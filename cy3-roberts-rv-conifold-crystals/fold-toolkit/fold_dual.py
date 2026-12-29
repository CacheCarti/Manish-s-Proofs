"""
fold_dual.py — FOLD-DUAL (Engine 12)

Exact rational Lagrange bilinear concomitant J(t=0) for balanced hypergeometric
Picard-Fuchs operators:
    D_n u = [e^{-t/2}(d_t - a_u)^n - sign * e^{t/2}(d_t + a_u)^n] u = 0,
paired with its adjoint shifted by b_v = 1/2 - a_u:
  * Self-dual (a_u = b_v = 1/4): odd n -> symmetric (GO_n), even n -> skew-symmetric (GSp_n).
  * Non-self-dual (e.g. D.3: a_u = 1/6, b_v = 1/3): pairs L_6 (1/3) with L_6_bar (2/3).
"""

from fractions import Fraction
import math
from typing import Dict, List, Optional, Tuple

Matrix = List[List[Fraction]]


def _to_frac(x) -> Fraction:
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x, 1)
    if isinstance(x, tuple) and len(x) == 2:
        return Fraction(x[0], x[1])
    return Fraction(x)


def compute_lagrange_concomitant(n: int, a_u, b_v=None, sign: int = 1) -> Matrix:
    """Compute exact n x n J[i][j] = coeff of v^{(i)}(0) * u^{(j)}(0) in B(v, u)|_{t=0}."""
    au = _to_frac(a_u)
    bv = Fraction(1, 2) - au if b_v is None else _to_frac(b_v)
    if au + bv != Fraction(1, 2):
        raise ValueError(f"Expected a_u + b_v == 1/2, got {au} + {bv}")
    if sign not in (1, -1):
        raise ValueError(f"sign must be +1 or -1, got {sign}")

    J: Matrix = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for coeff_term, sv, su in ((1, -bv, -au), (-sign, bv, au)):
        for k in range(n):
            m = (n - 1) - k
            s_alt = (-1) ** k
            for i in range(k + 1):
                ci = math.comb(k, i) * (sv ** (k - i))
                for j in range(m + 1):
                    cj = math.comb(m, j) * (su ** (m - j))
                    J[i][j] += coeff_term * s_alt * ci * cj
    return J


def is_symmetric(M: Matrix) -> bool:
    n = len(M)
    return all(M[i][j] == M[j][i] for i in range(n) for j in range(n))


def is_skew_symmetric(M: Matrix) -> bool:
    n = len(M)
    return all(M[i][j] == -M[j][i] for i in range(n) for j in range(n))


def mat_mul(A: Matrix, B: Matrix) -> Matrix:
    r, k, c = len(A), len(B), len(B[0])
    return [
        [sum((A[i][m] * B[m][j] for m in range(k)), Fraction(0)) for j in range(c)]
        for i in range(r)
    ]


def mat_transpose(A: Matrix) -> Matrix:
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def check_mum_duality(n: int, p: int = 5) -> Dict[str, object]:
    """Verify N^T J_MUM = -J_MUM N and D^T J_MUM D = p^{n-1} J_MUM."""
    J_mum = [[Fraction((-1) ** i if i + j == n - 1 else 0) for j in range(n)] for i in range(n)]
    N = [[Fraction(1 if j == i + 1 else 0) for j in range(n)] for i in range(n)]
    D = [[Fraction(p ** i if i == j else 0) for j in range(n)] for i in range(n)]
    NtJ = mat_mul(mat_transpose(N), J_mum)
    JN = mat_mul(J_mum, N)
    DJD = mat_mul(mat_transpose(D), mat_mul(J_mum, D))
    return {
        "n": n,
        "p": p,
        "J_MUM": J_mum,
        "N_transpose_J_eq_minus_J_N": all(NtJ[i][j] == -JN[i][j] for i in range(n) for j in range(n)),
        "D_J_D_eq_p_pow_n_minus_1_J": all(DJD[i][j] == (p ** (n - 1)) * J_mum[i][j] for i in range(n) for j in range(n)),
        "is_symmetric": is_symmetric(J_mum),
        "is_skew_symmetric": is_skew_symmetric(J_mum),
    }


def submatrix(M: Matrix, idxs: List[int]) -> Matrix:
    return [[M[i][j] for j in idxs] for i in idxs]


def inv_2x2(M: Matrix) -> Optional[Matrix]:
    det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    if det == 0:
        return None
    return [[M[1][1] / det, -M[0][1] / det], [-M[1][0] / det, M[0][0] / det]]


def analyze_2x2_block(
    J_2x2: Matrix,
    scale: Tuple[Fraction, Fraction] = (Fraction(1), Fraction(1)),
) -> Dict[str, object]:
    """Rescale 2x2 sub-block by (s0, s1), invert, and find rational isotropic lines of J_inv."""
    sc = [_to_frac(scale[0]), _to_frac(scale[1])]
    J_eta = [[J_2x2[i][j] * sc[i] * sc[j] for j in range(2)] for i in range(2)]
    det = J_eta[0][0] * J_eta[1][1] - J_eta[0][1] * J_eta[1][0]
    J_inv = inv_2x2(J_eta)
    iso: List[Tuple[Fraction, Fraction]] = []
    if J_inv is not None and is_symmetric(J_inv):
        a, b, c = J_inv[0][0], J_inv[0][1], J_inv[1][1]
        if a == 0:
            iso.append((Fraction(1), Fraction(0)))
            iso.append((Fraction(1), -2 * b / c) if c != 0 else (Fraction(0), Fraction(1)))
        else:
            disc = b * b - a * c
            if disc >= 0:
                rn, rd = math.isqrt(disc.numerator), math.isqrt(disc.denominator)
                if rn * rn == disc.numerator and rd * rd == disc.denominator:
                    sq = Fraction(rn, rd)
                    iso.append(((-b + sq) / a, Fraction(1)))
                    if sq != 0:
                        iso.append(((-b - sq) / a, Fraction(1)))
    return {"J_eta": J_eta, "det": det, "J_eta_inv": J_inv, "isotropic_lines_of_J_inv": iso}


def matrix_rank(M: Matrix) -> int:
    """Exact rank of a Fraction matrix via Gaussian elimination."""
    A = [row[:] for row in M]
    rows, cols = len(A), len(A[0])
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(cols)]
        r += 1
        if r == rows:
            break
    return r


def compute_lagrange_concomitant_balanced(alphas: List, z=1) -> Matrix:
    """
    Exact n x n Lagrange bilinear concomitant J(z) in the Euler jet basis
    (1, theta, ..., theta^{n-1}) for any balanced self-adjoint hypergeometric
    operator L_n = theta^n - z * prod_{j=1}^n (theta + alpha_j) where the
    multiset {alpha_j} equals {1 - alpha_j} (so Q(-theta - 1) = (-1)^n Q(theta)
    and L_n^* = (-1)^n L_n, satisfying u*L_n(v) - (-1)^n L_n(u)*v = theta(u^T J(z) v)).
    """
    al = [_to_frac(a) for a in alphas]
    n = len(al)
    zv = _to_frac(z)
    if sorted(al) != sorted(Fraction(1) - a for a in al):
        raise ValueError(f"Multiset {al} is not self-dual ({{a}} != {{1-a}})")

    Q: List[Fraction] = [Fraction(1)]
    for a in al:
        nxt = [Fraction(0)] * (len(Q) + 1)
        for i, c in enumerate(Q):
            nxt[i] += c * a
            nxt[i + 1] += c
        Q = nxt

    J: Matrix = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    # Contribution of theta^n
    for j in range(n):
        J[j][n - 1 - j] += Fraction((-1) ** j)
    # Subtract z * Q(theta) shifted by theta^j(z u) = z (theta + 1)^j u
    for k, ck in enumerate(Q):
        for j in range(k):
            s_alt = (-1) ** j
            col = k - 1 - j
            for a in range(j + 1):
                J[a][col] -= zv * ck * s_alt * math.comb(j, a)
    return J
