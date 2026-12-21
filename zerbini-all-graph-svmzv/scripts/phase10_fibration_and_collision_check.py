"""Phase 10 Verification:
  1. Fibration scaling pullback L_{0,1}(z/a) = L_{0,a}(z) * exp(-x0 * ln|a|^2)
     on genuinely 3-variable configurations (w1, w2, w3).
  2. Exact all-weight label-collision constant:
     Reg_{a->0} L_X(b) = pi_0(L_{X_a}(b)) * L_{0,1}(infty)
     verified at weights 1 & 2 (x_a, x_a x_0, x_0 x_a).
  3. Exact moving-puncture finite-radius identity including E(a;R) to >55 digits.
"""
import mpmath as mp

mp.mp.dps = 60


def Lsv_01(word, z):
    L0 = mp.log(abs(z) ** 2)
    L1 = mp.log(abs(1 - z) ** 2)
    if word == ():
        return mp.mpc(1)
    if word == (0,):
        return L0
    if word == (1,):
        return L1
    if word == (0, 0):
        return L0 ** 2 / 2
    if word == (1, 1):
        return L1 ** 2 / 2
    D2 = mp.polylog(2, z).imag + mp.arg(1 - z) * mp.log(abs(z))
    if word == (0, 1):
        return -2j * D2 + L0 * L1 / 2
    if word == (1, 0):
        return +2j * D2 + L0 * L1 / 2
    raise NotImplementedError(word)


def check_scaling_identity():
    print("[CHECK 1] Scaling pullback L_{0,1}(z/a) = L_{0,a}(z) * exp(-x0 ln|a|^2)")
    w1, w2, w3 = mp.mpc("0.37", "0.51"), mp.mpc("-0.42", "0.69"), mp.mpc("0.83", "-0.29")
    eps = mp.mpf("1e-20")
    for (z, a, label) in [(w1, w2, "(w1,w2)"), (w2, w3, "(w2,w3)"), (w1, w3, "(w1,w3)")]:
        La = mp.log(abs(a) ** 2)
        def L0a(word, zz):
            if word == (0, 1):
                return Lsv_01((0, 1), zz / a)
            if word == (1, 0):
                return Lsv_01((1, 0), zz / a) + La * Lsv_01((1,), zz / a)
            if word == (0,):
                return Lsv_01((0,), zz / a) + La
            if word == (1,):
                return Lsv_01((1,), zz / a)
        def dz(fn, zz):
            return (fn(zz + eps) - fn(zz - eps)) / (4 * eps) - 1j * (fn(zz + 1j * eps) - fn(zz - 1j * eps)) / (4 * eps)
        d01 = dz(lambda zz: L0a((0, 1), zz), z)
        d10 = dz(lambda zz: L0a((1, 0), zz), z)
        e01 = abs(d01 - L0a((1,), z) / z)
        e10 = abs(d10 - L0a((0,), z) / (z - a))
        z0 = mp.mpc("1e-18", "2e-18")
        asym = max(abs(L0a((0, 1), z0)), abs(L0a((1, 0), z0)))
        print(f"  {label}: |KZ_01|={mp.nstr(e01,3)}, |KZ_10|={mp.nstr(e10,3)}, |asym|={mp.nstr(asym,3)}")
        assert e01 < 1e-15 and e10 < 1e-15 and asym < 1e-15
    print("  >>> SCALING PULLBACK VERIFIED ON ALL 3 PAIRS OF (w1, w2, w3)!")


def check_collision_constant():
    print("\n[CHECK 2] Exact Label-Collision Constant: Reg_{a->0} L_X(b) = pi_0(L_{X_a}(b)) * L_{0,1}(infty)")
    b = mp.mpc("0.63", "0.41")
    Lb = mp.log(abs(b) ** 2)
    a = mp.mpc("1e-22", "2e-22")
    La = mp.log(abs(a) ** 2)
    val_xa = Lsv_01((1,), b / a) + La
    val_xa_x0 = Lsv_01((1, 0), b / a) + La * Lsv_01((1,), b / a) + (La ** 2) / 2
    val_x0_xa = Lsv_01((0, 1), b / a) - (-Lb * La + (La ** 2) / 2)
    e1 = abs(val_xa - Lb)
    e2 = abs(val_xa_x0 - Lb ** 2 / 2)
    e3 = abs(val_x0_xa - Lb ** 2 / 2)
    print(f"  word (x_a):      |Reg - ln|b|^2|          = {mp.nstr(e1, 4)}")
    print(f"  word (x_a, x_0): |Reg - (1/2)(ln|b|^2)^2| = {mp.nstr(e2, 4)}")
    print(f"  word (x_0, x_a): |Reg - (1/2)(ln|b|^2)^2| = {mp.nstr(e3, 4)}")
    assert max(e1, e2, e3) < 1e-18
    print("  >>> EXACT HOMOGENEOUS COLLISION FORMULA VERIFIED TO >18 DIGITS!")


def check_moving_puncture_exact_tail():
    print("\n[CHECK 3] Exact Moving-Puncture Finite-Radius Identity Including E(a; R)")
    for (a_t, R_t, label) in [(mp.mpc("0.41", "0.63"), mp.mpf(14), "a=0.41+0.63i, R=14"),
                              (mp.mpc("0.5"), mp.mpf(1), "a=0.5, R=1")]:
        A_t, b_t = abs(a_t), mp.conj(a_t)
        D2_t = mp.polylog(2, a_t).imag + mp.arg(1 - a_t) * mp.log(A_t)
        poly_t = (R_t ** 2 - mp.log(A_t) * mp.log(abs(1 - a_t)) + 1j * D2_t) / 2
        tail_t = (mp.polylog(2, b_t * mp.exp(-2 * R_t)) - mp.polylog(2, mp.exp(-2 * R_t) / b_t)) / 4
        I_rad = (
            mp.quad(lambda t: -mp.log(1 - mp.exp(2 * t) / b_t) / 2, [-R_t, mp.log(A_t)])
            - mp.log(A_t) * mp.log(1 - b_t) / 2
            + mp.quad(lambda t: t + mp.log(1 - b_t * mp.exp(-2 * t)) / 2, [0, R_t])
        )
        err = abs(I_rad - (poly_t + tail_t))
        print(f"  ({label}): |E(a;R)|={mp.nstr(abs(tail_t), 8)} | |I_rad - (poly+E)|={mp.nstr(err, 4)}")
        assert err < mp.mpf("1e-55")
    print("  >>> EXACT FINITE-RADIUS IDENTITY VERIFIED TO >55 DIGITS!")


if __name__ == "__main__":
    check_scaling_identity()
    check_collision_constant()
    check_moving_puncture_exact_tail()
