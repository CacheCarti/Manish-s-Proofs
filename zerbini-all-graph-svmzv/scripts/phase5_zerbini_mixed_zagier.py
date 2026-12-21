import math
from fractions import Fraction
import sympy as sp

print("=== PHASE 5P: ZAGIER P_m SINGLE-VALUED DECOMPOSITION OF ASYMMETRIC Phi_{a,b}(z) ===")

def B_rat(j):
    if j == 0: return Fraction(1)
    if j == 1: return Fraction(-1, 2)
    b = sp.bernoulli(j)
    return Fraction(b.p, b.q)

def f_ab_poisson_coeffs(a, b):
    W = a + b
    tp = [sp.Integer(0)] * W
    for k in range(b):
        r = b - 1 - k
        eM = a + r
        rat = Fraction((-1) ** r * (math.perm(a + r - 1, r) if r > 0 else 1), math.factorial(k) * math.factorial(r) * (2 ** eM))
        ipow = (1 + k - eM) % 4
        tp[k] += sp.Rational(rat.numerator, rat.denominator) * (sp.I ** ipow)
    tm = [sp.Integer(0)] * W
    for k in range(a):
        r = a - 1 - k
        eM = b + r
        rat = Fraction((-1) ** (a + 1 + k) * (math.perm(b + r - 1, r) if r > 0 else 1), math.factorial(k) * math.factorial(r) * (2 ** eM))
        ipow = (1 + k - eM) % 4
        tm[k] += sp.Rational(rat.numerator, rat.denominator) * (sp.I ** ipow)
    if W % 2 == 0:
        c_rf = sp.Rational((-1) ** (W // 2 - 1), math.factorial(W))
    else:
        c_rf = sp.I * sp.Rational((-1) ** ((W - 1) // 2 + 1), math.factorial(W))
    m0_odd = c_rf * sp.Rational(-W, 2)
    return tp, tm, m0_odd

all_ab_ok = True
tot_cases = 0
for W in range(2, 9):
    for a in range(W + 1):
        b = W - a
        tot_cases += 1
        tp, tm, m0_odd = f_ab_poisson_coeffs(a, b)
        phi_re = [sp.simplify(((-1) ** r) * (tp[r] + tm[r])) for r in range(W - 1)]
        phi_im = [sp.simplify(((-1) ** r) * sp.I * (tp[r] - tm[r])) for r in range(W - 1)]
        p0_re = W % 2
        n_re = (W - p0_re) // 2
        al_re = [sp.Integer(0)] * n_re
        for k in range(n_re):
            r = p0_re + 2 * k
            al_re[k] = sp.simplify(phi_re[r] - sum(al_re[j] * sp.Rational(2 ** (r - p0_re - 2 * j), math.factorial(r - p0_re - 2 * j)) * sp.Rational(B_rat(r - p0_re - 2 * j).numerator, B_rat(r - p0_re - 2 * j).denominator) for j in range(k)))
        ok_re = all(
            sp.simplify(sum(al_re[j] * sp.Rational(2 ** (r - p0_re - 2 * j), math.factorial(r - p0_re - 2 * j)) * sp.Rational(B_rat(r - p0_re - 2 * j).numerator, B_rat(r - p0_re - 2 * j).denominator) for j in range(n_re) if p0_re + 2 * j <= r) - phi_re[r]) == 0
            for r in range(W - 1)
        )
        p0_im = 1 - (W % 2)
        n_im = (W - 1 - p0_im) // 2
        al_im = [sp.Integer(0)] * n_im
        for k in range(n_im):
            r = p0_im + 2 * k
            al_im[k] = sp.simplify(phi_im[r] - sum(al_im[j] * sp.Rational(2 ** (r - p0_im - 2 * j), math.factorial(r - p0_im - 2 * j)) * sp.Rational(B_rat(r - p0_im - 2 * j).numerator, B_rat(r - p0_im - 2 * j).denominator) for j in range(k)))
        ok_im = all(
            sp.simplify(sum(al_im[j] * sp.Rational(2 ** (r - p0_im - 2 * j), math.factorial(r - p0_im - 2 * j)) * sp.Rational(B_rat(r - p0_im - 2 * j).numerator, B_rat(r - p0_im - 2 * j).denominator) for j in range(n_im) if p0_im + 2 * j <= r) - phi_im[r]) == 0
            for r in range(W - 1)
        )
        if not (ok_re and ok_im):
            all_ab_ok = False
            print(f"  FAIL at (a,b)=({a},{b}) W={W}: ok_re={ok_re}, ok_im={ok_im}, phi_re={phi_re}, phi_im={phi_im}")
print(f"1. ALL (a, b) with 2 <= a+b <= 8 ({tot_cases} cases!) decompose EXACTLY into Zagier P_m^{{Re}}/P_m^{{Im}} (ZERO stray arg(1-z)!): {all_ab_ok}")
