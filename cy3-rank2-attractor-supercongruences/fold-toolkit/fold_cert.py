"""
fold_cert.py — FOLD-CERT (Engine 15)

1. Instant, axiom-free Lean 4.37.0 Bezout-witness emitters for large-integer
   coprimality and multi-integer gcd proofs (eliminates recursive `Nat.gcd`
   kernel timeouts inside `decide`).
2. Clean-room hostile-referee LaTeX linter (ASCII/pdfLaTeX safety, missing/unused
   refs & citations, balanced begin/end environments, and red-flag phrases).
"""

import math
import re
from typing import List, Dict

from .fold_peel import egcd, factor_int


def emit_lean_coprime_witness(a: int, b: int, theorem_name: str = "coprime_witness") -> str:
    """
    Emit a pure multiplication/addition Lean 4.37 theorem proving gcd(a, b) = 1
    via an explicit integer Bezout witness `x * a + y * b = 1` (axiom-free via `decide`).
    """
    g, x, y = egcd(a, b)
    if g != 1:
        raise ValueError(f"Expected coprime integers, got gcd({a}, {b}) = {g}")
    return (
        f"theorem {theorem_name} :\n"
        f"    (({x} : Int) * {a} + ({y} : Int) * {b} = 1) := by\n"
        f"  decide\n"
    )


def emit_lean_gcd_witness(nums: List[int], theorem_name: str = "gcd_witness") -> str:
    """
    Emit an axiom-free Lean 4.37 theorem certifying the exact gcd `g` of a list
    of positive integers via:
      (1) exact divisibility factorizations `n_i = g * q_i`,
      (2) explicit Bezout linear combination `sum c_i * n_i = g`, and
      (3) prime factorization of `g`.
    """
    if not nums or any(n <= 0 for n in nums):
        raise ValueError("nums must be a non-empty list of positive integers")
    g = nums[0]
    coeffs = [1]
    for n in nums[1:]:
        g_new, x, y = egcd(g, n)
        coeffs = [c * x for c in coeffs] + [y]
        g = g_new
    assert sum(c * n for c, n in zip(coeffs, nums)) == g

    fac = factor_int(g)
    fac_str = " * ".join(f"{p}" if e == 1 else f"{p} ^ {e}" for p, e in sorted(fac.items()))

    lines = [f"theorem {theorem_name} :"]
    for i, n in enumerate(nums):
        lines.append(f"    (({n} : Int) = {g} * {n // g}) ∧")
    bez = " + ".join(f"({c}) * {n}" for c, n in zip(coeffs, nums))
    lines.append(f"    (({bez} : Int) = {g}) ∧")
    lines.append(f"    (({g} : Nat) = {fac_str}) := by")
    lines.append("  decide")
    return "\n".join(lines) + "\n"


RED_FLAG_PATTERNS = [
    (r"verified to \d+ (decimal )?digits", "Numerical-only justification — replace with exact proof"),
    (r"and identically for", "Shortcut claim — verify every row/case explicitly!"),
    (r"obvious(ly)?|clearly|trivially", "Audit rigor: check no hidden step is skipped"),
    (r"TODO|FIXME|TBD|XXX", "Unresolved placeholder"),
    # FOLD-CERT v2 hostile-referee guards (absorbed from Paper 3 v2 audit):
    (r"F_0\s*=\s*D\\?,?\s*\\Phi_p\(\s*N\s*\)", "Overconvergence bug: F_0 must be D Phi_p(pN) = Phi_p(N) D, not D Phi_p(N)"),
    (r"c_\{p\^\{r-1\}\}\s*\\in\s*\\Z(?:_p|p)\^\\times", "Integrality bug: c_{p^{r-1}} is in Z_p (NOT always Z_p^x when p | num(alpha_s))"),
    (r"R\s*=\s*\\Z(?:_p|p)\\langle\s*z,\s*\(1\s*-\s*z\)\^\{-1\}\\rangle(?![^\n]*\\dagger)", "Algebra bug: Frobenius matrix lives over dagger algebra R^dagger, not Tate algebra R"),
]


def lint_tex_file(path: str) -> Dict[str, object]:
    """Run clean-room pdfLaTeX + hostile-referee checks on a .tex manuscript."""
    with open(path, encoding="utf-8") as f:
        txt = f.read()
    lines = txt.splitlines()

    non_ascii = [
        (i + 1, col + 1, ch)
        for i, line in enumerate(lines)
        for col, ch in enumerate(line)
        if ord(ch) > 127
    ]
    labels = set(re.findall(r"\\label\{([^}]+)\}", txt))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", txt))
    bibs = set(re.findall(r"\\bibitem\{([^}]+)\}", txt))
    cites = set()
    for m in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", txt):
        for k in m.split(","):
            cites.add(k.strip())

    begins = re.findall(r"\\begin\{([^}]+)\}", txt)
    ends = re.findall(r"\\end\{([^}]+)\}", txt)

    red_flags = []
    for i, line in enumerate(lines):
        for pat, msg in RED_FLAG_PATTERNS:
            if re.search(pat, line, flags=re.IGNORECASE):
                red_flags.append((i + 1, msg, line.strip()[:100]))

    return {
        "path": path,
        "lines": len(lines),
        "non_ascii_count": len(non_ascii),
        "non_ascii_sample": non_ascii[:10],
        "missing_refs": sorted(refs - labels),
        "missing_cites": sorted(cites - bibs),
        "unused_bibs": sorted(bibs - cites),
        "balanced_envs": sorted(begins) == sorted(ends),
        "red_flags": red_flags,
    }
