# Certified New World-Record Lower Bound for the Fourier Entropy–Influence Constant ($C_{71}$)

**Author:** Jagrit Vats (Independent Researcher, Bengaluru, India · [github.com/jagritvats](https://github.com/jagritvats))  
**Repository:** [github.com/jagritvats/fei-c71-record](https://github.com/jagritvats/fei-c71-record)

**Certified Lower Bound:**
$$C_{71} = C_{\mathrm{FEI}} \ge C_{\mathrm{mon}} \ge \mathbf{6.521851167347822397084357798334\dots}$$

This repository contains the complete, self-contained verification artifacts accompanying the manuscript *"Breaking the Fourier Entropy–Influence Lower Bound Record via Single-Variable Fixing and Edge-Gap Injection on $\mathrm{AG}(2,3)$"* and the pull request updating `constants/71a.md` in [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems).

---

## Summary of Certified Witnesses

All witnesses are explicit, finite, balanced, monotone Boolean functions strictly surpassing the August 2026 record ($6.521845710923046575\dots$, Numaro, `doi:10.5281/zenodo.21497769`) via our **Universal Single-Variable Fixing & Edge-Gap Injection Theorem** applied to the $9$ isolated gap edges of the $\mathrm{AG}(2,3) = \mathbb{F}_3^2$ $2$-vs-$2$ trinary core $L_0$:

| Witness | Variables $n$ | Exact Total Influence $I[f]$ | Certified Lower Bound (`mpmath.iv`, 100 digits) | Gain vs. Aug 2026 |
| :--- | ---: | :--- | :--- | :--- |
| $F_{\mathrm{AG}}$ (Aug 2026 baseline) | $18$ | $261 / 128$ | $6.521845710923046575658143972948\dots$ | baseline |
| **$F_{162}$** (1-level gap injection) | $162$ | $68{,}013 / 32{,}768$ | $6.521850083658612443633672199029\dots$ | $+4.372735 \times 10^{-6}$ |
| **$F_{621}$** (4-step spine injection) | $621$ | $1{,}146{,}757{,}521{,}141 / 549{,}755{,}813{,}888$ | $6.521850931662041488586443410604\dots$ | $+5.220738 \times 10^{-6}$ |
| **$Q_1$** (depth-1 coupled spine) | $2{,}481$ | exact rational | $6.521850931662041488586443410604\dots$ | $+5.220738 \times 10^{-6}$ |
| **$Q_2$** (depth-2 coupled spine) | $89{,}313$ | exact rational | $6.521851156735385638793214674476\dots$ | $+5.445812 \times 10^{-6}$ |
| **$Q_{20}$** (depth-20 coupled spine) | $9.212 \times 10^{32}$ | exact rational | **$6.521851167347822397084357798334\dots$** | **$+5.456424 \times 10^{-6}$** |

Fixed-point enclosure (IVT / contraction-certified, width $\le 1.57 \times 10^{-80}$):
$$C_* \in [6.52185116734782239708435779833475547\dots,\; 6.52185116734782239708435779833475548\dots].$$

---

## Independent Verification (< 5 seconds)

### 1. Exact Rational WHT + 100-Digit Interval Certification (`certify_fei_record.py`)
```bash
pip install -r requirements.txt
python certify_fei_record.py
```
Verifies:
- Exact integer/rational Walsh–Hadamard transforms and Parseval identities (`fractions.Fraction`),
- Two exhaustive $2^{13} = 8{,}192$ brute-force truth-table checks of the Universal Edge-Gap Injection Theorem (distinct flipped bits with $\mathrm{Maj}_5$, same flipped bit $c_2 = 2$ with $\mathrm{Maj}_3 \circ_1 \mathrm{Maj}_3$, plus the shared-block entropy-loss check),
- 100-digit outward-rounded `mpmath.iv` enclosures for $F_{\mathrm{AG}}, F_{162}, F_{621}, Q_1, \dots, Q_{20}$ and the fixed point $(\mu_*, C_*)$.

### 2. Pure-Core Lean 4.36.0 Kernel Proof (`HI1_FEI_Record.lean`)
```bash
lean HI1_FEI_Record.lean
```
Zero external dependencies (no Mathlib required), zero `sorry`, zero custom axioms, zero `native_decide`. Kernel-verifies:
- `FEIRecord.ag23_cross_intersecting`, `ag23_exact_balance`, `ag23_monotone` (all $512 \times 9$ edges of $L_0$),
- `FEIRecord.ag23_gap_exact_cover`, `ag23_gap_edges_isolated`, `ag23_exact_influences` ($I_{x_p} = 57/256$, $I[F_{\mathrm{AG}}] = 261/128$),
- `FEIRecord.single_var_fixing_global_monotone` & `ag23_injection_global_monotone` (abstract & instantiated global monotonicity of Single-Variable Fixing).

---

## Contents

- `certify_fei_record.py` — Standalone exact rational + 100-digit `mpmath.iv` certifier
- `HI1_FEI_Record.lean` — Pure-core Lean 4.36.0 formalization
- `paper.tex` — Complete LaTeX manuscript (`amsart`)
- `.github/workflows/verify.yml` — Automated CI running both Python & Lean 4 verification
- `CITATION.cff` / `.zenodo.json` — Archival citation metadata

## AI-Assistance Disclosure
Large language models assisted with exploratory search, verification-script scaffolding, and LaTeX exposition. All proofs and references were independently audited by the author, and every mathematical claim is certified by deterministic exact rational arithmetic, 100-digit outward-rounded `mpmath.iv` interval arithmetic, and the Lean 4.36.0 kernel.
