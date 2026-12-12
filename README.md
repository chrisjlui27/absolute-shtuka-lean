# Track 4: Lean sandbox for candidate C (q-integers in ℤ[q])

_Dec 9, 2026. Lean v4.36.0, Mathlib tag v4.36.0 (fc4f59e5), built from source. Every theorem below compiles with no `sorry`; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound` (see `QSandbox/Check.lean`)._

## Bottom line

1. **The arithmetic of candidate C is now formal.** In ℤ[q], [n]_q has exact addition, it factors into cyclotomics, at q = 1 its size is n, its prime-level part has size rad n, and the dropped part is exactly the Frobenius pullbacks.
2. **The A–C bridge is formal.** Buium's δ_p sits inside ℤ[q] as the p-derivation of the Λ-ring, and A's additivity defect is the toric obstruction.
3. **Conditional abc is proved.** Take the q-identity [a] + q^a[b] = [c] and any additive D. Assume (Trunc), (NV) and (Ar). Then c^(1−ε) ≤ K · rad a · rad b · rad c. Coprimality and (Ad) come for free in ℤ[q]; Euclid's algorithm works there (Bezout, not only over ℚ).
4. **Two precise breaks:**
   - For D = d/dq, 2·W(1) = a·b·c exactly. So (Ar) fails by a full factor of c, and nothing is truncated.
   - **New no-go:** a derivation of ℚ[q] that kills Frobenius pullbacks to first order (Φ_{p²} ∣ D Φ_{p²} for every prime p) is zero. So the truncating derivative of the literature pass (§3.2, P7) **cannot be a derivation of the polynomial ring**. It has to live on a completion (Habiro ring), or it is not a derivation.

## What is proved (file `QSandbox/QInteger.lean` unless noted)

| Lean name | Statement | Role |
|---|---|---|
| `qint_add` | [a+b]_q = [a]_q + q^a [b]_q | (Ad), exact |
| `qint_eq_prod_cyclotomic` | [n]_q = ∏_{d∣n, d>1} Φ_d | factorization |
| `prod_eval_one_cyclotomic` | ∏_{d∣n, d>1} Φ_d(1) = n | diagonal size log n (bridge 4) |
| `qrad_eval_one` | ∏_{p∣n prime} Φ_p(1) = rad n | truncation gives log rad n |
| `qint_eq_qrad_mul_qcof`, `qcof_eval_one` | [n] = qrad·qcof, and rad n · qcof(1) = n | dropped part has size n/rad n |
| `cyclotomic_prime_pow_eq_psi` | Φ_{p^{k+1}} = ψ^{p^k} Φ_p | dropped points = Frobenius pullbacks |
| `C_dvd_psi_sub_pow`, `delta_qint_eval_one` | p ∣ ψ^p f − f^p in ℤ[q]; p·δ_p([n]_q)(1) = n − n^p | bridge 1: A ⊂ C |
| `Cp_eq_toric_obstruction` | c^p·δ_toric(1 − a/c) = ((a+b)^p − a^p − b^p)/p | bridge 2: A's defect |
| `isCoprime_qint`, `isCoprime_X_qint` | gcd(a,b) = 1 ⇒ [a]_q, [b]_q coprime in ℤ[q]; q coprime to [c]_q | coprimality |
| `trunc_wronskian_dvd`, `size_bound` | abstract Mason–Stothers step over any ring with ev : R → ℤ | engine |
| `qabc_conditional` | (Trunc) + (NV) + (Ar) ⇒ c^(1−ε) ≤ K·rad a·rad b·rad c | conditional abc |
| `wr_int_eq_zero` | Der(ℤ) = 0, so W = 0 over ℤ | why we need ℤ[q] |
| `two_mul_wr_derivative_eval_one` | for d/dq, 2·W(1) = abc | break 1 |
| `trunc_of_kills_dropped` | Leibniz D killing the dropped factors ⇒ (Trunc) | P7 ⇒ truncation |
| `no_frobenius_killing_derivation` (`NoGo.lean`) | D ∈ Der(ℚ[q]), Φ_{p²} ∣ D Φ_{p²} ∀p ⇒ D = 0 | break 2 |

## The hypotheses, stated explicitly

In `qabc_conditional`, D : ℤ[q] → ℤ[q] is only assumed additive. The three hypotheses are:
- **(Trunc)** [a] ∣ qrad(a)·D[a], q^a[b] ∣ q^a·qrad(b)·D(q^a[b]), and [c] ∣ qrad(c)·D[c].
- **(NV)** W(1) ≠ 0, where W = A·D B − B·D A.
- **(Ar)** |W(1)| ≤ K·a·b·c^ε. This is the missing Archimedean size with positivity.

How to read this honestly: D may depend on the triple. If it does, the hypotheses are close to restating abc (Pasten's circularity). The content is that ℤ[q] gives (Ad) and coprimality for free, and that the derivative route through P7 is closed on ℚ[q].

## Where it breaks, and what that says

- **d/dq** satisfies (Ad) and (NV) but has (Ar) off by a factor c: W(1) = abc/2. It also fails (Trunc) whenever n is not prime (for example n = 4 or 6): [n]_q is squarefree in ℚ[q], so the dropped factors cannot divide [n]_q′. This last point is not formalized.
- **Any derivation of ℚ[q]** is g·d/dq. Killing Φ_{p²} forces Φ_{p²} ∣ g for every p. The degree p(p−1) grows, so g = 0.
- **Open question this raises (not checked):** Does the Habiro ring, or another completion of ℤ[q], have a nonzero element divisible by every Φ_{p²}? If Habiro's injectivity results for infinite sets of roots of unity apply, it may not. In that case the truncating operator must be a non-derivation, such as a Frobenius-twisted (Buium-style) operator, or it must live on an Archimedean or analytic version.

## §10 Habiro no-escape (`QSandbox/HabiroNoGo.lean`, track 5 thread)

`habiro_no_escape`: for any ℤ[q]-algebra R whose elements evaluate at q = 1 and q = ζ_{p²} through polynomials (true for the Habiro ring by definition), a derivation D with Φ_{p²} ∣ D Φ_{p²} for all p has (D q)(1) = 0, so `habiro_wronskian_eval_one_eq_zero`: the Wronskian vanishes at q = 1 and (NV) fails. Details: `research/track5-derivative/habiro-fact-verification.md`.

## §11 Cyclotomic Liouville inequality (`QSandbox/Liouville.lean`, Dec 10, 2026)

| Lean name | Statement | Role |
|---|---|---|
| `liouville_cyclotomic_one` | Φ_n^{e_n} ∣ f for prime powers n ∈ s ⇒ ∏ (minFac n)^{e_n} ∣ f(1) | Liouville, divisibility form |
| `liouville_log` | f(1) ≠ 0 ⇒ Σ_{n∈s} ord_{Φ_n}(f)·Λ(n) ≤ log\|f(1)\| | Liouville, log form (μ ≤ log\|f(1)\|) |
| `logMahlerMeasure_int_nonneg` | f ∈ ℤ[q] nonzero ⇒ m(f) ≥ 0 | Archimedean companion (Mathlib's Mahler measure) |
| `rad_mul_prod_dropped` | rad n · ∏_{p^k ∣ n, k≥2} p = n | dropped points carry n / rad n |
| `qabc_of_frobenius_mult` | F vanishes at every ζ_{p^k} (k ≥ 2, p^k ∣ abc), F(1) ≠ 0, \|F(1)\| ≤ K·a·b·c^ε ⇒ c^(1−ε) ≤ K·rad a·rad b·rad c | conditional abc with **no derivative** |
| `qabc_of_mu` | μ_s(F) ≥ log(abc/R), log\|F(1)\| ≤ log K + log ab + ε log c ⇒ (1−ε) log c ≤ log K + log R | the memo's interface Prop, log form |
| `trunc_frobenius_mult` | (Trunc) ⇒ the Wronskian vanishes at every Frobenius-pullback point | (Trunc) is exactly Frobenius multiplicity |
| `qabc_conditional'` | §6 re-proved as `trunc_frobenius_mult` + Liouville + (Ar) | factorization of the old proof |
| `trivialF_eval_dvd` (`Sharpness.lean`) | every F with the Frobenius multiplicity has trivialF(1) ∣ F(1), trivialF = ∏ dropped Φ_{p^k} | Liouville is sharp |
| `exists_frobenius_mult_iff` (`Sharpness.lean`) | an F with (Mult), F(1) ≠ 0, \|F(1)\| ≤ K·a·b·c^ε exists ⇔ abc ≤ rad(a)rad(b)rad(c)·K·a·b·c^ε | **the interface is equivalent to abc**, so Liouville alone cannot force it |

What this changes: (NV) and (Ar) are now hypotheses on a single polynomial F, with D gone. Liouville supplies the lower bound \|F(1)\| ≥ abc/rad for free, so (Ar) is the only Archimedean input left, and it is a pure upper bound. The open problem is to construct F: Frobenius-pullback multiplicity, F(1) ≠ 0, and \|F(1)\| ≤ K·a·b·c^ε. Liouville also shows (Ar) cannot be weakened: with the Frobenius multiplicity in place, \|F(1)\| ≥ abc/rad always holds.

## How to build

Use `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` in this folder. The Mathlib cache host is blocked in the cloud environment, so the first `lake build` compiles about 5,900 Mathlib modules from source (about 1 hour on 4 cores). After that, `lake build QSandbox` checks everything, and `lake env lean QSandbox/Check.lean` prints the axioms.
