/-
Track 4 sandbox: candidate C (q-integers in ℤ[q], the Λ-ring / Habiro direction).

Contents
  §1  q-integers, exact addition (Ad), cyclotomic factorization.
  §2  Diagonal size: measured at q = 1, [n]_q has size n (log n), prime-level factors give rad n,
      the dropped factors are Frobenius pullbacks Φ_{p^{k+1}} = ψ^{p^k} Φ_p.
  §3  Bridge A ⊂ C: δ_p([n]_q) ∈ ℤ[q] and δ_p([n]_q)(1) = (n - n^p)/p (Buium's δ_p).
  §4  Bridge A: additivity defect C_p(a,b) = c^p · δ_toric(1 - a/c).
  §5  Euclid in ℤ[q]: coprime a, b ⇒ [a]_q, [b]_q coprime in ℤ[q] (Bezout, not just over ℚ).
  §6  Conditional abc: (Ad) + (Trunc) + (NV) + (Ar) ⇒ abc, over any ring with an evaluation to ℤ;
      specialised to the q-integer triple [a] + q^a [b] = [c].
  §7  Where it breaks: for D = d/dq, 2·W(1) = a·b·c, so (Ar) fails by a full factor of c.
      Over ℤ, every derivation is zero, so (NV) fails.
  §8  (Trunc) follows from "D kills Frobenius pullbacks to first order" (P7).
-/
import QSandbox.Imports

open Polynomial Finset

namespace QSandbox

/-! ## §1 q-integers -/

/-- The q-integer `[n]_q = 1 + q + ⋯ + q^(n-1) ∈ ℤ[q]`. -/
noncomputable def qint (n : ℕ) : ℤ[X] := ∑ i ∈ range n, X ^ i

@[simp] lemma qint_zero : qint 0 = 0 := by simp [qint]

@[simp] lemma qint_one : qint 1 = 1 := by simp [qint]

/-- **(Ad)** exact addition law: `[a + b]_q = [a]_q + q^a [b]_q`. -/
theorem qint_add (a b : ℕ) : qint (a + b) = qint a + X ^ a * qint b := by
  unfold qint
  rw [Finset.sum_range_add, Finset.mul_sum]
  simp [pow_add]

/-- `(q - 1)[n]_q = q^n - 1`. -/
theorem qint_mul_X_sub_one (n : ℕ) : (X - 1) * qint n = X ^ n - 1 := mul_geom_sum X n

/-- Specialisation to q = 1 recovers n. -/
@[simp] theorem qint_eval_one (n : ℕ) : (qint n).eval 1 = n := by
  simp [qint]

/-- `[n]_q = ∏_{d ∣ n, d > 1} Φ_d(q)`. -/
theorem qint_eq_prod_cyclotomic {n : ℕ} (hn : 0 < n) :
    qint n = ∏ d ∈ n.divisors.erase 1, cyclotomic d ℤ :=
  (prod_cyclotomic_eq_geom_sum hn ℤ).symm

/-- `[m]_q ∣ [m k]_q`. -/
theorem qint_dvd_qint_mul (m k : ℕ) : qint m ∣ qint (m * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, qint_add]
    exact dvd_add ih (dvd_mul_left _ _)

/-! ## §2 The diagonal size, truncation, and Frobenius pullbacks -/

/-- Measured by its intersection with the section q = 1, `[n]_q` has size n:
`∏_{d ∣ n, d > 1} Φ_d(1) = n`. (Taking logs: `∑ Λ(d) = log n`.) -/
theorem prod_eval_one_cyclotomic {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors.erase 1, (cyclotomic d ℤ).eval 1 = n := by
  rw [← eval_prod, ← qint_eq_prod_cyclotomic hn, qint_eval_one]

/-- The prime-level truncation of `[n]_q`: keep only `Φ_p` for primes `p ∣ n`. -/
noncomputable def qrad (n : ℕ) : ℤ[X] := ∏ p ∈ n.primeFactors, cyclotomic p ℤ

/-- At q = 1 the truncation has size `rad n`. -/
theorem qrad_eval_one (n : ℕ) :
    (qrad n).eval 1 = ((UniqueFactorizationMonoid.radical n : ℕ) : ℤ) := by
  rw [qrad, eval_prod, Nat.radical_eq_prod_primeFactors]
  push_cast
  refine Finset.prod_congr rfl fun p hp => ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact eval_one_cyclotomic_prime

theorem primeFactors_subset_divisors_erase_one (n : ℕ) :
    n.primeFactors ⊆ n.divisors.erase 1 := by
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  refine Finset.mem_erase.2 ⟨hp'.one_lt.ne', ?_⟩
  exact Nat.mem_divisors.2 ⟨Nat.dvd_of_mem_primeFactors hp, (Nat.mem_primeFactors.1 hp).2.2⟩

/-- The truncation divides the q-integer. -/
theorem qrad_dvd_qint {n : ℕ} (hn : 0 < n) : qrad n ∣ qint n := by
  rw [qint_eq_prod_cyclotomic hn, qrad]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (primeFactors_subset_divisors_erase_one n)

/-- The dropped factors: `[n]_q = qrad n * qcof n`. -/
noncomputable def qcof (n : ℕ) : ℤ[X] :=
  ∏ d ∈ n.divisors.erase 1 \ n.primeFactors, cyclotomic d ℤ

theorem qint_eq_qrad_mul_qcof {n : ℕ} (hn : 0 < n) : qint n = qrad n * qcof n := by
  rw [qint_eq_prod_cyclotomic hn, qrad, qcof, mul_comm,
    Finset.prod_sdiff (primeFactors_subset_divisors_erase_one n)]

/-- At q = 1 the dropped factors have size `n / rad n`. -/
theorem qcof_eval_one {n : ℕ} (hn : 0 < n) :
    ((UniqueFactorizationMonoid.radical n : ℕ) : ℤ) * (qcof n).eval 1 = n := by
  rw [← qrad_eval_one, ← eval_mul, ← qint_eq_qrad_mul_qcof hn, qint_eval_one]

/-- The Adams operation / Frobenius lift `ψ^m : q ↦ q^m` on ℤ[q]. -/
noncomputable abbrev psi (m : ℕ) : ℤ[X] →ₐ[ℤ] ℤ[X] := expand ℤ m

/-- **Frobenius pullbacks.** `Φ_{p^{k+1}} = ψ^{p^k} Φ_p`. So the cyclotomic points dropped by the
truncation (`ζ_{p^k}`, `k ≥ 2`) are exactly Frobenius pullbacks of prime-level points. -/
theorem cyclotomic_prime_pow_eq_psi {p : ℕ} (hp : p.Prime) (k : ℕ) :
    cyclotomic (p ^ (k + 1)) ℤ = psi (p ^ k) (cyclotomic p ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [cyclotomic_prime_pow_eq_geom_sum hp, cyclotomic_prime, psi, map_sum]
  simp [expand_X]

/-! ## §3 Bridge A ⊂ C: Buium's δ_p inside ℤ[q] -/

/-- Frobenius congruence: `ψ^p f ≡ f^p (mod p)` in ℤ[q]. -/
theorem C_dvd_psi_sub_pow {p : ℕ} (hp : p.Prime) (f : ℤ[X]) :
    C (p : ℤ) ∣ psi p f - f ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h : map (Int.castRingHom (ZMod p)) (psi p f - f ^ p) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, psi, map_expand, ZMod.expand_card, sub_self]
  have := congrArg (fun g => g.coeff i) h
  simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom] using this

/-- The p-derivation of the Λ-ring ℤ[q]: `δ_p f = (ψ^p f - f^p)/p`. -/
noncomputable def delta {p : ℕ} (hp : p.Prime) (f : ℤ[X]) : ℤ[X] :=
  (C_dvd_psi_sub_pow hp f).choose

theorem delta_spec {p : ℕ} (hp : p.Prime) (f : ℤ[X]) :
    psi p f - f ^ p = C (p : ℤ) * delta hp f :=
  (C_dvd_psi_sub_pow hp f).choose_spec

/-- **Bridge identity 1.** `δ_p([n]_q)` lies in ℤ[q] and at q = 1 it is Buium's
`δ_p(n) = (n - n^p)/p`. -/
theorem delta_qint_eval_one {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p : ℤ) * (delta hp (qint n)).eval 1 = n - n ^ p := by
  have := congrArg (eval 1) (delta_spec hp (qint n))
  simp only [eval_sub, eval_pow, eval_mul, eval_C, psi, expand_eval, one_pow,
    qint_eval_one] at this
  exact this.symm

theorem delta_qint_eval_one' {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (delta hp (qint n)).eval 1 = ((n : ℤ) - n ^ p) / p := by
  rw [← delta_qint_eval_one hp n, Int.mul_ediv_cancel_left]
  exact_mod_cast hp.ne_zero

/-! ## §4 Bridge A: the additivity defect is the toric obstruction -/

/-- **Bridge identity 2.** For the toric lift `z ↦ z^p`, `δ(1 - z) = ((1 - z^p) - (1 - z)^p)/p`.
At `z = a/c` with `a + b = c`: `c^p δ(1 - a/c) = C_p(a,b) = ((a+b)^p - a^p - b^p)/p`. -/
theorem Cp_eq_toric_obstruction (p : ℕ) {a b c : ℚ} (hc : c ≠ 0) (habc : a + b = c) :
    c ^ p * ((1 - (a / c) ^ p) - (1 - a / c) ^ p) / p = ((a + b) ^ p - a ^ p - b ^ p) / p := by
  have h1 : c ^ p * (a / c) ^ p = a ^ p := by rw [← mul_pow, mul_div_cancel₀ _ hc]
  have h2 : c ^ p * (1 - a / c) ^ p = b ^ p := by
    rw [← mul_pow]
    congr 1
    field_simp
    linarith
  rw [mul_sub, mul_sub, mul_one, h1, h2, habc]

/-! ## §5 Euclid's algorithm in ℤ[q] -/

/-- If `gcd(a, b) = 1` then `[a]_q` and `[b]_q` generate the unit ideal of ℤ[q]. -/
theorem isCoprime_qint {a b : ℕ} (h : Nat.Coprime a b) : IsCoprime (qint a) (qint b) := by
  induction a, b using Nat.gcd.induction with
  | H0 n =>
    have : n = 1 := by simpa [Nat.Coprime] using h
    subst this
    simpa using isCoprime_one_right
  | H1 m n hm ih =>
    have h' : Nat.Coprime (n % m) m := by
      unfold Nat.Coprime at h ⊢; rwa [Nat.gcd_rec] at h
    have key := ih h'
    -- [n] = [n % m] + q^(n % m) [m (n / m)], and [m] ∣ [m (n/m)]
    obtain ⟨t, ht⟩ := qint_dvd_qint_mul m (n / m)
    have hn : qint n = qint (n % m) + qint m * (X ^ (n % m) * t) := by
      conv_lhs => rw [← Nat.mod_add_div n m]
      rw [qint_add, ht]; ring
    rw [hn]
    exact key.symm.add_mul_left_right _

/-- `q` is coprime to `[c]_q` for `c ≥ 1`, since `[c]_q ≡ 1 (mod q)`. -/
theorem isCoprime_X_qint {c : ℕ} (hc : 0 < c) : IsCoprime (X : ℤ[X]) (qint c) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hc
  have : qint (0 + c + 1) = 1 + X * qint c := by
    rw [zero_add, add_comm, qint_add]; simp
  rw [this]
  exact ⟨-qint c, 1, by ring⟩

/-! ## §6 Conditional abc -/

/-- The Wronskian `W(x, y) = x D y - y D x` of an arbitrary map `D`. -/
def wr {R : Type*} [CommRing R] (D : R → R) (x y : R) : R := x * D y - y * D x

/-- **Truncated divisibility.** If `D` is additive and each of `a, b, c` divides its truncation
times its derivative, then `a b c ∣ t_a t_b t_c W(a, b)`. -/
theorem trunc_wronskian_dvd {R : Type*} [CommRing R] (D : R → R)
    (hD : ∀ x y, D (x + y) = D x + D y)
    {a b c ta tb tc : R} (hsum : a + b = c)
    (hab : IsCoprime a b) (hbc : IsCoprime b c) (hac : IsCoprime a c)
    (Ta : a ∣ ta * D a) (Tb : b ∣ tb * D b) (Tc : c ∣ tc * D c) :
    a * b * c ∣ ta * tb * tc * wr D a b := by
  have hDc : D c = D a + D b := by rw [← hsum, hD]
  have h1 : a ∣ ta * wr D a b := by
    have : ta * wr D a b = a * (ta * D b) - b * (ta * D a) := by unfold wr; ring
    rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right Ta _)
  have h2 : b ∣ tb * wr D a b := by
    have : tb * wr D a b = a * (tb * D b) - b * (tb * D a) := by unfold wr; ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right Tb _) (dvd_mul_right _ _)
  have h3 : c ∣ tc * wr D a b := by
    have : tc * wr D a b = c * (tc * D b) - b * (tc * D c) := by
      unfold wr; rw [hDc, ← hsum]; ring
    rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right Tc _)
  have h1' : a ∣ ta * tb * tc * wr D a b :=
    (dvd_mul_of_dvd_left h1 (tb * tc)).trans ⟨1, by ring⟩
  have h2' : b ∣ ta * tb * tc * wr D a b :=
    (dvd_mul_of_dvd_left h2 (ta * tc)).trans ⟨1, by ring⟩
  have h3' : c ∣ ta * tb * tc * wr D a b :=
    (dvd_mul_of_dvd_left h3 (ta * tb)).trans ⟨1, by ring⟩
  exact (hac.mul_left hbc).mul_dvd (hab.mul_dvd h1' h2') h3'

/-- **Abstract abc.** Push the divisibility through an evaluation `ev : R →+* ℤ` (the "diagonal").
If the Wronskian survives at the diagonal (NV), sizes compare. -/
theorem size_bound {R : Type*} [CommRing R] (ev : R →+* ℤ) (D : R → R)
    (hD : ∀ x y, D (x + y) = D x + D y)
    {a b c ta tb tc : R} (hsum : a + b = c)
    (hab : IsCoprime a b) (hbc : IsCoprime b c) (hac : IsCoprime a c)
    (Ta : a ∣ ta * D a) (Tb : b ∣ tb * D b) (Tc : c ∣ tc * D c)
    (hT : ev (ta * tb * tc) ≠ 0) (hNV : ev (wr D a b) ≠ 0) :
    (ev a).natAbs * (ev b).natAbs * (ev c).natAbs ≤
      (ev (ta * tb * tc)).natAbs * (ev (wr D a b)).natAbs := by
  have hd := map_dvd ev (trunc_wronskian_dvd D hD hsum hab hbc hac Ta Tb Tc)
  have e : ev (a * b * c) = ev a * ev b * ev c := by simp only [map_mul]
  rw [map_mul ev (ta * tb * tc), e] at hd
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at hd'
  refine Nat.le_of_dvd ?_ hd'
  exact Nat.mul_pos (Int.natAbs_pos.mpr hT) (Int.natAbs_pos.mpr hNV)

/-- **Conditional abc for candidate C.** Take the exact q-identity `[a] + q^a [b] = [c]`, any
additive `D : ℤ[q] → ℤ[q]`, and the prime-level truncations. Assume
* (Trunc) each term divides its truncation times its derivative;
* (NV) the Wronskian does not vanish at q = 1;
* (Ar) `|W(1)| ≤ K a b c^ε`.
Then `c^(1-ε) ≤ K · rad a · rad b · rad c` (= `K · rad(abc)` for coprime triples). -/
theorem qabc_conditional (D : ℤ[X] → ℤ[X]) (hD : ∀ x y, D (x + y) = D x + D y)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) (hcop : Nat.Coprime a b)
    (Ta : qint a ∣ qrad a * D (qint a))
    (Tb : X ^ a * qint b ∣ (X ^ a * qrad b) * D (X ^ a * qint b))
    (Tc : qint c ∣ qrad c * D (qint c))
    (hNV : (wr D (qint a) (X ^ a * qint b)).eval 1 ≠ 0)
    {ε K : ℝ}
    (hAr : |(((wr D (qint a) (X ^ a * qint b)).eval (1 : ℤ) : ℤ) : ℝ)| ≤ K * a * b * (c : ℝ) ^ ε) :
    (c : ℝ) ^ (1 - ε) ≤
      K * ((UniqueFactorizationMonoid.radical a : ℕ) * (UniqueFactorizationMonoid.radical b : ℕ) *
        (UniqueFactorizationMonoid.radical c : ℕ) : ℕ) := by
  have hc : 0 < c := by omega
  have hsumq : qint a + X ^ a * qint b = qint c := by rw [← hsum, qint_add]
  have hab : IsCoprime (qint a) (X ^ a * qint b) :=
    IsCoprime.mul_right ((isCoprime_X_qint ha).symm.pow_right) (isCoprime_qint hcop)
  have hcop_bc : Nat.Coprime b c := by
    rw [← hsum]; exact (Nat.coprime_add_self_right.mpr hcop.symm)
  have hcop_ac : Nat.Coprime a c := by
    rw [← hsum]; exact (Nat.coprime_self_add_right.mpr hcop)
  have hbc : IsCoprime (X ^ a * qint b) (qint c) :=
    IsCoprime.mul_left ((isCoprime_X_qint hc).pow_left) (isCoprime_qint hcop_bc)
  have hac : IsCoprime (qint a) (qint c) := isCoprime_qint hcop_ac
  have hT : (evalRingHom (1 : ℤ)) (qrad a * (X ^ a * qrad b) * qrad c) ≠ 0 := by
    simp only [coe_evalRingHom, eval_mul, eval_pow, eval_X, one_pow, one_mul, qrad_eval_one]
    have := Nat.radical_pos a; have := Nat.radical_pos b; have := Nat.radical_pos c
    positivity
  have key := size_bound (evalRingHom (1 : ℤ)) D hD hsumq hab hbc hac Ta Tb Tc hT hNV
  simp only [coe_evalRingHom, eval_mul, eval_pow, eval_X, one_pow, one_mul, qint_eval_one,
    qrad_eval_one, Int.natAbs_mul, Int.natAbs_natCast] at key
  -- key : a * b * c ≤ rad a * rad b * rad c * |W(1)|
  set W := (wr D (qint a) (X ^ a * qint b)).eval 1
  set r := UniqueFactorizationMonoid.radical a * UniqueFactorizationMonoid.radical b *
    UniqueFactorizationMonoid.radical c
  have key' : (a : ℝ) * b * c ≤ r * |(W : ℝ)| := by
    have : ((a * b * c : ℕ) : ℝ) ≤ ((r * W.natAbs : ℕ) : ℝ) := by exact_mod_cast key
    push_cast at this
    simpa [Nat.cast_natAbs, Int.cast_abs] using this
  have hr : (0 : ℝ) ≤ r := by positivity
  have hab0 : (0 : ℝ) < a * b := by positivity
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have h2 : (a : ℝ) * b * c ≤ r * (K * a * b * (c : ℝ) ^ ε) :=
    key'.trans (mul_le_mul_of_nonneg_left hAr hr)
  have h3 : (c : ℝ) ≤ r * K * (c : ℝ) ^ ε := by
    have : (a * b : ℝ) * c ≤ (a * b) * (r * K * (c : ℝ) ^ ε) := by nlinarith
    exact le_of_mul_le_mul_left this hab0
  have hcε : (0 : ℝ) < (c : ℝ) ^ ε := Real.rpow_pos_of_pos hc0 ε
  rw [Real.rpow_sub hc0, Real.rpow_one, div_le_iff₀ hcε]
  push_cast
  linarith

/-! ## §7 Where it breaks -/

/-- Over ℤ every additive Leibniz map vanishes (Der(ℤ) = 0), so (NV) fails for every
triple of integers: the derivative has to live on a bigger ring such as ℤ[q]. -/
theorem wr_int_eq_zero (D : ℤ →+ ℤ) (hL : ∀ x y, D (x * y) = x * D y + y * D x) (a b : ℤ) :
    wr D a b = 0 := by
  have h1 : D 1 = 0 := by have := hL 1 1; simp at this; linarith
  have hz : ∀ n : ℤ, D n = 0 := fun n => by
    have := D.map_zsmul n 1; rwa [smul_eq_mul, mul_one, h1, smul_zero] at this
  simp [wr, hz]

/-- `2 · [n]_q'(1) = n (n - 1)`. -/
theorem two_mul_derivative_qint_eval_one (n : ℕ) :
    2 * (derivative (qint n)).eval 1 = (n : ℤ) * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qint_add, qint_one, mul_one, derivative_add, eval_add, mul_add, ih, derivative_X_pow]
    simp; ring

/-- **The break for d/dq.** With `D = d/dq`, `2 W(1) = a b c`. So (Ar) would need
`c^(1-ε) ≤ 2K`: it fails by a full factor of c. Every prime of `abc` divides `W(1)` to full order,
nothing is truncated. -/
theorem two_mul_wr_derivative_eval_one (a b : ℕ) :
    2 * (wr derivative (qint a) (X ^ a * qint b)).eval 1 = (a : ℤ) * b * (a + b) := by
  have ha := two_mul_derivative_qint_eval_one a
  have hb := two_mul_derivative_qint_eval_one b
  simp only [wr, eval_sub, eval_mul, derivative_mul, eval_add, derivative_X_pow, eval_pow,
    eval_X, one_pow, one_mul, qint_eval_one, eval_C] at *
  linear_combination (a : ℤ) * hb - (b : ℤ) * ha

/-! ## §8 Truncation from killing Frobenius pullbacks -/

/-- If `D` is Leibniz and `h ∣ D h`, then `g h ∣ g · D (g h)`: a factor that D "does not see"
(to first order) is removed by multiplying with only the remaining factor `g`. -/
theorem dvd_mul_D_of_dvd_D {R : Type*} [CommRing R] (D : R → R)
    (hL : ∀ x y, D (x * y) = x * D y + y * D x) {g h : R} (hh : h ∣ D h) :
    g * h ∣ g * D (g * h) := by
  rw [hL, mul_add]
  refine dvd_add ?_ ?_
  · obtain ⟨k, hk⟩ := hh
    exact ⟨g * k, by rw [hk]; ring⟩
  · exact ⟨D g, by ring⟩

theorem dvd_D_prod {R : Type*} [CommRing R] (D : R → R)
    (hL : ∀ x y, D (x * y) = x * D y + y * D x) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, f i ∣ D (f i)) : (∏ i ∈ s, f i) ∣ D (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : D 1 = 0 := by have := hL 1 1; simp at this; linear_combination this
    simp [this]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, hL]
    exact dvd_add
      (mul_dvd_mul (dvd_refl _) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))
      (by rw [mul_comm]; exact mul_dvd_mul (dvd_refl _) (hf i (Finset.mem_insert_self i s)))

/-- **(P7) ⇒ (Trunc).** If a Leibniz `D` kills (to first order) every dropped factor of `[n]_q`,
then `[n]_q ∣ qrad n · D [n]_q`. By §2 the dropped prime-power factors are the Frobenius
pullbacks `ψ^{p^k} Φ_p` (k ≥ 1); the other dropped factors are `Φ_d` with `d` not a prime power,
which are 1 at q = 1. -/
theorem trunc_of_kills_dropped (D : ℤ[X] → ℤ[X]) (hL : ∀ x y, D (x * y) = x * D y + y * D x)
    {n : ℕ} (hn : 0 < n)
    (hkill : ∀ d ∈ n.divisors.erase 1 \ n.primeFactors, cyclotomic d ℤ ∣ D (cyclotomic d ℤ)) :
    qint n ∣ qrad n * D (qint n) := by
  rw [qint_eq_qrad_mul_qcof hn]
  exact dvd_mul_D_of_dvd_D D hL (dvd_D_prod D hL _ _ hkill)

end QSandbox
