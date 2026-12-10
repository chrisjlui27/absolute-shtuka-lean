/-
§11 Cyclotomic Liouville inequality and the Frobenius-multiplicity form of conditional abc.

For f ∈ ℤ[q] with f(1) ≠ 0:
  log |f(1)| ≥ ∑_n ord_{Φ_n}(f) · Λ(n)                    (`liouville_log`)
equivalently ∏ p^{ord_{Φ_{p^k}} f} divides f(1)            (`liouville_cyclotomic_one`).
This is the ℤ[q] version of "a nonzero integer has |n| ≥ 1", with von Mangoldt weights.
Proof: distinct cyclotomics are coprime over ℚ, they are monic so divisibility descends to ℤ[q],
and Φ_{p^k}(1) = p.

Consequence for the abc route: `qabc_of_frobenius_mult` needs no derivative at all. Any F ∈ ℤ[q]
that vanishes at every Frobenius-pullback point ζ_{p^k} (k ≥ 2, p^k ∣ abc) and has F(1) ≠ 0 satisfies
|F(1)| ≥ abc/rad(abc) by Liouville, so the single Archimedean hypothesis |F(1)| ≤ K·a·b·c^ε gives
c^(1-ε) ≤ K·rad a·rad b·rad c. `trunc_frobenius_mult` shows (Trunc) of §6 produces exactly this
multiplicity on the Wronskian, and `qabc_conditional'` re-derives §6 through Liouville.
-/
import QSandbox.NoGo
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.Polynomial.MahlerMeasure

open Polynomial Finset

namespace QSandbox

/-! ### Liouville at q = 1 -/

/-- Pairwise distinct cyclotomic powers: if each divides `f` in ℤ[q], so does their product.
(Distinct cyclotomics are not coprime in ℤ[q], e.g. Res(Φ_p, Φ_{p²}) = p, so we pass through ℚ[q]
and come back using monicity.) -/
theorem prod_cyclotomic_pow_dvd {f : ℤ[X]} (s : Finset ℕ) (e : ℕ → ℕ)
    (h : ∀ n ∈ s, cyclotomic n ℤ ^ e n ∣ f) : ∏ n ∈ s, cyclotomic n ℤ ^ e n ∣ f := by
  have hmon : (∏ n ∈ s, cyclotomic n ℤ ^ e n).Monic :=
    monic_prod_of_monic _ _ fun n _ => (cyclotomic.monic n ℤ).pow _
  rw [← map_dvd_map (Int.castRingHom ℚ) Int.cast_injective hmon, Polynomial.map_prod]
  simp only [Polynomial.map_pow, map_cyclotomic_int]
  refine Finset.prod_dvd_of_coprime ?_ fun n hn => ?_
  · intro m _ n _ hmn
    exact (cyclotomic.isCoprime_rat hmn).pow
  · have := Polynomial.map_dvd (Int.castRingHom ℚ) (h n hn)
    simpa only [Polynomial.map_pow, map_cyclotomic_int] using this

/-- `Φ_{p^k}(1) = p`, written with `minFac` so that `Λ(n) = log (minFac n)`. -/
theorem eval_one_cyclotomic_isPrimePow {n : ℕ} (hn : IsPrimePow n) :
    (cyclotomic n ℤ).eval 1 = (n.minFac : ℤ) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hn
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [zero_add, eval_one_cyclotomic_prime_pow, hp.pow_minFac (Nat.succ_ne_zero j)]

/-- **Cyclotomic Liouville inequality at q = 1 (divisibility form).** If `Φ_n^{e n} ∣ f` for each
prime power `n ∈ s`, then `∏ (minFac n)^{e n} ∣ f(1)`. -/
theorem liouville_cyclotomic_one (f : ℤ[X]) (s : Finset ℕ) (hs : ∀ n ∈ s, IsPrimePow n)
    (e : ℕ → ℕ) (h : ∀ n ∈ s, cyclotomic n ℤ ^ e n ∣ f) :
    (∏ n ∈ s, (n.minFac : ℤ) ^ e n) ∣ f.eval 1 := by
  have := map_dvd (evalRingHom (1 : ℤ)) (prod_cyclotomic_pow_dvd s e h)
  simp only [coe_evalRingHom, eval_prod, eval_pow] at this
  rwa [Finset.prod_congr rfl fun n hn => by rw [eval_one_cyclotomic_isPrimePow (hs n hn)]] at this

/-- The order of vanishing of `f` along `Φ_n` (0 if `f = 0`). -/
noncomputable def ordCyc (n : ℕ) (f : ℤ[X]) : ℕ := multiplicity (cyclotomic n ℤ) f

theorem liouville_multiplicity (f : ℤ[X]) (s : Finset ℕ) (hs : ∀ n ∈ s, IsPrimePow n) :
    (∏ n ∈ s, (n.minFac : ℤ) ^ ordCyc n f) ∣ f.eval 1 :=
  liouville_cyclotomic_one f s hs _ fun _ _ => pow_multiplicity_dvd _ _

/-- The von Mangoldt-weighted multiplicity of `f` at q = 1, over a finite window `s`. -/
noncomputable def mu (s : Finset ℕ) (f : ℤ[X]) : ℝ :=
  ∑ n ∈ s, (ordCyc n f : ℝ) * ArithmeticFunction.vonMangoldt n

/-- **Cyclotomic Liouville inequality (log form).** For `f(1) ≠ 0` and every finite `s`,
`∑_{n ∈ s} ord_{Φ_n}(f) · Λ(n) ≤ log |f(1)|`. -/
theorem liouville_log (f : ℤ[X]) (hf : f.eval 1 ≠ 0) (s : Finset ℕ) :
    mu s f ≤ Real.log |((f.eval 1 : ℤ) : ℝ)| := by
  classical
  set t := s.filter IsPrimePow with ht
  have hdvd := liouville_multiplicity f t (fun n hn => (Finset.mem_filter.1 hn).2)
  have hle : (∏ n ∈ t, (n.minFac : ℤ) ^ ordCyc n f) ≤ |f.eval 1| :=
    Int.le_of_dvd (abs_pos.2 hf) ((dvd_abs _ _).2 hdvd)
  have hsum : mu s f = ∑ n ∈ t, (ordCyc n f : ℝ) * Real.log (n.minFac) := by
    rw [mu, ht, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ArithmeticFunction.vonMangoldt_apply]
    split_ifs <;> simp
  have hpos : ∀ n ∈ t, (0 : ℝ) < (n.minFac : ℝ) ^ ordCyc n f := fun n _ =>
    pow_pos (by exact_mod_cast Nat.minFac_pos n) _
  rw [hsum]
  calc ∑ n ∈ t, (ordCyc n f : ℝ) * Real.log (n.minFac)
      = Real.log (∏ n ∈ t, (n.minFac : ℝ) ^ ordCyc n f) := by
        rw [Real.log_prod fun n hn => (hpos n hn).ne']
        exact Finset.sum_congr rfl fun n _ => (Real.log_pow _ _).symm
    _ ≤ Real.log |((f.eval 1 : ℤ) : ℝ)| := by
        apply Real.log_le_log (Finset.prod_pos hpos)
        have : ((∏ n ∈ t, (n.minFac : ℤ) ^ ordCyc n f : ℤ) : ℝ) ≤ ((|f.eval 1| : ℤ) : ℝ) := by
          exact_mod_cast hle
        push_cast at this
        exact this

/-- Archimedean companion: the Mahler measure of a nonzero integer polynomial is ≥ 1 (log ≥ 0). -/
theorem logMahlerMeasure_int_nonneg {f : ℤ[X]} (hf : f ≠ 0) :
    0 ≤ (f.map (Int.castRingHom ℂ)).logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure]
  apply Real.log_nonneg
  apply one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
  rw [leadingCoeff_map_of_injective (RingHom.injective_int _)]
  have h1 : (1 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := by
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 hf)
  simpa [Complex.norm_intCast] using h1

/-! ### The Frobenius-pullback points of n -/

/-- The prime powers `p^k`, `k ≥ 2`, dividing `n`: the points `ζ_{p^k}` dropped by `qrad`. -/
noncomputable def dropped (n : ℕ) : Finset ℕ := {d ∈ n.divisors | IsPrimePow d} \ n.primeFactors

theorem mem_dropped {n d : ℕ} :
    d ∈ dropped n ↔ d ∈ n.divisors ∧ IsPrimePow d ∧ d ∉ n.primeFactors := by
  rw [dropped, Finset.mem_sdiff, Finset.mem_filter, and_assoc]

theorem isPrimePow_of_mem_dropped {n d : ℕ} (h : d ∈ dropped n) : IsPrimePow d :=
  (mem_dropped.1 h).2.1

theorem not_prime_of_mem_dropped {n d : ℕ} (h : d ∈ dropped n) : ¬ d.Prime := fun hp => by
  obtain ⟨hd, -, hnot⟩ := mem_dropped.1 h
  obtain ⟨hdn, hn0⟩ := Nat.mem_divisors.1 hd
  exact hnot (Nat.mem_primeFactors.2 ⟨hp, hdn, hn0⟩)

theorem dropped_subset (n : ℕ) : dropped n ⊆ n.divisors.erase 1 \ n.primeFactors := by
  intro d h
  obtain ⟨hd, hpp, hnot⟩ := mem_dropped.1 h
  exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hpp.ne_one, hd⟩, hnot⟩

/-- `rad n · ∏_{p^k ∈ dropped n} p = n`: the dropped points carry exactly `n / rad n`. -/
theorem rad_mul_prod_dropped {n : ℕ} (hn : 0 < n) :
    ((UniqueFactorizationMonoid.radical n : ℕ) : ℤ) * ∏ d ∈ dropped n, (d.minFac : ℤ) = n := by
  rw [← qcof_eval_one hn, qcof, eval_prod]
  congr 1
  rw [← Finset.prod_subset (dropped_subset n)]
  · exact Finset.prod_congr rfl fun d hd =>
      (eval_one_cyclotomic_isPrimePow (isPrimePow_of_mem_dropped hd)).symm
  · intro d hS hnot
    apply eval_one_cyclotomic_not_prime_pow
    intro p hp k hk
    subst hk
    obtain ⟨hS1, hS2⟩ := Finset.mem_sdiff.1 hS
    rcases k with _ | k
    · exact (Finset.mem_erase.1 hS1).1 (pow_zero p)
    · exact hnot (mem_dropped.2 ⟨(Finset.mem_erase.1 hS1).2,
        hp.isPrimePow.pow (Nat.succ_ne_zero k), hS2⟩)

theorem cyclotomic_dvd_qint_of_mem_dropped {n d : ℕ} (hn : 0 < n) (hd : d ∈ dropped n) :
    cyclotomic d ℤ ∣ qint n := by
  rw [qint_eq_prod_cyclotomic hn]
  exact Finset.dvd_prod_of_mem _ (dropped_subset n hd |> Finset.mem_sdiff.1 |>.1)

theorem disjoint_dropped {a b : ℕ} (h : Nat.Coprime a b) : Disjoint (dropped a) (dropped b) := by
  refine Finset.disjoint_left.2 fun d hda hdb => ?_
  have h1 := Nat.dvd_gcd (Nat.dvd_of_mem_divisors (mem_dropped.1 hda).1)
    (Nat.dvd_of_mem_divisors (mem_dropped.1 hdb).1)
  rw [h.gcd_eq_one, Nat.dvd_one] at h1
  exact (isPrimePow_of_mem_dropped hda).ne_one h1

/-! ### abc from Frobenius multiplicity + one Archimedean bound -/

/-- **Conditional abc, Liouville form.** No derivative is needed. Let `F ∈ ℤ[q]` vanish at every
Frobenius-pullback point `ζ_{p^k}` (`k ≥ 2`, `p^k ∣ a`, `b` or `c`), with `F(1) ≠ 0`. By Liouville,
`|F(1)| ≥ abc / (rad a · rad b · rad c)`. So the Archimedean bound `|F(1)| ≤ K a b c^ε` gives
`c^(1-ε) ≤ K · rad a · rad b · rad c`. -/
theorem qabc_of_frobenius_mult (F : ℤ[X]) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hcop : Nat.Coprime a b)
    (hmult : ∀ d ∈ dropped a ∪ dropped b ∪ dropped c, cyclotomic d ℤ ∣ F)
    (hNV : F.eval 1 ≠ 0) {ε K : ℝ}
    (hAr : |((F.eval 1 : ℤ) : ℝ)| ≤ K * a * b * (c : ℝ) ^ ε) :
    (c : ℝ) ^ (1 - ε) ≤
      K * ((UniqueFactorizationMonoid.radical a : ℕ) * (UniqueFactorizationMonoid.radical b : ℕ) *
        (UniqueFactorizationMonoid.radical c : ℕ) : ℕ) := by
  have hc : 0 < c := by omega
  have hcop_bc : Nat.Coprime b c := by
    rw [← hsum]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hcop_ac : Nat.Coprime a c := by
    rw [← hsum]; exact Nat.coprime_self_add_right.mpr hcop
  set s := dropped a ∪ dropped b ∪ dropped c with hs
  have hspp : ∀ n ∈ s, IsPrimePow n := by
    intro n hn
    rcases Finset.mem_union.1 hn with h | h
    · rcases Finset.mem_union.1 h with h | h <;> exact isPrimePow_of_mem_dropped h
    · exact isPrimePow_of_mem_dropped h
  have hL := liouville_cyclotomic_one F s hspp (fun _ => 1) (by simpa using hmult)
  simp only [pow_one] at hL
  have hdisj1 : Disjoint (dropped a) (dropped b) := disjoint_dropped hcop
  have hdisj2 : Disjoint (dropped a ∪ dropped b) (dropped c) :=
    Finset.disjoint_union_left.2 ⟨disjoint_dropped hcop_ac, disjoint_dropped hcop_bc⟩
  rw [hs, Finset.prod_union hdisj2, Finset.prod_union hdisj1] at hL
  set Pa := ∏ d ∈ dropped a, (d.minFac : ℤ)
  set Pb := ∏ d ∈ dropped b, (d.minFac : ℤ)
  set Pc := ∏ d ∈ dropped c, (d.minFac : ℤ)
  have hP : Pa * Pb * Pc ≤ |F.eval 1| := Int.le_of_dvd (abs_pos.2 hNV) ((dvd_abs _ _).2 hL)
  have ea := rad_mul_prod_dropped ha
  have eb := rad_mul_prod_dropped hb
  have ec := rad_mul_prod_dropped hc
  set ra := ((UniqueFactorizationMonoid.radical a : ℕ) : ℤ)
  set rb := ((UniqueFactorizationMonoid.radical b : ℕ) : ℤ)
  set rc := ((UniqueFactorizationMonoid.radical c : ℕ) : ℤ)
  have hr0 : 0 ≤ ra * rb * rc := by positivity
  have keyZ : (a : ℤ) * b * c ≤ ra * rb * rc * |F.eval 1| := by
    rw [← ea, ← eb, ← ec]
    calc ra * Pa * (rb * Pb) * (rc * Pc) = ra * rb * rc * (Pa * Pb * Pc) := by ring
      _ ≤ ra * rb * rc * |F.eval 1| := mul_le_mul_of_nonneg_left hP hr0
  set r := UniqueFactorizationMonoid.radical a * UniqueFactorizationMonoid.radical b *
    UniqueFactorizationMonoid.radical c
  have key' : (a : ℝ) * b * c ≤ r * |((F.eval 1 : ℤ) : ℝ)| := by
    have : (((a : ℤ) * b * c : ℤ) : ℝ) ≤ ((ra * rb * rc * |F.eval 1| : ℤ) : ℝ) := by
      exact_mod_cast keyZ
    push_cast at this
    simpa [r, ra, rb, rc] using this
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
  linarith

/-- **The memo's interface `Prop`, log form.** If some `F` with `F(1) ≠ 0` has weighted
multiplicity `μ_s(F) ≥ log(abc / R)` and `log|F(1)| ≤ log K + log(ab) + ε log c`, then
`(1 - ε) log c ≤ log K + log R`. With `R = rad(abc)` this is abc(ε). The multiplicity may sit at
any prime-power points in `s` and with any order; Liouville is the only positivity used. -/
theorem qabc_of_mu (F : ℤ[X]) (s : Finset ℕ) (hNV : F.eval 1 ≠ 0) {a b c R K ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hR : 0 < R)
    (hmu : Real.log (a * b * c / R) ≤ mu s F)
    (hAr : Real.log |((F.eval 1 : ℤ) : ℝ)| ≤ Real.log K + Real.log (a * b) + ε * Real.log c) :
    (1 - ε) * Real.log c ≤ Real.log K + Real.log R := by
  have hL := liouville_log F hNV s
  rw [Real.log_div (by positivity) hR.ne', Real.log_mul (by positivity) hc.ne',
    Real.log_mul ha.ne' hb.ne'] at hmu
  rw [Real.log_mul ha.ne' hb.ne'] at hAr
  nlinarith

/-! ### (Trunc) is Frobenius multiplicity of the Wronskian -/

/-- Over ℚ, `Φ_d` for a dropped `d` is coprime to the truncation factor `qrad a · q^a qrad b · qrad c`. -/
theorem isCoprime_cyclotomic_trunc {d : ℕ} (hd0 : 0 < d) (hdp : ¬ d.Prime) (a b c : ℕ) :
    IsCoprime (cyclotomic d ℚ)
      ((qrad a * (X ^ a * qrad b) * qrad c).map (Int.castRingHom ℚ)) := by
  have hq : ∀ m : ℕ, IsCoprime (cyclotomic d ℚ)
      ((qrad m).map (Int.castRingHom ℚ)) := fun m => by
    rw [qrad, Polynomial.map_prod]
    refine IsCoprime.prod_right fun p hp => ?_
    rw [map_cyclotomic_int]
    exact cyclotomic.isCoprime_rat fun h => hdp (h ▸ Nat.prime_of_mem_primeFactors hp)
  have hX : IsCoprime (cyclotomic d ℚ) ((X ^ a : ℤ[X]).map (Int.castRingHom ℚ)) := by
    rw [Polynomial.map_pow, map_X]
    exact (isCoprime_X_cyclotomic d hd0).symm.pow_right
  simp only [Polynomial.map_mul] at hX ⊢
  exact ((hq a).mul_right (hX.mul_right (hq b))).mul_right (hq c)

/-- **(Trunc) ⇒ Frobenius multiplicity.** Under the hypotheses of `qabc_conditional`, the
Wronskian `W` vanishes at every Frobenius-pullback point of `a`, `b`, `c`. -/
theorem trunc_frobenius_mult (D : ℤ[X] → ℤ[X]) (hD : ∀ x y, D (x + y) = D x + D y)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) (hcop : Nat.Coprime a b)
    (Ta : qint a ∣ qrad a * D (qint a))
    (Tb : X ^ a * qint b ∣ (X ^ a * qrad b) * D (X ^ a * qint b))
    (Tc : qint c ∣ qrad c * D (qint c)) :
    ∀ d ∈ dropped a ∪ dropped b ∪ dropped c,
      cyclotomic d ℤ ∣ wr D (qint a) (X ^ a * qint b) := by
  have hc : 0 < c := by omega
  have hsumq : qint a + X ^ a * qint b = qint c := by rw [← hsum, qint_add]
  have hab : IsCoprime (qint a) (X ^ a * qint b) :=
    IsCoprime.mul_right ((isCoprime_X_qint ha).symm.pow_right) (isCoprime_qint hcop)
  have hcop_bc : Nat.Coprime b c := by
    rw [← hsum]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hcop_ac : Nat.Coprime a c := by
    rw [← hsum]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : IsCoprime (X ^ a * qint b) (qint c) :=
    IsCoprime.mul_left ((isCoprime_X_qint hc).pow_left) (isCoprime_qint hcop_bc)
  have hac : IsCoprime (qint a) (qint c) := isCoprime_qint hcop_ac
  have hT := trunc_wronskian_dvd D hD hsumq hab hbc hac Ta Tb Tc
  intro d hd
  have hdabc : cyclotomic d ℤ ∣ qint a * (X ^ a * qint b) * qint c := by
    rcases Finset.mem_union.1 hd with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact (cyclotomic_dvd_qint_of_mem_dropped ha h).mul_right _ |>.mul_right _
      · exact ((cyclotomic_dvd_qint_of_mem_dropped hb h).mul_left _).mul_left _ |>.mul_right _
    · exact (cyclotomic_dvd_qint_of_mem_dropped hc h).mul_left _
  have hdp : IsPrimePow d ∧ ¬ d.Prime := by
    rcases Finset.mem_union.1 hd with h | h
    · rcases Finset.mem_union.1 h with h | h <;>
        exact ⟨isPrimePow_of_mem_dropped h, not_prime_of_mem_dropped h⟩
    · exact ⟨isPrimePow_of_mem_dropped h, not_prime_of_mem_dropped h⟩
  have hdvd := Polynomial.map_dvd (Int.castRingHom ℚ) (hdabc.trans hT)
  rw [map_cyclotomic_int, Polynomial.map_mul] at hdvd
  have hW := (isCoprime_cyclotomic_trunc hdp.1.pos hdp.2 a b c).dvd_of_dvd_mul_left hdvd
  rw [← map_cyclotomic_int] at hW
  exact (map_dvd_map (Int.castRingHom ℚ) Int.cast_injective (cyclotomic.monic d ℤ)).1 hW

/-- `qabc_conditional` re-derived through Liouville: (Trunc) gives Frobenius multiplicity of `W`,
Liouville turns it into `|W(1)| ≥ abc / rad`, and (Ar) is the only Archimedean input. -/
theorem qabc_conditional' (D : ℤ[X] → ℤ[X]) (hD : ∀ x y, D (x + y) = D x + D y)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) (hcop : Nat.Coprime a b)
    (Ta : qint a ∣ qrad a * D (qint a))
    (Tb : X ^ a * qint b ∣ (X ^ a * qrad b) * D (X ^ a * qint b))
    (Tc : qint c ∣ qrad c * D (qint c))
    (hNV : (wr D (qint a) (X ^ a * qint b)).eval 1 ≠ 0)
    {ε K : ℝ}
    (hAr : |(((wr D (qint a) (X ^ a * qint b)).eval (1 : ℤ) : ℤ) : ℝ)| ≤ K * a * b * (c : ℝ) ^ ε) :
    (c : ℝ) ^ (1 - ε) ≤
      K * ((UniqueFactorizationMonoid.radical a : ℕ) * (UniqueFactorizationMonoid.radical b : ℕ) *
        (UniqueFactorizationMonoid.radical c : ℕ) : ℕ) :=
  qabc_of_frobenius_mult _ ha hb hsum hcop
    (trunc_frobenius_mult D hD ha hb hsum hcop Ta Tb Tc) hNV hAr

end QSandbox

namespace QSandbox

/-- **The Liouville interface is exactly abc.** Converse of `qabc_of_frobenius_mult`: if
`c^(1-ε) ≤ K · rad a · rad b · rad c`, then `F = ∏_{p^k dropped} Φ_{p^k}` satisfies all three
hypotheses. So Liouville cannot force abc by itself; the content must be an upper bound on `|F(1)|`
that comes from somewhere else (as degree does in Mason–Stothers). -/
theorem exists_frobenius_mult_of_abc {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hcop : Nat.Coprime a b) {ε K : ℝ}
    (habc : (c : ℝ) ^ (1 - ε) ≤
      K * ((UniqueFactorizationMonoid.radical a : ℕ) * (UniqueFactorizationMonoid.radical b : ℕ) *
        (UniqueFactorizationMonoid.radical c : ℕ) : ℕ)) :
    ∃ F : ℤ[X], (∀ d ∈ dropped a ∪ dropped b ∪ dropped c, cyclotomic d ℤ ∣ F) ∧
      F.eval 1 ≠ 0 ∧ |((F.eval 1 : ℤ) : ℝ)| ≤ K * a * b * (c : ℝ) ^ ε := by
  have hc : 0 < c := by omega
  have hcop_bc : Nat.Coprime b c := by
    rw [← hsum]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hcop_ac : Nat.Coprime a c := by
    rw [← hsum]; exact Nat.coprime_self_add_right.mpr hcop
  have hdisj1 : Disjoint (dropped a) (dropped b) := disjoint_dropped hcop
  have hdisj2 : Disjoint (dropped a ∪ dropped b) (dropped c) :=
    Finset.disjoint_union_left.2 ⟨disjoint_dropped hcop_ac, disjoint_dropped hcop_bc⟩
  set s := dropped a ∪ dropped b ∪ dropped c with hs
  refine ⟨∏ d ∈ s, cyclotomic d ℤ, fun d hd => Finset.dvd_prod_of_mem _ hd, ?_⟩
  have hspp : ∀ n ∈ s, IsPrimePow n := by
    intro n hn
    rcases Finset.mem_union.1 hn with h | h
    · rcases Finset.mem_union.1 h with h | h <;> exact isPrimePow_of_mem_dropped h
    · exact isPrimePow_of_mem_dropped h
  have hev : (∏ d ∈ s, cyclotomic d ℤ).eval 1 =
      (∏ d ∈ dropped a, (d.minFac : ℤ)) * (∏ d ∈ dropped b, (d.minFac : ℤ)) *
        ∏ d ∈ dropped c, (d.minFac : ℤ) := by
    rw [eval_prod, Finset.prod_congr rfl fun n hn => eval_one_cyclotomic_isPrimePow (hspp n hn),
      hs, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
  rw [hev]
  have hpos : ∀ n : ℕ, 0 < ∏ d ∈ dropped n, (d.minFac : ℤ) := fun n =>
    Finset.prod_pos fun d _ => by exact_mod_cast Nat.minFac_pos d
  have ea := rad_mul_prod_dropped ha
  have eb := rad_mul_prod_dropped hb
  have ec := rad_mul_prod_dropped hc
  have pa := hpos a
  have pb := hpos b
  have pc := hpos c
  generalize ∏ d ∈ dropped a, (d.minFac : ℤ) = Pa at *
  generalize ∏ d ∈ dropped b, (d.minFac : ℤ) = Pb at *
  generalize ∏ d ∈ dropped c, (d.minFac : ℤ) = Pc at *
  have hPa : (0 : ℝ) < Pa := by exact_mod_cast pa
  have hPb : (0 : ℝ) < Pb := by exact_mod_cast pb
  have hPc : (0 : ℝ) < Pc := by exact_mod_cast pc
  have ea' : ((UniqueFactorizationMonoid.radical a : ℕ) : ℝ) * Pa = a := by exact_mod_cast ea
  have eb' : ((UniqueFactorizationMonoid.radical b : ℕ) : ℝ) * Pb = b := by exact_mod_cast eb
  have ec' : ((UniqueFactorizationMonoid.radical c : ℕ) : ℝ) * Pc = c := by exact_mod_cast ec
  refine ⟨(mul_pos (mul_pos pa pb) pc).ne', ?_⟩
  push_cast
  rw [abs_of_pos (by positivity)]
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hcε : (0 : ℝ) < (c : ℝ) ^ ε := Real.rpow_pos_of_pos hc0 ε
  rw [Real.rpow_sub hc0, Real.rpow_one, div_le_iff₀ hcε] at habc
  push_cast at habc
  -- c ≤ K·ra·rb·rc·c^ε; multiply by Pa·Pb·Pc and use ra·Pa = a etc.
  have h := mul_le_mul_of_nonneg_left habc (le_of_lt (mul_pos (mul_pos hPa hPb) hPc))
  calc (Pa : ℝ) * Pb * Pc = Pa * Pb * Pc * c / c := by field_simp
    _ ≤ Pa * Pb * Pc * (K * (↑(UniqueFactorizationMonoid.radical a) *
          ↑(UniqueFactorizationMonoid.radical b) * ↑(UniqueFactorizationMonoid.radical c)) *
          (c : ℝ) ^ ε) / c := by gcongr
    _ = K * a * b * (c : ℝ) ^ ε := by
        rw [← ea', ← eb', ← ec']
        field_simp

end QSandbox
