/-
# The cyclotomic Liouville reduction is an equivalence

`qabc_of_frobenius_mult` (in `Liouville.lean`) asks for `F ∈ ℤ[q]` with
* (Mult) `Φ_d ∣ F` for every Frobenius-pullback point `d ∈ dropped a ∪ dropped b ∪ dropped c`,
* (NV) `F(1) ≠ 0`,
* (Ar) `|F(1)| ≤ K·a·b·c^ε`,
and concludes `c^(1-ε) ≤ K·rad a·rad b·rad c`.

This file shows the hypotheses cannot be "forced" from inside the reduction:
* `trivialF` (the product of the dropped cyclotomics) satisfies (Mult) and (NV), with
  `rad(a)·rad(b)·rad(c)·trivialF(1) = abc`;
* every `F` satisfying (Mult) has `trivialF(1) ∣ F(1)` (`trivialF_eval_dvd`), so `trivialF` minimises
  `|F(1)|` and Liouville is an equality for it;
* hence `exists_frobenius_mult_iff`: an `F` with (Mult), (NV), (Ar) exists **iff**
  `abc ≤ rad(a)rad(b)rad(c)·K·a·b·c^ε`, which is abc itself (with the same `K`, `ε`).

So any proof of abc through this route has to supply the upper bound (Ar) for some explicit `F`
by a mechanism that does not already know `abc/rad`; the multiplicity side adds no information.
-/
import QSandbox.Liouville

open Polynomial Finset

namespace QSandbox

/-- The smallest admissible `F`: the product of the cyclotomic polynomials at the dropped points. -/
noncomputable def trivialF (a b c : ℕ) : ℤ[X] :=
  ∏ d ∈ dropped a ∪ dropped b ∪ dropped c, cyclotomic d ℤ

theorem trivialF_mult (a b c : ℕ) :
    ∀ d ∈ dropped a ∪ dropped b ∪ dropped c, cyclotomic d ℤ ∣ trivialF a b c :=
  fun _ hd => Finset.dvd_prod_of_mem _ hd

theorem isPrimePow_of_mem_dropped3 {a b c d : ℕ} (hd : d ∈ dropped a ∪ dropped b ∪ dropped c) :
    IsPrimePow d := by
  rcases Finset.mem_union.1 hd with h | h
  · rcases Finset.mem_union.1 h with h | h <;> exact isPrimePow_of_mem_dropped h
  · exact isPrimePow_of_mem_dropped h

theorem trivialF_eval_one (a b c : ℕ) :
    (trivialF a b c).eval 1 = ∏ d ∈ dropped a ∪ dropped b ∪ dropped c, (d.minFac : ℤ) := by
  rw [trivialF, eval_prod]
  exact Finset.prod_congr rfl fun d hd =>
    eval_one_cyclotomic_isPrimePow (isPrimePow_of_mem_dropped3 hd)

/-- **Liouville is sharp.** Every `F` with the Frobenius multiplicity has `trivialF(1) ∣ F(1)`. -/
theorem trivialF_eval_dvd (a b c : ℕ) (F : ℤ[X])
    (hmult : ∀ d ∈ dropped a ∪ dropped b ∪ dropped c, cyclotomic d ℤ ∣ F) :
    (trivialF a b c).eval 1 ∣ F.eval 1 := by
  have hL := liouville_cyclotomic_one F (dropped a ∪ dropped b ∪ dropped c)
    (fun _ hn => isPrimePow_of_mem_dropped3 hn) (fun _ => 1) (by simpa using hmult)
  simp only [pow_one] at hL
  rwa [trivialF_eval_one]

/-- `rad a · rad b · rad c · trivialF(1) = a·b·c` for a coprime triple. -/
theorem rad_mul_trivialF_eval {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hcop : Nat.Coprime a b) :
    ((UniqueFactorizationMonoid.radical a : ℕ) : ℤ) * (UniqueFactorizationMonoid.radical b : ℕ) *
      (UniqueFactorizationMonoid.radical c : ℕ) * (trivialF a b c).eval 1 = a * b * c := by
  have hc : 0 < c := by omega
  have hcop_bc : Nat.Coprime b c := by
    rw [← hsum]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hcop_ac : Nat.Coprime a c := by
    rw [← hsum]; exact Nat.coprime_self_add_right.mpr hcop
  have hdisj1 : Disjoint (dropped a) (dropped b) := disjoint_dropped hcop
  have hdisj2 : Disjoint (dropped a ∪ dropped b) (dropped c) :=
    Finset.disjoint_union_left.2 ⟨disjoint_dropped hcop_ac, disjoint_dropped hcop_bc⟩
  rw [trivialF_eval_one, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
  rw [← rad_mul_prod_dropped ha, ← rad_mul_prod_dropped hb, ← rad_mul_prod_dropped hc]
  ring

theorem trivialF_eval_ne_zero {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hcop : Nat.Coprime a b) : (trivialF a b c).eval 1 ≠ 0 := by
  intro h0
  have := rad_mul_trivialF_eval ha hb hsum hcop
  rw [h0, mul_zero] at this
  have hc : 0 < c := by omega
  have : (0 : ℤ) < a * b * c := by positivity
  omega

/-- **The reduction is an equivalence.** For a coprime triple `a + b = c`, an `F ∈ ℤ[q]` with the
Frobenius multiplicity, `F(1) ≠ 0` and `|F(1)| ≤ K·a·b·c^ε` exists iff
`a·b·c ≤ rad(a)·rad(b)·rad(c)·(K·a·b·c^ε)`, i.e. iff abc holds for this triple with these constants. -/
theorem exists_frobenius_mult_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hcop : Nat.Coprime a b) (K ε : ℝ) :
    (∃ F : ℤ[X], (∀ d ∈ dropped a ∪ dropped b ∪ dropped c, cyclotomic d ℤ ∣ F) ∧
        F.eval 1 ≠ 0 ∧ |((F.eval 1 : ℤ) : ℝ)| ≤ K * a * b * (c : ℝ) ^ ε) ↔
      ((a * b * c : ℕ) : ℝ) ≤
        ((UniqueFactorizationMonoid.radical a * UniqueFactorizationMonoid.radical b *
          UniqueFactorizationMonoid.radical c : ℕ) : ℝ) * (K * a * b * (c : ℝ) ^ ε) := by
  set R : ℕ := UniqueFactorizationMonoid.radical a * UniqueFactorizationMonoid.radical b *
    UniqueFactorizationMonoid.radical c with hR
  have key := rad_mul_trivialF_eval ha hb hsum hcop
  have keyR : ((R : ℤ) : ℝ) * (((trivialF a b c).eval 1 : ℤ) : ℝ) = ((a * b * c : ℕ) : ℝ) := by
    have : ((R : ℤ) * (trivialF a b c).eval 1 : ℤ) = ((a * b * c : ℕ) : ℤ) := by
      rw [hR]; push_cast at key ⊢; linarith
    exact_mod_cast this
  have hpos : (0 : ℤ) < (trivialF a b c).eval 1 := by
    have hc : 0 < c := by omega
    have hRnn : (0 : ℤ) ≤ R := Int.natCast_nonneg R
    have habc : (0 : ℤ) < a * b * c := by positivity
    have : (R : ℤ) * (trivialF a b c).eval 1 = a * b * c := by
      rw [hR]; push_cast at key ⊢; linarith
    by_contra hneg
    push Not at hneg
    nlinarith
  have hR0 : (0 : ℝ) ≤ ((R : ℤ) : ℝ) := by exact_mod_cast (Int.natCast_nonneg R)
  constructor
  · rintro ⟨F, hmult, hNV, hAr⟩
    obtain ⟨m, hm⟩ := trivialF_eval_dvd a b c F hmult
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hNV hm
    have h1 : |(((trivialF a b c).eval 1 : ℤ) : ℝ)| ≤ |((F.eval 1 : ℤ) : ℝ)| := by
      rw [hm]; push_cast
      rw [abs_mul]
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      nlinarith [abs_nonneg (((trivialF a b c).eval 1 : ℤ) : ℝ)]
    have h2 : (((trivialF a b c).eval 1 : ℤ) : ℝ) ≤ K * a * b * (c : ℝ) ^ ε := by
      have := le_abs_self (((trivialF a b c).eval 1 : ℤ) : ℝ); linarith
    rw [← keyR]
    push_cast at hR0 ⊢
    exact mul_le_mul_of_nonneg_left h2 (by exact_mod_cast hR0)
  · intro h
    refine ⟨trivialF a b c, trivialF_mult a b c, hpos.ne', ?_⟩
    have hRpos : (0 : ℝ) < ((R : ℤ) : ℝ) := by
      have : (0 : ℝ) < ((a * b * c : ℕ) : ℝ) := by
        have hc : 0 < c := by omega
        positivity
      rw [← keyR] at this
      have hF : (0 : ℝ) < (((trivialF a b c).eval 1 : ℤ) : ℝ) := by exact_mod_cast hpos
      exact pos_of_mul_pos_left this hF.le
    rw [abs_of_pos (by exact_mod_cast hpos)]
    rw [← keyR] at h
    push_cast at h hRpos ⊢
    exact le_of_mul_le_mul_left h hRpos

end QSandbox
