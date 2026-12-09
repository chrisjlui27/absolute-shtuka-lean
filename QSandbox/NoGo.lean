/-
§9 No-go: inside ℚ[q] (hence ℤ[q]) no nonzero derivation kills Frobenius pullbacks.

Hypothesis (P7, first order): Φ_{p²} = ψ^p Φ_p divides D(Φ_{p²}) for every prime p.
Conclusion: D = 0. Reason: every derivation is g·d/dq; then Φ_{p²} ∣ g for all p, impossible
for g ≠ 0 by degree. So the truncating derivative cannot live on the polynomial ring: it needs a
completion (Habiro ring) or a different kind of operator.
-/
import QSandbox.QInteger
import Mathlib.Algebra.Polynomial.Derivation

open Polynomial

namespace QSandbox

theorem derivation_apply_eq (D : Derivation ℚ ℚ[X] ℚ[X]) (f : ℚ[X]) :
    D f = D X * derivative f := by
  have h : D = D X • (derivative' : Derivation ℚ ℚ[X] ℚ[X]) :=
    derivation_ext (by simp)
  conv_lhs => rw [h]
  simp

theorem isCoprime_X_cyclotomic (n : ℕ) (hn : 0 < n) : IsCoprime (X : ℚ[X]) (cyclotomic n ℚ) := by
  obtain ⟨h, hh⟩ := cyclotomic.dvd_X_pow_sub_one n ℚ
  refine ⟨X ^ (n - 1), -h, ?_⟩
  have : X ^ (n - 1) * X = (X : ℚ[X]) ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [this, neg_mul, mul_comm h, ← hh]; ring

theorem no_frobenius_killing_derivation (D : Derivation ℚ ℚ[X] ℚ[X])
    (hkill : ∀ p : ℕ, p.Prime → cyclotomic (p ^ 2) ℚ ∣ D (cyclotomic (p ^ 2) ℚ)) : D = 0 := by
  apply derivation_ext
  by_contra hg
  set g := D X with hgdef
  simp only [zero_apply] at hg
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (g.natDegree + 1)
  have : Fact p.Prime := ⟨hp⟩
  set Φ := cyclotomic (p ^ 2) ℚ with hΦ
  have hexp : Φ = expand ℚ p (cyclotomic p ℚ) := by
    rw [hΦ, sq, cyclotomic_expand_eq_cyclotomic hp (dvd_refl p)]
  have hD : D Φ = g * (expand ℚ p (derivative (cyclotomic p ℚ)) * (C (p : ℚ) * X ^ (p - 1))) := by
    rw [derivation_apply_eq, hexp, derivative_expand, C_eq_natCast]
  have h1 : IsCoprime Φ (expand ℚ p (derivative (cyclotomic p ℚ))) := by
    rw [hexp]
    exact IsCoprime.map (separable_cyclotomic p ℚ) (expand ℚ p : ℚ[X] →+* ℚ[X])
  have h2 : IsCoprime Φ (C (p : ℚ) * X ^ (p - 1)) := by
    refine IsCoprime.mul_right ?_ ?_
    · exact ⟨0, C ((p : ℚ)⁻¹), by
        rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero), C_1]⟩
    · exact (isCoprime_X_cyclotomic _ (pow_pos hp.pos 2)).symm.pow_right
  have hdvd : Φ ∣ g := by
    have := hkill p hp
    rw [hD] at this
    exact (h1.mul_right h2).dvd_of_dvd_mul_right this
  have hdeg := natDegree_le_of_dvd hdvd hg
  rw [natDegree_cyclotomic, show p ^ 2 = p ^ (1 + 1) by norm_num,
    Nat.totient_prime_pow_succ hp, pow_one] at hdeg
  have : p ≤ p * (p - 1) := Nat.le_mul_of_pos_right p (by have := hp.two_le; omega)
  omega

end QSandbox
