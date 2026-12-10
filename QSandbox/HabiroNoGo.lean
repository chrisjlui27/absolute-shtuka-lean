/-
§10 The Habiro ring does not escape the no-go (track 5, §2.2), with the quoted fact removed.

Track 5's sketch used "ℋ/(Φ_n) ≅ ℤ[ζ_n]", quoted from memory. The argument below needs much less:
only that ℋ has evaluation maps at q = 1 and at q = ζ_{p²} which, *on any single element*, agree with
some polynomial. In ℋ = lim ℤ[q]/((q;q)_N) this is the definition: for N ≥ p², both evaluations
factor through ℤ[q]/((q;q)_N), so a polynomial representative of g mod (q;q)_N works.

So the theorem is stated for an arbitrary commutative ℤ[q]-algebra R with that interface, and an
arbitrary derivation D (no continuity needed). Conclusion: if D kills every Φ_{p²} to first order,
then g = D q has g(1) = 0, hence the d/dq-type Wronskian vanishes at q = 1 and (NV) fails.
-/
import QSandbox.NoGo
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex

open Polynomial

namespace QSandbox

/-- Polynomial core: Φ_{p²} ∣ P in ℤ[q] forces p ∣ P(1), because Φ_{p²}(1) = p. -/
theorem p_dvd_eval_one_of_cyclotomic_sq_dvd {p : ℕ} (hp : p.Prime) {P : ℤ[X]}
    (h : cyclotomic (p ^ 2) ℤ ∣ P) : (p : ℤ) ∣ P.eval 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, rfl⟩ := h
  rw [eval_mul, show p ^ 2 = p ^ (1 + 1) by norm_num, eval_one_cyclotomic_prime_pow]
  exact dvd_mul_right _ _

/-- If P ∈ ℤ[q] vanishes at a primitive p²-th root of unity in ℂ, then p ∣ P(1). -/
theorem p_dvd_eval_one_of_aeval_eq_zero {p : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ 2)) {P : ℤ[X]} (h : aeval ζ P = 0) : (p : ℤ) ∣ P.eval 1 := by
  apply p_dvd_eval_one_of_cyclotomic_sq_dvd hp
  have hpos : 0 < p ^ 2 := pow_pos hp.pos 2
  rw [cyclotomic_eq_minpoly hζ hpos]
  exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hpos) h

/-- Φ_{p²}′ does not vanish at a primitive p²-th root of unity (separability over ℂ). -/
theorem aeval_derivative_cyclotomic_ne_zero {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) : aeval ζ (derivative (cyclotomic n ℤ)) ≠ 0 := by
  have : NeZero (n : ℂ) := ⟨by exact_mod_cast hn.ne'⟩
  have hsep : (cyclotomic n ℂ).Separable := separable_cyclotomic n ℂ
  have hroot : aeval ζ (cyclotomic n ℂ) = 0 := by
    rw [coe_aeval_eq_eval]; exact hζ.isRoot_cyclotomic hn
  have := hsep.aeval_derivative_ne_zero hroot
  rw [coe_aeval_eq_eval] at this
  rwa [aeval_def, eval₂_eq_eval_map, ← derivative_map, map_cyclotomic]

/-- Any ℤ-derivation of a ℤ[q]-algebra acts on the image of ℤ[q] as g · d/dq, with g = D q. -/
theorem derivation_algebraMap_eq {R : Type*} [CommRing R] [Algebra ℤ[X] R]
    (D : Derivation ℤ R R) (f : ℤ[X]) :
    D (algebraMap ℤ[X] R f) = algebraMap ℤ[X] R (derivative f) * D (algebraMap ℤ[X] R X) := by
  set D' : Derivation ℤ ℤ[X] R := D.compAlgebraMap ℤ[X]
  have hD' : D' = mkDerivation ℤ (D' X) := derivation_ext (by simp)
  have : D' f = mkDerivation ℤ (D' X) f := by rw [← hD']
  rw [mkDerivation_apply, Algebra.smul_def] at this
  simpa [D'] using this

/-- **Habiro no-escape.** R: a commutative ℤ[q]-algebra with evaluations at q = 1 (to ℤ) and at
primitive p²-th roots of unity (to ℂ), each agreeing on any single element with a polynomial
(true in the Habiro ring by definition). If a derivation D kills every Φ_{p²} to first order,
then g(1) = 0 for g = D q. -/
theorem habiro_no_escape {R : Type*} [CommRing R] [Algebra ℤ[X] R]
    (D : Derivation ℤ R R)
    (ev1 : R →+* ℤ)
    (ζ : ℕ → ℂ) (hζ : ∀ p : ℕ, p.Prime → IsPrimitiveRoot (ζ p) (p ^ 2))
    (evζ : ℕ → R →+* ℂ) (hevζ : ∀ (p : ℕ) (P : ℤ[X]), evζ p (algebraMap ℤ[X] R P) = aeval (ζ p) P)
    (approx : ∀ (p : ℕ) (g : R), ∃ P : ℤ[X], ev1 g = P.eval 1 ∧ evζ p g = aeval (ζ p) P)
    (hkill : ∀ p : ℕ, p.Prime → algebraMap ℤ[X] R (cyclotomic (p ^ 2) ℤ) ∣
      D (algebraMap ℤ[X] R (cyclotomic (p ^ 2) ℤ))) :
    ev1 (D (algebraMap ℤ[X] R X)) = 0 := by
  set g := D (algebraMap ℤ[X] R X)
  -- p ∣ g(1) for every prime p
  have hdvd : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ ev1 g := by
    intro p hp
    have hpos : 0 < p ^ 2 := pow_pos hp.pos 2
    obtain ⟨h, hh⟩ := hkill p hp
    rw [derivation_algebraMap_eq] at hh
    have hz := congrArg (evζ p) hh
    simp only [map_mul, hevζ] at hz
    have hΦ : aeval (ζ p) (cyclotomic (p ^ 2) ℤ) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
      exact (hζ p hp).isRoot_cyclotomic hpos
    rw [hΦ, zero_mul] at hz
    have hg : evζ p g = 0 :=
      (mul_eq_zero.mp hz).resolve_left (aeval_derivative_cyclotomic_ne_zero hpos (hζ p hp))
    obtain ⟨P, hP1, hPζ⟩ := approx p g
    rw [hP1]
    exact p_dvd_eval_one_of_aeval_eq_zero hp (hζ p hp) (hPζ ▸ hg)
  -- an integer divisible by every prime is 0
  by_contra hne
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes ((ev1 g).natAbs + 1)
  have := Int.natAbs_dvd_natAbs.mpr (hdvd p hp)
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) this
  simp at this
  omega

/-- Consequence for the Wronskian: for A, B ∈ ℤ[q], W_D(A,B) = g · W_{d/dq}(A,B) on the image of
ℤ[q], so under the hypotheses of `habiro_no_escape`, W_D(A,B)(1) = 0 and (NV) fails. -/
theorem habiro_wronskian_eval_one_eq_zero {R : Type*} [CommRing R] [Algebra ℤ[X] R]
    (D : Derivation ℤ R R) (ev1 : R →+* ℤ)
    (hg : ev1 (D (algebraMap ℤ[X] R X)) = 0) (A B : ℤ[X]) :
    ev1 (algebraMap ℤ[X] R A * D (algebraMap ℤ[X] R B)
      - algebraMap ℤ[X] R B * D (algebraMap ℤ[X] R A)) = 0 := by
  rw [derivation_algebraMap_eq D B, derivation_algebraMap_eq D A]
  simp only [map_sub, map_mul, hg, mul_zero, sub_zero]

/-- Sanity check that the interface is non-vacuous: ℤ[q] itself satisfies it. -/
example (D : Derivation ℤ ℤ[X] ℤ[X])
    (hkill : ∀ p : ℕ, p.Prime → cyclotomic (p ^ 2) ℤ ∣ D (cyclotomic (p ^ 2) ℤ)) :
    (D X).eval 1 = 0 := by
  have hζ : ∀ p : ℕ, p.Prime → IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (p ^ 2 : ℕ)))
      (p ^ 2) := fun p hp => Complex.isPrimitiveRoot_exp _ (pow_pos hp.pos 2).ne'
  exact habiro_no_escape (R := ℤ[X]) D (evalRingHom 1)
    (fun p => Complex.exp (2 * Real.pi * Complex.I / (p ^ 2 : ℕ))) hζ
    (fun p => ((aeval (Complex.exp (2 * Real.pi * Complex.I / (p ^ 2 : ℕ))) :
      ℤ[X] →ₐ[ℤ] ℂ) : ℤ[X] →+* ℂ))
    (fun p P => rfl) (fun p g => ⟨g, rfl, rfl⟩) hkill

end QSandbox
