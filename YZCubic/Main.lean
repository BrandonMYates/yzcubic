/-
Copyright (c) 2026 Brandon Yates. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import YZCubic.Basic
import YZCubic.FactorDegree
import YZCubic.Windows
import YZCubic.EllipticKill
import YZCubic.Fermat

/-!
# No polynomial family of degree at most four for `y·z·(y+z) = x³ + x² + 3x − 1`

This file assembles the four legs into the advertised theorem.

Write `f = X³ + X² + 3X − 1` and let `g` be nonconstant of degree `n ≤ 4`.

* **Leg A** (`YZCubic.FactorDegree`). Every nonzero divisor of `f ∘ g` has degree
  divisible by `3`, because `f` is irreducible of degree `3` and the tower law
  applies to `ℚ ⊆ ℚ(g θ) ⊆ ℚ(θ)` for `θ` a root of an irreducible factor.

* **Leg B** (`YZCubic.Windows`). The three slots `u`, `v`, `u+v` all divide
  `f ∘ g`, so all three slot degrees lie in `3ℕ` and sum to `3n`; and the largest
  slot degree is attained at least twice. For `n = 1` no shape survives; for
  `n = 2` and `n = 4` one slot is a nonzero constant; for `n = 3` all three slots
  are cubic.

* **Legs C and E** (`YZCubic.EllipticKill`). A constant slot `C γ` lets one
  complete the square on the other two, producing `(f + C δ) ∘ g = C γ' * w ^ 2`.
  That is impossible for every `δ` and every `γ' ≠ 0`: `f + C δ` is coprime to
  its derivative, coprimality survives composition, and differentiating forces
  `w ∣ g'` — but `2 * deg w = 3n` while `deg g' = n - 1`.

* **Leg D** (`YZCubic.Fermat`). When all three slots are cubic, comparing leading
  coefficients of `u·v·(u+v) = f ∘ g` gives `A·B·(A+B) = G³` in nonzero
  rationals, i.e. a rational point with `G ≠ 0` on the plane cubic
  `x³ = yz(y+z)` — the Fermat cubic. Fermat's Last Theorem for exponent three
  says there is none.
-/

namespace YZCubic

open Polynomial

/-- **Bridge test.** The library's `fq` is *definitionally* the polynomial the
Challenge file writes inline, so a proof about `fq` is a proof about the
Challenge's statement with no translation step. -/
example : (X ^ 3 + X ^ 2 + 3 * X - 1 : Polynomial ℚ) = fq := rfl

/-- Legs C and E: a window with a nonzero constant slot is empty. -/
theorem window_const_slot {g u v : ℚ[X]} (hg : 0 < g.natDegree)
    (hslot : (∃ γ : ℚ, γ ≠ 0 ∧ u = C γ) ∨ (∃ γ : ℚ, γ ≠ 0 ∧ v = C γ) ∨
      (∃ γ : ℚ, γ ≠ 0 ∧ u + v = C γ))
    (h : u * v * (u + v) = fq.comp g) : False := by
  have hcomp : ∀ δ : ℚ, (fq + C δ).comp g = fq.comp g + C δ := by
    intro δ; rw [add_comp, C_comp]
  rcases hslot with ⟨γ, hγ, hu⟩ | ⟨γ, hγ, hv⟩ | ⟨γ, hγ, huv⟩ <;>
    obtain ⟨e, rfl⟩ : ∃ e : ℚ, γ = 2 * e := ⟨γ / 2, by ring⟩ <;>
    have he : e ≠ 0 := by rintro rfl; simp at hγ
  · -- `u = C (2e)`, so `4 f∘g + (2e)³ = (2e) (u + 2v)²` after scaling.
    have key : (fq + C (2 * e ^ 3)).comp g = C (2 * e) * (C e + v) ^ 2 := by
      rw [hcomp, ← h, hu]
      simp only [map_mul, map_pow, map_ofNat]
      ring
    exact no_comp_eq_const_mul_sq (fq_add_C_natDegree _)
      (fq_add_C_isCoprime_derivative _) (by simpa using he) hg key
  · have key : (fq + C (2 * e ^ 3)).comp g = C (2 * e) * (C e + u) ^ 2 := by
      rw [hcomp, ← h, hv]
      simp only [map_mul, map_pow, map_ofNat]
      ring
    exact no_comp_eq_const_mul_sq (fq_add_C_natDegree _)
      (fq_add_C_isCoprime_derivative _) (by simpa using he) hg key
  · have hvu : v = C (2 * e) - u := by rw [← huv]; ring
    have key : (fq + C (-(2 * e ^ 3))).comp g = C (-(2 * e)) * (u - C e) ^ 2 := by
      rw [hcomp, ← h, huv, hvu]
      simp only [map_mul, map_pow, map_ofNat, map_neg]
      ring
    exact no_comp_eq_const_mul_sq (fq_add_C_natDegree _)
      (fq_add_C_isCoprime_derivative _)
      (by simp only [ne_eq, neg_eq_zero]; simpa using he) hg key

/-- Leg D: the `deg g = 3` window is empty, by Fermat's Last Theorem for
exponent three applied to the leading coefficients. -/
theorem window_three {g u v : ℚ[X]} (hg3 : g.natDegree = 3)
    (h : u * v * (u + v) = fq.comp g) : False := by
  obtain ⟨hu3, hv3, hs3⟩ :=
    window_three_degrees fq_natDegree
      (fun q hq hdvd => three_dvd_natDegree_of_dvd (by omega) hq hdvd) hg3 h
  have hu0 : u ≠ 0 := fun hc => by simp [hc] at hu3
  have hv0 : v ≠ 0 := fun hc => by simp [hc] at hv3
  have hs0 : u + v ≠ 0 := fun hc => by simp [hc] at hs3
  have hg0 : g ≠ 0 := fun hc => by simp [hc] at hg3
  have hsum : (u + v).leadingCoeff = u.leadingCoeff + v.leadingCoeff := by
    unfold Polynomial.leadingCoeff
    rw [hu3, hv3, hs3, coeff_add]
  have hlhs : (u * v * (u + v)).leadingCoeff
      = u.leadingCoeff * v.leadingCoeff * (u.leadingCoeff + v.leadingCoeff) := by
    rw [leadingCoeff_mul, leadingCoeff_mul, hsum]
  have hrhs : (fq.comp g).leadingCoeff = g.leadingCoeff ^ 3 := by
    rw [leadingCoeff_comp (by omega), fq_monic.leadingCoeff, fq_natDegree, one_mul]
  have key : u.leadingCoeff * v.leadingCoeff * (u.leadingCoeff + v.leadingCoeff)
      = g.leadingCoeff ^ 3 := by rw [← hlhs, ← hrhs, h]
  exact no_cube_of_mul_add (leadingCoeff_ne_zero.2 hu0) (leadingCoeff_ne_zero.2 hv0)
    (hsum ▸ leadingCoeff_ne_zero.2 hs0) (leadingCoeff_ne_zero.2 hg0) key

/-- **No polynomial family of degree at most four.**

There is no triple of rational polynomials `(g, u, v)` with `g` nonconstant of
degree at most `4` satisfying `u · v · (u + v) = (X³ + X² + 3X − 1) ∘ g`.

Equivalently: the Diophantine equation `y·z·(y+z) = x³ + x² + 3x − 1` admits no
polynomial parametrisation `(x, y, z) = (g(t), u(t), v(t))` over `ℚ` in which the
`x`-coordinate has degree between `1` and `4`.

This statement concerns polynomial families only. It does **not** assert that the
equation has no integer solutions. -/
theorem no_polynomial_family_deg_le_four
    (g u v : Polynomial ℚ) (hg : 0 < g.natDegree) (hg4 : g.natDegree ≤ 4)
    (h : u * v * (u + v) = (X ^ 3 + X ^ 2 + 3 * X - 1 : Polynomial ℚ).comp g) :
    False := by
  have h' : u * v * (u + v) = fq.comp g := h
  by_cases hne : g.natDegree = 3
  · exact window_three hne h'
  · exact window_const_slot hg
      (exists_constant_slot fq_natDegree
        (fun q hq hdvd => three_dvd_natDegree_of_dvd hg hq hdvd) hg hg4 hne h') h'

/-- The `deg g ≤ 2` milestone, as a corollary. -/
theorem no_polynomial_family_deg_le_two
    (g u v : Polynomial ℚ) (hg : 0 < g.natDegree) (hg2 : g.natDegree ≤ 2)
    (h : u * v * (u + v) = (X ^ 3 + X ^ 2 + 3 * X - 1 : Polynomial ℚ).comp g) :
    False :=
  no_polynomial_family_deg_le_four g u v hg (by omega) h

end YZCubic

-- Axiom audit: every theorem below must rest on exactly
-- `[propext, Classical.choice, Quot.sound]`.
#print axioms YZCubic.no_polynomial_family_deg_le_four
#print axioms YZCubic.no_polynomial_family_deg_le_two
#print axioms YZCubic.window_const_slot
#print axioms YZCubic.window_three
