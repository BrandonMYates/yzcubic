/-
`YZCubic/FactorDegree.lean` — Leg A.

Every nonzero divisor of `fq.comp g` has degree divisible by 3.

Proof: for an irreducible `h ∣ fq.comp g`, the field `L = AdjoinRoot h` contains
`β = g(θ)` with `θ` a root of `h`; `β` is a root of `fq`, which is monic
irreducible, so `minpoly ℚ β = fq` and `[ℚ⟮β⟯ : ℚ] = 3`.  The tower
`ℚ ⊆ ℚ⟮β⟯ ⊆ L` gives `3 ∣ [L : ℚ] = h.natDegree`.  General divisors follow by
strong induction on the degree, splitting off irreducible factors.

Zero `sorry`.
-/
import Mathlib
import YZCubic.Basic

namespace YZCubic

open Polynomial IntermediateField

/-- **Leg A, irreducible case.**  Every `ℚ`-irreducible factor of `fq.comp g` has
degree divisible by `3`.  (No hypothesis on `g` is needed: if `g` is constant then
`fq.comp g` is a nonzero constant — `fq` has no rational root — and has no
irreducible factors at all.) -/
theorem three_dvd_natDegree_of_irreducible {g h : ℚ[X]} (hh : Irreducible h)
    (hdvd : h ∣ fq.comp g) : 3 ∣ h.natDegree := by
  haveI : Fact (Irreducible h) := ⟨hh⟩
  have hne : h ≠ 0 := hh.ne_zero
  haveI : FiniteDimensional ℚ (AdjoinRoot h) := (AdjoinRoot.powerBasis hne).finite
  have hfinrank : Module.finrank ℚ (AdjoinRoot h) = h.natDegree := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hne)]
    exact AdjoinRoot.powerBasis_dim hne
  -- The `ℚ`-algebra structure on `AdjoinRoot h` found by instance search is the
  -- `DivisionRing.toRatAlgebra` one, NOT `AdjoinRoot.instAlgebra`; ring maps out
  -- of `ℚ` are unique, so the two `algebraMap`s agree.
  have halg : (algebraMap ℚ (AdjoinRoot h)) = AdjoinRoot.of h := Subsingleton.elim _ _
  have hzero : (aeval (AdjoinRoot.root h)) (fq.comp g) = 0 := by
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, map_mul]
    have hh0 : (aeval (AdjoinRoot.root h)) h = 0 := by
      rw [Polynomial.aeval_def, halg, AdjoinRoot.eval₂_root]
    rw [hh0, zero_mul]
  have hroot : (aeval ((aeval (AdjoinRoot.root h)) g)) fq = 0 := by
    rw [← Polynomial.aeval_comp]; exact hzero
  set β : AdjoinRoot h := (aeval (AdjoinRoot.root h)) g with hβ
  have hint : IsIntegral ℚ β := ⟨fq, fq_monic, hroot⟩
  have hmin : minpoly ℚ β = fq :=
    (minpoly.eq_of_irreducible_of_monic fq_irreducible hroot fq_monic).symm
  have h3 : Module.finrank ℚ ℚ⟮β⟯ = 3 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, fq_natDegree]
  have htower : Module.finrank ℚ ℚ⟮β⟯ * Module.finrank ℚ⟮β⟯ (AdjoinRoot h)
      = Module.finrank ℚ (AdjoinRoot h) := Module.finrank_mul_finrank ℚ ℚ⟮β⟯ (AdjoinRoot h)
  exact ⟨Module.finrank ℚ⟮β⟯ (AdjoinRoot h), by rw [← hfinrank, ← htower, h3]⟩

/-- Strong-induction workhorse for the general divisor statement. -/
private theorem three_dvd_aux (g : ℚ[X]) :
    ∀ n : ℕ, ∀ q : ℚ[X], q.natDegree = n → q ≠ 0 → q ∣ fq.comp g → 3 ∣ q.natDegree := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hqn hq hdvd
    by_cases hu : IsUnit q
    · rw [Polynomial.natDegree_eq_zero_of_isUnit hu]
      exact dvd_zero 3
    · obtain ⟨r, hr, hrdvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hq
      obtain ⟨q', rfl⟩ := hrdvd
      have hrne : r ≠ 0 := hr.ne_zero
      have hq'ne : q' ≠ 0 := by rintro rfl; simp at hq
      have hdeg : (r * q').natDegree = r.natDegree + q'.natDegree :=
        Polynomial.natDegree_mul hrne hq'ne
      have hrpos : 0 < r.natDegree := Irreducible.natDegree_pos hr
      have hr3 : 3 ∣ r.natDegree :=
        three_dvd_natDegree_of_irreducible hr ((dvd_mul_right r q').trans hdvd)
      have hq'3 : 3 ∣ q'.natDegree :=
        ih q'.natDegree (by omega) q' rfl hq'ne ((dvd_mul_left q' r).trans hdvd)
      omega

set_option linter.unusedVariables false in
/-- **Leg A.**  Every nonzero divisor of `fq.comp g` has degree divisible by `3`. -/
theorem three_dvd_natDegree_of_dvd {g q : ℚ[X]} (hg : 0 < g.natDegree)
    (hq : q ≠ 0) (hdvd : q ∣ fq.comp g) : 3 ∣ q.natDegree :=
  three_dvd_aux g q.natDegree q rfl hq hdvd

end YZCubic
