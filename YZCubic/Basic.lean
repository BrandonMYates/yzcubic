/-
`YZCubic/Basic.lean` — the cubic `f = X³ + X² + 3X − 1` over `ℚ`.

Provides: the definition `fq`, its degree/monicity, irreducibility over `ℚ`,
an explicit Bézout certificate for `IsCoprime (fq + C δ) (derivative (fq + C δ))`
valid for *every* `δ : ℚ`, and the degree of `fq + C δ`.

Zero `sorry`.
-/
import Mathlib

namespace YZCubic

open Polynomial

/-- The cubic `X³ + X² + 3X − 1` over `ℚ`.

`noncomputable` is forced by `Polynomial`'s `Sub` instance; the definitional
bridge `(X ^ 3 + X ^ 2 + 3 * X - 1 : ℚ[X]) = fq := rfl` still holds. -/
noncomputable def fq : ℚ[X] := X ^ 3 + X ^ 2 + 3 * X - 1

/-- Definitional bridge to the literal appearing in `Challenge.lean`. -/
example : (X ^ 3 + X ^ 2 + 3 * X - 1 : Polynomial ℚ) = YZCubic.fq := rfl

/-! ### Degree, monicity -/

theorem fq_natDegree : fq.natDegree = 3 := by
  unfold fq; compute_degree!

theorem fq_monic : fq.Monic := by
  unfold fq; monicity!

theorem fq_ne_zero : fq ≠ 0 := fq_monic.ne_zero

theorem fq_add_C_natDegree (δ : ℚ) : (fq + C δ).natDegree = 3 := by
  rw [Polynomial.natDegree_add_C]; exact fq_natDegree

/-! ### The derivative -/

theorem fq_derivative : derivative fq = 3 * X ^ 2 + 2 * X + 3 := by
  unfold fq
  simp [derivative_sub, derivative_add, derivative_mul, derivative_pow, map_ofNat]

theorem fq_add_C_derivative (δ : ℚ) : derivative (fq + C δ) = derivative fq := by
  simp

/-! ### Irreducibility over `ℚ`

`fq` is monic with constant term `−1`, so any rational root is an integer
dividing `1`, i.e. `±1`; `fq.eval 1 = 4` and `fq.eval (−1) = −4`. -/

/-- The same cubic over `ℤ`, used only for the rational-root argument. -/
noncomputable def fz : ℤ[X] := X ^ 3 + X ^ 2 + 3 * X - 1

theorem fz_map : fz.map (Int.castRingHom ℚ) = fq := by
  unfold fz fq
  simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

theorem fz_monic : fz.Monic := by
  unfold fz; monicity!

theorem fq_no_root (x : ℚ) : ¬ fq.IsRoot x := by
  intro h
  have haeval : (aeval x) fz = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    have hcast : (algebraMap ℤ ℚ) = (Int.castRingHom ℚ) := rfl
    rw [hcast, fz_map]
    exact h
  obtain ⟨r', hr', hdvd⟩ := exists_integer_of_is_root_of_monic (K := ℚ) fz_monic haeval
  have hc0 : fz.coeff 0 = -1 := by unfold fz; simp
  rw [hc0] at hdvd
  have hu : IsUnit r' := isUnit_of_dvd_one (by simpa using hdvd.neg_right)
  rw [Int.isUnit_iff] at hu
  rcases hu with h1 | h1 <;> subst h1 <;> simp [hr'] at h <;>
    · unfold fq at h; simp at h; norm_num at h

theorem fq_irreducible : Irreducible fq := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc, fq_natDegree]; omega
  · exact fq_no_root

/-! ### Coprimality of `fq + C δ` with its derivative, uniformly in `δ`

The certificate

```
(-48X + (27δ − 68)) · (X³+X²+3X+(δ−1))
  + (16X² + (28 − 9δ)X + (36 − 3δ)) · (3X²+2X+3)
= 27δ² − 104δ + 176
```

together with `27·(27δ² − 104δ + 176) = (27δ − 52)² + 2048 > 0`. -/

/-- The Bézout identity. Both cofactors have rational coefficients depending
affinely on `δ`; the right-hand side is the (rescaled) discriminant of the
shifted cubic. -/
theorem bezout (δ : ℚ) :
    (C (-48 : ℚ) * X + C (27 * δ - 68)) * (fq + C δ)
      + (C (16 : ℚ) * X ^ 2 + C (28 - 9 * δ) * X + C (36 - 3 * δ)) * (derivative fq)
    = C (27 * δ ^ 2 - 104 * δ + 176) := by
  rw [fq_derivative]
  unfold fq
  simp only [map_sub, map_mul, map_add, map_neg, map_ofNat, map_pow]
  ring

/-- `27 * (27δ² − 104δ + 176) = (27δ − 52)² + 2048`, hence never zero. -/
theorem discr_ne_zero (δ : ℚ) : 27 * δ ^ 2 - 104 * δ + 176 ≠ 0 := by
  nlinarith [sq_nonneg (27 * δ - 52)]

theorem fq_add_C_isCoprime_derivative (δ : ℚ) :
    IsCoprime (fq + C δ) (derivative (fq + C δ)) := by
  rw [fq_add_C_derivative]
  have hrne : (27 * δ ^ 2 - 104 * δ + 176 : ℚ) ≠ 0 := discr_ne_zero δ
  refine ⟨C (27 * δ ^ 2 - 104 * δ + 176 : ℚ)⁻¹ * (C (-48 : ℚ) * X + C (27 * δ - 68)),
          C (27 * δ ^ 2 - 104 * δ + 176 : ℚ)⁻¹ *
            (C (16 : ℚ) * X ^ 2 + C (28 - 9 * δ) * X + C (36 - 3 * δ)), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, bezout δ, ← C_mul, inv_mul_cancel₀ hrne, C_1]

end YZCubic
