/-
# EllipticKill — `y² = F(x)` admits no polynomial parametrisation

Self-contained (`import Mathlib` only).

Main export:

* `YZCubic.no_comp_eq_const_mul_sq` — if `F : ℚ[X]` is a cubic that is coprime to
  its own derivative (i.e. squarefree), `g` is nonconstant and `γ ≠ 0`, then
  `F.comp g = C γ * w ^ 2` is impossible.

Auxiliary export:

* `IsCoprime.comp` — composition on the right preserves coprimality in `ℚ[X]`.
  Declared in the root namespace so that dot notation (`h.comp`) resolves; a
  `YZCubic`-namespaced alias `YZCubic.isCoprime_comp` is provided as well.

The argument, in four lines:

1. `IsCoprime F F'` composes to `IsCoprime (F ∘ g) (F' ∘ g)`.
2. `w ∣ F ∘ g`, so `IsCoprime w (F' ∘ g)`.
3. Differentiating `F ∘ g = C γ * w²` gives `g' * (F' ∘ g) = w * (2γ * w')`,
   so `w ∣ g' * (F' ∘ g)`, and with (2), `w ∣ g'`.
4. Degrees: `2 * deg w = 3 * deg g` and `deg w ≤ deg g - 1`, so
   `3 * deg g ≤ 2 * deg g - 2` with `deg g ≥ 1`.  Contradiction.
-/
import Mathlib

open Polynomial

/-- Composition on the right preserves coprimality: a Bézout identity
`a * p + b * q = 1` composes to `(a ∘ g) * (p ∘ g) + (b ∘ g) * (q ∘ g) = 1`. -/
theorem IsCoprime.comp {p q g : ℚ[X]} (h : IsCoprime p q) :
    IsCoprime (p.comp g) (q.comp g) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a.comp g, b.comp g, ?_⟩
  rw [← mul_comp, ← mul_comp, ← add_comp, hab, one_comp]

namespace YZCubic

/-- `YZCubic`-namespaced alias for `IsCoprime.comp`. -/
theorem isCoprime_comp {p q g : ℚ[X]} (h : IsCoprime p q) :
    IsCoprime (p.comp g) (q.comp g) :=
  IsCoprime.comp h

/-- A squarefree cubic composed with a nonconstant polynomial is never a constant
times a square.  (This is "`y² = F(x)` is an elliptic curve, hence admits no
polynomial parametrisation", proved without leaving `ℚ[X]`.) -/
theorem no_comp_eq_const_mul_sq
    {F : ℚ[X]} (hF3 : F.natDegree = 3) (hFco : IsCoprime F (derivative F))
    {γ : ℚ} (hγ : γ ≠ 0) {g w : ℚ[X]} (hg : 0 < g.natDegree)
    (hEq : F.comp g = C γ * w ^ 2) : False := by
  set n := g.natDegree with hn
  -- Step 0: `F ∘ g` has degree `3n > 0`, hence is nonzero, hence `w ≠ 0`.
  have hcompdeg : (F.comp g).natDegree = 3 * n := by
    rw [natDegree_comp, hF3]
  have hcompne : F.comp g ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hcompdeg
    omega
  have hwne : w ≠ 0 := by
    intro h
    rw [h] at hEq
    simp at hEq
    exact hcompne hEq
  -- Step 4a: `2 * deg w = 3 * n`.
  have hdegw : 2 * w.natDegree = 3 * n := by
    rw [← hcompdeg, hEq, natDegree_C_mul hγ, natDegree_pow]
  -- Step 1: coprimality is preserved by composition.
  have hco1 : IsCoprime (F.comp g) ((derivative F).comp g) := IsCoprime.comp hFco
  -- Step 2: `w ∣ F ∘ g`, hence `w` is coprime to `F' ∘ g`.
  have hwdvd : w ∣ F.comp g := ⟨C γ * w, by rw [hEq]; ring⟩
  have hco2 : IsCoprime w ((derivative F).comp g) :=
    IsCoprime.of_isCoprime_of_dvd_left hco1 hwdvd
  -- Step 3: differentiate `F ∘ g = C γ * w ^ 2`.
  have hkey : derivative g * ((derivative F).comp g) = w * (C γ * C 2 * derivative w) := by
    have h := congrArg derivative hEq
    rw [derivative_comp] at h
    rw [h]
    simp [derivative_mul, derivative_pow]
    ring
  have hdvd1 : w ∣ derivative g * ((derivative F).comp g) := by
    rw [hkey]; exact Dvd.intro _ rfl
  have hdvd2 : w ∣ derivative g := hco2.dvd_of_dvd_mul_right hdvd1
  -- Step 4b: `g' ≠ 0` in characteristic zero, and `deg g' = n - 1`.
  have hdg : derivative g ≠ 0 := by
    rw [Ne, derivative_eq_zero]
    omega
  have hle : w.natDegree ≤ (derivative g).natDegree := natDegree_le_of_dvd hdvd2 hdg
  rw [natDegree_derivative] at hle
  -- `3 * n = 2 * deg w ≤ 2 * (n - 1)` with `1 ≤ n`.
  omega

end YZCubic
