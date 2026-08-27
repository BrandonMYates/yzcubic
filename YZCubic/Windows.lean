/-
Copyright (c) 2026 Brandon Yates. All rights reserved.
Released under Apache 2.0 license.

# Leg B — slot-degree window classification

Self-contained: depends on `Mathlib` only.

Setting: `u * v * (u + v) = p ∘ g` with `p` cubic, `g` nonconstant, and *every*
nonzero divisor of `p ∘ g` of degree divisible by `3` (that hypothesis is Leg A,
supplied by the caller as `hdiv`).

The three slots `u`, `v`, `u + v` each divide `p ∘ g`, so all three slot degrees
lie in `3ℕ`, and they sum to `3 * deg g`.  Three `natDegree_add_le` /
`natDegree_sub_le` inequalities say the maximum of the three is attained at least
twice.  Those facts are packaged once in `slot_degree_facts`; each window is then
a pure `ℕ`-arithmetic finish on top of it.

* `deg g = 1`: no shape survives at all — `(3,0,0)`, `(0,3,0)`, `(0,0,3)` each
  violate one of the three inequalities.  (The window is empty outright, so any
  conclusion holds there.)
* `deg g = 2`: forces `{3,3,0}` — one slot is a nonzero constant.
* `deg g = 3`: forces `(3,3,3)` — all three slots are cubic.  This is Window B.
* `deg g = 4`: forces `{6,6,0}` — one slot is a nonzero constant.

`exists_constant_slot` is the `deg g ∈ {1,2,4}` statement; `window_three_degrees`
is the `deg g = 3` statement.
-/
import Mathlib

namespace YZCubic

open Polynomial

/-- The machinery shared by every window: with `p` cubic, `g` nonconstant, and all
nonzero divisors of `p ∘ g` of degree divisible by `3`, the three slots of a
factorisation `u * v * (u + v) = p ∘ g` are nonzero, have degrees divisible by `3`
summing to `3 * deg g`, and their maximum degree is attained at least twice. -/
private theorem slot_degree_facts
    {g u v p : ℚ[X]} (hp3 : p.natDegree = 3)
    (hdiv : ∀ q : ℚ[X], q ≠ 0 → q ∣ p.comp g → 3 ∣ q.natDegree)
    (hg : 0 < g.natDegree)
    (h : u * v * (u + v) = p.comp g) :
    (u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0) ∧
      (3 ∣ u.natDegree ∧ 3 ∣ v.natDegree ∧ 3 ∣ (u + v).natDegree) ∧
      u.natDegree + v.natDegree + (u + v).natDegree = 3 * g.natDegree ∧
      (u + v).natDegree ≤ max u.natDegree v.natDegree ∧
      u.natDegree ≤ max (u + v).natDegree v.natDegree ∧
      v.natDegree ≤ max (u + v).natDegree u.natDegree := by
  -- Step 1: `deg (p ∘ g) = 3 * deg g > 0`, so no slot vanishes.
  have hcompdeg : (p.comp g).natDegree = 3 * g.natDegree := by
    rw [natDegree_comp, hp3]
  have hcompne : p.comp g ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hcompdeg
    omega
  have hprod : u * v * (u + v) ≠ 0 := by rw [h]; exact hcompne
  have hu : u ≠ 0 := by intro h0; apply hprod; simp [h0]
  have hv : v ≠ 0 := by intro h0; apply hprod; simp [h0]
  have hw : u + v ≠ 0 := by intro h0; apply hprod; rw [h0]; ring
  -- Step 2: each slot divides `p ∘ g`, hence has degree divisible by `3`.
  have hdu : u ∣ p.comp g := ⟨v * (u + v), by rw [← h]; ring⟩
  have hdv : v ∣ p.comp g := ⟨u * (u + v), by rw [← h]; ring⟩
  have hdw : (u + v) ∣ p.comp g := ⟨u * v, by rw [← h]; ring⟩
  have h3u : 3 ∣ u.natDegree := hdiv u hu hdu
  have h3v : 3 ∣ v.natDegree := hdiv v hv hdv
  have h3w : 3 ∣ (u + v).natDegree := hdiv _ hw hdw
  -- Step 3: the three slot degrees sum to `3 * deg g`.
  have hsum : u.natDegree + v.natDegree + (u + v).natDegree = 3 * g.natDegree := by
    rw [← hcompdeg, ← h, natDegree_mul (mul_ne_zero hu hv) hw, natDegree_mul hu hv]
  -- Step 4: the maximum of the three slot degrees is attained at least twice.
  have hi1 : (u + v).natDegree ≤ max u.natDegree v.natDegree := natDegree_add_le u v
  have hi2 : u.natDegree ≤ max (u + v).natDegree v.natDegree := by
    have he : u = (u + v) - v := by ring
    calc u.natDegree = ((u + v) - v).natDegree := by rw [← he]
      _ ≤ max (u + v).natDegree v.natDegree := natDegree_sub_le _ _
  have hi3 : v.natDegree ≤ max (u + v).natDegree u.natDegree := by
    have he : v = (u + v) - u := by ring
    calc v.natDegree = ((u + v) - u).natDegree := by rw [← he]
      _ ≤ max (u + v).natDegree u.natDegree := natDegree_sub_le _ _
  exact ⟨⟨hu, hv, hw⟩, ⟨h3u, h3v, h3w⟩, hsum, hi1, hi2, hi3⟩

/-- **Slot-degree classification (Leg B).**  If `u * v * (u + v) = p ∘ g` with `p`
a cubic all of whose nonzero divisors have degree divisible by `3`, and
`1 ≤ deg g ≤ 4` with `deg g ≠ 3`, then one of the three slots `u`, `v`, `u + v`
is a nonzero constant. -/
theorem exists_constant_slot
    {g u v p : ℚ[X]} (hp3 : p.natDegree = 3)
    (hdiv : ∀ q : ℚ[X], q ≠ 0 → q ∣ p.comp g → 3 ∣ q.natDegree)
    (hg : 0 < g.natDegree) (hg4 : g.natDegree ≤ 4) (hne : g.natDegree ≠ 3)
    (h : u * v * (u + v) = p.comp g) :
    (∃ γ : ℚ, γ ≠ 0 ∧ u = C γ) ∨ (∃ γ : ℚ, γ ≠ 0 ∧ v = C γ) ∨
      (∃ γ : ℚ, γ ≠ 0 ∧ u + v = C γ) := by
  obtain ⟨⟨hu, hv, hw⟩, ⟨h3u, h3v, h3w⟩, hsum, hi1, hi2, hi3⟩ :=
    slot_degree_facts hp3 hdiv hg h
  -- `deg g ∈ {1, 2, 4}` forces a slot degree of `0`.
  have key : u.natDegree = 0 ∨ v.natDegree = 0 ∨ (u + v).natDegree = 0 := by omega
  -- A nonzero slot of degree `0` is a nonzero constant.
  rcases key with hk | hk | hk
  · exact Or.inl ⟨u.coeff 0, fun h0 => hu (by rw [eq_C_of_natDegree_eq_zero hk, h0, map_zero]),
      eq_C_of_natDegree_eq_zero hk⟩
  · exact Or.inr (Or.inl ⟨v.coeff 0,
      fun h0 => hv (by rw [eq_C_of_natDegree_eq_zero hk, h0, map_zero]),
      eq_C_of_natDegree_eq_zero hk⟩)
  · exact Or.inr (Or.inr ⟨(u + v).coeff 0,
      fun h0 => hw (by rw [eq_C_of_natDegree_eq_zero hk, h0, map_zero]),
      eq_C_of_natDegree_eq_zero hk⟩)

/-- The `deg g = 3` window: all three slots are cubic.  Every other shape with all
degrees in `3ℕ` summing to `9` — the `(9,0,0)` permutations and the `(6,3,0)`
permutations — violates one of the three "maximum attained twice" inequalities. -/
theorem window_three_degrees
    {g u v p : ℚ[X]} (hp3 : p.natDegree = 3)
    (hdiv : ∀ q : ℚ[X], q ≠ 0 → q ∣ p.comp g → 3 ∣ q.natDegree)
    (hg3 : g.natDegree = 3)
    (h : u * v * (u + v) = p.comp g) :
    u.natDegree = 3 ∧ v.natDegree = 3 ∧ (u + v).natDegree = 3 := by
  obtain ⟨-, ⟨h3u, h3v, h3w⟩, hsum, hi1, hi2, hi3⟩ :=
    slot_degree_facts hp3 hdiv (by omega) h
  refine ⟨?_, ?_, ?_⟩ <;> omega

end YZCubic
