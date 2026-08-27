/-
# Fermat — the curve at infinity `x³ = yz(y+z)`

Self-contained (`import Mathlib` only).  Zero `sorry`.

Main export:

* `YZCubic.no_cube_of_mul_add` — `A · B · (A + B) = G³` has no solution in
  nonzero rationals.  Equivalently the smooth plane cubic `x³ = yz(y+z)` — the
  curve at infinity of the surface `yz(y+z) = f(x)` — has only the three
  rational points with `x = 0`.  This is Fermat's Last Theorem for exponent
  three, reached through Mathlib's `fermatLastTheoremThree`.

## Proof architecture

1. `no_cube_of_mul_add_int_coprime` — the coprime integer case.  With
   `IsCoprime a b`, the three factors `a`, `b`, `a + b` of the cube `g³` are
   pairwise coprime, so each is itself a cube.  The step where the *odd*
   exponent does real work (`Associated (d³) a` gives `a = d³` or
   `a = -(d³) = (-d)³`) is packaged by Mathlib as
   `Int.eq_pow_of_mul_eq_pow_odd_left`.  Then `x³ + y³ = z³` with `x y z ≠ 0`
   contradicts `fermatLastTheoremThree` transported along
   `fermatLastTheoremFor_iff_int`.
2. `no_cube_of_mul_add_int` — the general integer case: divide out
   `d := Int.gcd a b`; `d³ ∣ g³` gives `d ∣ g` (`Int.pow_dvd_pow_iff`), and
   cancelling `d³` lands in the coprime case.
3. `no_cube_of_mul_add` — the rational case.  Scaling by the *single* integer
   `L := A.den * B.den * G.den` clears all three denominators at once
   (`L·A`, `L·B`, `L·G` are all integers), and the equation is homogeneous of
   degree three: `(LA)(LB)(LA + LB) = L³·A·B·(A+B) = L³G³ = (LG)³`.  Choosing
   `L` to absorb `G.den` as well avoids having to prove that a rational whose
   cube is an integer is an integer.

Note that `fermatLastTheoremFor_iff_rat` does *not* short-circuit steps 1–2:
over `ℚ` the descent "each coprime factor of a cube is a cube" is false, so the
argument must pass through `ℤ`.
-/
import Mathlib

namespace YZCubic

private theorem odd_three : Odd 3 := by decide

/-- Coprime integer case: `a · b · (a + b) = g³` is impossible for nonzero
coprime integers `a, b` with `a + b ≠ 0`. -/
private theorem no_cube_of_mul_add_int_coprime {a b g : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) (hcop : IsCoprime a b)
    (h : a * b * (a + b) = g ^ 3) : False := by
  -- `a`, `b`, `a + b` are pairwise coprime.
  have hAsum : IsCoprime a (a + b) := by
    simpa [add_comm] using hcop.add_mul_left_right 1
  have hBsum : IsCoprime b (a + b) := by
    simpa using hcop.symm.add_mul_left_right 1
  -- Each is therefore a cube (this is where oddness of the exponent is used).
  obtain ⟨x, hx⟩ : ∃ x : ℤ, a = x ^ 3 :=
    Int.eq_pow_of_mul_eq_pow_odd_left (hcop.mul_right hAsum) odd_three (by rw [← h]; ring)
  obtain ⟨y, hy⟩ : ∃ y : ℤ, b = y ^ 3 :=
    Int.eq_pow_of_mul_eq_pow_odd_left (hcop.symm.mul_right hBsum) odd_three (by rw [← h]; ring)
  obtain ⟨z, hz⟩ : ∃ z : ℤ, a + b = z ^ 3 :=
    Int.eq_pow_of_mul_eq_pow_odd_left (hAsum.symm.mul_right hBsum.symm) odd_three
      (by rw [← h]; ring)
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; exact ha hx
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy; exact hb hy
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact hab hz
  exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) x y z hx0 hy0 hz0
    (by rw [← hx, ← hy, ← hz])

/-- Integer case: `a · b · (a + b) = g³` is impossible for nonzero integers
`a, b` with `a + b ≠ 0`. -/
private theorem no_cube_of_mul_add_int {a b g : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (h : a * b * (a + b) = g ^ 3) : False := by
  have hpos : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b ha
  obtain ⟨a', b', hcop, hae, hbe⟩ := Int.exists_gcd_one hpos
  set d : ℤ := (Int.gcd a b : ℤ) with hd
  have hd0 : d ≠ 0 := by
    simp only [hd]
    exact_mod_cast hpos.ne'
  -- `d³ ∣ g³`, hence `d ∣ g`.
  have hdg : d ∣ g := by
    rw [← Int.pow_dvd_pow_iff (n := 3) (by norm_num), ← h, hae, hbe]
    exact ⟨a' * b' * (a' + b'), by ring⟩
  obtain ⟨g', hg'⟩ := hdg
  have key : a' * b' * (a' + b') = g' ^ 3 := by
    have hcancel : (a' * b' * (a' + b')) * d ^ 3 = g' ^ 3 * d ^ 3 := by
      rw [hae, hbe, hg'] at h
      linear_combination h
    exact mul_right_cancel₀ (pow_ne_zero 3 hd0) hcancel
  have ha' : a' ≠ 0 := by rintro rfl; simp at hae; exact ha hae
  have hb' : b' ≠ 0 := by rintro rfl; simp at hbe; exact hb hbe
  have hab' : a' + b' ≠ 0 := by
    intro hz
    exact hab (by rw [hae, hbe, ← add_mul, hz, zero_mul])
  exact no_cube_of_mul_add_int_coprime ha' hb' hab' (Int.isCoprime_iff_gcd_eq_one.mpr hcop) key

set_option linter.unusedVariables false in
/-- `A·B·(A+B) = G³` has no solution in nonzero rationals. Equivalently, the
smooth plane cubic `x³ = yz(y+z)` (the curve at infinity of the surface
`yz(y+z) = f(x)`) has only the three rational points with `x = 0`. This is
Fermat's Last Theorem for exponent three.

The hypothesis `hG` is redundant given the other three; it is kept in the
signature so that application sites need not re-derive it. -/
theorem no_cube_of_mul_add {A B G : ℚ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) (hG : G ≠ 0)
    (h : A * B * (A + B) = G ^ 3) : False := by
  have hdA : ((A.den : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr A.den_ne_zero
  have hdB : ((B.den : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr B.den_ne_zero
  have hdG : ((G.den : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr G.den_ne_zero
  have eA : ((A.num : ℚ)) = A * (A.den : ℚ) := (div_eq_iff hdA).mp (Rat.num_div_den A)
  have eB : ((B.num : ℚ)) = B * (B.den : ℚ) := (div_eq_iff hdB).mp (Rat.num_div_den B)
  have eG : ((G.num : ℚ)) = G * (G.den : ℚ) := (div_eq_iff hdG).mp (Rat.num_div_den G)
  -- The single scaling factor `L = A.den * B.den * G.den` clears every denominator.
  have hL : ((A.den : ℚ) * (B.den : ℚ) * (G.den : ℚ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hdA hdB) hdG
  obtain ⟨a, ca⟩ : ∃ a : ℤ, (a : ℚ) = ((A.den : ℚ) * (B.den : ℚ) * (G.den : ℚ)) * A :=
    ⟨A.num * (B.den : ℤ) * (G.den : ℤ), by push_cast [eA]; ring⟩
  obtain ⟨b, cb⟩ : ∃ b : ℤ, (b : ℚ) = ((A.den : ℚ) * (B.den : ℚ) * (G.den : ℚ)) * B :=
    ⟨B.num * (A.den : ℤ) * (G.den : ℤ), by push_cast [eB]; ring⟩
  obtain ⟨g, cg⟩ : ∃ g : ℤ, (g : ℚ) = ((A.den : ℚ) * (B.den : ℚ) * (G.den : ℚ)) * G :=
    ⟨G.num * (A.den : ℤ) * (B.den : ℤ), by push_cast [eG]; ring⟩
  have ha : a ≠ 0 := by
    intro hz
    rw [hz] at ca
    exact (mul_ne_zero hL hA) (by exact_mod_cast ca.symm)
  have hb : b ≠ 0 := by
    intro hz
    rw [hz] at cb
    exact (mul_ne_zero hL hB) (by exact_mod_cast cb.symm)
  have hab : a + b ≠ 0 := by
    intro hz
    have hz' : ((a : ℚ) + (b : ℚ)) = 0 := by
      exact_mod_cast congrArg (fun n : ℤ => (n : ℚ)) hz
    rw [ca, cb, ← mul_add] at hz'
    exact (mul_ne_zero hL hAB) hz'
  refine no_cube_of_mul_add_int (g := g) ha hb hab ?_
  have hq : (a : ℚ) * (b : ℚ) * ((a : ℚ) + (b : ℚ)) = (g : ℚ) ^ 3 := by
    rw [ca, cb, cg]
    linear_combination ((A.den : ℚ) * (B.den : ℚ) * (G.den : ℚ)) ^ 3 * h
  exact_mod_cast hq

end YZCubic
