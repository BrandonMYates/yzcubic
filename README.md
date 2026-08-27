# YZCubic

A Lean 4 formalization of:

> **Theorem.** The Diophantine equation `y·z·(y+z) = x³ + x² + 3x − 1` admits no
> polynomial parametrization `(x, y, z) = (g(t), u(t), v(t))` over `ℚ` in which
> the `x`-coordinate `g` is nonconstant of degree at most 4.

```lean
theorem no_polynomial_family_deg_le_four
    (g u v : Polynomial ℚ) (hg : 0 < g.natDegree) (hg4 : g.natDegree ≤ 4)
    (h : u * v * (u + v) = (X ^ 3 + X ^ 2 + 3 * X - 1 : Polynomial ℚ).comp g) :
    False
```

The equation is recorded on MathOverflow (question 509449) as the smallest cubic
equation with open solvability under the size ordering `H(P) = Σ|aᵢ|·2^{dᵢ}`
(`H = 35`). This theorem does **not** decide whether the equation has integer
solutions and makes no claim to; it closes one standard route to an affirmative
answer — a low-degree polynomial family — over `ℚ`, which is the stronger
reading (an integer family is in particular a rational one). Degree 5 is not
covered and not claimed: it admits slot-degree shapes (`{6, 6, 3}`, where the
leading coefficients of the two degree-6 slots cancel) that this argument does
not reach.

## Proof architecture

Write `f = X³ + X² + 3X − 1` (irreducible over `ℚ`, coprime to its derivative —
`Basic.lean`, with an explicit Bézout certificate valid for `f + C δ` for every
constant `δ`). Let `g` be nonconstant of degree `n ≤ 4`.

* **Leg A** (`FactorDegree.lean`): every nonzero divisor of `f ∘ g` has degree
  divisible by 3. For an irreducible factor `h`, the field `ℚ[x]/(h)` contains a
  root of `f`, and the tower law gives `3 ∣ deg h`; general divisors follow by
  induction.
* **Leg B** (`Windows.lean`): the slots `u`, `v`, `u + v` all divide `f ∘ g`, so
  the three slot degrees lie in `3ℕ`, sum to `3n`, and the maximum is attained
  at least twice. Pure `ℕ`-arithmetic then leaves: nothing at `n = 1`; a
  nonzero-constant slot at `n = 2` and `n = 4`; all three slots cubic at `n = 3`.
* **Legs C/E** (`EllipticKill.lean`): a constant slot lets one complete the
  square, producing `(f + C δ) ∘ g = C γ · w²`. Impossible: coprimality of
  `f + C δ` with its derivative survives composition, differentiating forces
  `w ∣ g'`, and `2·deg w = 3n` against `deg g' = n − 1`.
* **Leg D** (`Fermat.lean`): with all three slots cubic, comparing leading
  coefficients gives `A·B·(A + B) = G³` in nonzero rationals — a nontrivial
  rational point on the plane cubic `x³ = yz(y+z)`, which is the Fermat cubic.
  Fermat's Last Theorem for exponent 3 (Mathlib's `fermatLastTheoremThree`)
  says there is none.

`Main.lean` assembles the legs and ends with the axiom audit: every theorem
depends on exactly `[propext, Classical.choice, Quot.sound]`. The library
contains no `sorry`, no `native_decide`, and no axiom declarations, and imports
Mathlib only (pinned `v4.32.0`).

## Building

```
lake update && lake exe cache get && lake build
```

## License

Apache 2.0.
