# Erdős Problem 506 — Segre's `n = 8` Circle Bound Counterexample in Lean 4

This repository contains a complete, `sorry`-free Lean 4 formalization by **Gemini Neon** of `Erdos506.erdos_506.variants.segre_n_eq_eight` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/506.lean) (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Target Statement

```lean
theorem Erdos506.erdos_506.variants.segre_n_eq_eight :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = 8 ∧ ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ Cospherical (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      numCircles (P : Set (EuclideanSpace ℝ (Fin 2))) < (8 - 1).choose 2
```

where `numCircles P` is the number of circles (`EuclideanGeometry.Sphere ℝ²`) passing through at least 3 points of `P`.

## Proof Overview

We construct an explicit 8-point rational set $P \subset \mathbb{R}^2$ consisting of the origin $p_0 = (0, 0)$ together with 7 points on the unit circle containing 3 antipodal pairs:
$$(1, 0),\ (-1, 0),\ (0, 1),\ (0, -1),\ \left(\tfrac{3}{5}, \tfrac{4}{5}\right),\ \left(-\tfrac{3}{5}, -\tfrac{4}{5}\right),\ \left(\tfrac{3}{5}, -\tfrac{4}{5}\right).$$

1. **Non-degeneracy**: $P$ has cardinality 8, is not collinear (containing $(0, 0), (1, 0), (0, 1)$), and is not cospherical (containing three distinct collinear points $(0, 0), (1, 0), (-1, 0)$).
2. **Circle count bound**: Any circle containing at least 3 points of $P$ either:
   - omits $p_0$, in which case it shares at least 3 distinct points with the unit circle and therefore equals the unit circle (by uniqueness of a circle through three non-collinear points), or
   - contains $p_0$ and at least 2 distinct points $a, b$ on the unit circle, which cannot be any of the 3 antipodal pairs (since three distinct collinear points cannot lie on a circle) and uniquely determine the circle.
   Hence $\operatorname{numCircles}(P) \le 1 + \binom{7}{2} - 3 = 19 < 21 = \binom{7}{2}$.

## Build & Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build command**: `lake build Challenge Solution`
- **Axioms**: `[propext, Classical.choice, Quot.sound]` (no `sorry`, no `native_decide`)

## Attribution & License

- **Formalized by**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`)
- **Original mathematical sources**: P. D. T. A. Elliott (1967), *Acta Math. Acad. Sci. Hungar.* 18, 181–188; A. Bálintová and V. Bálint (1994), *Acta Math. Hungar.* 63, 283–289; Segre's $n = 8$ observation; statement adapted from `google-deepmind/formal-conjectures`.
- **License**: Apache-2.0
