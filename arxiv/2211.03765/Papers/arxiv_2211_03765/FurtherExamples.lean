module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne A. Johnson, "Exponential Hilbert series
and hierarchical log-linear models", arXiv:2211.03765 (v2), https://arxiv.org/abs/2211.03765v2.
Original paper copyright (c) 2022 Wayne A. Johnson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2211_03765.MainTheorems
public import Papers.arxiv_2211_03765.SimplicialExamples

/-!
# Further Hierarchical Log-Linear Model Examples

This module formalizes the three families of hierarchical log-linear models from Section 5 of
Wayne A. Johnson's *Exponential Hilbert series and hierarchical log-linear models*
(`arXiv:2211.03765v2`), proved under standard Lean axioms:

1. **Main effect model (`⊥`)**: coarse and fine exponential Hilbert series evaluations give
   heterogeneous rank $1 - m + \sum_{i=1}^m r_i$, uniform rank $1 - m + mr = 1 + m(r - 1)$,
   embedded submanifold dimension $m(r - 1)$, degrees of freedom $r^m - 1 - m(r - 1)$, and the
   exact Dehn–Sommerville criterion `Fintype.card ι = 2`.
2. **Saturated model (`⊤`)**: uniform-outcome rank $r^m$, embedded submanifold dimension
   $r^m - 1$, zero degrees of freedom, and failure of Dehn–Sommerville symmetry on every nonempty
   finite vertex type.
3. **Boundary of the saturated model (`simplexBoundaryUniv (Fin m)`)**: Dehn–Sommerville
   hierarchical model with alternating binomial rank
   $\sum_{i=0}^{m-1} (-1)^{m-1-i} \binom{m}{i} r^i = r^m - (r - 1)^m$, embedded submanifold
   dimension $r^m - (r - 1)^m - 1$, and $(r - 1)^m$ degrees of freedom, agreeing with
   $(-1)^{i+1}$ for even $m$ and negating the rank for odd $m$.

## Main declarations

- **Main effect model (`⊥`)**: `isDSHierarchical_bot_iff`, `isDSHierarchical_bot_fin_two`,
  `not_isDSHierarchical_bot_fin_of_ne_two`, `isDSHierarchicalModel_bot_fin_two`,
  `not_isDSHierarchicalModel_bot_fin_of_ne_two`, `rank_hierarchicalMatrix_bot_fin`,
  `rank_hierarchicalMatrix_bot_const`, `rank_hierarchicalMatrix_bot_const_nat`,
  `isEmbeddedSubmanifold_hierarchicalModel_bot_const`,
  `finrank_tangent_hierarchicalModel_bot_const`, `codim_tangent_hierarchicalModel_bot_const`.
- **Saturated model (`⊤`)**: `not_isDSHierarchical_top`, `not_isDSHierarchicalModel_top`,
  `rank_hierarchicalMatrix_top_const`, `isEmbeddedSubmanifold_hierarchicalModel_top_const`,
  `finrank_tangent_hierarchicalModel_top_const`, `codim_tangent_hierarchicalModel_top`.
- **Boundary of the saturated model (`simplexBoundaryUniv`)**:
  `isDSHierarchical_simplexBoundaryUniv`, `isDSHierarchicalModel_simplexBoundaryUniv`,
  `rank_hierarchicalMatrix_simplexBoundaryUniv_eq_sum`,
  `rank_hierarchicalMatrix_simplexBoundaryUniv`,
  `rank_hierarchicalMatrix_simplexBoundaryUniv_nat`,
  `isEmbeddedSubmanifold_hierarchicalModel_simplexBoundaryUniv`,
  `finrank_tangent_hierarchicalModel_simplexBoundaryUniv`,
  `codim_tangent_hierarchicalModel_simplexBoundaryUniv`,
  `rank_hierarchicalMatrix_simplexBoundaryUniv_of_even`,
  `erratum_boundary_saturated_odd_sign_lt_zero`,
  `erratum_boundary_saturated_fin_three_two`.

## Source correspondence

- `arXiv:2211.03765v2`, Section 5, Example 1 (The Main Effect Model, `main.tex` lines 291–309):
  `isDSHierarchical_bot_iff`, `isDSHierarchical_bot_fin_two`,
  `not_isDSHierarchical_bot_fin_of_ne_two`, `isDSHierarchicalModel_bot_fin_two`,
  `not_isDSHierarchicalModel_bot_fin_of_ne_two`, `rank_hierarchicalMatrix_bot_fin`,
  `rank_hierarchicalMatrix_bot_const`, `rank_hierarchicalMatrix_bot_const_nat`,
  `isEmbeddedSubmanifold_hierarchicalModel_bot_const`,
  `finrank_tangent_hierarchicalModel_bot_const`, `codim_tangent_hierarchicalModel_bot_const`.
- `arXiv:2211.03765v2`, Section 5, Example 2 (The Saturated Model, `main.tex` lines 291,
  311–328): `not_isDSHierarchical_top`, `not_isDSHierarchicalModel_top`,
  `rank_hierarchicalMatrix_top_const`, `isEmbeddedSubmanifold_hierarchicalModel_top_const`,
  `finrank_tangent_hierarchicalModel_top_const`, `codim_tangent_hierarchicalModel_top`.
- `arXiv:2211.03765v2`, Section 5, final example (boundary of the saturated model, `main.tex`
  lines 330–338): `isDSHierarchical_simplexBoundaryUniv`,
  `isDSHierarchicalModel_simplexBoundaryUniv`,
  `rank_hierarchicalMatrix_simplexBoundaryUniv_eq_sum`,
  `rank_hierarchicalMatrix_simplexBoundaryUniv`,
  `rank_hierarchicalMatrix_simplexBoundaryUniv_nat`,
  `isEmbeddedSubmanifold_hierarchicalModel_simplexBoundaryUniv`,
  `finrank_tangent_hierarchicalModel_simplexBoundaryUniv`,
  `codim_tangent_hierarchicalModel_simplexBoundaryUniv`,
  `rank_hierarchicalMatrix_simplexBoundaryUniv_of_even`,
  `erratum_boundary_saturated_odd_sign_lt_zero`,
  `erratum_boundary_saturated_fin_three_two`.

## Formalization notes

- **Main effect model Dehn–Sommerville criterion (`main.tex` line 291, `arXiv:2211.03765v2`)**:
  Section 5 remarks unconditionally that neither the main effect model nor the saturated model is
  a DS-hierarchical model. While `⊤` is never DS-hierarchical on a nonempty finite vertex type
  (`not_isDSHierarchical_top`, `not_isDSHierarchicalModel_top`) and `⊥` on `Fin m` is not
  DS-hierarchical for $m = 1$ and $m \ge 3$ (`not_isDSHierarchical_bot_fin_of_ne_two`,
  `not_isDSHierarchicalModel_bot_fin_of_ne_two`), on `Fin 2` the two-vertex main effect complex
  is the $0$-sphere $\partial\Delta_1$ and does yield a DS-hierarchical model
  (`isDSHierarchical_bot_iff`, `isDSHierarchical_bot_fin_two`,
  `isDSHierarchicalModel_bot_fin_two`).
- **Sign parity on the boundary of the saturated model (`main.tex` lines 332–336,
  `arXiv:2211.03765v2`)**: For $\Gamma = \partial\Delta_{m-1}$ ($m \ge 2$, $d = m - 1$),
  Corollary 2 gives $\mathrm{rank}(A_\Gamma) = \sum_{i=0}^{m-1} (-1)^{m-1-i} \binom{m}{i} r^i =
  r^m - (r - 1)^m$ (`rank_hierarchicalMatrix_simplexBoundaryUniv_eq_sum`,
  `rank_hierarchicalMatrix_simplexBoundaryUniv`). The sign $(-1)^{i+1}$ written on line 336
  agrees with $(-1)^{m-1-i}$ when $m$ is even
  (`rank_hierarchicalMatrix_simplexBoundaryUniv_of_even`), whereas for odd $m$ and $r \ge 2$ the
  sum with sign $(-1)^{i+1}$ equals $-\mathrm{rank}(A_\Gamma) = -(r^m - (r - 1)^m) < 0$
  (`erratum_boundary_saturated_odd_sign_lt_zero`; at $m = 3$, $r = 2$, the rank is $7$ while the
  $(-1)^{i+1}$ sum is $-7$, `erratum_boundary_saturated_fin_three_two`).
-/

public section

namespace Papers.arxiv_2211_03765

open AbstractSimplicialComplex Manifold
open scoped Manifold

/-! ### 1. Main Effect Model (`⊥`) -/

section MainEffectModel

/-- On a nonempty finite vertex type `ι`, `IsDSHierarchical (⊥ : AbstractSimplicialComplex ι)`
holds if and only if `Fintype.card ι = 2`. -/
theorem isDSHierarchical_bot_iff {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsDSHierarchical (⊥ : AbstractSimplicialComplex ι) ↔ Fintype.card ι = 2 := by
  rw [isDSHierarchical_iff, isDehnSommerville_bot_iff]

/-- On `Fin 2`, `⊥ : AbstractSimplicialComplex (Fin 2)` is Dehn–Sommerville hierarchical. -/
theorem isDSHierarchical_bot_fin_two :
    IsDSHierarchical (⊥ : AbstractSimplicialComplex (Fin 2)) := by
  rw [isDSHierarchical_bot_iff]; simp

/-- For `1 ≤ m` and `m ≠ 2`, `⊥ : AbstractSimplicialComplex (Fin m)` is not Dehn–Sommerville
hierarchical. -/
theorem not_isDSHierarchical_bot_fin_of_ne_two {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≠ 2) :
    ¬ IsDSHierarchical (⊥ : AbstractSimplicialComplex (Fin m)) := by
  rw [isDSHierarchical_iff]; exact not_isDehnSommerville_bot_fin_of_ne_two hm1 hm2

/-- On `Fin 2`, `hierarchicalModel ⊥ Ω` is a Dehn–Sommerville hierarchical log-linear model. -/
theorem isDSHierarchicalModel_bot_fin_two (Ω : Fin 2 → Type*) [∀ i, Fintype (Ω i)] :
    IsDSHierarchicalModel (⊥ : AbstractSimplicialComplex (Fin 2)) Ω
      (hierarchicalModel (⊥ : AbstractSimplicialComplex (Fin 2)) Ω) :=
  (isDSHierarchicalModel_self _ Ω).mp isDSHierarchical_bot_fin_two

/-- For `1 ≤ m` and `m ≠ 2`, no probability model on `(⊥ : AbstractSimplicialComplex (Fin m), Ω)`
is a Dehn–Sommerville hierarchical log-linear model. -/
theorem not_isDSHierarchicalModel_bot_fin_of_ne_two {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≠ 2)
    {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] (M : Set ((∀ i, Ω i) → ℝ)) :
    ¬ IsDSHierarchicalModel (⊥ : AbstractSimplicialComplex (Fin m)) Ω M :=
  fun h ↦ not_isDSHierarchical_bot_fin_of_ne_two hm1 hm2 (isDSHierarchicalModel_iff.mp h).1

/-- Heterogeneous-outcome rank formula for the main effect model on `Fin m`, derived via the coarse
exponential Hilbert series of `⊥`:
`((hierarchicalMatrix ⊥ Ω).rank : ℤ) = 1 - m + ∑ i : Fin m, Fintype.card (Ω i)`. -/
theorem rank_hierarchicalMatrix_bot_fin {m : ℕ} (Ω : Fin m → Type*)
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] :
    ((hierarchicalMatrix (⊥ : AbstractSimplicialComplex (Fin m)) Ω).rank : ℤ) =
      1 - (m : ℤ) + ∑ i : Fin m, (Fintype.card (Ω i) : ℤ) := by
  have hreal : (((hierarchicalMatrix (⊥ : AbstractSimplicialComplex (Fin m)) Ω).rank : ℤ) : ℝ) =
      ((1 - (m : ℤ) + ∑ i : Fin m, (Fintype.card (Ω i) : ℤ) : ℤ) : ℝ) := by
    push_cast
    rw [rank_hierarchicalMatrix_eq_evalCoarseExpHilbertSeries, evalCoarseExpHilbertSeries_bot]
    have hterm : ∀ i : Fin m,
        Real.exp (Real.log (Fintype.card (Ω i))) = (Fintype.card (Ω i) : ℝ) :=
      fun i ↦ Real.exp_log (Nat.cast_pos.mpr (Fintype.card_pos (α := Ω i)))
    have hexp : ∑ i : Fin m, (Real.exp (Real.log (Fintype.card (Ω i))) - 1) =
        (∑ i : Fin m, (Fintype.card (Ω i) : ℝ)) - m := by
      rw [Finset.sum_sub_distrib]; simp [hterm]
    linarith
  exact Int.cast_injective hreal

/-- Uniform-outcome integer rank formula for the main effect model on `Fin m` (`r > 0`), derived
via the fine exponential Hilbert series of `⊥`:
`((hierarchicalMatrix ⊥ Ω).rank : ℤ) = 1 - m + m * r`. -/
theorem rank_hierarchicalMatrix_bot_const {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)]
    {r : ℕ} (hr : 0 < r) (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) :
    ((hierarchicalMatrix (⊥ : AbstractSimplicialComplex (Fin m)) Ω).rank : ℤ) =
      1 - (m : ℤ) + (m : ℤ) * r := by
  have hreal : (((hierarchicalMatrix (⊥ : AbstractSimplicialComplex (Fin m)) Ω).rank : ℤ) : ℝ) =
      ((1 - (m : ℤ) + (m : ℤ) * r : ℤ) : ℝ) := by
    push_cast
    rw [rank_hierarchicalMatrix_const_eq_evalFineExpHilbertSeries _ hr hcard,
      evalFineExpHilbertSeries_bot, Fintype.card_fin, Real.exp_log (Nat.cast_pos.mpr hr)]
    ring
  exact Int.cast_injective hreal

/-- Uniform-outcome natural-number rank formula for the main effect model on `Fin m` (`r > 0`):
`(hierarchicalMatrix ⊥ Ω).rank = 1 + m * (r - 1)`. -/
theorem rank_hierarchicalMatrix_bot_const_nat {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)]
    {r : ℕ} (hr : 0 < r) (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) :
    (hierarchicalMatrix (⊥ : AbstractSimplicialComplex (Fin m)) Ω).rank = 1 + m * (r - 1) := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [rank_hierarchicalMatrix_bot_const hr hcard]; push_cast [Nat.cast_sub hr]; ring

/-- Under uniform outcome count `r > 0`, the main effect model on `Fin m` is a smooth embedded
submanifold of dimension `m * (r - 1)`. -/
theorem isEmbeddedSubmanifold_hierarchicalModel_bot_const {m : ℕ} {Ω : Fin m → Type*}
    [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r) (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) :
    IsEmbeddedSubmanifold 𝓘(ℝ, (∀ i, Ω i) → ℝ) ⊤ (m * (r - 1))
      (hierarchicalModel (⊥ : AbstractSimplicialComplex (Fin m)) Ω) := by
  have : ∀ i, Nonempty (Ω i) := fun i ↦ Fintype.card_pos_iff.mp (hcard i ▸ hr)
  have hsub := isEmbeddedSubmanifold_hierarchicalModel (⊥ : AbstractSimplicialComplex (Fin m)) Ω
  rwa [rank_hierarchicalMatrix_bot_const_nat hr hcard, Nat.add_sub_cancel_left] at hsub

/-- Under uniform outcome count `r > 0`, the tangent subspace at every `p ∈ hierarchicalModel ⊥ Ω`
on `Fin m` has real dimension `m * (r - 1)`. -/
theorem finrank_tangent_hierarchicalModel_bot_const {m : ℕ} {Ω : Fin m → Type*}
    [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r) (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r)
    {p : (∀ i, Ω i) → ℝ} (hp : p ∈ hierarchicalModel (⊥ : AbstractSimplicialComplex (Fin m)) Ω) :
    Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (∀ i, Ω i) → ℝ)
      (hierarchicalModel (⊥ : AbstractSimplicialComplex (Fin m)) Ω) p) = m * (r - 1) := by
  have : ∀ i, Nonempty (Ω i) := fun i ↦ Fintype.card_pos_iff.mp (hcard i ▸ hr)
  rw [finrank_tangent_hierarchicalModel _ Ω hp, rank_hierarchicalMatrix_bot_const_nat hr hcard,
    Nat.add_sub_cancel_left]

/-- Under uniform outcome count `r > 0`, the degrees of freedom of the main effect model on `Fin m`
at every `p ∈ hierarchicalModel ⊥ Ω` equals `r ^ m - 1 - m * (r - 1)`. -/
theorem codim_tangent_hierarchicalModel_bot_const {m : ℕ} {Ω : Fin m → Type*}
    [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r) (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r)
    {p : (∀ i, Ω i) → ℝ} (hp : p ∈ hierarchicalModel (⊥ : AbstractSimplicialComplex (Fin m)) Ω) :
    Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (∀ i, Ω i) → ℝ)
        (probSimplexInterior (∀ i, Ω i)) p) -
      Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (∀ i, Ω i) → ℝ)
        (hierarchicalModel (⊥ : AbstractSimplicialComplex (Fin m)) Ω) p) =
      r ^ m - 1 - m * (r - 1) := by
  have : ∀ i, Nonempty (Ω i) := fun i ↦ Fintype.card_pos_iff.mp (hcard i ▸ hr)
  have hprod : (∏ i : Fin m, Fintype.card (Ω i)) = r ^ m := by simp [hcard]
  rw [codim_tangent_hierarchicalModel _ Ω hp, hprod,
    rank_hierarchicalMatrix_bot_const_nat hr hcard]; omega

end MainEffectModel

/-! ### 2. Saturated Model (`⊤`) -/

section SaturatedModel

/-- On every nonempty finite vertex type `ι`, `⊤ : AbstractSimplicialComplex ι` is not
Dehn–Sommerville hierarchical. -/
theorem not_isDSHierarchical_top {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬ IsDSHierarchical (⊤ : AbstractSimplicialComplex ι) := by
  rw [isDSHierarchical_iff]; exact not_isDehnSommerville_top

/-- On every nonempty finite vertex type `ι`, no probability model on
`(⊤ : AbstractSimplicialComplex ι, Ω)` satisfies `IsDSHierarchicalModel`. -/
theorem not_isDSHierarchicalModel_top {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : ι → Type*}
    [∀ v, Fintype (Ω v)] (M : Set ((∀ v, Ω v) → ℝ)) :
    ¬ IsDSHierarchicalModel (⊤ : AbstractSimplicialComplex ι) Ω M :=
  fun h ↦ not_isDSHierarchical_top (isDSHierarchicalModel_iff.mp h).1

/-- Uniform-outcome rank formula for the saturated model on `Fin m` (`r > 0`), proved via the
`e`-vector polynomial of `⊤`: `(hierarchicalMatrix ⊤ Ω).rank = r ^ m`. -/
theorem rank_hierarchicalMatrix_top_const {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)]
    {r : ℕ} (hr : 0 < r) (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) :
    (hierarchicalMatrix (⊤ : AbstractSimplicialComplex (Fin m)) Ω).rank = r ^ m := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [rank_hierarchicalMatrix_const_eq_sum_eCoeff _ hr hcard, maxFaceCard_top, Fintype.card_fin,
    Finset.sum_eq_single m]
  · have htop := eCoeff_top_self (ι := Fin m)
    rw [Fintype.card_fin] at htop; rw [htop, one_mul, Nat.cast_pow]
  · intro k hk hne
    have hlt : k < Fintype.card (Fin m) := by
      rw [Fintype.card_fin]; have := Finset.mem_range.mp hk; omega
    rw [eCoeff_top_of_lt hlt, zero_mul]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot

/-- Under uniform outcome count `r > 0`, the saturated model on `Fin m` is a smooth embedded
submanifold of dimension `r ^ m - 1`. -/
theorem isEmbeddedSubmanifold_hierarchicalModel_top_const {m : ℕ} {Ω : Fin m → Type*}
    [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r) (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) :
    IsEmbeddedSubmanifold 𝓘(ℝ, (∀ i, Ω i) → ℝ) ⊤ (r ^ m - 1)
      (hierarchicalModel (⊤ : AbstractSimplicialComplex (Fin m)) Ω) := by
  have : ∀ i, Nonempty (Ω i) := fun i ↦ Fintype.card_pos_iff.mp (hcard i ▸ hr)
  have hsub := isEmbeddedSubmanifold_hierarchicalModel (⊤ : AbstractSimplicialComplex (Fin m)) Ω
  rwa [rank_hierarchicalMatrix_top_const hr hcard] at hsub

/-- Under uniform outcome count `r > 0`, the tangent subspace at every `p ∈ hierarchicalModel ⊤ Ω`
on `Fin m` has real dimension `r ^ m - 1`. -/
theorem finrank_tangent_hierarchicalModel_top_const {m : ℕ} {Ω : Fin m → Type*}
    [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r) (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r)
    {p : (∀ i, Ω i) → ℝ} (hp : p ∈ hierarchicalModel (⊤ : AbstractSimplicialComplex (Fin m)) Ω) :
    Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (∀ i, Ω i) → ℝ)
      (hierarchicalModel (⊤ : AbstractSimplicialComplex (Fin m)) Ω) p) = r ^ m - 1 := by
  have : ∀ i, Nonempty (Ω i) := fun i ↦ Fintype.card_pos_iff.mp (hcard i ▸ hr)
  rw [finrank_tangent_hierarchicalModel _ Ω hp, rank_hierarchicalMatrix_top_const hr hcard]

/-- **Zero degrees of freedom for the saturated model.** On nonempty finite coordinate state spaces
`Ω`, the tangent codimension of `hierarchicalModel ⊤ Ω` inside `probSimplexInterior (∀ v, Ω v)`
vanishes at every `p ∈ hierarchicalModel ⊤ Ω`. -/
theorem codim_tangent_hierarchicalModel_top {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] [Fintype (∀ v, Ω v)] {p : (∀ v, Ω v) → ℝ}
    (hp : p ∈ hierarchicalModel (⊤ : AbstractSimplicialComplex ι) Ω) :
    Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (∀ v, Ω v) → ℝ)
        (probSimplexInterior (∀ v, Ω v)) p) -
      Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (∀ v, Ω v) → ℝ)
        (hierarchicalModel (⊤ : AbstractSimplicialComplex ι) Ω) p) = 0 := by
  rw [codim_tangent_hierarchicalModel _ Ω hp, rank_hierarchicalMatrix_top, Nat.sub_self]

end SaturatedModel

/-! ### 3. Boundary of the Saturated Model (`simplexBoundaryUniv`) -/

section BoundaryOfSaturatedModel

/-- On every nontrivial finite vertex type `ι`, `simplexBoundaryUniv ι` is Dehn–Sommerville
hierarchical. -/
theorem isDSHierarchical_simplexBoundaryUniv (ι : Type*) [Fintype ι] [Nontrivial ι] :
    IsDSHierarchical (simplexBoundaryUniv ι) :=
  isDSHierarchical_iff.mpr (isDehnSommerville_simplexBoundaryUniv ι)

/-- On every nontrivial finite vertex type `ι`, `hierarchicalModel (simplexBoundaryUniv ι) Ω` is a
Dehn–Sommerville hierarchical log-linear model. -/
theorem isDSHierarchicalModel_simplexBoundaryUniv (ι : Type*) [Fintype ι] [Nontrivial ι]
    (Ω : ι → Type*) [∀ v, Fintype (Ω v)] :
    IsDSHierarchicalModel (simplexBoundaryUniv ι) Ω
      (hierarchicalModel (simplexBoundaryUniv ι) Ω) :=
  (isDSHierarchicalModel_self _ Ω).mp (isDSHierarchical_simplexBoundaryUniv ι)

/-- **Alternating binomial rank formula for the boundary of the saturated model.** On a nontrivial
index type `Fin m` with uniform outcome count `r > 0`, `((hierarchicalMatrix ... Ω).rank : ℤ)`
equals `∑ i ∈ Finset.range m, (-1) ^ (m - 1 - i) * m.choose i * r ^ i`. -/
theorem rank_hierarchicalMatrix_simplexBoundaryUniv_eq_sum {m : ℕ} [Nontrivial (Fin m)]
    {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r)
    (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) :
    ((hierarchicalMatrix (simplexBoundaryUniv (Fin m)) Ω).rank : ℤ) =
      ∑ i ∈ Finset.range m, (-1 : ℤ) ^ (m - 1 - i) * (m.choose i : ℤ) * (r : ℤ) ^ i := by
  have hm : 1 < m := by simpa using Fintype.one_lt_card (α := Fin m)
  rw [rank_hierarchicalMatrix_of_isDSHierarchical (isDSHierarchical_simplexBoundaryUniv (Fin m))
    hr hcard, maxFaceCard_simplexBoundaryUniv, Fintype.card_fin,
    Nat.sub_add_cancel (by omega : 1 ≤ m)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hlt : i < Fintype.card (Fin m) := by rw [Fintype.card_fin]; exact Finset.mem_range.mp hi
  rw [faceCount_simplexBoundaryUniv_of_lt hlt, Fintype.card_fin]

private lemma sum_alternating_simplexBoundaryUniv_eq (m : ℕ) (x : ℤ) :
    ∑ i ∈ Finset.range m, (-1 : ℤ) ^ (m - 1 - i) * (m.choose i : ℤ) * x ^ i =
      x ^ m - (x - 1) ^ m := by
  have hpow : (x - 1) ^ m =
      (∑ i ∈ Finset.range m, x ^ i * (-1 : ℤ) ^ (m - i) * (m.choose i : ℤ)) + x ^ m := by
    have h := add_pow x (-1 : ℤ) m
    rw [Finset.sum_range_succ] at h; simpa [sub_eq_add_neg] using h
  have hneg : ∑ i ∈ Finset.range m, x ^ i * (-1 : ℤ) ^ (m - i) * (m.choose i : ℤ) =
      -(∑ i ∈ Finset.range m, (-1 : ℤ) ^ (m - 1 - i) * (m.choose i : ℤ) * x ^ i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    rw [show m - i = (m - 1 - i) + 1 by omega, pow_succ]; ring
  linarith

/-- Closed-form integer rank of the boundary of the saturated model on `Fin m` (`r > 0`):
`((hierarchicalMatrix (simplexBoundaryUniv (Fin m)) Ω).rank : ℤ) = r ^ m - (r - 1) ^ m`. -/
theorem rank_hierarchicalMatrix_simplexBoundaryUniv {m : ℕ} [Nontrivial (Fin m)]
    {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r)
    (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) :
    ((hierarchicalMatrix (simplexBoundaryUniv (Fin m)) Ω).rank : ℤ) =
      (r : ℤ) ^ m - ((r : ℤ) - 1) ^ m := by
  rw [rank_hierarchicalMatrix_simplexBoundaryUniv_eq_sum hr hcard,
    sum_alternating_simplexBoundaryUniv_eq m (r : ℤ)]

/-- Closed-form natural-number rank of the boundary of the saturated model on `Fin m` (`r > 0`):
`(hierarchicalMatrix (simplexBoundaryUniv (Fin m)) Ω).rank = r ^ m - (r - 1) ^ m`. -/
theorem rank_hierarchicalMatrix_simplexBoundaryUniv_nat {m : ℕ} [Nontrivial (Fin m)]
    {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r)
    (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) :
    (hierarchicalMatrix (simplexBoundaryUniv (Fin m)) Ω).rank = r ^ m - (r - 1) ^ m := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [rank_hierarchicalMatrix_simplexBoundaryUniv hr hcard,
    Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le r 1) m), Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub hr, Nat.cast_one]

/-- On `Fin m` with uniform outcome count `r > 0`, `hierarchicalModel (simplexBoundaryUniv (Fin m))`
is a smooth embedded submanifold of dimension `r ^ m - (r - 1) ^ m - 1`. -/
theorem isEmbeddedSubmanifold_hierarchicalModel_simplexBoundaryUniv {m : ℕ} [Nontrivial (Fin m)]
    {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r)
    (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) :
    IsEmbeddedSubmanifold 𝓘(ℝ, (∀ i, Ω i) → ℝ) ⊤ (r ^ m - (r - 1) ^ m - 1)
      (hierarchicalModel (simplexBoundaryUniv (Fin m)) Ω) := by
  have : ∀ i, Nonempty (Ω i) := fun i ↦ Fintype.card_pos_iff.mp (hcard i ▸ hr)
  have hsub := isEmbeddedSubmanifold_hierarchicalModel (simplexBoundaryUniv (Fin m)) Ω
  rwa [rank_hierarchicalMatrix_simplexBoundaryUniv_nat hr hcard] at hsub

/-- At every `p ∈ hierarchicalModel (simplexBoundaryUniv (Fin m)) Ω` (`r > 0`), the model tangent
subspace has real dimension `r ^ m - (r - 1) ^ m - 1`. -/
theorem finrank_tangent_hierarchicalModel_simplexBoundaryUniv {m : ℕ} [Nontrivial (Fin m)]
    {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r)
    (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) {p : (∀ i, Ω i) → ℝ}
    (hp : p ∈ hierarchicalModel (simplexBoundaryUniv (Fin m)) Ω) :
    Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (∀ i, Ω i) → ℝ)
      (hierarchicalModel (simplexBoundaryUniv (Fin m)) Ω) p) = r ^ m - (r - 1) ^ m - 1 := by
  have : ∀ i, Nonempty (Ω i) := fun i ↦ Fintype.card_pos_iff.mp (hcard i ▸ hr)
  rw [finrank_tangent_hierarchicalModel _ Ω hp,
    rank_hierarchicalMatrix_simplexBoundaryUniv_nat hr hcard]

/-- **Degrees-of-freedom formula for the boundary of the saturated model.** At every
`p ∈ hierarchicalModel (simplexBoundaryUniv (Fin m)) Ω` (`r > 0`), the tangent codimension inside
`probSimplexInterior (∀ i, Ω i)` equals `(r - 1) ^ m`. -/
theorem codim_tangent_hierarchicalModel_simplexBoundaryUniv {m : ℕ} [Nontrivial (Fin m)]
    {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r)
    (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) {p : (∀ i, Ω i) → ℝ}
    (hp : p ∈ hierarchicalModel (simplexBoundaryUniv (Fin m)) Ω) :
    Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (∀ i, Ω i) → ℝ)
        (probSimplexInterior (∀ i, Ω i)) p) -
      Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (∀ i, Ω i) → ℝ)
        (hierarchicalModel (simplexBoundaryUniv (Fin m)) Ω) p) =
      (r - 1) ^ m := by
  have : ∀ i, Nonempty (Ω i) := fun i ↦ Fintype.card_pos_iff.mp (hcard i ▸ hr)
  have hprod : (∏ i : Fin m, Fintype.card (Ω i)) = r ^ m := by simp [hcard]
  rw [codim_tangent_hierarchicalModel _ Ω hp, hprod,
    rank_hierarchicalMatrix_simplexBoundaryUniv_nat hr hcard,
    Nat.sub_sub_self (Nat.pow_le_pow_left (Nat.sub_le r 1) m)]

/-- When `Even m` (`r > 0`), the sign `(-1) ^ (m - 1 - i)` agrees with `(-1) ^ (i + 1)`, so
`((hierarchicalMatrix (simplexBoundaryUniv (Fin m)) Ω).rank : ℤ)` equals
`∑ i ∈ Finset.range m, (-1) ^ (i + 1) * m.choose i * r ^ i`. -/
theorem rank_hierarchicalMatrix_simplexBoundaryUniv_of_even {m : ℕ} [Nontrivial (Fin m)]
    (heven : Even m) {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r)
    (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) :
    ((hierarchicalMatrix (simplexBoundaryUniv (Fin m)) Ω).rank : ℤ) =
      ∑ i ∈ Finset.range m, (-1 : ℤ) ^ (i + 1) * (m.choose i : ℤ) * (r : ℤ) ^ i := by
  have hm : 1 < m := by simpa using Fintype.one_lt_card (α := Fin m)
  rw [rank_hierarchicalMatrix_const_eq_sum_eCoeff _ hr hcard, maxFaceCard_simplexBoundaryUniv,
    Fintype.card_fin, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ Fintype.card (Fin m) - 1 := by
    rw [Fintype.card_fin]; have := Finset.mem_range.mp hi; omega
  rw [eCoeff_simplexBoundaryUniv_of_even (by rwa [Fintype.card_fin]) hle, Fintype.card_fin]

/-- When `Odd m` and `2 ≤ r`, the alternating sum with sign `(-1) ^ (i + 1)` equals
`-(r ^ m - (r - 1) ^ m) = -((hierarchicalMatrix (simplexBoundaryUniv (Fin m)) Ω).rank : ℤ)`, is
strictly negative, and therefore disagrees with the matrix rank. -/
theorem erratum_boundary_saturated_odd_sign_lt_zero {m : ℕ} [Nontrivial (Fin m)] (hodd : Odd m)
    {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 2 ≤ r)
    (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) :
    (∑ i ∈ Finset.range m, (-1 : ℤ) ^ (i + 1) * (m.choose i : ℤ) * (r : ℤ) ^ i =
        -((r : ℤ) ^ m - ((r : ℤ) - 1) ^ m)) ∧
      (∑ i ∈ Finset.range m, (-1 : ℤ) ^ (i + 1) * (m.choose i : ℤ) * (r : ℤ) ^ i < 0) ∧
      (∑ i ∈ Finset.range m, (-1 : ℤ) ^ (i + 1) * (m.choose i : ℤ) * (r : ℤ) ^ i ≠
        ((hierarchicalMatrix (simplexBoundaryUniv (Fin m)) Ω).rank : ℤ)) := by
  have hm : 1 < m := by simpa using Fintype.one_lt_card (α := Fin m)
  have hneg_sum : ∑ i ∈ Finset.range m, (-1 : ℤ) ^ (i + 1) * (m.choose i : ℤ) * (r : ℤ) ^ i =
      -(∑ i ∈ Finset.range m, (-1 : ℤ) ^ (m - 1 - i) * (m.choose i : ℤ) * (r : ℤ) ^ i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hmul : (-1 : ℤ) ^ (m - 1 - i) * (-1 : ℤ) ^ (i + 1) = -1 := by
      rw [← pow_add, show (m - 1 - i) + (i + 1) = m by omega, hodd.neg_one_pow]
    have hsq : (-1 : ℤ) ^ (m - 1 - i) * (-1 : ℤ) ^ (m - 1 - i) = 1 := by
      rw [← mul_pow]; norm_num
    have hsign : (-1 : ℤ) ^ (i + 1) = -((-1 : ℤ) ^ (m - 1 - i)) := by
      linear_combination (-1 : ℤ) ^ (m - 1 - i) * hmul - (-1 : ℤ) ^ (i + 1) * hsq
    rw [hsign]; ring
  have heq : ∑ i ∈ Finset.range m, (-1 : ℤ) ^ (i + 1) * (m.choose i : ℤ) * (r : ℤ) ^ i =
      -((r : ℤ) ^ m - ((r : ℤ) - 1) ^ m) := by
    rw [hneg_sum, sum_alternating_simplexBoundaryUniv_eq m (r : ℤ)]
  have hlt_pow : ((r : ℤ) - 1) ^ m < (r : ℤ) ^ m := by
    have hr_int : (2 : ℤ) ≤ (r : ℤ) := Nat.ofNat_le_cast.mpr hr
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  have hlt_zero :
      ∑ i ∈ Finset.range m, (-1 : ℤ) ^ (i + 1) * (m.choose i : ℤ) * (r : ℤ) ^ i < 0 := by
    rw [heq]; linarith
  have hrank := rank_hierarchicalMatrix_simplexBoundaryUniv (by omega : 0 < r) hcard
  refine ⟨heq, hlt_zero, ?_⟩
  rw [hrank, heq]; linarith

/-- Concrete odd-`m` witness on `Fin 3` with binary variables `Fin 2` (`m = 3`, `r = 2`):
`hierarchicalMatrix (simplexBoundaryUniv (Fin 3)) (fun _ ↦ Fin 2)` has rank `7`, whereas
`∑ i ∈ Finset.range 3, (-1) ^ (i + 1) * 3.choose i * 2 ^ i = -7 ≠ 7`. -/
theorem erratum_boundary_saturated_fin_three_two :
    (hierarchicalMatrix (simplexBoundaryUniv (Fin 3)) (fun _ ↦ Fin 2)).rank = 7 ∧
      (∑ i ∈ Finset.range 3, (-1 : ℤ) ^ (i + 1) * ((3 : ℕ).choose i : ℤ) * (2 : ℤ) ^ i) = -7 ∧
      (∑ i ∈ Finset.range 3, (-1 : ℤ) ^ (i + 1) * ((3 : ℕ).choose i : ℤ) * (2 : ℤ) ^ i) ≠
        ((hierarchicalMatrix (simplexBoundaryUniv (Fin 3)) (fun _ ↦ Fin 2)).rank : ℤ) := by
  have hrank :
      (hierarchicalMatrix (simplexBoundaryUniv (Fin 3)) (fun _ ↦ Fin 2)).rank = 7 := by
    rw [rank_hierarchicalMatrix_simplexBoundaryUniv_nat (m := 3) (r := 2) (by decide)
      (fun _ ↦ Fintype.card_fin 2)]; decide
  have hsum :
      (∑ i ∈ Finset.range 3, (-1 : ℤ) ^ (i + 1) * ((3 : ℕ).choose i : ℤ) * (2 : ℤ) ^ i) = -7 := by
    decide
  refine ⟨hrank, hsum, ?_⟩
  rw [hsum, hrank]; norm_num

end BoundaryOfSaturatedModel

end Papers.arxiv_2211_03765
