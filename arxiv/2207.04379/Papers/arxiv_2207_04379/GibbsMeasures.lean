module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, I. A. Sattarov, and
   A. M. Tukhtabaev, "Periodic points of a p-adic operator and their p-adic Gibbs measures",
   arXiv:2207.04379 (v1), https://arxiv.org/abs/2207.04379. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2207_04379.KolmogorovExtension
public import Papers.arxiv_2207_04379.PadicGibbsNonexistence

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Papers.arxiv_2207_04379.PadicPrelims
/-!
# $p$-adic Gibbs Measures: Theorem 9 Refutation & Infinite-Volume GpGM Reductions (§4.1–§4.3)

This module formalizes the refutation of Theorem 9 for eq. (4.1) and Definition 1 (building on
`PadicGibbsNonexistence`), together with the infinite-volume `PadicCylinderMeasure` reductions for
translation-invariant and $G_2^{(2)}$-periodic generalized $p$-adic Gibbs measures (GpGMs) of
§4.1–§4.3 of `arXiv:2207.04379v1` on Cayley trees `IsCayleyTree` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2207_04379.not_exists_compatible_isPadicGibbsField`.
- `Papers.arxiv_2207_04379.IsTranslationInvariantField`,
  `Papers.arxiv_2207_04379.translationInvariantCompatibleEquivFixedPoint`,
  `Papers.arxiv_2207_04379.natCard_translationInvariantCompatible_eq_fixedPointSet`,
  `Papers.arxiv_2207_04379.IsTwoPeriodicBipartiteField`,
  `Papers.arxiv_2207_04379.isTwoPeriodicBipartiteField_involutionCayleyTree_iff`,
  `Papers.arxiv_2207_04379.natCard_evenParityPeriodicCompatible_eq_twoPeriodicCompatible`,
  `Papers.arxiv_2207_04379.twoPeriodicCompatibleEquivTwoPeriodicPoint`,
  `Papers.arxiv_2207_04379.natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet`,
  `Papers.arxiv_2207_04379.involutionCayleyTree_two_zero_witness`.
- `Papers.arxiv_2207_04379.IsGeneralizedPadicGibbsMeasure`,
  `Papers.arxiv_2207_04379.IsTranslationInvariantGpGM`,
  `Papers.arxiv_2207_04379.IsTwoPeriodicGpGM`,
  `Papers.arxiv_2207_04379.finiteVolumePartitionFunction_one_ti_eq`,
  `Papers.arxiv_2207_04379.finiteVolumePartitionFunction_one_twoPeriodic_eq`,
  `Papers.arxiv_2207_04379.translationInvariantGpGMEquivCompatible`,
  `Papers.arxiv_2207_04379.natCard_translationInvariantGpGM_eq_fixedPointSet`,
  `Papers.arxiv_2207_04379.twoPeriodicGpGMEquivCompatible`,
  `Papers.arxiv_2207_04379.natCard_twoPeriodicGpGM_eq_twoPeriodicPointSet`,
  `Papers.arxiv_2207_04379.isEmpty_twoPeriodicGpGM_of_hcSum_eq_one`,
  `Papers.arxiv_2207_04379.exists_translationInvariantGpGM_involutionCayleyTree_two`,
  `Papers.arxiv_2207_04379.exists_consistent_padicGibbsDistribution_involutionCayleyTree_two`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`):
  - §4.1, Theorem 9 refutation and GpGMs (lines 549–582):
    `IsGeneralizedPadicGibbsMeasure`,
    `exists_consistent_padicGibbsDistribution_involutionCayleyTree_two`,
    `not_exists_compatible_isPadicGibbsField` (see also `PadicGibbsNonexistence.lean` for
    `padicGibbsDisc`, `IsPadicGibbsField`, and `not_exists_compatible_padicGibbsField_seq`).
  - §4.2–§4.3, eq. (4.4) (lines 583–608): `IsTranslationInvariantField`,
    `translationInvariantCompatibleEquivFixedPoint`,
    `natCard_translationInvariantCompatible_eq_fixedPointSet`, `IsTwoPeriodicBipartiteField`,
    `isTwoPeriodicBipartiteField_involutionCayleyTree_iff`,
    `natCard_evenParityPeriodicCompatible_eq_twoPeriodicCompatible`,
    `twoPeriodicCompatibleEquivTwoPeriodicPoint`,
    `natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet`, `involutionCayleyTree_two_zero_witness`,
    `IsTranslationInvariantGpGM`, `IsTwoPeriodicGpGM`,
    `translationInvariantGpGMEquivCompatible`, `twoPeriodicGpGMEquivCompatible`.

## Source formalization notes

- Theorem 9 (`main.tex` lines 569–571) claims nonexistence of any $p$-adic Gibbs distribution
  under Definition 1 ($\lambda_i, z_{i,x} \in \mathcal{E}_p$) for eq. (4.1), but its proof
  (`main.tex` lines 573–579) applies Definition 1 to the summable *effective* equation (4.3)
  (`not_exists_compatible_padicGibbsField_seq` and its $C_0$-null counterpart
  `not_exists_compatible_isPadicGibbsField`). In eq. (4.1) the $p$-adic probability measure
  $\nu(i) \to 0$ supplies summability while $\lambda_i, z_{i,x} \in \mathcal{E}_p$, refuted by
  `exists_consistent_padicGibbsDistribution_involutionCayleyTree_two` over $\mathbb{Q}_5$.
- For finite-volume Gibbs distributions (eq. (4.1)) on a Cayley tree of order $2$ with
  normalized vacuum weight $\lambda_0 \nu(0) = 1$, $Z_1 = u^2 (2u - 1)$ for a
  translation-invariant fixed point $u = 1 + \sum_j z^{\mathrm{eff}}_j$ (vanishing iff $u = 1/2$,
  which occurs only at $\theta = -1/8$) and $Z_1 = u_1^2 (\theta - 1)$ for a $2$-periodic
  point (vanishing iff $\theta = 1$). Consequently `translationInvariantGpGMEquivCompatible`
  requires $\theta \neq -1/8$ and `twoPeriodicGpGMEquivCompatible` requires $\theta \neq 1$,
  while at $\theta = 1$ no normalized $2$-periodic GpGM exists
  (`isEmpty_twoPeriodicGpGM_of_hcSum_eq_one`).
-/

public section

namespace Papers.arxiv_2207_04379

open Filter Topology
open scoped ZeroAtInfty

/-- Effective-field counterpart to Theorem 9 for null sequences: on a Cayley tree of order $k$
with root $x_0$, there exists no compatible null-sequence $p$-adic Gibbs boundary field
$(\lambda, z)$ taking values in $\mathcal{E}_p$ (`IsCompatibleBoundaryField`, corresponding to the
effective eq. (4.3)/(4.4) rather than the unabsorbed finite-volume eq. (4.1) refuted by
`exists_consistent_padicGibbsDistribution_involutionCayleyTree_two`). -/
theorem not_exists_compatible_isPadicGibbsField {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime] (lam : C₀(ℕ, ℚ_[p])) :
    ¬∃ z : V → C₀(ℕ, ℚ_[p]),
      IsPadicGibbsField G lam (fun x ↦ z x) ∧ IsCompatibleBoundaryField G x₀ lam z := by
  rintro ⟨z, hz, -⟩
  obtain ⟨x₁, _⟩ := exists_dist_eq_one_of_isCayleyTree hG x₀
  exact not_isPadicGibbsSequence (z x₁)
    (isPadicGibbsSequence_iff.mpr (isPadicGibbsSeq_iff.mp ((isPadicGibbsField_iff.mp hz).2 x₁)))

/-! ### Translation-invariant and $G_2^{(2)}$-periodic GpGMs on the Cayley tree of order $2$ -/

section GeneralizedGibbsMeasures

/-- A boundary field $z : V \to C_0(\mathbb{N}, \mathbb{Q}_p)$ is translation-invariant if
$z_x = z_y$ for all $x, y \in V$. -/
def IsTranslationInvariantField {V : Type*} {p : ℕ} [Fact p.Prime]
    (z : V → C₀(ℕ, ℚ_[p])) : Prop :=
  ∀ x y : V, z x = z y

/-- Definitional unfolding of `IsTranslationInvariantField`. -/
theorem isTranslationInvariantField_def {V : Type*} {p : ℕ} [Fact p.Prime]
    (z : V → C₀(ℕ, ℚ_[p])) :
    IsTranslationInvariantField z ↔ ∀ x y : V, z x = z y := by rfl

@[grind =]
theorem isTranslationInvariantField_iff {V : Type*} {p : ℕ} [Fact p.Prime]
    {z : V → C₀(ℕ, ℚ_[p])} :
    IsTranslationInvariantField z ↔ ∀ x y : V, z x = z y := by rfl

private lemma one_add_ne_zero_iff_ne_neg_one {p : ℕ} [Fact p.Prime] (a : ℚ_[p]) :
    1 + a ≠ 0 ↔ a ≠ -1 :=
  ⟨fun h ha ↦ h (by rw [ha]; ring), fun h ha ↦ h (by linear_combination ha)⟩

/-- On a Cayley tree of order $2$, translation-invariant compatible boundary fields are in
explicit bijection with non-singular fixed points of `hcOperator lam`. -/
noncomputable def translationInvariantCompatibleEquivFixedPoint {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam : C₀(ℕ, ℚ_[p])) :
    {z : V → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} ≃
      fixedPointSet lam where
  toFun z :=
    ⟨z.1 x₀, by
      obtain ⟨x₁, hd1⟩ := exists_dist_eq_one_of_isCayleyTree hG x₀
      have hx₁_ne : x₁ ≠ x₀ := by
        rintro rfl
        simp at hd1
      have hpos : 0 < (directSuccessors G x₀ x₁).ncard := by
        rw [ncard_directSuccessors_of_ne hG hx₁_ne]
        norm_num
      obtain ⟨y₁, hy₁⟩ := (Set.ncard_pos (finite_directSuccessors G x₀ x₁)).mp hpos
      have hz_ti := isTranslationInvariantField_iff.mp z.2.1
      obtain ⟨hden, hrec⟩ := (isCompatibleBoundaryField_iff.mp z.2.2) x₁ hx₁_ne
      rw [mem_fixedPointSet_iff, isOperatorFixedPoint_iff]
      refine ⟨?_, ?_⟩
      · have h1 := hden y₁ hy₁
        rw [hz_ti y₁ x₀] at h1
        exact (one_add_ne_zero_iff_ne_neg_one _).mp h1
      · calc hcOperator lam (z.1 x₀)
            = ((1 + hcSum (z.1 x₀)) ^ 2)⁻¹ • lam := hcOperator_def _ _
          _ = (∏ᶠ y ∈ directSuccessors G x₀ x₁, (1 + hcSum (z.1 y))⁻¹) • lam := by
              rw [finprod_directSuccessors_const hG hx₁_ne (fun y _ ↦ by rw [hz_ti y x₀]),
                inv_pow]
          _ = z.1 x₁ := hrec.symm
          _ = z.1 x₀ := hz_ti x₁ x₀⟩
  invFun u :=
    ⟨fun _ ↦ u.1, isTranslationInvariantField_iff.mpr fun _ _ ↦ rfl,
      isCompatibleBoundaryField_iff.mpr fun x hx ↦ by
        have hu := isOperatorFixedPoint_iff.mp (mem_fixedPointSet_iff.mp u.2)
        refine ⟨fun _ _ ↦ (one_add_ne_zero_iff_ne_neg_one _).mpr hu.1, ?_⟩
        rw [finprod_directSuccessors_const hG hx (fun _ _ ↦ rfl), inv_pow, ← hcOperator_def, hu.2]⟩
  left_inv z := Subtype.ext (funext fun x ↦ (isTranslationInvariantField_iff.mp z.2.1 x x₀).symm)
  right_inv _ := Subtype.ext rfl

/-- The number of translation-invariant generalized $p$-adic Gibbs boundary fields on a Cayley
tree of order $2$ equals the number of fixed points of `hcOperator lam`. -/
theorem natCard_translationInvariantCompatible_eq_fixedPointSet {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam : C₀(ℕ, ℚ_[p])) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
      IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} =
      Nat.card (fixedPointSet lam) :=
  Nat.card_congr (translationInvariantCompatibleEquivFixedPoint hG x₀ lam)

/-- When $\sum_n \lambda_n \neq 0$, the number of translation-invariant generalized $p$-adic Gibbs
boundary fields on a Cayley tree of order $2$ equals the number of roots in $\mathbb{Q}_p$ of
$t^3 - t/3 = \sum_n \lambda_n + 2/27$. -/
theorem natCard_translationInvariantCompatible_eq_depressedCubic {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    {lam : C₀(ℕ, ℚ_[p])} (hθ : hcSum lam ≠ 0) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
      IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} =
      Nat.card {t : ℚ_[p] | t ^ 3 - t / 3 = hcSum lam + 2 / 27} := by
  rw [natCard_translationInvariantCompatible_eq_fixedPointSet hG x₀ lam,
    natCard_fixedPointSet_eq_depressedCubic_of_ne_zero hθ]

/-- When $\sum_n \lambda_n = 0$, there is a unique translation-invariant generalized $p$-adic Gibbs
boundary field on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantCompatible_of_hcSum_eq_zero {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    {lam : C₀(ℕ, ℚ_[p])} (hθ : hcSum lam = 0) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
      IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} = 1 := by
  rw [natCard_translationInvariantCompatible_eq_fixedPointSet hG x₀ lam,
    natCard_fixedPointSet_of_hcSum_eq_zero hθ]

/-- A boundary field $z : V \to C_0(\mathbb{N}, \mathbb{Q}_p)$ is strictly $2$-periodic
($G_2^{(2)}$-periodic) relative to $x_0$ if there exist distinct $z_0 \neq z_1$ such that $z_x$
alternates between $z_0$ and $z_1$ according to the parity of $d(x_0, x)$. -/
def IsTwoPeriodicBipartiteField {V : Type*} (G : SimpleGraph V) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (z : V → C₀(ℕ, ℚ_[p])) : Prop :=
  ∃ z₀ z₁ : C₀(ℕ, ℚ_[p]), z₀ ≠ z₁ ∧
    ∀ x : V, z x = if Even (G.dist x₀ x) then z₀ else z₁

/-- Definitional unfolding of `IsTwoPeriodicBipartiteField`. -/
theorem isTwoPeriodicBipartiteField_def {V : Type*} (G : SimpleGraph V) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (z : V → C₀(ℕ, ℚ_[p])) :
    IsTwoPeriodicBipartiteField G x₀ z ↔
      ∃ z₀ z₁ : C₀(ℕ, ℚ_[p]), z₀ ≠ z₁ ∧
        ∀ x : V, z x = if Even (G.dist x₀ x) then z₀ else z₁ := by rfl

@[grind =]
theorem isTwoPeriodicBipartiteField_iff {V : Type*} {G : SimpleGraph V} {x₀ : V} {p : ℕ}
    [Fact p.Prime] {z : V → C₀(ℕ, ℚ_[p])} :
    IsTwoPeriodicBipartiteField G x₀ z ↔
      ∃ z₀ z₁ : C₀(ℕ, ℚ_[p]), z₀ ≠ z₁ ∧
        ∀ x : V, z x = if Even (G.dist x₀ x) then z₀ else z₁ := by rfl

private lemma bipartiteField_eval_succ {V : Type*} {G : SimpleGraph V} {x₀ x y : V}
    {p : ℕ} [Fact p.Prime] {z : V → C₀(ℕ, ℚ_[p])} {z₀ z₁ : C₀(ℕ, ℚ_[p])}
    (hz : ∀ v : V, z v = if Even (G.dist x₀ v) then z₀ else z₁)
    (hy : y ∈ directSuccessors G x₀ x) :
    z y = if Even (G.dist x₀ x) then z₁ else z₀ := by
  by_cases hev : Even (G.dist x₀ x)
  · have hodd : ¬Even (G.dist x₀ y) := by
      rw [(mem_directSuccessors_iff.mp hy).2, Nat.even_add_one]
      exact not_not.mpr hev
    simp [hz y, hev, hodd]
  · have hevy : Even (G.dist x₀ y) := by
      rw [(mem_directSuccessors_iff.mp hy).2, Nat.even_add_one]
      exact hev
    simp [hz y, hev, hevy]

private lemma twoPeriodic_forward_aux {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (lam : C₀(ℕ, ℚ_[p]))
    {z : V → C₀(ℕ, ℚ_[p])} (hper : IsTwoPeriodicBipartiteField G x₀ z)
    (hcomp : IsCompatibleBoundaryField G x₀ lam z) :
    IsOperatorTwoPeriodicPoint lam (z x₀) ∧
      ∀ x : V, z x = if Even (G.dist x₀ x) then z x₀ else hcOperator lam (z x₀) := by
  obtain ⟨z₀, z₁, hne, hz⟩ := isTwoPeriodicBipartiteField_iff.mp hper
  have hzx₀ : z x₀ = z₀ := by simp [hz x₀]
  obtain ⟨x₁, hd1⟩ := exists_dist_eq_one_of_isCayleyTree hG x₀
  have hx₁_ne : x₁ ≠ x₀ := by
    rintro rfl
    simp at hd1
  have hnot_ev1 : ¬Even (G.dist x₀ x₁) := by simp [hd1]
  have hzx₁ : z x₁ = z₁ := by simp [hz x₁, hnot_ev1]
  obtain ⟨x₂, hd2⟩ := exists_dist_eq_two_of_isCayleyTree hG x₀
  have hx₂_ne : x₂ ≠ x₀ := by
    rintro rfl
    simp at hd2
  have hev2 : Even (G.dist x₀ x₂) := by simp [hd2]
  have hzx₂ : z x₂ = z₀ := by simp [hz x₂, hev2]
  have hpos1 : 0 < (directSuccessors G x₀ x₁).ncard := by
    rw [ncard_directSuccessors_of_ne hG hx₁_ne]
    norm_num
  obtain ⟨y₁, hy₁⟩ := (Set.ncard_pos (finite_directSuccessors G x₀ x₁)).mp hpos1
  have hpos2 : 0 < (directSuccessors G x₀ x₂).ncard := by
    rw [ncard_directSuccessors_of_ne hG hx₂_ne]
    norm_num
  obtain ⟨y₂, hy₂⟩ := (Set.ncard_pos (finite_directSuccessors G x₀ x₂)).mp hpos2
  rw [isCompatibleBoundaryField_iff] at hcomp
  obtain ⟨hden1, hrec1⟩ := hcomp x₁ hx₁_ne
  obtain ⟨hden2, hrec2⟩ := hcomp x₂ hx₂_ne
  have hzy₁ : z y₁ = z x₀ := by
    simp only [bipartiteField_eval_succ hz hy₁, hnot_ev1, ↓reduceIte, hzx₀]
  have hzy₂ : z y₂ = z₁ := by
    simp only [bipartiteField_eval_succ hz hy₂, hev2, ↓reduceIte]
  have hop1 : hcOperator lam (z x₀) = z₁ := by
    calc hcOperator lam (z x₀)
        = ((1 + hcSum (z x₀)) ^ 2)⁻¹ • lam := hcOperator_def _ _
      _ = (∏ᶠ y ∈ directSuccessors G x₀ x₁, (1 + hcSum (z y))⁻¹) • lam := by
          rw [finprod_directSuccessors_const hG hx₁_ne (c := (1 + hcSum (z x₀))⁻¹)
            (fun y hy ↦ by
              simp only [bipartiteField_eval_succ hz hy, hnot_ev1, ↓reduceIte, hzx₀]), inv_pow]
      _ = z x₁ := hrec1.symm
      _ = z₁ := hzx₁
  have hop2 : hcOperator lam (hcOperator lam (z x₀)) = z x₀ := by
    calc hcOperator lam (hcOperator lam (z x₀))
        = hcOperator lam z₁ := by rw [hop1]
      _ = ((1 + hcSum z₁) ^ 2)⁻¹ • lam := hcOperator_def _ _
      _ = (∏ᶠ y ∈ directSuccessors G x₀ x₂, (1 + hcSum (z y))⁻¹) • lam := by
          rw [finprod_directSuccessors_const hG hx₂_ne (c := (1 + hcSum z₁)⁻¹)
            (fun y hy ↦ by
              simp only [bipartiteField_eval_succ hz hy, hev2, ↓reduceIte]), inv_pow]
      _ = z x₂ := hrec2.symm
      _ = z₀ := hzx₂
      _ = z x₀ := hzx₀.symm
  refine ⟨isOperatorTwoPeriodicPoint_iff.mpr ⟨?_, ?_, hop2, ?_⟩, ?_⟩
  · have h1 := hden1 y₁ hy₁
    rw [hzy₁] at h1
    exact (one_add_ne_zero_iff_ne_neg_one _).mp h1
  · have h2 := hden2 y₂ hy₂
    rw [hzy₂, ← hop1] at h2
    exact (one_add_ne_zero_iff_ne_neg_one _).mp h2
  · rw [hop1, hzx₀]
    exact hne.symm
  · intro x
    rw [hz x, ← hzx₀, ← hop1]

/-- On a Cayley tree of order $2$, $G_2^{(2)}$-periodic compatible boundary fields are in
explicit bijection with non-singular minimal $2$-periodic points of `hcOperator lam`. -/
noncomputable def twoPeriodicCompatibleEquivTwoPeriodicPoint {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam : C₀(ℕ, ℚ_[p])) :
    {z : V → C₀(ℕ, ℚ_[p]) //
      IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} ≃
      twoPeriodicPointSet lam where
  toFun z := ⟨z.1 x₀, mem_twoPeriodicPointSet_iff.mpr
    (twoPeriodic_forward_aux hG x₀ lam z.2.1 z.2.2).1⟩
  invFun u :=
    ⟨fun x ↦ if Even (G.dist x₀ x) then u.1 else hcOperator lam u.1,
      isTwoPeriodicBipartiteField_iff.mpr ⟨u.1, hcOperator lam u.1,
        (isOperatorTwoPeriodicPoint_iff.mp (mem_twoPeriodicPointSet_iff.mp u.2)).2.2.2.symm,
        fun _ ↦ rfl⟩,
      isCompatibleBoundaryField_iff.mpr fun x hx ↦ by
        have hu := isOperatorTwoPeriodicPoint_iff.mp (mem_twoPeriodicPointSet_iff.mp u.2)
        by_cases hev : Even (G.dist x₀ x)
        · refine ⟨fun y hy ↦ ?_, ?_⟩
          · have hy_odd : ¬Even (G.dist x₀ y) := by
              rw [(mem_directSuccessors_iff.mp hy).2, Nat.even_add_one]
              exact not_not.mpr hev
            simp only [hy_odd, ↓reduceIte]
            exact (one_add_ne_zero_iff_ne_neg_one _).mpr hu.2.1
          · simp only [hev, ↓reduceIte]
            rw [finprod_directSuccessors_const hG hx (c := (1 + hcSum (hcOperator lam u.1))⁻¹)
              (fun y hy ↦ by
                have hy_odd : ¬Even (G.dist x₀ y) := by
                  rw [(mem_directSuccessors_iff.mp hy).2, Nat.even_add_one]
                  exact not_not.mpr hev
                simp only [hy_odd, ↓reduceIte]), inv_pow, ← hcOperator_def, hu.2.2.1]
        · refine ⟨fun y hy ↦ ?_, ?_⟩
          · have hy_ev : Even (G.dist x₀ y) := by
              rw [(mem_directSuccessors_iff.mp hy).2, Nat.even_add_one]
              exact hev
            simp only [hy_ev, ↓reduceIte]
            exact (one_add_ne_zero_iff_ne_neg_one _).mpr hu.1
          · simp only [hev, ↓reduceIte]
            rw [finprod_directSuccessors_const hG hx (c := (1 + hcSum u.1)⁻¹)
              (fun y hy ↦ by
                have hy_ev : Even (G.dist x₀ y) := by
                  rw [(mem_directSuccessors_iff.mp hy).2, Nat.even_add_one]
                  exact hev
                simp only [hy_ev, ↓reduceIte]), inv_pow, ← hcOperator_def]⟩
  left_inv z := Subtype.ext (funext fun x ↦
    ((twoPeriodic_forward_aux hG x₀ lam z.2.1 z.2.2).2 x).symm)
  right_inv _ := Subtype.ext (by simp)

/-- The number of $G_2^{(2)}$-periodic generalized $p$-adic Gibbs boundary fields on a Cayley
tree of order $2$ equals the number of minimal $2$-periodic points of `hcOperator lam`. -/
theorem natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam : C₀(ℕ, ℚ_[p])) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
      IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} =
      Nat.card (twoPeriodicPointSet lam) :=
  Nat.card_congr (twoPeriodicCompatibleEquivTwoPeriodicPoint hG x₀ lam)

/-- When $\sum_n \lambda_n \in \{0, 4\}$, there are no $G_2^{(2)}$-periodic generalized $p$-adic
Gibbs boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_of_eq_zero_or_eq_four {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    {lam : C₀(ℕ, ℚ_[p])} (h : hcSum lam = 0 ∨ hcSum lam = 4) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
      IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 0 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam,
    natCard_twoPeriodicPointSet_of_eq_zero_or_eq_four h]

/-- When $\sum_n \lambda_n \notin \{0, 4\}$, the number of $G_2^{(2)}$-periodic generalized
$p$-adic Gibbs boundary fields on a Cayley tree of order $2$ equals $2$ if
$(\sum_n \lambda_n)^2 - 4\sum_n \lambda_n$ is a square in $\mathbb{Q}_p$ and $0$ otherwise. -/
theorem natCard_twoPeriodicCompatible_eq_ite {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] {lam : C₀(ℕ, ℚ_[p])}
    (h0 : hcSum lam ≠ 0) (h4 : hcSum lam ≠ 4) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
      IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} =
      @ite ℕ (∃ w : ℚ_[p], w ^ 2 = (hcSum lam) ^ 2 - 4 * hcSum lam)
        (Classical.propDecidable _) 2 0 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam,
    natCard_twoPeriodicPointSet h0 h4]

/-- A boundary field $z : G_{k+1} \to C_0(\mathbb{N}, \mathbb{Q}_p)$ on the canonical Cayley
tree `SimpleGraph.involutionCayleyTree (Fin (k + 1))` is strictly $2$-periodic relative to the
identity root $1$ (`IsTwoPeriodicBipartiteField`) if and only if $z$ is non-constant and invariant
under left translation by the index-$2$ parity subgroup
$G_{k+1}^{(2)} = \mathrm{Group.evenParitySubgroup}\,(\mathrm{Fin}\,(k + 1))$. -/
theorem isTwoPeriodicBipartiteField_involutionCayleyTree_iff (k : ℕ) {p : ℕ} [Fact p.Prime]
    (z : Group.InvolutionFreeProduct (Fin (k + 1)) → C₀(ℕ, ℚ_[p])) :
    IsTwoPeriodicBipartiteField (SimpleGraph.involutionCayleyTree (Fin (k + 1))) 1 z ↔
      (∃ g, z g ≠ z 1) ∧
        ∀ g ∈ Group.evenParitySubgroup (Fin (k + 1)), ∀ w, z (g * w) = z w := by
  classical
  set G := SimpleGraph.involutionCayleyTree (Fin (k + 1))
  set s₀ : Group.InvolutionFreeProduct (Fin (k + 1)) := Group.involutionGen (0 : Fin (k + 1))
  have hs₀_not : s₀ ∉ Group.evenParitySubgroup (Fin (k + 1)) := by simp [s₀]
  rw [isTwoPeriodicBipartiteField_iff]
  constructor
  · rintro ⟨z₀, z₁, hne, hz⟩
    have hz1 : z 1 = z₀ := by simp [hz 1]
    have hzs₀ : z s₀ = z₁ := by
      have hnot : ¬Even (G.dist 1 s₀) := by
        rw [even_dist_involutionCayleyTree_one_iff]
        exact hs₀_not
      simp [hz s₀, hnot]
    refine ⟨⟨s₀, by rw [hzs₀, hz1]; exact hne.symm⟩, fun g hg w ↦ ?_⟩
    rw [hz (g * w), hz w]
    by_cases hw : Even (G.dist 1 w)
    · have hgw : Even (G.dist 1 (g * w)) :=
        (even_dist_involutionCayleyTree_mul_left_iff hg w).mpr hw
      simp only [hw, hgw, ↓reduceIte]
    · have hgw : ¬Even (G.dist 1 (g * w)) :=
        mt (even_dist_involutionCayleyTree_mul_left_iff hg w).mp hw
      simp only [hw, hgw, ↓reduceIte]
  · rintro ⟨⟨g, hgz⟩, hper⟩
    have heven_eq : ∀ w ∈ Group.evenParitySubgroup (Fin (k + 1)), z w = z 1 := fun w hw ↦ by
      simpa using hper w hw 1
    have hodd_eq : ∀ w ∉ Group.evenParitySubgroup (Fin (k + 1)), z w = z s₀ := fun w hw ↦ by
      have hprod : w * s₀ ∈ Group.evenParitySubgroup (Fin (k + 1)) :=
        (Group.not_mem_evenParitySubgroup_mul_involutionGen_iff w (0 : Fin (k + 1))).mpr hw
      calc z w = z ((w * s₀) * s₀) := by rw [mul_assoc, Group.involutionGen_sq, mul_one]
        _ = z s₀ := hper (w * s₀) hprod s₀
    have hg_not : g ∉ Group.evenParitySubgroup (Fin (k + 1)) := fun hg ↦ hgz (heven_eq g hg)
    have hne : z 1 ≠ z s₀ := by rw [← hodd_eq g hg_not]; exact hgz.symm
    refine ⟨z 1, z s₀, hne, fun x ↦ ?_⟩
    by_cases hx : Even (G.dist 1 x)
    · simp [hx, heven_eq x ((even_dist_involutionCayleyTree_one_iff k x).mp hx)]
    · simp [hx, hodd_eq x (mt (even_dist_involutionCayleyTree_one_iff k x).mpr hx)]

/-- On the canonical Cayley tree `SimpleGraph.involutionCayleyTree (Fin 3)` of order $2$ with root
$1$, the number of non-constant $G_2^{(2)}$-periodic compatible boundary fields equals the number of
strictly $2$-periodic (`IsTwoPeriodicBipartiteField`) compatible boundary fields. -/
theorem natCard_evenParityPeriodicCompatible_eq_twoPeriodicCompatible {p : ℕ} [Fact p.Prime]
    (lam : C₀(ℕ, ℚ_[p])) :
    Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[p]) //
        ((∃ g, z g ≠ z 1) ∧
          ∀ g ∈ Group.evenParitySubgroup (Fin 3), ∀ w, z (g * w) = z w) ∧
        IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} =
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[p]) //
        IsTwoPeriodicBipartiteField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ ?_)
  rw [isTwoPeriodicBipartiteField_involutionCayleyTree_iff 2 z]

/-- Concrete intended-domain witness on the canonical Cayley tree
`SimpleGraph.involutionCayleyTree (Fin 3)` of order $2$: for $\lambda = 0$, the zero boundary field
is translation-invariant and compatible (`Nat.card = 1`), whereas no null-sequence $p$-adic Gibbs
boundary field in $\mathcal{E}_p$ exists. -/
theorem involutionCayleyTree_two_zero_witness (p : ℕ) [Fact p.Prime] :
    IsCayleyTree (SimpleGraph.involutionCayleyTree (Fin 3)) 2 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1
            (0 : C₀(ℕ, ℚ_[p])) z} = 1 ∧
      ¬∃ z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[p]),
        IsPadicGibbsField (SimpleGraph.involutionCayleyTree (Fin 3))
          (0 : C₀(ℕ, ℚ_[p])) (fun x ↦ z x) :=
  ⟨isCayleyTree_involutionCayleyTree (by omega),
    natCard_translationInvariantCompatible_of_hcSum_eq_zero
      (isCayleyTree_involutionCayleyTree (by omega)) 1 hcSum_zero,
    not_exists_isPadicGibbsField (SimpleGraph.involutionCayleyTree (Fin 3)) 0⟩

end GeneralizedGibbsMeasures

/-! ### Infinite-volume generalized $p$-adic Gibbs measures (`PadicCylinderMeasure`) -/

section GeneralizedPadicGibbsMeasures

open scoped ZeroAtInfty

/-- An infinite-volume `PadicCylinderMeasure` $\mu$ on global admissible Hard-Core configurations
`AdmissibleConfig G` is a generalized $p$-adic Gibbs measure (GpGM) for activity $\lambda$ and
discrete $p$-adic probability measure $\nu$ if there exist a $p$-adically bounded boundary field
$z$ with $z_{0, x} = 1$ and $\lambda_i \nu(i) \to 0$ such that the finite-volume Hard-Core
distributions $(\mu^{(n)})_{n \ge 1}$ are consistent and coincide with $\mu$ on every elementary
ball cylinder `ballCylinder hG x₀ n σ₀` ($n \ge 1$). -/
def IsGeneralizedPadicGibbsMeasure {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (μ : PadicCylinderMeasure hG x₀ p) : Prop :=
  ∃ (z : V → ℕ → ℚ_[p]) (_htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (_hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)),
    (∀ x, z x 0 = 1) ∧ IsConsistentGibbsFamily hG x₀ lam nu z ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
        μ (ballCylinder hG x₀ n σ₀) = finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1

/-- Definitional unfolding of `IsGeneralizedPadicGibbsMeasure`. -/
theorem isGeneralizedPadicGibbsMeasure_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (μ : PadicCylinderMeasure hG x₀ p) :
    IsGeneralizedPadicGibbsMeasure hG x₀ lam nu μ ↔
      ∃ (z : V → ℕ → ℚ_[p]) (_htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
        (_hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)),
        (∀ x, z x 0 = 1) ∧ IsConsistentGibbsFamily hG x₀ lam nu z ∧
          ∀ (n : ℕ), 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
            μ (ballCylinder hG x₀ n σ₀) = finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1 := by
  rfl

@[grind =]
theorem isGeneralizedPadicGibbsMeasure_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} {hG : IsCayleyTree G k} {x₀ : V} {p : ℕ} [Fact p.Prime]
    {lam nu : ℕ → ℚ_[p]} {μ : PadicCylinderMeasure hG x₀ p} :
    IsGeneralizedPadicGibbsMeasure hG x₀ lam nu μ ↔
      ∃ (z : V → ℕ → ℚ_[p]) (_htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
        (_hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)),
        (∀ x, z x 0 = 1) ∧ IsConsistentGibbsFamily hG x₀ lam nu z ∧
          ∀ (n : ℕ), 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
            μ (ballCylinder hG x₀ n σ₀) = finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1 := by
  rfl

/-- An infinite-volume `PadicCylinderMeasure` $\mu$ is a translation-invariant generalized
$p$-adic Gibbs measure (TIGpGM) if it is obtained by $p$-adic Kolmogorov extension from a
consistent translation-invariant boundary field $z_x = z_y$ ($z_{0, x} = 1$). -/
def IsTranslationInvariantGpGM {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (μ : PadicCylinderMeasure hG x₀ p) : Prop :=
  ∃ (z : V → ℕ → ℚ_[p]) (_htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (_hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)),
    (∀ x y : V, z x = z y) ∧ (∀ x, z x 0 = 1) ∧ IsConsistentGibbsFamily hG x₀ lam nu z ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
        μ (ballCylinder hG x₀ n σ₀) = finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1

/-- Definitional unfolding of `IsTranslationInvariantGpGM`. -/
theorem isTranslationInvariantGpGM_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (μ : PadicCylinderMeasure hG x₀ p) :
    IsTranslationInvariantGpGM hG x₀ lam nu μ ↔
      ∃ (z : V → ℕ → ℚ_[p]) (_htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
        (_hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)),
        (∀ x y : V, z x = z y) ∧ (∀ x, z x 0 = 1) ∧ IsConsistentGibbsFamily hG x₀ lam nu z ∧
          ∀ (n : ℕ), 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
            μ (ballCylinder hG x₀ n σ₀) = finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1 := by
  rfl

@[grind =]
theorem isTranslationInvariantGpGM_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} {hG : IsCayleyTree G k} {x₀ : V} {p : ℕ} [Fact p.Prime]
    {lam nu : ℕ → ℚ_[p]} {μ : PadicCylinderMeasure hG x₀ p} :
    IsTranslationInvariantGpGM hG x₀ lam nu μ ↔
      ∃ (z : V → ℕ → ℚ_[p]) (_htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
        (_hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)),
        (∀ x y : V, z x = z y) ∧ (∀ x, z x 0 = 1) ∧ IsConsistentGibbsFamily hG x₀ lam nu z ∧
          ∀ (n : ℕ), 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
            μ (ballCylinder hG x₀ n σ₀) = finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1 := by
  rfl

/-- Every translation-invariant GpGM is a generalized $p$-adic Gibbs measure. -/
theorem IsTranslationInvariantGpGM.isGeneralizedPadicGibbsMeasure {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} {hG : IsCayleyTree G k} {x₀ : V} {p : ℕ} [Fact p.Prime]
    {lam nu : ℕ → ℚ_[p]} {μ : PadicCylinderMeasure hG x₀ p}
    (h : IsTranslationInvariantGpGM hG x₀ lam nu μ) :
    IsGeneralizedPadicGibbsMeasure hG x₀ lam nu μ := by
  rcases h with ⟨z, htend, hz, _, hz0, hcons, hμ⟩
  exact ⟨z, htend, hz, hz0, hcons, hμ⟩

private lemma dist_ge_one_of_ne {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) {x₀ x : V} (hx : x ≠ x₀) : 1 ≤ G.dist x₀ x := by
  by_contra hlt
  exact hx ((isCayleyTree_iff.mp hG).2.1.connected.dist_eq_zero_iff.mp (by omega)).symm

/-- Intrinsic cylinder-ratio property of a translation-invariant GpGM: for every spin $i + 1$,
the ratio of the single-site excitation cylinder at $(x, i + 1)$ to the vacuum cylinder on
$V_{d(x_0, x)}$ is constant across all non-root vertices $x \neq x_0$. -/
theorem IsTranslationInvariantGpGM.ratio_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} {hG : IsCayleyTree G k} {x₀ : V} {p : ℕ} [Fact p.Prime]
    {lam nu : ℕ → ℚ_[p]} (h0 : lam 0 * nu 0 = 1) {μ : PadicCylinderMeasure hG x₀ p}
    (hμ_ti : IsTranslationInvariantGpGM hG x₀ lam nu μ)
    {x y : V} (hx : x ≠ x₀) (hy : y ≠ x₀) (i : ℕ) :
    μ (ballCylinder hG x₀ (G.dist x₀ x)
        ⟨fun v ↦ if v.1 = x then i + 1 else 0, isAdmissibleBallConfig_iff.mpr fun u v hadj ↦ by
          by_cases hu : u.1 = x
          · have hv_ne : v.1 ≠ x := fun h ↦ hadj.ne (hu.trans h.symm)
            simp [hu, hv_ne]
          · simp [hu]⟩) /
      μ (ballCylinder hG x₀ (G.dist x₀ x)
          ⟨fun _ ↦ 0, isAdmissibleBallConfig_iff.mpr fun _ _ _ ↦ by simp⟩) =
      μ (ballCylinder hG x₀ (G.dist x₀ y)
          ⟨fun v ↦ if v.1 = y then i + 1 else 0, isAdmissibleBallConfig_iff.mpr fun u v hadj ↦ by
            by_cases hu : u.1 = y
            · have hv_ne : v.1 ≠ y := fun h ↦ hadj.ne (hu.trans h.symm)
              simp [hu, hv_ne]
            · simp [hu]⟩) /
        μ (ballCylinder hG x₀ (G.dist x₀ y)
            ⟨fun _ ↦ 0, isAdmissibleBallConfig_iff.mpr fun _ _ _ ↦ by simp⟩) := by
  rcases hμ_ti with ⟨z, htend, hz, hz_ti, hz0, hcons, hμ⟩
  rw [padicCylinderMeasure_ratio_eq_effectiveBoundaryField hG x₀ lam nu z htend hz h0 hz0
      μ hμ hx i ((isConsistentGibbsFamily_iff.mp hcons).1 _ (dist_ge_one_of_ne hG hx)),
    padicCylinderMeasure_ratio_eq_effectiveBoundaryField hG x₀ lam nu z htend hz h0 hz0
      μ hμ hy i ((isConsistentGibbsFamily_iff.mp hcons).1 _ (dist_ge_one_of_ne hG hy))]
  simp only [effectiveBoundaryField_apply, hz_ti x y]

/-- An infinite-volume `PadicCylinderMeasure` $\mu$ is a strictly $2$-periodic
($G_2^{(2)}$-periodic) generalized $p$-adic Gibbs measure ($2$-periodic GpGM) relative to root
$x_0$ if it is obtained by $p$-adic Kolmogorov extension from a consistent $2$-periodic boundary
field alternating on distance parity whose shifted effective boundary field is strictly $2$-periodic
(`IsTwoPeriodicBipartiteField`). -/
def IsTwoPeriodicGpGM {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (μ : PadicCylinderMeasure hG x₀ p) : Prop :=
  ∃ (z : V → ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)),
    (∀ x, z x 0 = 1) ∧
      (∃ z₀ z₁ : ℕ → ℚ_[p], ∀ x : V, z x = if Even (G.dist x₀ x) then z₀ else z₁) ∧
      IsTwoPeriodicBipartiteField G x₀ (effectiveBoundaryField lam nu z htend hz) ∧
      IsConsistentGibbsFamily hG x₀ lam nu z ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
        μ (ballCylinder hG x₀ n σ₀) = finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1

/-- Definitional unfolding of `IsTwoPeriodicGpGM`. -/
theorem isTwoPeriodicGpGM_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (μ : PadicCylinderMeasure hG x₀ p) :
    IsTwoPeriodicGpGM hG x₀ lam nu μ ↔
      ∃ (z : V → ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
        (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)),
        (∀ x, z x 0 = 1) ∧
          (∃ z₀ z₁ : ℕ → ℚ_[p], ∀ x : V, z x = if Even (G.dist x₀ x) then z₀ else z₁) ∧
          IsTwoPeriodicBipartiteField G x₀ (effectiveBoundaryField lam nu z htend hz) ∧
          IsConsistentGibbsFamily hG x₀ lam nu z ∧
          ∀ (n : ℕ), 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
            μ (ballCylinder hG x₀ n σ₀) = finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1 := by
  rfl

@[grind =]
theorem isTwoPeriodicGpGM_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    {hG : IsCayleyTree G k} {x₀ : V} {p : ℕ} [Fact p.Prime]
    {lam nu : ℕ → ℚ_[p]} {μ : PadicCylinderMeasure hG x₀ p} :
    IsTwoPeriodicGpGM hG x₀ lam nu μ ↔
      ∃ (z : V → ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
        (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)),
        (∀ x, z x 0 = 1) ∧
          (∃ z₀ z₁ : ℕ → ℚ_[p], ∀ x : V, z x = if Even (G.dist x₀ x) then z₀ else z₁) ∧
          IsTwoPeriodicBipartiteField G x₀ (effectiveBoundaryField lam nu z htend hz) ∧
          IsConsistentGibbsFamily hG x₀ lam nu z ∧
          ∀ (n : ℕ), 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
            μ (ballCylinder hG x₀ n σ₀) = finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1 := by
  rfl

/-- Every $2$-periodic GpGM is a generalized $p$-adic Gibbs measure. -/
theorem IsTwoPeriodicGpGM.isGeneralizedPadicGibbsMeasure {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} {hG : IsCayleyTree G k} {x₀ : V} {p : ℕ} [Fact p.Prime]
    {lam nu : ℕ → ℚ_[p]} {μ : PadicCylinderMeasure hG x₀ p}
    (h : IsTwoPeriodicGpGM hG x₀ lam nu μ) :
    IsGeneralizedPadicGibbsMeasure hG x₀ lam nu μ := by
  rcases h with ⟨z, htend, hz, hz0, _, _, hcons, hμ⟩
  exact ⟨z, htend, hz, hz0, hcons, hμ⟩

/-- Exact $Z_1$ formula on a Cayley tree of order $2$ for any translation-invariant compatible
boundary field: with $u = 1 + \sum_j z^{\mathrm{eff}}_{j, x_0} \neq 0$,
$Z_1 = u^2 (2u - 1)$. -/
theorem finiteVolumePartitionFunction_one_ti_eq {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0 : ∀ x, z x 0 = 1)
    (hti : IsTranslationInvariantField (effectiveBoundaryField lam nu z htend hz))
    (hcomp : IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend)
      (effectiveBoundaryField lam nu z htend hz)) :
    let u := 1 + hcSum (effectiveBoundaryField lam nu z htend hz x₀)
    u ≠ 0 ∧ finiteVolumePartitionFunction hG x₀ 1 lam nu z = u ^ 2 * (2 * u - 1) := by
  let z_eff := effectiveBoundaryField lam nu z htend hz
  let lam_eff := effectiveActivity lam nu htend
  let fp : fixedPointSet lam_eff :=
    translationInvariantCompatibleEquivFixedPoint hG x₀ lam_eff ⟨z_eff, hti, hcomp⟩
  let s := fixedPointEquiv lam_eff fp
  have hs_ne : s.1 ≠ -1 := s.2.1
  have hs_eq : s.1 * (1 + s.1) ^ 2 = hcSum lam_eff := s.2.2
  have hs_val : s.1 = hcSum (z_eff x₀) := coe_fixedPointEquiv_apply lam_eff fp
  have hu_ne : 1 + hcSum (z_eff x₀) ≠ 0 :=
    (one_add_ne_zero_iff_ne_neg_one _).mpr (by rw [← hs_val]; exact hs_ne)
  have hθ : hcSum lam_eff = hcSum (z_eff x₀) * (1 + hcSum (z_eff x₀)) ^ 2 := by
    rw [← hs_val]; exact hs_eq.symm
  have hcard_root : (directSuccessorsFinset G x₀ x₀).card = 3 := by
    rw [← Set.ncard_coe_finset, coe_directSuccessorsFinset, ncard_directSuccessors_root hG x₀]
  have hZ1 := finiteVolumePartitionFunction_one_eq hG x₀ lam nu z htend hz h0 hz0
  have hprod : (∏ y ∈ directSuccessorsFinset G x₀ x₀, (1 + hcSum (z_eff y))) =
      (1 + hcSum (z_eff x₀)) ^ 3 := by
    calc (∏ y ∈ directSuccessorsFinset G x₀ x₀, (1 + hcSum (z_eff y)))
        = ∏ _y ∈ directSuccessorsFinset G x₀ x₀, (1 + hcSum (z_eff x₀)) :=
          Finset.prod_congr rfl fun y _ ↦ congrArg (fun f ↦ 1 + hcSum f) (hti y x₀)
      _ = (1 + hcSum (z_eff x₀)) ^ (directSuccessorsFinset G x₀ x₀).card := Finset.prod_const _
      _ = (1 + hcSum (z_eff x₀)) ^ 3 := by rw [hcard_root]
  refine ⟨hu_ne, ?_⟩
  rw [hZ1, hprod, hθ]
  ring

/-- Non-vanishing of $Z_1$ for any translation-invariant compatible boundary field on a Cayley
tree of order $2$ whenever $\theta = \sum_j \lambda^{\mathrm{eff}}_j \neq -1/8$. -/
theorem finiteVolumePartitionFunction_one_ti_ne_zero {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0 : ∀ x, z x 0 = 1)
    (hti : IsTranslationInvariantField (effectiveBoundaryField lam nu z htend hz))
    (hcomp : IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend)
      (effectiveBoundaryField lam nu z htend hz))
    (hne : hcSum (effectiveActivity lam nu htend) ≠ -1 / 8) :
    finiteVolumePartitionFunction hG x₀ 1 lam nu z ≠ 0 := by
  obtain ⟨hu_ne, hZ1⟩ :=
    finiteVolumePartitionFunction_one_ti_eq hG x₀ lam nu z htend hz h0 hz0 hti hcomp
  rw [hZ1]
  intro hzero
  rcases mul_eq_zero.mp hzero with hsq | hlin
  · exact hu_ne (eq_zero_of_pow_eq_zero hsq)
  · have hu : (1 + hcSum (effectiveBoundaryField lam nu z htend hz x₀)) = 1 / 2 := by
      have h2 : (2 : ℚ_[p]) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h2
      linear_combination hlin
    let fp : fixedPointSet (effectiveActivity lam nu htend) :=
      translationInvariantCompatibleEquivFixedPoint hG x₀ _ ⟨_, hti, hcomp⟩
    have hθ := (fixedPointEquiv (effectiveActivity lam nu htend) fp).2.2
    have hz0_eq : (fixedPointEquiv (effectiveActivity lam nu htend) fp).1 = -1 / 2 := by
      rw [coe_fixedPointEquiv_apply]
      change hcSum (effectiveBoundaryField lam nu z htend hz x₀) = -1 / 2
      linear_combination hu
    rw [hz0_eq] at hθ
    apply hne
    linear_combination -hθ

/-- Exact $Z_1$ formula on a Cayley tree of order $2$ for any $2$-periodic compatible boundary
field: with $u_1 = 1 + \sum_j (F_{\lambda^{\mathrm{eff}}}(z^{\mathrm{eff}}_{x_0}))_j \neq 0$,
$Z_1 = u_1^2 (\theta - 1)$, where $\theta = \sum_j \lambda^{\mathrm{eff}}_j$. -/
theorem finiteVolumePartitionFunction_one_twoPeriodic_eq {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0 : ∀ x, z x 0 = 1)
    (hper : IsTwoPeriodicBipartiteField G x₀ (effectiveBoundaryField lam nu z htend hz))
    (hcomp : IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend)
      (effectiveBoundaryField lam nu z htend hz)) :
    let z_eff := effectiveBoundaryField lam nu z htend hz
    let lam_eff := effectiveActivity lam nu htend
    let u₁ := 1 + hcSum (hcOperator lam_eff (z_eff x₀))
    u₁ ≠ 0 ∧
      finiteVolumePartitionFunction hG x₀ 1 lam nu z = u₁ ^ 2 * (hcSum lam_eff - 1) := by
  let z_eff := effectiveBoundaryField lam nu z htend hz
  let lam_eff := effectiveActivity lam nu htend
  obtain ⟨h2p, hvals⟩ := twoPeriodic_forward_aux hG x₀ lam_eff hper hcomp
  rcases isOperatorTwoPeriodicPoint_iff.mp h2p with ⟨hz0_ne, hz1_ne, hff, hne⟩
  let u₀ := 1 + hcSum (z_eff x₀)
  let u₁ := 1 + hcSum (hcOperator lam_eff (z_eff x₀))
  have hu₀_ne : u₀ ≠ 0 := (one_add_ne_zero_iff_ne_neg_one _).mpr hz0_ne
  have hu₁_ne : u₁ ≠ 0 := (one_add_ne_zero_iff_ne_neg_one _).mpr hz1_ne
  have hθ₁ : u₀ ^ 2 * (u₁ - 1) = hcSum lam_eff := by
    have hs := hcSum_hcOperator lam_eff (z_eff x₀)
    have hsq : u₀ ^ 2 ≠ 0 := pow_ne_zero 2 hu₀_ne
    change hcSum (hcOperator lam_eff (z_eff x₀)) = hcSum lam_eff / u₀ ^ 2 at hs
    have hmul : hcSum (hcOperator lam_eff (z_eff x₀)) * u₀ ^ 2 = hcSum lam_eff :=
      (eq_div_iff hsq).mp hs
    linear_combination hmul
  have hθ₀ : u₁ ^ 2 * (u₀ - 1) = hcSum lam_eff := by
    have hs := congrArg hcSum hff
    rw [hcSum_hcOperator] at hs
    have hsq : u₁ ^ 2 ≠ 0 := pow_ne_zero 2 hu₁_ne
    have hmul : hcSum (z_eff x₀) * u₁ ^ 2 = hcSum lam_eff :=
      (eq_div_iff hsq).mp hs.symm
    linear_combination hmul
  have hu_ne : u₀ ≠ u₁ := by
    intro heq
    apply hne
    have hf1 : hcOperator lam_eff (z_eff x₀) = (u₀ ^ 2)⁻¹ • lam_eff := hcOperator_def _ _
    have hf2 : hcOperator lam_eff (hcOperator lam_eff (z_eff x₀)) = (u₁ ^ 2)⁻¹ • lam_eff :=
      hcOperator_def _ _
    calc hcOperator lam_eff (z_eff x₀)
        = (u₀ ^ 2)⁻¹ • lam_eff := hf1
      _ = (u₁ ^ 2)⁻¹ • lam_eff := by rw [heq]
      _ = hcOperator lam_eff (hcOperator lam_eff (z_eff x₀)) := hf2.symm
      _ = z_eff x₀ := hff
  have hdiff : (u₀ - u₁) * (u₀ * u₁ - (u₀ + u₁)) = 0 := by
    linear_combination hθ₁ - hθ₀
  have hprod_eq : u₀ * u₁ = u₀ + u₁ := by
    rcases mul_eq_zero.mp hdiff with hz | hp
    · exact absurd (sub_eq_zero.mp hz) hu_ne
    · exact sub_eq_zero.mp hp
  have hθ_sum : hcSum lam_eff = u₀ + u₁ := by
    calc hcSum lam_eff = u₁ ^ 2 * (u₀ - 1) := hθ₀.symm
      _ = u₁ * (u₀ * u₁) - u₁ ^ 2 := by ring
      _ = u₁ * (u₀ + u₁) - u₁ ^ 2 := by rw [hprod_eq]
      _ = u₀ * u₁ := by ring
      _ = u₀ + u₁ := hprod_eq
  have hcard_root : (directSuccessorsFinset G x₀ x₀).card = 3 := by
    rw [← Set.ncard_coe_finset, coe_directSuccessorsFinset, ncard_directSuccessors_root hG x₀]
  have hZ1 := finiteVolumePartitionFunction_one_eq hG x₀ lam nu z htend hz h0 hz0
  have hprod : (∏ y ∈ directSuccessorsFinset G x₀ x₀, (1 + hcSum (z_eff y))) = u₁ ^ 3 := by
    calc (∏ y ∈ directSuccessorsFinset G x₀ x₀, (1 + hcSum (z_eff y)))
        = ∏ _y ∈ directSuccessorsFinset G x₀ x₀, u₁ := Finset.prod_congr rfl fun y hy ↦ by
            have hy_dist : G.dist x₀ y = 1 := by
              have h := (mem_directSuccessorsFinset_iff.mp hy).2
              simpa [SimpleGraph.dist_self] using h
            have hnot : ¬Even (G.dist x₀ y) := by rw [hy_dist]; decide
            simp [z_eff, hvals y, hnot, u₁]
      _ = u₁ ^ (directSuccessorsFinset G x₀ x₀).card := Finset.prod_const _
      _ = u₁ ^ 3 := by rw [hcard_root]
  refine ⟨hu₁_ne, ?_⟩
  rw [hZ1, hprod]
  calc u₁ ^ 3 + hcSum lam_eff = u₁ ^ 3 + u₁ ^ 2 * (u₀ - 1) := by rw [hθ₀]
    _ = u₁ ^ 2 * (u₀ + u₁ - 1) := by ring
    _ = u₁ ^ 2 * (hcSum lam_eff - 1) := by rw [hθ_sum]

/-- Non-vanishing of $Z_1$ for any $2$-periodic compatible boundary field on a Cayley tree of
order $2$ whenever $\theta = \sum_j \lambda^{\mathrm{eff}}_j \neq 1$. -/
theorem finiteVolumePartitionFunction_one_twoPeriodic_ne_zero {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0 : ∀ x, z x 0 = 1)
    (hper : IsTwoPeriodicBipartiteField G x₀ (effectiveBoundaryField lam nu z htend hz))
    (hcomp : IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend)
      (effectiveBoundaryField lam nu z htend hz))
    (hne : hcSum (effectiveActivity lam nu htend) ≠ 1) :
    finiteVolumePartitionFunction hG x₀ 1 lam nu z ≠ 0 := by
  obtain ⟨hu₁_ne, hZ1⟩ :=
    finiteVolumePartitionFunction_one_twoPeriodic_eq hG x₀ lam nu z htend hz h0 hz0 hper hcomp
  rw [hZ1]
  exact mul_ne_zero (pow_ne_zero 2 hu₁_ne) (sub_ne_zero.mpr hne)

private noncomputable def rawBoundaryOfScalar {V : Type*} {p : ℕ} [Fact p.Prime] (c : V → ℚ_[p])
    (x : V) : ℕ → ℚ_[p]
  | 0 => 1
  | _ + 1 => c x

private lemma rawBoundaryOfScalar_zero {V : Type*} {p : ℕ} [Fact p.Prime] (c : V → ℚ_[p])
    (x : V) : rawBoundaryOfScalar c x 0 = 1 := rfl

private lemma bddAbove_rawBoundaryOfScalar {V : Type*} {p : ℕ} [Fact p.Prime] (c : V → ℚ_[p])
    (x : V) : BddAbove (Set.range fun i ↦ ‖rawBoundaryOfScalar c x i‖) :=
  ⟨max 1 ‖c x‖, by
    rintro _ ⟨i, rfl⟩
    rcases i with _ | _
    · exact le_trans (by simp [rawBoundaryOfScalar]) (le_max_left 1 ‖c x‖)
    · exact le_trans (by simp [rawBoundaryOfScalar]) (le_max_right 1 ‖c x‖)⟩

private lemma effectiveBoundaryField_rawBoundaryOfScalar {V : Type*} {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (c : V → ℚ_[p]) (x : V) :
    effectiveBoundaryField lam nu (rawBoundaryOfScalar c) htend
        (bddAbove_rawBoundaryOfScalar c) x =
      c x • effectiveActivity lam nu htend := by
  ext i
  rw [effectiveBoundaryField_apply, rawBoundaryOfScalar, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, effectiveActivity_apply]
  ring

private noncomputable def tiRawScalar {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (lam nu : ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (z_eff : {z : V → C₀(ℕ, ℚ_[p]) //
      IsTranslationInvariantField z ∧
        IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend) z}) : V → ℚ_[p] :=
  let fp := translationInvariantCompatibleEquivFixedPoint hG x₀
    (effectiveActivity lam nu htend) z_eff
  fun _ ↦ ((1 + hcSum fp.1) ^ 2)⁻¹

private lemma effectiveBoundaryField_tiRawScalar {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (lam nu : ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (z_eff : {z : V → C₀(ℕ, ℚ_[p]) //
      IsTranslationInvariantField z ∧
        IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend) z}) :
    effectiveBoundaryField lam nu (rawBoundaryOfScalar (tiRawScalar hG x₀ lam nu htend z_eff))
        htend (bddAbove_rawBoundaryOfScalar _) = z_eff.1 := by
  let fp := translationInvariantCompatibleEquivFixedPoint hG x₀
    (effectiveActivity lam nu htend) z_eff
  funext x
  rw [effectiveBoundaryField_rawBoundaryOfScalar]
  have hz_ti := isTranslationInvariantField_iff.mp z_eff.2.1
  have hfp := (isOperatorFixedPoint_iff.mp (mem_fixedPointSet_iff.mp fp.2)).2
  calc (((1 + hcSum fp.1) ^ 2)⁻¹ • effectiveActivity lam nu htend)
      = hcOperator (effectiveActivity lam nu htend) fp.1 := (hcOperator_def _ _).symm
    _ = fp.1 := hfp
    _ = z_eff.1 x := hz_ti x₀ x

private lemma tiRawGpGM_cons {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (lam nu : ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0)) (h0 : lam 0 * nu 0 = 1)
    (hne : hcSum (effectiveActivity lam nu htend) ≠ -1 / 8)
    (z_eff : {z : V → C₀(ℕ, ℚ_[p]) //
      IsTranslationInvariantField z ∧
        IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend) z}) :
    IsConsistentGibbsFamily hG x₀ lam nu
      (rawBoundaryOfScalar (tiRawScalar hG x₀ lam nu htend z_eff)) := by
  let c := tiRawScalar hG x₀ lam nu htend z_eff
  let z := rawBoundaryOfScalar c
  let hz := bddAbove_rawBoundaryOfScalar c
  have heff := effectiveBoundaryField_tiRawScalar hG x₀ lam nu htend z_eff
  have hti_eff : IsTranslationInvariantField (effectiveBoundaryField lam nu z htend hz) := by
    rw [heff]; exact z_eff.2.1
  have hcomp_eff : IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend)
      (effectiveBoundaryField lam nu z htend hz) := by
    rw [heff]; exact z_eff.2.2
  have hZ1 : finiteVolumePartitionFunction hG x₀ 1 lam nu z ≠ 0 :=
    finiteVolumePartitionFunction_one_ti_ne_zero hG x₀ lam nu z htend hz h0
      (rawBoundaryOfScalar_zero c) hti_eff hcomp_eff hne
  exact (isConsistentGibbsFamily_iff_isCompatibleBoundaryField hG x₀ lam nu z htend hz h0
    (rawBoundaryOfScalar_zero c) hZ1).mpr hcomp_eff

private noncomputable def tiRawGpGM {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (lam nu : ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0)) (h0 : lam 0 * nu 0 = 1)
    (hne : hcSum (effectiveActivity lam nu htend) ≠ -1 / 8)
    (z_eff : {z : V → C₀(ℕ, ℚ_[p]) //
      IsTranslationInvariantField z ∧
        IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend) z}) :
    {μ : PadicCylinderMeasure hG x₀ p // IsTranslationInvariantGpGM hG x₀ lam nu μ} :=
  let c := tiRawScalar hG x₀ lam nu htend z_eff
  let z := rawBoundaryOfScalar c
  let hz := bddAbove_rawBoundaryOfScalar c
  let hcons := tiRawGpGM_cons hG x₀ lam nu htend h0 hne z_eff
  ⟨kolmogorovCylinderMeasure hG x₀ lam nu z htend hz hcons,
    ⟨z, htend, hz, fun _ _ ↦ rfl, rawBoundaryOfScalar_zero c, hcons, fun _ hn σ₀ ↦
      kolmogorovCylinderMeasure_ballCylinder hG x₀ lam nu z htend hz hcons hn σ₀⟩⟩

/-- On a Cayley tree of order $2$ with $\lambda_0 \nu(0) = 1$, $\lambda_i \nu(i) \to 0$, and
$\sum_j \lambda^{\mathrm{eff}}_j \neq -1/8$ (avoiding the $Z_1 = 0$ singularity at $\theta =
-1/8$), infinite-volume translation-invariant GpGMs (`IsTranslationInvariantGpGM`) are in
canonical bijection with translation-invariant compatible effective boundary fields. -/
noncomputable def translationInvariantGpGMEquivCompatible {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (h0 : lam 0 * nu 0 = 1) (hne : hcSum (effectiveActivity lam nu htend) ≠ -1 / 8) :
    {μ : PadicCylinderMeasure hG x₀ p // IsTranslationInvariantGpGM hG x₀ lam nu μ} ≃
      {z : V → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧
          IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend) z} where
  toFun μ :=
    let z := Classical.choose μ.2
    let hz := Classical.choose (Classical.choose_spec (Classical.choose_spec μ.2))
    let spec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec μ.2))
    ⟨effectiveBoundaryField lam nu z htend hz,
      isTranslationInvariantField_iff.mpr fun x y ↦ by
        ext i; simp only [effectiveBoundaryField_apply]
        exact congrArg (fun f ↦ lam (i + 1) * nu (i + 1) * f (i + 1)) (spec.1 x y),
      (isConsistentGibbsFamily_iff_isCompatibleBoundaryField hG x₀ lam nu z htend hz h0 spec.2.1
        ((isConsistentGibbsFamily_iff.mp spec.2.2.1).1 1 le_rfl)).mp spec.2.2.1⟩
  invFun z_eff := tiRawGpGM hG x₀ lam nu htend h0 hne z_eff
  left_inv μ := by
    classical
    apply Subtype.ext
    dsimp only [tiRawGpGM]
    let z := Classical.choose μ.2
    let hz := Classical.choose (Classical.choose_spec (Classical.choose_spec μ.2))
    let spec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec μ.2))
    let z_eff_sub : {z : V → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧
          IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend) z} :=
      ⟨effectiveBoundaryField lam nu z htend hz,
        isTranslationInvariantField_iff.mpr fun x y ↦ by
          ext i; simp only [effectiveBoundaryField_apply]
          exact congrArg (fun f ↦ lam (i + 1) * nu (i + 1) * f (i + 1)) (spec.1 x y),
        (isConsistentGibbsFamily_iff_isCompatibleBoundaryField hG x₀ lam nu z htend hz h0 spec.2.1
          ((isConsistentGibbsFamily_iff.mp spec.2.2.1).1 1 le_rfl)).mp spec.2.2.1⟩
    have heff := effectiveBoundaryField_tiRawScalar hG x₀ lam nu htend z_eff_sub
    refine PadicCylinderMeasure.ext_ballCylinder fun n hn σ₀ ↦ ?_
    rw [kolmogorovCylinderMeasure_ballCylinder _ _ _ _ _ _ _ _ hn σ₀, spec.2.2.2 n hn σ₀]
    exact finiteVolumeGibbsDist_eq_of_effectiveBoundaryField_eq hG x₀ lam nu _ z htend _ hz h0
      (rawBoundaryOfScalar_zero _) spec.2.1 (fun x _ ↦ congrFun heff x) hn σ₀.1
  right_inv z_eff := by
    classical
    apply Subtype.ext
    dsimp only
    let μ_sub := tiRawGpGM hG x₀ lam nu htend h0 hne z_eff
    let c := tiRawScalar hG x₀ lam nu htend z_eff
    have heff' := effectiveBoundaryField_tiRawScalar hG x₀ lam nu htend z_eff
    have hcons' := tiRawGpGM_cons hG x₀ lam nu htend h0 hne z_eff
    let z := Classical.choose μ_sub.2
    let hz := Classical.choose (Classical.choose_spec (Classical.choose_spec μ_sub.2))
    let spec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec μ_sub.2))
    have hμ_eq : kolmogorovCylinderMeasure hG x₀ lam nu z htend hz spec.2.2.1 =
        kolmogorovCylinderMeasure hG x₀ lam nu (rawBoundaryOfScalar c) htend
          (bddAbove_rawBoundaryOfScalar c) hcons' :=
      PadicCylinderMeasure.ext_ballCylinder fun n hn σ₀ ↦ by
        rw [kolmogorovCylinderMeasure_ballCylinder _ _ _ _ _ _ _ _ hn σ₀, ← spec.2.2.2 n hn σ₀]
        rfl
    have hne_eff := effectiveBoundaryField_eq_of_padicCylinderMeasure_eq hG x₀ lam nu z
      (rawBoundaryOfScalar c) htend hz (bddAbove_rawBoundaryOfScalar c) h0 spec.2.1
      (rawBoundaryOfScalar_zero c) spec.2.2.1 hcons' hμ_eq
    obtain ⟨x₁, hx₁_dist⟩ := exists_dist_eq_one_of_isCayleyTree hG x₀
    have hx₁_ne : x₁ ≠ x₀ := by rintro rfl; simp at hx₁_dist
    funext x
    have hzx : effectiveBoundaryField lam nu z htend hz x =
        effectiveBoundaryField lam nu z htend hz x₁ := by
      ext i; simp only [effectiveBoundaryField_apply]
      exact congrArg (fun f ↦ lam (i + 1) * nu (i + 1) * f (i + 1)) (spec.1 x x₁)
    rw [hzx, hne_eff x₁ hx₁_ne, congrFun heff' x₁,
      (isTranslationInvariantField_iff.mp z_eff.2.1) x₁ x]

/-- Cardinality of infinite-volume translation-invariant GpGMs on a Cayley tree of order $2$
equals `Nat.card (fixedPointSet (effectiveActivity lam nu htend))` whenever $\lambda_0 \nu(0) = 1$,
$\lambda_i \nu(i) \to 0$, and $\sum_j \lambda^{\mathrm{eff}}_j \neq -1/8$. -/
theorem natCard_translationInvariantGpGM_eq_fixedPointSet {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (h0 : lam 0 * nu 0 = 1) (hne : hcSum (effectiveActivity lam nu htend) ≠ -1 / 8) :
    Nat.card {μ : PadicCylinderMeasure hG x₀ p // IsTranslationInvariantGpGM hG x₀ lam nu μ} =
      Nat.card (fixedPointSet (effectiveActivity lam nu htend)) := by
  rw [Nat.card_congr (translationInvariantGpGMEquivCompatible hG x₀ lam nu htend h0 hne),
    natCard_translationInvariantCompatible_eq_fixedPointSet hG x₀]

/-- When $\sum_j \lambda^{\mathrm{eff}}_j = 0$, there is unconditionally a unique
infinite-volume translation-invariant GpGM on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantGpGM_of_hcSum_eq_zero {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (h0 : lam 0 * nu 0 = 1) (hθ : hcSum (effectiveActivity lam nu htend) = 0) :
    Nat.card
        {μ : PadicCylinderMeasure hG x₀ p // IsTranslationInvariantGpGM hG x₀ lam nu μ} = 1 := by
  have hne : hcSum (effectiveActivity lam nu htend) ≠ -1 / 8 := by rw [hθ]; norm_num
  rw [natCard_translationInvariantGpGM_eq_fixedPointSet hG x₀ lam nu htend h0 hne,
    natCard_fixedPointSet_of_hcSum_eq_zero hθ]

private noncomputable def twoPerRawScalars {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (lam nu : ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (z_eff : {z : V → C₀(ℕ, ℚ_[p]) //
      IsTwoPeriodicBipartiteField G x₀ z ∧
        IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend) z}) :
    ℚ_[p] × ℚ_[p] :=
  let lam_eff := effectiveActivity lam nu htend
  let u := twoPeriodicCompatibleEquivTwoPeriodicPoint hG x₀ lam_eff z_eff
  (((1 + hcSum (hcOperator lam_eff u.1)) ^ 2)⁻¹, ((1 + hcSum u.1) ^ 2)⁻¹)

private noncomputable def twoPerRawScalar {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (lam nu : ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (z_eff : {z : V → C₀(ℕ, ℚ_[p]) //
      IsTwoPeriodicBipartiteField G x₀ z ∧
        IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend) z}) (x : V) : ℚ_[p] :=
  let cs := twoPerRawScalars hG x₀ lam nu htend z_eff
  if Even (G.dist x₀ x) then cs.1 else cs.2

private lemma effectiveBoundaryField_twoPerRawScalar {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (z_eff : {z : V → C₀(ℕ, ℚ_[p]) //
      IsTwoPeriodicBipartiteField G x₀ z ∧
        IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend) z}) :
    effectiveBoundaryField lam nu (rawBoundaryOfScalar (twoPerRawScalar hG x₀ lam nu htend z_eff))
        htend (bddAbove_rawBoundaryOfScalar _) = z_eff.1 := by
  let lam_eff := effectiveActivity lam nu htend
  let u := twoPeriodicCompatibleEquivTwoPeriodicPoint hG x₀ lam_eff z_eff
  have hvals := (twoPeriodic_forward_aux hG x₀ lam_eff z_eff.2.1 z_eff.2.2).2
  have hu := (isOperatorTwoPeriodicPoint_iff.mp (mem_twoPeriodicPointSet_iff.mp u.2)).2.2.1
  funext x
  rw [effectiveBoundaryField_rawBoundaryOfScalar, hvals x]
  by_cases hev : Even (G.dist x₀ x)
  · simp only [twoPerRawScalar, twoPerRawScalars, hev, ↓reduceIte]
    rw [← hcOperator_def]
    exact hu
  · simp only [twoPerRawScalar, twoPerRawScalars, hev, ↓reduceIte]
    exact (hcOperator_def _ _).symm

private lemma twoPeriodicRawGpGM_cons {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (lam nu : ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0)) (h0 : lam 0 * nu 0 = 1)
    (hne : hcSum (effectiveActivity lam nu htend) ≠ 1)
    (z_eff : {z : V → C₀(ℕ, ℚ_[p]) //
      IsTwoPeriodicBipartiteField G x₀ z ∧
        IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend) z}) :
    IsConsistentGibbsFamily hG x₀ lam nu
      (rawBoundaryOfScalar (twoPerRawScalar hG x₀ lam nu htend z_eff)) := by
  let c := twoPerRawScalar hG x₀ lam nu htend z_eff
  let z := rawBoundaryOfScalar c
  let hz := bddAbove_rawBoundaryOfScalar c
  have heff := effectiveBoundaryField_twoPerRawScalar hG x₀ lam nu htend z_eff
  have hZ1 : finiteVolumePartitionFunction hG x₀ 1 lam nu z ≠ 0 :=
    finiteVolumePartitionFunction_one_twoPeriodic_ne_zero hG x₀ lam nu z htend hz h0
      (rawBoundaryOfScalar_zero c) (by rw [heff]; exact z_eff.2.1)
      (by rw [heff]; exact z_eff.2.2) hne
  exact (isConsistentGibbsFamily_iff_isCompatibleBoundaryField hG x₀ lam nu z htend hz h0
    (rawBoundaryOfScalar_zero c) hZ1).mpr (by rw [heff]; exact z_eff.2.2)

private noncomputable def twoPeriodicRawGpGM {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (lam nu : ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0)) (h0 : lam 0 * nu 0 = 1)
    (hne : hcSum (effectiveActivity lam nu htend) ≠ 1)
    (z_eff : {z : V → C₀(ℕ, ℚ_[p]) //
      IsTwoPeriodicBipartiteField G x₀ z ∧
        IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend) z}) :
    {μ : PadicCylinderMeasure hG x₀ p // IsTwoPeriodicGpGM hG x₀ lam nu μ} :=
  let cs := twoPerRawScalars hG x₀ lam nu htend z_eff
  let c := twoPerRawScalar hG x₀ lam nu htend z_eff
  let z := rawBoundaryOfScalar c
  let hz := bddAbove_rawBoundaryOfScalar c
  let hcons := twoPeriodicRawGpGM_cons hG x₀ lam nu htend h0 hne z_eff
  ⟨kolmogorovCylinderMeasure hG x₀ lam nu z htend hz hcons,
    ⟨z, htend, hz, rawBoundaryOfScalar_zero c,
      ⟨fun i ↦ match i with | 0 => 1 | _ + 1 => cs.1,
       fun i ↦ match i with | 0 => 1 | _ + 1 => cs.2,
       fun x ↦ by by_cases hev : Even (G.dist x₀ x) <;> ext i <;>
         cases i <;> simp [z, rawBoundaryOfScalar, c, twoPerRawScalar, cs, hev]⟩,
      by rw [effectiveBoundaryField_twoPerRawScalar]; exact z_eff.2.1,
      hcons, fun _ hn σ₀ ↦ kolmogorovCylinderMeasure_ballCylinder _ _ _ _ _ _ _ _ hn σ₀⟩⟩

/-- On a Cayley tree of order $2$ with $\lambda_0 \nu(0) = 1$, $\lambda_i \nu(i) \to 0$, and
$\sum_j \lambda^{\mathrm{eff}}_j \neq 1$ (avoiding the $Z_1 = 0$ singularity at $\theta = 1$),
infinite-volume $2$-periodic GpGMs (`IsTwoPeriodicGpGM`) are in canonical bijection with
$G_2^{(2)}$-periodic compatible effective boundary fields. -/
noncomputable def twoPeriodicGpGMEquivCompatible {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (h0 : lam 0 * nu 0 = 1) (hne : hcSum (effectiveActivity lam nu htend) ≠ 1) :
    {μ : PadicCylinderMeasure hG x₀ p // IsTwoPeriodicGpGM hG x₀ lam nu μ} ≃
      {z : V → C₀(ℕ, ℚ_[p]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧
          IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend) z} where
  toFun μ :=
    let z := Classical.choose μ.2
    let hz := Classical.choose (Classical.choose_spec (Classical.choose_spec μ.2))
    let spec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec μ.2))
    ⟨effectiveBoundaryField lam nu z htend hz, spec.2.2.1,
      (isConsistentGibbsFamily_iff_isCompatibleBoundaryField hG x₀ lam nu z htend hz h0 spec.1
        ((isConsistentGibbsFamily_iff.mp spec.2.2.2.1).1 1 le_rfl)).mp spec.2.2.2.1⟩
  invFun z_eff := twoPeriodicRawGpGM hG x₀ lam nu htend h0 hne z_eff
  left_inv μ := by
    classical
    apply Subtype.ext
    dsimp only [twoPeriodicRawGpGM]
    let z := Classical.choose μ.2
    let hz := Classical.choose (Classical.choose_spec (Classical.choose_spec μ.2))
    let spec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec μ.2))
    let z_eff_sub : {z : V → C₀(ℕ, ℚ_[p]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧
          IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend) z} :=
      ⟨effectiveBoundaryField lam nu z htend hz, spec.2.2.1,
        (isConsistentGibbsFamily_iff_isCompatibleBoundaryField hG x₀ lam nu z htend hz h0 spec.1
          ((isConsistentGibbsFamily_iff.mp spec.2.2.2.1).1 1 le_rfl)).mp spec.2.2.2.1⟩
    have heff := effectiveBoundaryField_twoPerRawScalar hG x₀ lam nu htend z_eff_sub
    refine PadicCylinderMeasure.ext_ballCylinder fun n hn σ₀ ↦ ?_
    rw [kolmogorovCylinderMeasure_ballCylinder _ _ _ _ _ _ _ _ hn σ₀, spec.2.2.2.2 n hn σ₀]
    exact finiteVolumeGibbsDist_eq_of_effectiveBoundaryField_eq hG x₀ lam nu _ z htend _ hz h0
      (rawBoundaryOfScalar_zero _) spec.1 (fun x _ ↦ congrFun heff x) hn σ₀.1
  right_inv z_eff := by
    classical
    apply Subtype.ext
    dsimp only
    let μ_sub := twoPeriodicRawGpGM hG x₀ lam nu htend h0 hne z_eff
    let c := twoPerRawScalar hG x₀ lam nu htend z_eff
    have heff' := effectiveBoundaryField_twoPerRawScalar hG x₀ lam nu htend z_eff
    have hcons' := twoPeriodicRawGpGM_cons hG x₀ lam nu htend h0 hne z_eff
    let z := Classical.choose μ_sub.2
    let hz := Classical.choose (Classical.choose_spec (Classical.choose_spec μ_sub.2))
    let spec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec μ_sub.2))
    have hμ_eq : kolmogorovCylinderMeasure hG x₀ lam nu z htend hz spec.2.2.2.1 =
        kolmogorovCylinderMeasure hG x₀ lam nu (rawBoundaryOfScalar c) htend
          (bddAbove_rawBoundaryOfScalar c) hcons' :=
      PadicCylinderMeasure.ext_ballCylinder fun n hn σ₀ ↦ by
        rw [kolmogorovCylinderMeasure_ballCylinder _ _ _ _ _ _ _ _ hn σ₀,
          ← spec.2.2.2.2 n hn σ₀]
        rfl
    have hne_eff := effectiveBoundaryField_eq_of_padicCylinderMeasure_eq hG x₀ lam nu z
      (rawBoundaryOfScalar c) htend hz (bddAbove_rawBoundaryOfScalar c) h0 spec.1
      (rawBoundaryOfScalar_zero c) spec.2.2.2.1 hcons' hμ_eq
    obtain ⟨x₂, hx₂_dist⟩ := exists_dist_eq_two_of_isCayleyTree hG x₀
    have hx₂_ne : x₂ ≠ x₀ := by rintro rfl; simp at hx₂_dist
    have hx₂_even : Even (G.dist x₀ x₂) := by rw [hx₂_dist]; decide
    funext x
    by_cases hx : x = x₀
    · rw [hx]
      rcases isTwoPeriodicBipartiteField_iff.mp spec.2.2.1 with ⟨a₀, _, _, ha⟩
      rcases isTwoPeriodicBipartiteField_iff.mp z_eff.2.1 with ⟨b₀, _, _, hb⟩
      have he0 : effectiveBoundaryField lam nu z htend hz x₀ =
          effectiveBoundaryField lam nu z htend hz x₂ := by
        rw [ha x₀, ha x₂, SimpleGraph.dist_self]; simp [hx₂_even]
      have hf0 : z_eff.1 x₂ = z_eff.1 x₀ := by
        rw [hb x₀, hb x₂, SimpleGraph.dist_self]; simp [hx₂_even]
      rw [he0, hne_eff x₂ hx₂_ne, congrFun heff' x₂, hf0]
    · rw [hne_eff x hx, congrFun heff' x]

/-- Cardinality of infinite-volume $2$-periodic GpGMs on a Cayley tree of order $2$ equals
`Nat.card (twoPeriodicPointSet (effectiveActivity lam nu htend))` whenever $\lambda_0 \nu(0) = 1$,
$\lambda_i \nu(i) \to 0$, and $\sum_j \lambda^{\mathrm{eff}}_j \neq 1$. -/
theorem natCard_twoPeriodicGpGM_eq_twoPeriodicPointSet {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (h0 : lam 0 * nu 0 = 1) (hne : hcSum (effectiveActivity lam nu htend) ≠ 1) :
    Nat.card {μ : PadicCylinderMeasure hG x₀ p // IsTwoPeriodicGpGM hG x₀ lam nu μ} =
      Nat.card (twoPeriodicPointSet (effectiveActivity lam nu htend)) := by
  rw [Nat.card_congr (twoPeriodicGpGMEquivCompatible hG x₀ lam nu htend h0 hne),
    natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀]

/-- Partition-function singularity at $\theta = 1$: when $\lambda_0 \nu(0) = 1$ and
$\sum_j \lambda^{\mathrm{eff}}_j = 1$, every $2$-periodic compatible boundary field on a Cayley
tree of order $2$ has $Z_1 = 0$, so there exists no infinite-volume $2$-periodic GpGM
(`IsEmpty`, `Nat.card = 0`). -/
theorem isEmpty_twoPeriodicGpGM_of_hcSum_eq_one {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (h0 : lam 0 * nu 0 = 1) (hθ : hcSum (effectiveActivity lam nu htend) = 1) :
    IsEmpty {μ : PadicCylinderMeasure hG x₀ p // IsTwoPeriodicGpGM hG x₀ lam nu μ} := by
  refine ⟨fun ⟨μ, hμ⟩ ↦ ?_⟩
  rcases hμ with ⟨z, htend', hz, hz0, _, hper, hcons, _⟩
  have hcomp : IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend')
      (effectiveBoundaryField lam nu z htend' hz) :=
    (isConsistentGibbsFamily_iff_isCompatibleBoundaryField hG x₀ lam nu z htend' hz h0 hz0
      ((isConsistentGibbsFamily_iff.mp hcons).1 1 le_rfl)).mp hcons
  obtain ⟨_, hZ1⟩ :=
    finiteVolumePartitionFunction_one_twoPeriodic_eq hG x₀ lam nu z htend' hz h0 hz0 hper hcomp
  have heff_eq : effectiveActivity lam nu htend' = effectiveActivity lam nu htend := by ext i; rfl
  rw [heff_eq, hθ, sub_self, mul_zero] at hZ1
  exact (isConsistentGibbsFamily_iff.mp hcons).1 1 le_rfl hZ1

/-- When $\lambda_0 \nu(0) = 1$, $\lambda_i \nu(i) \to 0$, and
$\sum_j \lambda^{\mathrm{eff}}_j = 1$, the cardinality of infinite-volume $2$-periodic GpGMs on a
Cayley tree of order $2$ is $0$. -/
theorem natCard_twoPeriodicGpGM_of_hcSum_eq_one {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (h0 : lam 0 * nu 0 = 1) (hθ : hcSum (effectiveActivity lam nu htend) = 1) :
    Nat.card {μ : PadicCylinderMeasure hG x₀ p // IsTwoPeriodicGpGM hG x₀ lam nu μ} = 0 := by
  have hne := isEmpty_twoPeriodicGpGM_of_hcSum_eq_one hG x₀ lam nu htend h0 hθ
  rw [Nat.card_congr (Equiv.equivEmpty _)]
  simp

private lemma isPadicProbMeasure_geom {p : ℕ} [Fact p.Prime] {r : ℚ_[p]} (hr : ‖r‖ < 1) :
    IsPadicProbMeasure (fun i ↦ (1 - r) * r ^ i) ∧ 1 - r ≠ 0 ∧ ‖1 - r‖ = 1 := by
  have hne_norm : ‖(1 : ℚ_[p])‖ ≠ ‖(-r)‖ := by rw [norm_neg, norm_one]; exact hr.ne'
  have h1mr_norm : ‖1 - r‖ = 1 := by
    rw [sub_eq_add_neg, norm_add_eq_max_of_ne hne_norm, norm_neg, norm_one, max_eq_left hr.le]
  have h1mr_ne : 1 - r ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1mr_norm; norm_num at h1mr_norm
  have hsum : HasSum (fun i : ℕ ↦ (1 - r) * r ^ i) 1 := by
    simpa [mul_inv_cancel₀ h1mr_ne] using (hasSum_geometric_of_norm_lt_one hr).mul_left (1 - r)
  exact ⟨isPadicProbMeasure_iff.mpr ⟨hsum.summable, hsum.tsum_eq⟩, h1mr_ne, h1mr_norm⟩

/-- Non-vacuity witness for `IsTranslationInvariantGpGM` on the canonical Cayley tree
`SimpleGraph.involutionCayleyTree (Fin 3)` of order $2$: for every prime $p$, using the geometric
$p$-adic probability measure $\nu(i) = (1 - p) p^i$, there exists a genuine infinite-volume
`PadicCylinderMeasure` satisfying `IsTranslationInvariantGpGM` and `IsGeneralizedPadicGibbsMeasure`.
-/
theorem exists_translationInvariantGpGM_involutionCayleyTree_two (p : ℕ) [hp : Fact p.Prime] :
    ∃ (lam : ℕ → ℚ_[p])
      (μ : PadicCylinderMeasure (isCayleyTree_involutionCayleyTree (k := 2) (by decide)) 1 p),
      let nu : ℕ → ℚ_[p] := fun i ↦ (1 - (p : ℚ_[p])) * (p : ℚ_[p]) ^ i
      lam 0 * nu 0 = 1 ∧ IsPadicProbMeasure nu ∧
        IsTranslationInvariantGpGM (isCayleyTree_involutionCayleyTree (k := 2) (by decide)) 1
          lam nu μ ∧
        IsGeneralizedPadicGibbsMeasure (isCayleyTree_involutionCayleyTree (k := 2) (by decide)) 1
          lam nu μ := by
  let G := SimpleGraph.involutionCayleyTree (Fin 3)
  let hG : IsCayleyTree G 2 := isCayleyTree_involutionCayleyTree (k := 2) (by decide)
  let nu : ℕ → ℚ_[p] := fun i ↦ (1 - (p : ℚ_[p])) * (p : ℚ_[p]) ^ i
  have hp_lt : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨hnu, h1mp_ne, _⟩ := isPadicProbMeasure_geom hp_lt
  let lam : ℕ → ℚ_[p]
    | 0 => (1 - (p : ℚ_[p]))⁻¹
    | 1 => (1 + (p : ℚ_[p])) ^ 2 / (1 - (p : ℚ_[p]))
    | _ + 2 => 0
  have h0 : lam 0 * nu 0 = 1 := by simp [lam, nu, inv_mul_cancel₀ h1mp_ne]
  have h1 : lam 1 * nu 1 = (p : ℚ_[p]) * (1 + (p : ℚ_[p])) ^ 2 := by
    simp only [lam, nu, pow_one]; field_simp [h1mp_ne]
  have hge2 : ∀ m : ℕ, lam (m + 2) * nu (m + 2) = 0 := fun m ↦ by simp [lam]
  have htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℚ_[p]))).congr' (Filter.eventually_cofinite.mpr
      (((Set.finite_singleton 0).union (Set.finite_singleton 1)).subset fun i hi ↦ by
        rcases i with _ | _ | m <;> simp [lam] at hi ⊢))
  have heffAct : effectiveActivity lam nu htend =
      ZeroAtInftyContinuousMap.single 0 ((p : ℚ_[p]) * (1 + (p : ℚ_[p])) ^ 2) := by
    ext i; rcases i with _ | m <;> simp [h1, hge2]
  have hne : hcSum (effectiveActivity lam nu htend) ≠ -1 / 8 := by
    rw [heffAct, hcSum_single]
    intro heq
    have h1pp_le : ‖1 + (p : ℚ_[p])‖ ≤ 1 := by
      have hle := IsUltrametricDist.norm_add_le_max (1 : ℚ_[p]) (p : ℚ_[p])
      rw [norm_one] at hle; exact hle.trans (max_le le_rfl hp_lt.le)
    have hnorm_lhs : ‖(p : ℚ_[p]) * (1 + (p : ℚ_[p])) ^ 2‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) h1pp_le)
        (norm_nonneg _)).trans_lt (by linarith)
    have h8_le : ‖(8 : ℚ_[p])‖ ≤ 1 := by
      have h2_le : ‖(2 : ℚ_[p])‖ ≤ 1 := by
        have hle := IsUltrametricDist.norm_add_le_max (1 : ℚ_[p]) 1; norm_num at hle; exact hle
      simpa only [show (8 : ℚ_[p]) = 2 ^ 3 by norm_num, norm_pow] using
        pow_le_one₀ (norm_nonneg _) h2_le
    have hnorm_rhs : 1 ≤ ‖(-1 / 8 : ℚ_[p])‖ := by
      rw [neg_div, norm_neg, one_div, norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.mpr (by norm_num))).mpr h8_le
    rw [heq] at hnorm_lhs; linarith
  have h1pp_ne : 1 + (p : ℚ_[p]) ≠ 0 := fun h ↦ by
    have : ‖(p : ℚ_[p])‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    linarith
  let z0 : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[p]) :=
    fun _ ↦ ZeroAtInftyContinuousMap.single 0 (p : ℚ_[p])
  have hcomp : IsCompatibleBoundaryField G 1 (effectiveActivity lam nu htend) z0 :=
    isCompatibleBoundaryField_iff.mpr fun x hx ↦
      ⟨fun y _ ↦ by dsimp only [z0]; rw [hcSum_single]; exact h1pp_ne, by
        rw [finprod_directSuccessors_const hG hx (c := (1 + (p : ℚ_[p]))⁻¹)
            (fun _ _ ↦ by dsimp only [z0]; rw [hcSum_single]), inv_pow, heffAct]
        ext i; rcases i with _ | m
        · simp only [z0, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            ZeroAtInftyContinuousMap.single_apply, ↓reduceIte]; field_simp [h1pp_ne]
        · simp [z0]⟩
  let μ_sub := (translationInvariantGpGMEquivCompatible hG 1 lam nu htend h0 hne).symm
    ⟨z0, isTranslationInvariantField_iff.mpr fun _ _ ↦ rfl, hcomp⟩
  exact ⟨lam, μ_sub.1, h0, hnu, μ_sub.2, μ_sub.2.isGeneralizedPadicGibbsMeasure⟩

/-- Counterexample refuting Theorem 9 (`main.tex`, lines 569–571) for eq. (4.1) and Definition 1:
over $\mathbb{Q}_5$ on the Cayley tree `SimpleGraph.involutionCayleyTree (Fin 3)` of order $2$,
taking the non-degenerate $5$-adic probability measure $\nu(i) = (1 - 25) \cdot 25^i$,
$\lambda_0 = (1 - 25)^{-1}$, $\lambda_i = 1$ ($i \ge 1$), and $z_{0, x} = 1$, $z_{i, x} = c$
($i \ge 1$, the Hensel root in $\mathbb{Z}_5$ of $c (1 + 25 c)^2 = 1$ with $|c - 1|_5 \le 1/25$),
all coordinates satisfy $\lambda_i, z_{i, x} \in \mathcal{E}_5$ (`IsPadicGibbsField`), the
finite-volume distributions of eq. (4.1) are consistent (`IsConsistentGibbsFamily`), and their
Kolmogorov extension defines a translation-invariant generalized $p$-adic Gibbs measure $\mu$. -/
theorem exists_consistent_padicGibbsDistribution_involutionCayleyTree_two :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let G := SimpleGraph.involutionCayleyTree (Fin 3)
    let hG := isCayleyTree_involutionCayleyTree (k := 2) (by decide)
    ∃ (lam nu : ℕ → ℚ_[5]) (z : Group.InvolutionFreeProduct (Fin 3) → ℕ → ℚ_[5])
      (μ : PadicCylinderMeasure hG 1 5),
      IsPadicProbMeasure nu ∧ (∀ i, nu i ≠ 0) ∧
        IsPadicGibbsField G lam z ∧ lam 0 * nu 0 = 1 ∧ (∀ x, z x 0 = 1) ∧
        IsConsistentGibbsFamily hG 1 lam nu z ∧
        IsTranslationInvariantGpGM hG 1 lam nu μ := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let G := SimpleGraph.involutionCayleyTree (Fin 3)
  let hG := isCayleyTree_involutionCayleyTree (k := 2) (by decide)
  let nu : ℕ → ℚ_[5] := fun i ↦ (1 - 25 : ℚ_[5]) * (25 : ℚ_[5]) ^ i
  let lam : ℕ → ℚ_[5] := fun i ↦ if i = 0 then (1 - 25 : ℚ_[5])⁻¹ else 1
  have h25_norm : ‖(25 : ℚ_[5])‖ = 1 / 25 := by
    rw [show (25 : ℚ_[5]) = ((5 : ℕ) : ℚ_[5]) ^ 2 by norm_num, norm_pow, Padic.norm_p]
    norm_num
  have h25z : ‖(25 : ℤ_[5])‖ = 1 / 25 := by
    change ‖((25 : ℤ_[5]) : ℚ_[5])‖ = 1 / 25
    rw [show ((25 : ℤ_[5]) : ℚ_[5]) = (25 : ℚ_[5]) by norm_cast, h25_norm]
  have h5_rpow : (1 / 25 : ℝ) < (5 : ℝ) ^ (-(1 : ℝ) / ((5 : ℝ) - 1)) := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (x := (5 : ℝ)) (by norm_num)
      (by norm_num : (-2 : ℝ) < -(1 : ℝ) / ((5 : ℝ) - 1))
    rwa [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, show ((5 : ℝ) ^ 2)⁻¹ = (1 / 25 : ℝ) by norm_num] at hlt
  obtain ⟨hnu_prob, h1m25_ne, h1m25_norm⟩ :=
    isPadicProbMeasure_geom (by rw [h25_norm]; norm_num : ‖(25 : ℚ_[5])‖ < 1)
  have hnu_ne : ∀ i, nu i ≠ 0 :=
    fun i ↦ mul_ne_zero h1m25_ne (pow_ne_zero i (by norm_num : (25 : ℚ_[5]) ≠ 0))
  have hlam_gibbs : IsPadicGibbsSeq lam := isPadicGibbsSeq_iff.mpr fun i ↦ by
    rw [mem_padicGibbsDisc_iff]
    by_cases hi : i = 0
    · subst hi
      have hdiff : (1 - 25 : ℚ_[5])⁻¹ - 1 = (25 : ℚ_[5]) * (1 - 25 : ℚ_[5])⁻¹ := by
        field_simp [h1m25_ne]; ring
      simpa only [lam, ↓reduceIte, hdiff, norm_mul, norm_inv, h25_norm, h1m25_norm,
        inv_one, mul_one, Nat.cast_ofNat] using h5_rpow
    · simpa [lam, hi] using Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) _
  let F : Polynomial ℤ_[5] :=
    Polynomial.C (625 : ℤ_[5]) * Polynomial.X ^ 3 +
      Polynomial.C (50 : ℤ_[5]) * Polynomial.X ^ 2 + Polynomial.X - 1
  have hF_eval : ∀ r : ℤ_[5], F.eval r = r * (1 + 25 * r) ^ 2 - 1 := fun r ↦ by
    simp only [F, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]; ring
  have hF1 : ‖F.eval 1‖ ≤ 1 / 25 := by
    rw [hF_eval 1, show (1 : ℤ_[5]) * (1 + 25 * 1) ^ 2 - 1 = (25 : ℤ_[5]) * 27 by ring,
      norm_mul, h25z]
    simpa using mul_le_mul_of_nonneg_left (PadicInt.norm_le_one (27 : ℤ_[5]))
      (by norm_num : (0 : ℝ) ≤ 1 / 25)
  have hFd1 : ‖F.derivative.eval 1‖ = 1 := by
    have hev : F.derivative.eval 1 = (1 + 5 * 395 : ℤ_[5]) := by
      simp only [F, Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_pow,
        Nat.cast_ofNat, Polynomial.derivative_X, mul_one, Polynomial.derivative_one, sub_zero,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      norm_num
    rw [hev]
    change ‖((1 + 5 * 395 : ℤ_[5]) : ℚ_[5])‖ = 1
    have hcast : ((1 + 5 * 395 : ℤ_[5]) : ℚ_[5]) = 1 + (5 : ℚ_[5]) * ((395 : ℤ_[5]) : ℚ_[5]) := by
      push_cast; rfl
    rw [hcast]
    have h5lt : ‖(5 : ℚ_[5]) * ((395 : ℤ_[5]) : ℚ_[5])‖ < 1 := by
      rw [norm_mul, show (5 : ℚ_[5]) = ((5 : ℕ) : ℚ_[5]) by norm_num, Padic.norm_p]
      exact (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by norm_num)).trans_lt
        (by norm_num)
    rw [norm_add_eq_max_of_ne (by rw [norm_one]; exact h5lt.ne'), norm_one,
      max_eq_left h5lt.le]
  obtain ⟨c, hc_root, -, -, -⟩ :=
    hensels_lemma (by rw [hFd1]; linarith [hF1] : ‖F.eval 1‖ < ‖F.derivative.eval 1‖ ^ 2)
  let cQ : ℚ_[5] := c
  have hc0 : c * (1 + 25 * c) ^ 2 = 1 := sub_eq_zero.mp (by simpa [hF_eval c] using hc_root)
  have hcQ_eq : cQ * (1 + 25 * cQ) ^ 2 = 1 := by
    simpa [cQ, show ((25 : ℤ_[5]) : ℚ_[5]) = 25 by norm_cast] using
      congrArg (PadicInt.Coe.ringHom (p := 5)) hc0
  have hcQ_close : ‖cQ - 1‖ < (5 : ℝ) ^ (-(1 : ℝ) / ((5 : ℝ) - 1)) := by
    have hfactor : c - 1 = -(25 * c ^ 2 * (2 + 25 * c)) := by linear_combination hc0
    have hcle : ‖c - 1‖ ≤ 1 / 25 := by
      rw [hfactor, norm_neg, norm_mul, norm_mul, h25z, norm_pow]
      calc (1 / 25 : ℝ) * ‖c‖ ^ 2 * ‖2 + 25 * c‖ ≤ (1 / 25 : ℝ) * 1 ^ 2 * 1 := by
            gcongr
            · exact PadicInt.norm_le_one _
            · exact PadicInt.norm_le_one _
        _ = 1 / 25 := by norm_num
    exact lt_of_le_of_lt (show ‖cQ - 1‖ ≤ 1 / 25 from hcle) h5_rpow
  let z := rawBoundaryOfScalar (fun _ : Group.InvolutionFreeProduct (Fin 3) ↦ cQ)
  have hz_gibbs : IsPadicGibbsField G lam z :=
    isPadicGibbsField_iff.mpr ⟨hlam_gibbs, fun _ ↦ isPadicGibbsSeq_iff.mpr fun i ↦ by
      rw [mem_padicGibbsDisc_iff]
      rcases i with _ | _
      · simpa [z, rawBoundaryOfScalar] using Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) _
      · simpa [z, rawBoundaryOfScalar] using hcQ_close⟩
  have hlam_nu0 : lam 0 * nu 0 = 1 := by simp [lam, nu, inv_mul_cancel₀ h1m25_ne]
  have htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0) :=
    (isPadicProbMeasure_iff.mp hnu_prob).1.tendsto_cofinite_zero.congr'
      (Filter.eventually_cofinite.mpr ((Set.finite_singleton 0).subset fun i hi ↦ by
        by_contra h0i
        have hi0 : i ≠ 0 := fun he ↦ h0i (by simp [he])
        exact hi (by simp [lam, nu, hi0])))
  let hz_bdd := bddAbove_rawBoundaryOfScalar (fun _ : Group.InvolutionFreeProduct (Fin 3) ↦ cQ)
  have htheta : hcSum (effectiveActivity lam nu htend) = 25 := by
    rw [hcSum_def]
    have hgeom : HasSum (fun i : ℕ ↦ (25 : ℚ_[5]) ^ i) (1 - 25 : ℚ_[5])⁻¹ :=
      hasSum_geometric_of_norm_lt_one (by rw [h25_norm]; norm_num)
    have hsum : HasSum (fun i : ℕ ↦ (1 - 25 : ℚ_[5]) * (25 : ℚ_[5]) ^ (i + 1)) 25 := by
      convert (hgeom.mul_left (25 : ℚ_[5])).mul_left (1 - 25 : ℚ_[5]) using 1
      · funext i; ring
      · field_simp [h1m25_ne]
    simpa [effectiveActivity_apply, lam, nu] using hsum.tsum_eq
  have h1p25c_ne : (1 + 25 * cQ : ℚ_[5]) ≠ 0 := fun h ↦ by
    rw [h] at hcQ_eq; norm_num at hcQ_eq
  have heff_sum : ∀ x,
      hcSum (effectiveBoundaryField lam nu z htend hz_bdd x) = 25 * cQ := fun x ↦ by
    rw [effectiveBoundaryField_rawBoundaryOfScalar, hcSum_smul, htheta, mul_comm]
  have hcomp : IsCompatibleBoundaryField G 1 (effectiveActivity lam nu htend)
      (effectiveBoundaryField lam nu z htend hz_bdd) :=
    isCompatibleBoundaryField_iff.mpr fun x hx ↦
      ⟨fun y _ ↦ by rw [heff_sum y]; exact h1p25c_ne, by
        rw [finprod_directSuccessors_const hG hx (c := (1 + 25 * cQ)⁻¹)
            (fun y _ ↦ by rw [heff_sum y]), inv_pow]
        have hinv : ((1 + 25 * cQ) ^ 2)⁻¹ = cQ := (eq_inv_of_mul_eq_one_left hcQ_eq).symm
        rw [hinv, effectiveBoundaryField_rawBoundaryOfScalar]⟩
  have hti : IsTranslationInvariantField (effectiveBoundaryField lam nu z htend hz_bdd) :=
    isTranslationInvariantField_iff.mpr fun _ _ ↦ by
      ext i; simp [z, rawBoundaryOfScalar]
  have hZ1_ne : finiteVolumePartitionFunction hG 1 1 lam nu z ≠ 0 :=
    finiteVolumePartitionFunction_one_ti_ne_zero hG 1 lam nu z htend hz_bdd hlam_nu0
      (rawBoundaryOfScalar_zero _) hti hcomp (by rw [htheta]; norm_num)
  have hcons : IsConsistentGibbsFamily hG 1 lam nu z :=
    (isConsistentGibbsFamily_iff_isCompatibleBoundaryField hG 1 lam nu z htend hz_bdd hlam_nu0
      (rawBoundaryOfScalar_zero _) hZ1_ne).mpr hcomp
  let μ := kolmogorovCylinderMeasure hG 1 lam nu z htend hz_bdd hcons
  exact ⟨lam, nu, z, μ, hnu_prob, hnu_ne, hz_gibbs, hlam_nu0, rawBoundaryOfScalar_zero _, hcons,
    ⟨z, htend, hz_bdd, fun _ _ ↦ rfl, rawBoundaryOfScalar_zero _, hcons,
      fun _ hn σ₀ ↦ kolmogorovCylinderMeasure_ballCylinder _ _ _ _ _ _ _ _ hn σ₀⟩⟩

end GeneralizedPadicGibbsMeasures

end Papers.arxiv_2207_04379
