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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2207_04379.FiniteVolumeGibbs

import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
/-!
# $p$-adic Gibbs Measures: Nonexistence (Theorem 9) & Generalized Gibbs Reductions (§4.1–§4.3)

This module formalizes Definition 1, Theorem 9, and the
translation-invariant and $G_2^{(2)}$-periodic generalized $p$-adic Gibbs boundary-field
reductions of §4.1–§4.3 of `arXiv:2207.04379v1` on Cayley trees `IsCayleyTree`, building on
`FiniteVolumeGibbs` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2207_04379.padicGibbsDisc`, `Papers.arxiv_2207_04379.IsPadicGibbsSeq`,
  `Papers.arxiv_2207_04379.IsPadicGibbsSequence`,
  `Papers.arxiv_2207_04379.IsPadicGibbsField`,
  `Papers.arxiv_2207_04379.exists_isPadicGibbsField`,
  `Papers.arxiv_2207_04379.not_isPadicGibbsSeq_of_summable`,
  `Papers.arxiv_2207_04379.not_exists_compatible_padicGibbsField_seq`,
  `Papers.arxiv_2207_04379.not_isPadicGibbsSequence`,
  `Papers.arxiv_2207_04379.not_exists_isPadicGibbsField`,
  `Papers.arxiv_2207_04379.not_exists_compatible_isPadicGibbsField`.
- `Papers.arxiv_2207_04379.IsTranslationInvariantField`,
  `Papers.arxiv_2207_04379.translationInvariantCompatibleEquivFixedPoint`,
  `Papers.arxiv_2207_04379.natCard_translationInvariantCompatible_eq_fixedPointSet`,
  `Papers.arxiv_2207_04379.IsTwoPeriodicBipartiteField`,
  `Papers.arxiv_2207_04379.isTwoPeriodicBipartiteField_involutionCayleyTree_iff`,
  `Papers.arxiv_2207_04379.natCard_evenParityPeriodicCompatible_eq_twoPeriodicCompatible`,
  `Papers.arxiv_2207_04379.twoPeriodicCompatibleEquivTwoPeriodicPoint`,
  `Papers.arxiv_2207_04379.natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet`,
  `Papers.arxiv_2207_04379.involutionCayleyTree_two_zero_witness`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`):
  - §4.1, Definition 1 and Theorem 9 (`\label{existence}`, lines 549–582):
    `padicGibbsDisc`, `IsPadicGibbsSeq`, `IsPadicGibbsSequence`, `IsPadicGibbsField`,
    `exists_isPadicGibbsField`, `not_isPadicGibbsSeq_of_summable`,
    `not_exists_compatible_padicGibbsField_seq`, `not_isPadicGibbsSequence`,
    `not_exists_isPadicGibbsField`, `not_exists_compatible_isPadicGibbsField`.
  - §4.2–§4.3, `\label{comp.2}` (lines 583–608): `IsTranslationInvariantField`,
    `translationInvariantCompatibleEquivFixedPoint`,
    `natCard_translationInvariantCompatible_eq_fixedPointSet`, `IsTwoPeriodicBipartiteField`,
    `isTwoPeriodicBipartiteField_involutionCayleyTree_iff`,
    `natCard_evenParityPeriodicCompatible_eq_twoPeriodicCompatible`,
    `twoPeriodicCompatibleEquivTwoPeriodicPoint`,
    `natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet`, `involutionCayleyTree_two_zero_witness`.

## Source formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_04379

open Filter Topology
open scoped ZeroAtInfty


section PadicGibbsNonexistence

/-- The open $p$-adic Gibbs disc $\mathcal{E}_p = \{a \in \mathbb{Q}_p \mid |a - 1|_p <
p^{-1/(p - 1)}\}$. -/
def padicGibbsDisc (p : ℕ) [Fact p.Prime] : Set ℚ_[p] :=
  {a : ℚ_[p] | ‖a - 1‖ < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))}

/-- Definitional unfolding of `padicGibbsDisc`. -/
theorem padicGibbsDisc_def (p : ℕ) [Fact p.Prime] :
    padicGibbsDisc p = {a : ℚ_[p] | ‖a - 1‖ < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))} := by rfl

@[simp, grind =]
theorem mem_padicGibbsDisc_iff {p : ℕ} [Fact p.Prime] {a : ℚ_[p]} :
    a ∈ padicGibbsDisc p ↔ ‖a - 1‖ < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by rfl

/-- A sequence $u : \mathbb{N} \to \mathbb{Q}_p$ is a $p$-adic Gibbs sequence if every coordinate
$u_i$ lies in $\mathcal{E}_p$. -/
def IsPadicGibbsSeq {p : ℕ} [Fact p.Prime] (u : ℕ → ℚ_[p]) : Prop :=
  ∀ i : ℕ, u i ∈ padicGibbsDisc p

/-- Definitional unfolding of `IsPadicGibbsSeq`. -/
theorem isPadicGibbsSeq_def {p : ℕ} [Fact p.Prime] (u : ℕ → ℚ_[p]) :
    IsPadicGibbsSeq u ↔ ∀ i : ℕ, u i ∈ padicGibbsDisc p := by rfl

@[simp, grind =]
theorem isPadicGibbsSeq_iff {p : ℕ} [Fact p.Prime] {u : ℕ → ℚ_[p]} :
    IsPadicGibbsSeq u ↔ ∀ i : ℕ, u i ∈ padicGibbsDisc p := by rfl

/-- A null sequence $u \in C_0(\mathbb{N}, \mathbb{Q}_p)$ is a $p$-adic Gibbs sequence if every
coordinate $u_i$ lies in $\mathcal{E}_p$. -/
def IsPadicGibbsSequence {p : ℕ} [Fact p.Prime] (u : C₀(ℕ, ℚ_[p])) : Prop :=
  ∀ i : ℕ, u i ∈ padicGibbsDisc p

/-- Definitional unfolding of `IsPadicGibbsSequence`. -/
theorem isPadicGibbsSequence_def {p : ℕ} [Fact p.Prime] (u : C₀(ℕ, ℚ_[p])) :
    IsPadicGibbsSequence u ↔ ∀ i : ℕ, u i ∈ padicGibbsDisc p := by rfl

@[simp, grind =]
theorem isPadicGibbsSequence_iff {p : ℕ} [Fact p.Prime] {u : C₀(ℕ, ℚ_[p])} :
    IsPadicGibbsSequence u ↔ ∀ i : ℕ, u i ∈ padicGibbsDisc p := by rfl

/-- A pair $(\lambda, z)$ of sequences defines a $p$-adic Gibbs boundary field (Definition 1) if
$\lambda_i \in \mathcal{E}_p$ and $z_{i, x} \in \mathcal{E}_p$ for all
$i \in \mathbb{N}$ and $x \in V$. -/
def IsPadicGibbsField {V : Type*} (_G : SimpleGraph V) {p : ℕ} [Fact p.Prime]
    (lam : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p]) : Prop :=
  IsPadicGibbsSeq lam ∧ ∀ x : V, IsPadicGibbsSeq (z x)

/-- Definitional unfolding of `IsPadicGibbsField`. -/
theorem isPadicGibbsField_def {V : Type*} (G : SimpleGraph V) {p : ℕ} [Fact p.Prime]
    (lam : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p]) :
    IsPadicGibbsField G lam z ↔
      IsPadicGibbsSeq lam ∧ ∀ x : V, IsPadicGibbsSeq (z x) := by rfl

@[simp, grind =]
theorem isPadicGibbsField_iff {V : Type*} {G : SimpleGraph V} {p : ℕ} [Fact p.Prime]
    {lam : ℕ → ℚ_[p]} {z : V → ℕ → ℚ_[p]} :
    IsPadicGibbsField G lam z ↔
      IsPadicGibbsSeq lam ∧ ∀ x : V, IsPadicGibbsSeq (z x) := by rfl

/-- Non-vacuity witness for Definition 1: the constant-one sequences
$\lambda_i = 1$ and $z_{i, x} = 1$ satisfy `IsPadicGibbsField` on any graph $G$. -/
theorem exists_isPadicGibbsField {V : Type*} (G : SimpleGraph V) (p : ℕ) [hp : Fact p.Prime] :
    IsPadicGibbsField G (fun _ : ℕ ↦ (1 : ℚ_[p])) (fun (_ : V) (_ : ℕ) ↦ (1 : ℚ_[p])) := by
  have h1 : (1 : ℚ_[p]) ∈ padicGibbsDisc p := by
    rw [mem_padicGibbsDisc_iff, sub_self, norm_zero]
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    exact Real.rpow_pos_of_pos hp_pos _
  exact isPadicGibbsField_iff.mpr ⟨fun _ ↦ h1, fun _ _ ↦ h1⟩

private lemma not_isPadicGibbsSeq_of_tendsto_cofinite_zero {p : ℕ} [hp : Fact p.Prime]
    {u : ℕ → ℚ_[p]} (hu_lim : Tendsto u cofinite (𝓝 0)) :
    ¬IsPadicGibbsSeq u := by
  intro hu
  have hlim := Metric.tendsto_nhds.mp hu_lim 1 zero_lt_one
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim
  have hnorm_lt : ‖u N‖ < 1 := by
    simpa [dist_zero_right] using hN N le_rfl
  have hne : ‖u N‖ ≠ ‖(1 : ℚ_[p])‖ := by
    rw [norm_one]
    exact hnorm_lt.ne
  have hsub_one : ‖u N - 1‖ = 1 := by
    rw [norm_sub_eq_max_of_ne hne, norm_one, max_eq_right hnorm_lt.le]
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hexp_neg : -(1 : ℝ) / ((p : ℝ) - 1) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hp_gt)
  have hrpow_lt : (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp_gt hexp_neg
  have hmem := hu N
  rw [mem_padicGibbsDisc_iff, hsub_one] at hmem
  exact lt_irrefl (1 : ℝ) (hmem.trans hrpow_lt)

/-- No unconditionally summable sequence $u : \mathbb{N} \to \mathbb{Q}_p$ can have all
coordinates in $\mathcal{E}_p$: summability forces $u_i \to 0$, so eventually $|u_i - 1|_p = 1 >
p^{-1/(p-1)}$. -/
theorem not_isPadicGibbsSeq_of_summable {p : ℕ} [Fact p.Prime] {u : ℕ → ℚ_[p]}
    (hu : Summable u) :
    ¬IsPadicGibbsSeq u :=
  not_isPadicGibbsSeq_of_tendsto_cofinite_zero
    ((NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero u).mp hu)

/-- Theorem 9 for general sequences: on a Cayley tree of order $k$ with
root $x_0$, no $p$-adic Gibbs boundary field $(\lambda, z)$ with values in $\mathcal{E}_p$ can
satisfy the summable compatibility equation `\eqref{comp1}` on admissible configurations. -/
theorem not_exists_compatible_padicGibbsField_seq {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam : ℕ → ℚ_[p]) :
    ¬∃ z : V → ℕ → ℚ_[p],
      IsPadicGibbsField G lam z ∧
        ∀ x : V, x ≠ x₀ →
          (∀ y ∈ directSuccessors G x₀ x, Summable (z y) ∧ 1 + ∑' j, z y j ≠ 0) ∧
            ∀ i : ℕ, z x i = lam i * ∏ᶠ y ∈ directSuccessors G x₀ x, (1 + ∑' j, z y j)⁻¹ := by
  rintro ⟨z, hz, hcomp⟩
  obtain ⟨x₁, hd1⟩ := exists_dist_eq_one_of_isCayleyTree hG x₀
  have hx₁_ne : x₁ ≠ x₀ := by
    rintro rfl
    simp at hd1
  have hpos : 0 < (directSuccessors G x₀ x₁).ncard := by
    rw [ncard_directSuccessors_of_ne hG hx₁_ne]
    exact (isCayleyTree_iff.mp hG).1
  obtain ⟨y₁, hy₁⟩ := (Set.ncard_pos (finite_directSuccessors G x₀ x₁)).mp hpos
  exact not_isPadicGibbsSeq_of_summable ((hcomp x₁ hx₁_ne).1 y₁ hy₁).1
    ((isPadicGibbsField_iff.mp hz).2 y₁)

/-- No null sequence $u \in C_0(\mathbb{N}, \mathbb{Q}_p)$ can have all coordinates in
$\mathcal{E}_p$: since $u_i \to 0$ as $i \to \infty$, eventually $|u_i|_p < 1$ and hence
$|u_i - 1|_p = 1 > p^{-1/(p - 1)}$. -/
theorem not_isPadicGibbsSequence {p : ℕ} [Fact p.Prime] (u : C₀(ℕ, ℚ_[p])) :
    ¬IsPadicGibbsSequence u :=
  fun hu ↦ not_isPadicGibbsSeq_of_tendsto_cofinite_zero u.tendsto_cofinite hu

/-- On any nonempty vertex set $V$, there is no null-sequence $p$-adic Gibbs boundary field on
admissible configurations of the countable-spin Hard-Core model. -/
theorem not_exists_isPadicGibbsField {V : Type*} [Nonempty V] (G : SimpleGraph V) {p : ℕ}
    [Fact p.Prime] (lam : C₀(ℕ, ℚ_[p])) :
    ¬∃ z : V → C₀(ℕ, ℚ_[p]), IsPadicGibbsField G lam (fun x ↦ z x) := by
  rintro ⟨z, hz⟩
  exact not_isPadicGibbsSequence (z (Classical.arbitrary V))
    ((isPadicGibbsField_iff.mp hz).2 (Classical.arbitrary V))

/-- On a Cayley tree of order $k$ with root $x_0$, there exists no compatible null-sequence
$p$-adic Gibbs boundary field $(\lambda, z)$ taking values in $\mathcal{E}_p$. -/
theorem not_exists_compatible_isPadicGibbsField {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime] (lam : C₀(ℕ, ℚ_[p])) :
    ¬∃ z : V → C₀(ℕ, ℚ_[p]),
      IsPadicGibbsField G lam (fun x ↦ z x) ∧ IsCompatibleBoundaryField G x₀ lam z := by
  rintro ⟨z, hz, -⟩
  obtain ⟨x₁, _⟩ := exists_dist_eq_one_of_isCayleyTree hG x₀
  exact not_isPadicGibbsSequence (z x₁) ((isPadicGibbsField_iff.mp hz).2 x₁)

end PadicGibbsNonexistence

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

@[simp, grind =]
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

@[simp, grind =]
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

end Papers.arxiv_2207_04379
