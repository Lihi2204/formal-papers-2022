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
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2207_04379.CayleyTree
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Papers.arxiv_2207_04379.PadicPrelims
/-!
# $p$-adic Gibbs Disc & Effective-Field Nonexistence (§4.1, Definition 1)

This module formalizes Definition 1 (`padicGibbsDisc`, `IsPadicGibbsSeq`,
`IsPadicGibbsSequence`, `IsPadicGibbsField`) and the effective-equation nonexistence lemmas
(`not_exists_compatible_padicGibbsField_seq`, `not_isPadicGibbsSequence`,
`not_exists_isPadicGibbsField`) from §4.1 of `arXiv:2207.04379v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2207_04379.padicGibbsDisc`, `Papers.arxiv_2207_04379.IsPadicGibbsSeq`,
  `Papers.arxiv_2207_04379.IsPadicGibbsSequence`,
  `Papers.arxiv_2207_04379.IsPadicGibbsField`,
  `Papers.arxiv_2207_04379.exists_isPadicGibbsField`,
  `Papers.arxiv_2207_04379.not_isPadicGibbsSeq_of_summable`,
  `Papers.arxiv_2207_04379.not_exists_compatible_padicGibbsField_seq`,
  `Papers.arxiv_2207_04379.not_isPadicGibbsSequence`,
  `Papers.arxiv_2207_04379.not_exists_isPadicGibbsField`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`), §4.1, Definition 1 and lines 569–582:
  `padicGibbsDisc`, `IsPadicGibbsSeq`, `IsPadicGibbsSequence`, `IsPadicGibbsField`,
  `exists_isPadicGibbsField`, `not_isPadicGibbsSeq_of_summable`,
  `not_exists_compatible_padicGibbsField_seq`, `not_isPadicGibbsSequence`,
  `not_exists_isPadicGibbsField`. (The refutation of Theorem 9 for eq. (4.1) itself appears in
  `GibbsMeasures.lean` as `exists_consistent_padicGibbsDistribution_involutionCayleyTree_two`.)
-/

public section

namespace Papers.arxiv_2207_04379

open Filter Topology
open scoped ZeroAtInfty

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

@[grind =]
theorem isPadicGibbsSeq_iff {p : ℕ} [Fact p.Prime] {u : ℕ → ℚ_[p]} :
    IsPadicGibbsSeq u ↔ ∀ i : ℕ, u i ∈ padicGibbsDisc p := by rfl

/-- A null sequence $u \in C_0(\mathbb{N}, \mathbb{Q}_p)$ is a $p$-adic Gibbs sequence if every
coordinate $u_i$ lies in $\mathcal{E}_p$. -/
def IsPadicGibbsSequence {p : ℕ} [Fact p.Prime] (u : C₀(ℕ, ℚ_[p])) : Prop :=
  ∀ i : ℕ, u i ∈ padicGibbsDisc p

/-- Definitional unfolding of `IsPadicGibbsSequence`. -/
theorem isPadicGibbsSequence_def {p : ℕ} [Fact p.Prime] (u : C₀(ℕ, ℚ_[p])) :
    IsPadicGibbsSequence u ↔ ∀ i : ℕ, u i ∈ padicGibbsDisc p := by rfl

@[grind =]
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

@[grind =]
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

/-- Effective-field counterpart to Theorem 9: on a Cayley tree of order $k$ with root $x_0$, no
$p$-adic Gibbs boundary field $(\lambda, z)$ taking values in $\mathcal{E}_p$ can satisfy the
summable effective compatibility equation (eq. (4.3)) on admissible configurations. Unlike
Theorem 9's claim for eq. (4.1), eq. (4.3) absorbs $\nu(i)$ into the effective coordinates,
forcing summability of $z_y$ directly. -/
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

end Papers.arxiv_2207_04379
