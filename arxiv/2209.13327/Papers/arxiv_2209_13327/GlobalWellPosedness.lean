/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, Chengxia Lei, "Lotka-Volterra
   competition models on finite graphs", arXiv:2209.13327, https://arxiv.org/abs/2209.13327.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13327.Defs

import Papers.arxiv_2209_13327.DirichletAndWholeLogistic
import Papers.arxiv_2209_13327.GlobalParabolic
import Papers.arxiv_2209_13327.MaximumPrinciple
import Papers.arxiv_2209_13327.MonotoneMethods
import Papers.arxiv_2209_13327.SingleSpecies

/-!
# Global Well-Posedness, Positivity, and Upper Asymptotics of Graph Lotka–Volterra Systems

This module establishes mixed quasimonotonicity and local Lipschitz bounds for the two-species
Lotka–Volterra competition nonlinearity, global-in-time existence, uniqueness, uniform bounds,
and strict positivity of solutions on finite connected weighted graphs with Neumann or Dirichlet
boundary conditions and without boundary, and asymptotic upper bounds via single-species logistic
comparison.

## Main declarations

- **Nonlinearity properties**: `lvReaction_mixedQuasimonotone`, `lvReaction_lipschitzOn`.
- **Boundary-value well-posedness and positivity**: `lvBoundarySol_nonneg`,
  `existsUnique_lvBoundarySol`, `lvBoundarySol_pos_neumann`, `lvBoundarySol_pos_dirichlet`.
- **Whole-graph well-posedness and positivity**: `lvWholeSol_nonneg`, `existsUnique_lvWholeSol`,
  `lvWholeSol_pos`.
- **Single-species logistic upper bounds**: `eventually_lvBoundarySol_lt_add`,
  `eventually_lvWholeSol_lt_add`.

## Source correspondence

Corresponds to `sy1019.tex` (`arXiv:2209.13327`):
- Section 1 (`Theorem \ref{1.1}`, `Theorem \ref{1a}`, lines 182–188, 256–258).
- Section 4.1 (`Theorem \ref{1.1}` proof, lines 700–711).
- Section 4.2 (`\eqref{431}`, `\eqref{2}`, `\eqref{20220922-3}`, `\eqref{20220924-4}`,
  lines 716–742).
- Section 4.4 (`Theorem \ref{1a}` proof, `\eqref{4}`, `\eqref{22}`, `\eqref{20220924-7}`,
  lines 1230–1260).

## Formalization notes

In `Theorem \ref{1.1}` (`sy1019.tex`, lines 182–188,
`arXiv:2209.13327v4`), `existsUnique_lvBoundarySol` includes the `t = 0` boundary compatibility
condition `B u_0 = B v_0 = 0` on `\partial \Omega` (witnessed by
`counterexample_dirichlet_without_compat`). Additionally, as shown by
`counterexample_dirichlet_boundary_only_support`, under Dirichlet boundary conditions `u_0 = 0` on
`\partial \Omega` ensures that `u_0 \not\equiv 0` on `\bar{\Omega}` implies nontriviality on the
interior `\Omega` (needed for positive long-time convergence in `Theorem \ref{m1}`).
-/

public section

namespace Papers.arxiv_2209_13327

open Filter Set
open scoped Topology BigOperators

/-! ### Private Helpers -/

section Helpers

private lemma isTimeC1On_of_isTimeC1Ici {α : Type*} {S : Set α} {T : ℝ}
    {u : α → ℝ → ℝ} (hreg : IsTimeC1Ici S u) :
    IsTimeC1On S T u := by
  refine ⟨fun x ↦ (hreg.1 x).mono Icc_subset_Ici_self, ?_⟩
  obtain ⟨u', hu'c, hu'd⟩ := hreg.2
  refine ⟨u', fun x hx ↦ (hu'c x hx).mono Ioc_subset_Ioi_self,
    fun x hx t ht ↦ (hu'd x hx t ht.1).hasDerivWithinAt⟩

private lemma exists_bound_on_Icc {α : Type*} [Finite α] [Nonempty α] {T : ℝ} (hT : 0 ≤ T)
    {u : α → ℝ → ℝ} (hcont : ∀ x : α, ContinuousOn (u x) (Icc 0 T)) :
    ∃ M > 0, ∀ x : α, ∀ t ∈ Icc 0 T, |u x t| ≤ M := by
  have := Fintype.ofFinite α
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
  choose C hC using fun x : α ↦ isCompact_Icc.exists_bound_of_continuousOn (hcont x)
  refine ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty C),
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun x t ht ↦ ?_⟩
  exact (hC x t ht).trans ((Finset.le_sup' C (Finset.mem_univ x)).trans (le_max_right 1 _))

private lemma exists_extended_Icc_bounds {α : Type*} [Finite α] [Nonempty α] {T : ℝ} (hT : 0 ≤ T)
    {u₁ v₁ : α → ℝ → ℝ} (hu₁ : ∀ x : α, ContinuousOn (u₁ x) (Ici 0))
    (hv₁ : ∀ x : α, ContinuousOn (v₁ x) (Ici 0)) {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    ∃ M₁' M₂' : ℝ, 0 < M₁' ∧ 0 < M₂' ∧ M₁ ≤ M₁' ∧ M₂ ≤ M₂' ∧
      ∀ y : α, ∀ τ ∈ Icc 0 T, |u₁ y τ| ≤ M₁' ∧ |v₁ y τ| ≤ M₂' := by
  obtain ⟨B₁, _, hB₁⟩ := exists_bound_on_Icc hT (fun y ↦ (hu₁ y).mono Icc_subset_Ici_self)
  obtain ⟨B₂, _, hB₂⟩ := exists_bound_on_Icc hT (fun y ↦ (hv₁ y).mono Icc_subset_Ici_self)
  refine ⟨max M₁ B₁, max M₂ B₂, lt_of_lt_of_le hM₁ (le_max_left _ _),
    lt_of_lt_of_le hM₂ (le_max_left _ _), le_max_left _ _, le_max_left _ _,
    fun y τ hτ ↦ ⟨(hB₁ y τ hτ).trans (le_max_right _ _), (hB₂ y τ hτ).trans (le_max_right _ _)⟩⟩

private lemma lvReaction_continuousOn {α : Type*} (p : LVParams) (k : Fin 2) (x : α) :
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) ↦ lvReaction p k x q.1 q.2) (Ici 0 ×ˢ Set.univ) := by
  simp only [lvReaction_def]; split_ifs <;> fun_prop

private lemma lv_coeff_bound (p : LVParams) {Bu Bv u v : ℝ}
    (hBu_pos : 0 < Bu) (hBv_pos : 0 < Bv) (hu : |u| ≤ Bu) (hv : |v| ≤ Bv) :
    |p.b₁ * u + p.c₁ * v - p.a₁| ≤
      (p.b₁ + p.b₂) * Bu + (p.c₁ + p.c₂) * Bv + p.a₁ + p.a₂ + 1 ∧
    |p.b₂ * u + p.c₂ * v - p.a₂| ≤
      (p.b₁ + p.b₂) * Bu + (p.c₁ + p.c₂) * Bv + p.a₁ + p.a₂ + 1 := by
  refine ⟨?_, ?_⟩
  · have hu_le : p.b₁ * |u| ≤ p.b₁ * Bu := mul_le_mul_of_nonneg_left hu p.hb₁.le
    have hv_le : p.c₁ * |v| ≤ p.c₁ * Bv := mul_le_mul_of_nonneg_left hv p.hc₁.le
    have h3 : 0 ≤ p.b₂ * Bu := mul_nonneg p.hb₂.le hBu_pos.le
    have h4 : 0 ≤ p.c₂ * Bv := mul_nonneg p.hc₂.le hBv_pos.le
    have h1 := abs_sub (p.b₁ * u + p.c₁ * v) p.a₁
    have h2 := abs_add_le (p.b₁ * u) (p.c₁ * v)
    rw [abs_mul, abs_mul, abs_of_pos p.hb₁, abs_of_pos p.hc₁] at h2
    rw [abs_of_pos p.ha₁] at h1
    linarith [p.ha₂]
  · have hu_le : p.b₂ * |u| ≤ p.b₂ * Bu := mul_le_mul_of_nonneg_left hu p.hb₂.le
    have hv_le : p.c₂ * |v| ≤ p.c₂ * Bv := mul_le_mul_of_nonneg_left hv p.hc₂.le
    have h3 : 0 ≤ p.b₁ * Bu := mul_nonneg p.hb₁.le hBu_pos.le
    have h4 : 0 ≤ p.c₁ * Bv := mul_nonneg p.hc₁.le hBv_pos.le
    have h1 := abs_sub (p.b₂ * u + p.c₂ * v) p.a₂
    have h2 := abs_add_le (p.b₂ * u) (p.c₂ * v)
    rw [abs_mul, abs_mul, abs_of_pos p.hb₂, abs_of_pos p.hc₂] at h2
    rw [abs_of_pos p.ha₂] at h1
    linarith [p.ha₁]

private lemma logistic_diff_lipschitz {a β M u v : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hu0 : 0 ≤ u) (huM : u ≤ M) (hv0 : 0 ≤ v) (hvM : v ≤ M) :
    |u * (a - β * u) - v * (a - β * v)| ≤ (a + 2 * β * M) * |u - v| := by
  have hfact : u * (a - β * u) - v * (a - β * v) = (a - β * (u + v)) * (u - v) := by ring
  rw [hfact, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 : |a - β * (u + v)| ≤ a + β * (u + v) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg ha, abs_of_nonneg (mul_nonneg hβ (add_nonneg hu0 hv0))]
  exact h1.trans (by nlinarith)

private lemma uniform_eventually_lt_of_tendsto {α : Type*} [Finite α] [Nonempty α]
    {u v U V : α → ℝ → ℝ} {L₁ L₂ b₁ b₂ : ℝ}
    (huU : ∀ x : α, ∀ t ≥ 0, u x t ≤ U x t) (hvV : ∀ x : α, ∀ t ≥ 0, v x t ≤ V x t)
    (hU_lim : ∀ x : α, Tendsto (U x) atTop (𝓝 L₁))
    (hV_lim : ∀ x : α, Tendsto (V x) atTop (𝓝 L₂))
    (hb₁ : L₁ < b₁) (hb₂ : L₂ < b₂) :
    ∃ t₀ ≥ 0, ∀ x : α, ∀ t ≥ t₀, u x t < b₁ ∧ v x t < b₂ := by
  have := Fintype.ofFinite α
  choose T₁ hT₁ using fun x : α ↦ eventually_atTop.mp ((hU_lim x).eventually (gt_mem_nhds hb₁))
  choose T₂ hT₂ using fun x : α ↦ eventually_atTop.mp ((hV_lim x).eventually (gt_mem_nhds hb₂))
  let t₀ : ℝ := max 0 (max (Finset.univ.sup' Finset.univ_nonempty T₁)
    (Finset.univ.sup' Finset.univ_nonempty T₂))
  have ht₀_nn : 0 ≤ t₀ := le_max_left _ _
  refine ⟨t₀, ht₀_nn, fun x t ht ↦ ⟨(huU x t (ht₀_nn.trans ht)).trans_lt (hT₁ x t ?_),
    (hvV x t (ht₀_nn.trans ht)).trans_lt (hT₂ x t ?_)⟩⟩
  · exact ((Finset.le_sup' T₁ (Finset.mem_univ x)).trans (le_max_left _ _)).trans
      ((le_max_right _ _).trans ht)
  · exact ((Finset.le_sup' T₂ (Finset.mem_univ x)).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans ht)

end Helpers

/-! ### Mixed Quasimonotonicity and Local Lipschitz Property of `lvReaction` -/

section ReactionProperties

/-- The two-species Lotka–Volterra competition reaction field is quasimonotone nonincreasing on
any order interval `⟨W, Z⟩` with `W ≥ 0`. -/
theorem lvReaction_mixedQuasimonotone {V : Type*} (S : Set V) (I : Set ℝ) (p : LVParams)
    {W Z : Fin 2 → V → ℝ → ℝ} (hW : ∀ k x t, 0 ≤ W k x t) :
    IsMixedQuasimonotone S I (fun k x t z ↦ lvReaction p k x t z) (fun _ ↦ ∅) W Z := by
  refine ⟨fun _ ↦ Finset.notMem_empty _, ?_⟩
  intro k x _ t _ u v hu hv j hdiff huv
  refine ⟨fun hj ↦ False.elim (Finset.notMem_empty _ hj), ?_⟩
  rintro ⟨hjk, _⟩
  fin_cases k <;> fin_cases j
  · exact absurd rfl hjk
  · have h0 : u 0 = v 0 := hdiff 0 (by decide)
    have hu0 : 0 ≤ u 0 := (hW 0 x t).trans (hu 0).1
    change u 1 ≤ v 1 at huv
    change lvReaction p 0 x t v ≤ lvReaction p 0 x t u
    simp only [lvReaction_zero, ← h0]
    have hprod : p.c₁ * u 1 ≤ p.c₁ * v 1 := mul_le_mul_of_nonneg_left huv p.hc₁.le
    nlinarith
  · have h1 : u 1 = v 1 := hdiff 1 (by decide)
    have hu1 : 0 ≤ u 1 := (hW 1 x t).trans (hu 1).1
    change u 0 ≤ v 0 at huv
    change lvReaction p 1 x t v ≤ lvReaction p 1 x t u
    simp only [lvReaction_one, ← h1]
    have hprod : p.b₂ * u 0 ≤ p.b₂ * v 0 := mul_le_mul_of_nonneg_left huv p.hb₂.le
    nlinarith
  · exact absurd rfl hjk

/-- The two-species Lotka–Volterra competition reaction field is Lipschitz on any nonnegative box
`0 ≤ z 0 ≤ B₁`, `0 ≤ z 1 ≤ B₂`. -/
theorem lvReaction_lipschitzOn {V : Type*} (S : Set V) (I : Set ℝ) (p : LVParams)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    ∃ M > 0, IsFieldLipschitzOn S I (fun k x t z ↦ lvReaction p k x t z)
      (fun _ _ _ ↦ 0) (fun k _ _ ↦ if k = 0 then B₁ else B₂) M := by
  have ha₁ := p.ha₁.le; have ha₂ := p.ha₂.le
  have hb₁ := p.hb₁.le; have hb₂ := p.hb₂.le
  have hc₁ := p.hc₁.le; have hc₂ := p.hc₂.le
  let M : ℝ := p.a₁ + p.a₂ + (2 * p.b₁ + 2 * p.b₂ + p.c₁) * B₁ +
    (2 * p.c₁ + 2 * p.c₂ + p.b₂) * B₂ + 1
  have hM : 0 < M := by positivity
  refine ⟨M, hM, hM, ?_⟩
  intro k x _ t _ u v hu hv
  have hu0 : 0 ≤ u 0 ∧ u 0 ≤ B₁ := by simpa using hu 0
  have hv0 : 0 ≤ v 0 ∧ v 0 ≤ B₁ := by simpa using hv 0
  have hu1 : 0 ≤ u 1 ∧ u 1 ≤ B₂ := by simpa using hu 1
  have hv1 : 0 ≤ v 1 ∧ v 1 ≤ B₂ := by simpa using hv 1
  rw [Fin.sum_univ_two]
  fin_cases k
  · change |lvReaction p 0 x t u - lvReaction p 0 x t v| ≤ M * (|u 0 - v 0| + |u 1 - v 1|)
    simp only [lvReaction_zero]
    have hsplit : u 0 * (p.a₁ - p.b₁ * u 0 - p.c₁ * u 1) -
        v 0 * (p.a₁ - p.b₁ * v 0 - p.c₁ * v 1) =
        (p.a₁ - p.b₁ * (u 0 + v 0) - p.c₁ * u 1) * (u 0 - v 0) -
        p.c₁ * v 0 * (u 1 - v 1) := by ring
    have hc1 : |p.a₁ - p.b₁ * (u 0 + v 0) - p.c₁ * u 1| ≤ M := by
      have h1 := abs_sub (p.a₁ - p.b₁ * (u 0 + v 0)) (p.c₁ * u 1)
      have h2 := abs_sub p.a₁ (p.b₁ * (u 0 + v 0))
      rw [abs_of_nonneg ha₁, abs_of_nonneg (mul_nonneg hb₁ (by linarith))] at h2
      rw [abs_of_nonneg (mul_nonneg hc₁ hu1.1)] at h1
      dsimp only [M]; nlinarith
    have hc2 : |p.c₁ * v 0| ≤ M := by
      rw [abs_of_nonneg (mul_nonneg hc₁ hv0.1)]
      have h1 : p.c₁ * v 0 ≤ p.c₁ * B₁ := mul_le_mul_of_nonneg_left hv0.2 hc₁
      have h2 : 0 ≤ (2 * p.b₁ + 2 * p.b₂) * B₁ := by positivity
      have h3 : 0 ≤ (2 * p.c₁ + 2 * p.c₂ + p.b₂) * B₂ := by positivity
      dsimp only [M]; linarith
    calc |u 0 * (p.a₁ - p.b₁ * u 0 - p.c₁ * u 1) - v 0 * (p.a₁ - p.b₁ * v 0 - p.c₁ * v 1)|
      _ = |(p.a₁ - p.b₁ * (u 0 + v 0) - p.c₁ * u 1) * (u 0 - v 0) -
            p.c₁ * v 0 * (u 1 - v 1)| := by rw [hsplit]
      _ ≤ |(p.a₁ - p.b₁ * (u 0 + v 0) - p.c₁ * u 1) * (u 0 - v 0)| +
            |p.c₁ * v 0 * (u 1 - v 1)| := abs_sub _ _
      _ = |p.a₁ - p.b₁ * (u 0 + v 0) - p.c₁ * u 1| * |u 0 - v 0| +
            |p.c₁ * v 0| * |u 1 - v 1| := by rw [abs_mul, abs_mul]
      _ ≤ M * |u 0 - v 0| + M * |u 1 - v 1| :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hc2 (abs_nonneg _))
      _ = M * (|u 0 - v 0| + |u 1 - v 1|) := by ring
  · change |lvReaction p 1 x t u - lvReaction p 1 x t v| ≤ M * (|u 0 - v 0| + |u 1 - v 1|)
    simp only [lvReaction_one]
    have hsplit : u 1 * (p.a₂ - p.b₂ * u 0 - p.c₂ * u 1) -
        v 1 * (p.a₂ - p.b₂ * v 0 - p.c₂ * v 1) =
        (p.a₂ - p.b₂ * u 0 - p.c₂ * (u 1 + v 1)) * (u 1 - v 1) -
        p.b₂ * v 1 * (u 0 - v 0) := by ring
    have hc1 : |p.a₂ - p.b₂ * u 0 - p.c₂ * (u 1 + v 1)| ≤ M := by
      have h1 := abs_sub (p.a₂ - p.b₂ * u 0) (p.c₂ * (u 1 + v 1))
      have h2 := abs_sub p.a₂ (p.b₂ * u 0)
      rw [abs_of_nonneg ha₂, abs_of_nonneg (mul_nonneg hb₂ hu0.1)] at h2
      rw [abs_of_nonneg (mul_nonneg hc₂ (by linarith))] at h1
      dsimp only [M]; nlinarith
    have hc2 : |p.b₂ * v 1| ≤ M := by
      rw [abs_of_nonneg (mul_nonneg hb₂ hv1.1)]
      have h1 : p.b₂ * v 1 ≤ p.b₂ * B₂ := mul_le_mul_of_nonneg_left hv1.2 hb₂
      have h2 : 0 ≤ (2 * p.b₁ + 2 * p.b₂ + p.c₁) * B₁ := by positivity
      have h3 : 0 ≤ (2 * p.c₁ + 2 * p.c₂) * B₂ := by positivity
      dsimp only [M]; linarith
    calc |u 1 * (p.a₂ - p.b₂ * u 0 - p.c₂ * u 1) - v 1 * (p.a₂ - p.b₂ * v 0 - p.c₂ * v 1)|
      _ = |(p.a₂ - p.b₂ * u 0 - p.c₂ * (u 1 + v 1)) * (u 1 - v 1) -
            p.b₂ * v 1 * (u 0 - v 0)| := by rw [hsplit]
      _ ≤ |(p.a₂ - p.b₂ * u 0 - p.c₂ * (u 1 + v 1)) * (u 1 - v 1)| +
            |p.b₂ * v 1 * (u 0 - v 0)| := abs_sub _ _
      _ = |p.a₂ - p.b₂ * u 0 - p.c₂ * (u 1 + v 1)| * |u 1 - v 1| +
            |p.b₂ * v 1| * |u 0 - v 0| := by rw [abs_mul, abs_mul]
      _ ≤ M * |u 1 - v 1| + M * |u 0 - v 0| :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hc2 (abs_nonneg _))
      _ = M * (|u 0 - v 0| + |u 1 - v 1|) := by ring

end ReactionProperties

/-! ### Coupled Constant Upper-Lower Solutions and Parabolic Reformulations -/

section CoupledBounds

private lemma lv_coupledUpperLowerBoundary {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) (bk : BoundaryKind)
    (hbk : bk = .neumannInt ∨ bk = .dirichlet) (p : LVParams)
    {u₀ v₀ : W → ℝ} {M₁ M₂ T : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hM₁_ge : p.a₁ / p.b₁ ≤ M₁) (hM₂_ge : p.a₂ / p.c₂ ≤ M₂)
    (hu₀ : ∀ x : W, 0 ≤ u₀ x ∧ u₀ x ≤ M₁) (hv₀ : ∀ x : W, 0 ≤ v₀ x ∧ v₀ x ≤ M₂) :
    IsCoupledUpperLowerBoundary D (fun _ ↦ bk) (fun k x t z ↦ lvReaction p k x t z)
      (fun _ ↦ ∅) (fun _ _ _ ↦ 0) (fun k x ↦ if k = 0 then u₀ x else v₀ x) T
      (fun k _ _ ↦ if k = 0 then M₁ else M₂) (fun _ _ _ ↦ 0) := by
  let uBar : Fin 2 → W → ℝ → ℝ := fun k _ _ ↦ if k = 0 then M₁ else M₂
  let uUnder : Fin 2 → W → ℝ → ℝ := fun _ _ _ ↦ 0
  have hmin : ∀ k x t, 0 ≤ min (uBar k x t) (uUnder k x t) := fun k x t ↦ by
    dsimp only [uBar, uUnder]; split_ifs <;> simp [hM₁, hM₂]
  refine ⟨lvReaction_mixedQuasimonotone (D.interior : Set W) (Ioc 0 T) p hmin,
    fun _ ↦ ⟨fun _ ↦ continuousOn_const, ⟨fun _ _ ↦ 0, fun _ _ ↦ continuousOn_const,
      fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _⟩⟩,
    fun _ ↦ ⟨fun _ ↦ continuousOn_const, ⟨fun _ _ ↦ 0, fun _ _ ↦ continuousOn_const,
      fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _⟩⟩,
    fun k ↦ ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun x _ t _ ↦ ?_⟩,
    fun k x _ t _ ↦ ?_, fun k x ↦ ?_⟩
  · refine ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _, ?_, ?_⟩
    · fin_cases k
      · change lvReaction p 0 x t (coupleVec (fun _ ↦ ∅) 0 (fun l ↦ uBar l x t)
            (fun l ↦ uUnder l x t)) ≤ parabolicBoundaryVal D 0 0 (fun y ↦ uBar 0 y t) x
        simp only [uBar, uUnder, parabolicBoundaryVal_apply, interiorLaplacian_apply, sub_self,
          zero_mul, Finset.sum_const_zero, mul_zero, lvReaction_zero, coupleVec_apply,
          Finset.notMem_empty, or_false, ↓reduceIte, one_ne_zero]
        have h1 : p.a₁ ≤ M₁ * p.b₁ := (div_le_iff₀ p.hb₁).mp hM₁_ge
        nlinarith
      · change lvReaction p 1 x t (coupleVec (fun _ ↦ ∅) 1 (fun l ↦ uBar l x t)
            (fun l ↦ uUnder l x t)) ≤ parabolicBoundaryVal D 1 0 (fun y ↦ uBar 1 y t) x
        simp only [uBar, uUnder, parabolicBoundaryVal_apply, interiorLaplacian_apply, sub_self,
          zero_mul, Finset.sum_const_zero, mul_zero, lvReaction_one, coupleVec_apply,
          Finset.notMem_empty, or_false, ↓reduceIte, zero_ne_one]
        split_ifs with h10
        · exact absurd h10 (by decide)
        · have h2 : p.a₂ ≤ M₂ * p.c₂ := (div_le_iff₀ p.hc₂).mp hM₂_ge
          nlinarith
    · fin_cases k
      · change parabolicBoundaryVal D 0 0 (fun y ↦ uUnder 0 y t) x ≤
          lvReaction p 0 x t (coupleVec (fun _ ↦ ∅) 0 (fun l ↦ uUnder l x t) (fun l ↦ uBar l x t))
        simp [uUnder, parabolicBoundaryVal_apply, interiorLaplacian_apply, lvReaction_zero]
      · change parabolicBoundaryVal D 1 0 (fun y ↦ uUnder 1 y t) x ≤
          lvReaction p 1 x t (coupleVec (fun _ ↦ ∅) 1 (fun l ↦ uUnder l x t) (fun l ↦ uBar l x t))
        simp [uUnder, parabolicBoundaryVal_apply, interiorLaplacian_apply, lvReaction_one]
  · refine ⟨?_, ?_⟩
    · rcases hbk with h | h
      · rw [boundaryOp_const_neumann D (Or.inl h)]
      · rw [boundaryOp_dirichlet D h]
    · rcases hbk with h | h
      · rw [boundaryOp_const_neumann D (Or.inl h)]
      · rw [boundaryOp_dirichlet D h]; dsimp only [uBar]; split_ifs <;> assumption
  · fin_cases k
    · simpa [uBar, uUnder] using hu₀ x
    · simpa [uBar, uUnder] using hv₀ x

private lemma lv_coupledUpperLowerWhole {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams)
    {u₀ v₀ : V → ℝ} {M₁ M₂ T : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hM₁_ge : p.a₁ / p.b₁ ≤ M₁) (hM₂_ge : p.a₂ / p.c₂ ≤ M₂)
    (hu₀ : ∀ x : V, 0 ≤ u₀ x ∧ u₀ x ≤ M₁) (hv₀ : ∀ x : V, 0 ≤ v₀ x ∧ v₀ x ≤ M₂) :
    IsCoupledUpperLowerWhole D (fun k x t z ↦ lvReaction p k x t z)
      (fun _ ↦ ∅) (fun k x ↦ if k = 0 then u₀ x else v₀ x) T
      (fun k _ _ ↦ if k = 0 then M₁ else M₂) (fun _ _ _ ↦ 0) := by
  let uBar : Fin 2 → V → ℝ → ℝ := fun k _ _ ↦ if k = 0 then M₁ else M₂
  let uUnder : Fin 2 → V → ℝ → ℝ := fun _ _ _ ↦ 0
  have hmin : ∀ k x t, 0 ≤ min (uBar k x t) (uUnder k x t) := fun k x t ↦ by
    dsimp only [uBar, uUnder]; split_ifs <;> simp [hM₁, hM₂]
  refine ⟨lvReaction_mixedQuasimonotone Set.univ (Ioc 0 T) p hmin,
    fun _ ↦ ⟨fun _ ↦ continuousOn_const, ⟨fun _ _ ↦ 0, fun _ _ ↦ continuousOn_const,
      fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _⟩⟩,
    fun _ ↦ ⟨fun _ ↦ continuousOn_const, ⟨fun _ _ ↦ 0, fun _ _ ↦ continuousOn_const,
      fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _⟩⟩,
    fun k ↦ ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun x t _ ↦ ?_⟩, fun k x ↦ ?_⟩
  · refine ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _, ?_, ?_⟩
    · fin_cases k
      · change lvReaction p 0 x t (coupleVec (fun _ ↦ ∅) 0 (fun l ↦ uBar l x t)
            (fun l ↦ uUnder l x t)) ≤ parabolicWholeVal D 0 0 (fun y ↦ uBar 0 y t) x
        simp only [uBar, uUnder, parabolicWholeVal_apply, wholeLaplacian_apply, sub_self,
          zero_mul, Finset.sum_const_zero, mul_zero, lvReaction_zero, coupleVec_apply,
          Finset.notMem_empty, or_false, ↓reduceIte, one_ne_zero]
        have h1 : p.a₁ ≤ M₁ * p.b₁ := (div_le_iff₀ p.hb₁).mp hM₁_ge
        nlinarith
      · change lvReaction p 1 x t (coupleVec (fun _ ↦ ∅) 1 (fun l ↦ uBar l x t)
            (fun l ↦ uUnder l x t)) ≤ parabolicWholeVal D 1 0 (fun y ↦ uBar 1 y t) x
        simp only [uBar, uUnder, parabolicWholeVal_apply, wholeLaplacian_apply, sub_self,
          zero_mul, Finset.sum_const_zero, mul_zero, lvReaction_one, coupleVec_apply,
          Finset.notMem_empty, or_false, ↓reduceIte, zero_ne_one]
        split_ifs with h10
        · exact absurd h10 (by decide)
        · have h2 : p.a₂ ≤ M₂ * p.c₂ := (div_le_iff₀ p.hc₂).mp hM₂_ge
          nlinarith
    · fin_cases k
      · change parabolicWholeVal D 0 0 (fun y ↦ uUnder 0 y t) x ≤
          lvReaction p 0 x t (coupleVec (fun _ ↦ ∅) 0 (fun l ↦ uUnder l x t) (fun l ↦ uBar l x t))
        simp [uUnder, parabolicWholeVal_apply, wholeLaplacian_apply, lvReaction_zero]
      · change parabolicWholeVal D 1 0 (fun y ↦ uUnder 1 y t) x ≤
          lvReaction p 1 x t (coupleVec (fun _ ↦ ∅) 1 (fun l ↦ uUnder l x t) (fun l ↦ uBar l x t))
        simp [uUnder, parabolicWholeVal_apply, wholeLaplacian_apply, lvReaction_one]
  · fin_cases k
    · simpa [uBar, uUnder] using hu₀ x
    · simpa [uBar, uUnder] using hv₀ x

private lemma isParabolicBoundarySol_of_lvBoundarySol {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) (bk : BoundaryKind) (p : LVParams)
    {u₀ v₀ : W → ℝ} {u₁ v₁ : W → ℝ → ℝ} (T : ℝ)
    (hsol : IsLVBoundarySol D bk p u₀ v₀ u₁ v₁) :
    IsParabolicBoundarySol D (fun _ ↦ bk) (fun k y τ z ↦ lvReaction p k y τ z)
      (fun _ _ _ ↦ 0) (fun k y ↦ if k = 0 then u₀ y else v₀ y) T
      (fun k y τ ↦ if k = 0 then u₁ y τ else v₁ y τ) := by
  refine ⟨fun k ↦ by
      fin_cases k <;>
        exact isTimeC1On_of_isTimeC1Ici (by first | exact hsol.1 | exact hsol.2.1),
    fun k ↦ ?_⟩
  fin_cases k
  · obtain ⟨u₁', hu₁'c, hu₁'d⟩ := hsol.1.2
    refine ⟨fun y τ ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ u₁ z τ) y +
        u₁ y τ * (p.a₁ - p.b₁ * u₁ y τ - p.c₁ * v₁ y τ),
      fun y hy ↦ ((hu₁'c y hy).mono Ioc_subset_Ioi_self).congr fun τ hτ ↦
        (hsol.2.2.1 y hy τ hτ.1).1.unique (hu₁'d y hy τ hτ.1),
      fun y hy τ hτ ↦ ⟨(hsol.2.2.1 y hy τ hτ.1).1.hasDerivWithinAt, by
        simp [parabolicBoundaryVal_apply, lvReaction_zero]⟩,
      fun y hy τ hτ ↦ (hsol.2.2.2.1 y hy τ hτ.1).1, fun y ↦ (hsol.2.2.2.2 y).1⟩
  · obtain ⟨v₁', hv₁'c, hv₁'d⟩ := hsol.2.1.2
    refine ⟨fun y τ ↦ D.diff 1 * interiorLaplacian D 1 (fun z ↦ v₁ z τ) y +
        v₁ y τ * (p.a₂ - p.b₂ * u₁ y τ - p.c₂ * v₁ y τ),
      fun y hy ↦ ((hv₁'c y hy).mono Ioc_subset_Ioi_self).congr fun τ hτ ↦
        (hsol.2.2.1 y hy τ hτ.1).2.unique (hv₁'d y hy τ hτ.1),
      fun y hy τ hτ ↦ ⟨(hsol.2.2.1 y hy τ hτ.1).2.hasDerivWithinAt, by
        simp [parabolicBoundaryVal_apply, lvReaction_one]⟩,
      fun y hy τ hτ ↦ (hsol.2.2.2.1 y hy τ hτ.1).2, fun y ↦ (hsol.2.2.2.2 y).2⟩

private lemma isParabolicBoundarySol_of_ici {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    (F : Fin m → W → ℝ → (Fin m → ℝ) → ℝ) (g : Fin m → W → ℝ → ℝ)
    (φ : Fin m → W → ℝ) (T : ℝ) {w : Fin m → W → ℝ → ℝ}
    (hw : IsParabolicBoundarySolIci D bk F g φ w) :
    IsParabolicBoundarySol D bk F g φ T w := by
  refine ⟨fun k ↦ isTimeC1On_of_isTimeC1Ici (hw.1 k), fun k ↦ ?_⟩
  obtain ⟨w', hw'c, hw'd⟩ := (hw.1 k).2
  refine ⟨fun y τ ↦ D.diff k * interiorLaplacian D k (fun z ↦ w k z τ) y +
      F k y τ (fun l ↦ w l y τ),
    fun y hy ↦ ((hw'c y hy).mono Ioc_subset_Ioi_self).congr fun τ hτ ↦
      (hw.2.1 k y hy τ hτ.1).unique (hw'd y hy τ hτ.1),
    fun y hy τ hτ ↦ ⟨(hw.2.1 k y hy τ hτ.1).hasDerivWithinAt, by
      simp [parabolicBoundaryVal_apply]⟩,
    fun y hy τ hτ ↦ hw.2.2.1 k y hy τ hτ.1, fun y ↦ hw.2.2.2 k y⟩

private lemma isParabolicWholeSol_of_lvWholeSol {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams)
    {u₀ v₀ : V → ℝ} {u₁ v₁ : V → ℝ → ℝ} (T : ℝ)
    (hsol : IsLVWholeSol D p u₀ v₀ u₁ v₁) :
    IsParabolicWholeSol D (fun k y τ z ↦ lvReaction p k y τ z)
      (fun k y ↦ if k = 0 then u₀ y else v₀ y) T
      (fun k y τ ↦ if k = 0 then u₁ y τ else v₁ y τ) := by
  refine ⟨fun k ↦ by
      fin_cases k <;>
        exact isTimeC1On_of_isTimeC1Ici (by first | exact hsol.1 | exact hsol.2.1),
    fun k ↦ ?_⟩
  fin_cases k
  · obtain ⟨u₁', hu₁'c, hu₁'d⟩ := hsol.1.2
    refine ⟨fun y τ ↦ D.diff 0 * wholeLaplacian D 0 (fun z ↦ u₁ z τ) y +
        u₁ y τ * (p.a₁ - p.b₁ * u₁ y τ - p.c₁ * v₁ y τ),
      fun y ↦ ((hu₁'c y (mem_univ y)).mono Ioc_subset_Ioi_self).congr fun τ hτ ↦
        (hsol.2.2.1 y τ hτ.1).1.unique (hu₁'d y (mem_univ y) τ hτ.1),
      fun y τ hτ ↦ ⟨(hsol.2.2.1 y τ hτ.1).1.hasDerivWithinAt, by
        simp [parabolicWholeVal_apply, lvReaction_zero]⟩,
      fun y ↦ (hsol.2.2.2 y).1⟩
  · obtain ⟨v₁', hv₁'c, hv₁'d⟩ := hsol.2.1.2
    refine ⟨fun y τ ↦ D.diff 1 * wholeLaplacian D 1 (fun z ↦ v₁ z τ) y +
        v₁ y τ * (p.a₂ - p.b₂ * u₁ y τ - p.c₂ * v₁ y τ),
      fun y ↦ ((hv₁'c y (mem_univ y)).mono Ioc_subset_Ioi_self).congr fun τ hτ ↦
        (hsol.2.2.1 y τ hτ.1).2.unique (hv₁'d y (mem_univ y) τ hτ.1),
      fun y τ hτ ↦ ⟨(hsol.2.2.1 y τ hτ.1).2.hasDerivWithinAt, by
        simp [parabolicWholeVal_apply, lvReaction_one]⟩,
      fun y ↦ (hsol.2.2.2 y).2⟩

private lemma isParabolicWholeSol_of_ici {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) (F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ)
    (φ : Fin m → V → ℝ) (T : ℝ) {w : Fin m → V → ℝ → ℝ}
    (hw : IsParabolicWholeSolIci D F φ w) :
    IsParabolicWholeSol D F φ T w := by
  refine ⟨fun k ↦ isTimeC1On_of_isTimeC1Ici (hw.1 k), fun k ↦ ?_⟩
  obtain ⟨w', hw'c, hw'd⟩ := (hw.1 k).2
  refine ⟨fun y τ ↦ D.diff k * wholeLaplacian D k (fun z ↦ w k z τ) y +
      F k y τ (fun l ↦ w l y τ),
    fun y ↦ ((hw'c y (mem_univ y)).mono Ioc_subset_Ioi_self).congr fun τ hτ ↦
      (hw.2.1 k y τ hτ.1).unique (hw'd y (mem_univ y) τ hτ.1),
    fun y τ hτ ↦ ⟨(hw.2.1 k y τ hτ.1).hasDerivWithinAt, by
      simp [parabolicWholeVal_apply]⟩,
    fun y ↦ hw.2.2 k y⟩

end CoupledBounds

/-! ### Global Well-Posedness and Positivity on Graphs with Boundary -/

section Helpers
private lemma lv_h_bdd_of_bounds {α : Type*} (S : Set α) (p : LVParams) {u v : α → ℝ → ℝ}
    {T Bu Bv : ℝ} (hBu_pos : 0 < Bu) (hBv_pos : 0 < Bv)
    (hBu : ∀ y : α, ∀ τ ∈ Icc 0 T, |u y τ| ≤ Bu)
    (hBv : ∀ y : α, ∀ τ ∈ Icc 0 T, |v y τ| ≤ Bv) :
    ∃ M₀ : ℝ, ∀ k l : Fin 2, ∀ y ∈ S, ∀ τ ∈ Ioc 0 T,
      |(fun k l y τ ↦
        if k = l then
          (if k = 0 then p.b₁ * u y τ + p.c₁ * v y τ - p.a₁
           else p.b₂ * u y τ + p.c₂ * v y τ - p.a₂)
        else 0) k l y τ| ≤ M₀ := by
  let M : ℝ := (p.b₁ + p.b₂) * Bu + (p.c₁ + p.c₂) * Bv + p.a₁ + p.a₂ + 1
  refine ⟨M, fun k l y _ τ hτ ↦ ?_⟩
  dsimp only
  split_ifs with hkl hk
  · exact (lv_coeff_bound p hBu_pos hBv_pos (hBu y τ (Ioc_subset_Icc_self hτ))
      (hBv y τ (Ioc_subset_Icc_self hτ))).1
  · exact (lv_coeff_bound p hBu_pos hBv_pos (hBu y τ (Ioc_subset_Icc_self hτ))
      (hBv y τ (Ioc_subset_Icc_self hτ))).2
  · simp only [abs_zero]
    dsimp only [M]
    have := p.ha₁.le; have := p.ha₂.le; have := p.hb₁.le; have := p.hb₂.le
    have := p.hc₁.le; have := p.hc₂.le
    positivity

end Helpers

section BoundaryWellPosedness

/-- Nonnegativity on `\bar{Ω} × [0, ∞)` of every solution to the boundary-value Lotka–Volterra
system with nonnegative initial data `u₀, v₀ ≥ 0`, proved via `weak_max_principle_boundary_ge`. -/
theorem lvBoundarySol_nonneg {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) (bk : BoundaryKind) (p : LVParams)
    {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D bk p u₀ v₀ u v)
    (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x) :
    ∀ x : W, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t := by
  obtain ⟨x_any, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  intro x t ht
  let T : ℝ := t + 1
  have hT : 0 < T := by linarith
  obtain ⟨Bu, hBu_pos, hBu⟩ :=
    exists_bound_on_Icc hT.le (fun y ↦ (hsol.1.1 y).mono Icc_subset_Ici_self)
  obtain ⟨Bv, hBv_pos, hBv⟩ :=
    exists_bound_on_Icc hT.le (fun y ↦ (hsol.2.1.1 y).mono Icc_subset_Ici_self)
  let h : Fin 2 → Fin 2 → W → ℝ → ℝ := fun k l y τ ↦
    if k = l then
      (if k = 0 then p.b₁ * u y τ + p.c₁ * v y τ - p.a₁
       else p.b₂ * u y τ + p.c₂ * v y τ - p.a₂)
    else 0
  have hbdd := lv_h_bdd_of_bounds (D.interior : Set W) p hBu_pos hBv_pos hBu hBv
  let w : Fin 2 → W → ℝ → ℝ := fun k y τ ↦ if k = 0 then u y τ else v y τ
  have hineq : ∀ k, ∃ u' : W → ℝ → ℝ, ∀ y ∈ D.interior, ∀ τ ∈ Ioc 0 T,
      HasDerivWithinAt (w k y) (u' y τ) (Icc 0 T) τ ∧
      0 ≤ parabolicBoundaryVal D k (u' y τ) (fun z ↦ w k z τ) y +
        ∑ l : Fin 2, h k l y τ * w l y τ := by
    intro k; fin_cases k
    · refine ⟨fun y τ ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ u z τ) y +
          u y τ * (p.a₁ - p.b₁ * u y τ - p.c₁ * v y τ), fun y hy τ hτ ↦ ?_⟩
      refine ⟨(hsol.2.2.1 y hy τ hτ.1).1.hasDerivWithinAt, ?_⟩
      change 0 ≤ parabolicBoundaryVal D 0 _ (fun z ↦ w 0 z τ) y + ∑ l : Fin 2, h 0 l y τ * w l y τ
      rw [Fin.sum_univ_two]; simp [w, h, parabolicBoundaryVal_apply]; linarith
    · refine ⟨fun y τ ↦ D.diff 1 * interiorLaplacian D 1 (fun z ↦ v z τ) y +
          v y τ * (p.a₂ - p.b₂ * u y τ - p.c₂ * v y τ), fun y hy τ hτ ↦ ?_⟩
      refine ⟨(hsol.2.2.1 y hy τ hτ.1).2.hasDerivWithinAt, ?_⟩
      change 0 ≤ parabolicBoundaryVal D 1 _ (fun z ↦ w 1 z τ) y + ∑ l : Fin 2, h 1 l y τ * w l y τ
      rw [Fin.sum_univ_two]; simp [w, h, parabolicBoundaryVal_apply]; linarith
  have hreg : ∀ k, IsTimeC1On (D.interior : Set W) T (w k) := fun k ↦ by
    fin_cases k <;> exact isTimeC1On_of_isTimeC1Ici (by first | exact hsol.1 | exact hsol.2.1)
  have hinit : ∀ k y, 0 ≤ w k y 0 := fun k y ↦ by
    fin_cases k
    · simpa [w, (hsol.2.2.2.2 y).1] using hu₀_nn y
    · simpa [w, (hsol.2.2.2.2 y).2] using hv₀_nn y
  have hbc : ∀ k, ∀ y ∉ D.interior, ∀ τ ∈ Icc 0 T,
      0 ≤ boundaryOp D (fun _ ↦ bk) k (fun z ↦ w k z τ) y := fun k y hy τ hτ ↦ by
    fin_cases k <;>
      [exact (hsol.2.2.2.1 y hy τ hτ.1).1.ge; exact (hsol.2.2.2.1 y hy τ hτ.1).2.ge]
  have hw := weak_max_principle_boundary_ge D (fun _ ↦ bk) hT hbdd
    (fun k l hkl _ _ _ _ ↦ by simp [hkl]) hreg hineq hinit hbc
  exact ⟨hw 0 x t ⟨ht, by linarith⟩, hw 1 x t ⟨ht, by linarith⟩⟩

/-- Global-in-time existence, unconditional uniqueness, nonnegativity, and uniform upper bounds for
the two-species Lotka–Volterra boundary-value problem under Neumann or Dirichlet boundary
conditions. -/
theorem existsUnique_lvBoundarySol {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) (bk : BoundaryKind)
    (hbk : bk = .neumannInt ∨ bk = .dirichlet) (p : LVParams)
    {u₀ v₀ : W → ℝ} (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x)
    (hcompat : ∀ x ∉ D.interior,
      boundaryOp D (fun _ ↦ bk) 0 u₀ x = 0 ∧ boundaryOp D (fun _ ↦ bk) 1 v₀ x = 0) :
    ∃ u v : W → ℝ → ℝ,
      IsLVBoundarySol D bk p u₀ v₀ u v ∧
      (∀ x : W, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      (∃ M₁ M₂ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧ ∀ x : W, ∀ t ≥ 0, u x t ≤ M₁ ∧ v x t ≤ M₂) ∧
      ∀ u₁ v₁ : W → ℝ → ℝ, IsLVBoundarySol D bk p u₀ v₀ u₁ v₁ →
        ∀ x : W, ∀ t ≥ 0, u₁ x t = u x t ∧ v₁ x t = v x t := by
  obtain ⟨x_any, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  let M₁ : ℝ := max (p.a₁ / p.b₁) (Finset.univ.sup' Finset.univ_nonempty u₀)
  let M₂ : ℝ := max (p.a₂ / p.c₂) (Finset.univ.sup' Finset.univ_nonempty v₀)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (div_pos p.ha₁ p.hb₁) (le_max_left _ _)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le (div_pos p.ha₂ p.hc₂) (le_max_left _ _)
  have hu₀_le : ∀ x : W, u₀ x ≤ M₁ := fun x ↦
    (Finset.le_sup' u₀ (Finset.mem_univ x)).trans (le_max_right _ _)
  have hv₀_le : ∀ x : W, v₀ x ≤ M₂ := fun x ↦
    (Finset.le_sup' v₀ (Finset.mem_univ x)).trans (le_max_right _ _)
  let uBar : Fin 2 → W → ℝ → ℝ := fun k _ _ ↦ if k = 0 then M₁ else M₂
  let uUnder : Fin 2 → W → ℝ → ℝ := fun _ _ _ ↦ 0
  have hmin : (fun k x t ↦ min (uBar k x t) (uUnder k x t)) = fun _ _ _ ↦ 0 := by
    ext k x t; dsimp only [uBar, uUnder]; split_ifs <;> simp [hM₁_pos.le, hM₂_pos.le]
  have hmax : (fun k x t ↦ max (uBar k x t) (uUnder k x t)) = uBar := by
    ext k x t; dsimp only [uBar, uUnder]; split_ifs <;> simp [hM₁_pos.le, hM₂_pos.le]
  obtain ⟨w, hw_sol, hw_ord, _⟩ := existsUnique_parabolic_boundary_global D (fun _ ↦ bk)
    (F := fun k x t z ↦ lvReaction p k x t z) (inc := fun _ ↦ ∅)
    (g := fun _ _ _ ↦ 0) (φ := fun k x ↦ if k = 0 then u₀ x else v₀ x)
    (uBar := uBar) (uUnder := uUnder)
    (fun _ _ ↦ lv_coupledUpperLowerBoundary D bk hbk p hM₁_pos.le hM₂_pos.le
      (le_max_left _ _) (le_max_left _ _)
      (fun x ↦ ⟨hu₀_nn x, hu₀_le x⟩) (fun x ↦ ⟨hv₀_nn x, hv₀_le x⟩))
    (fun T _ ↦ by
      rw [hmin, hmax]
      obtain ⟨L, _, hL⟩ := lvReaction_lipschitzOn (D.interior : Set W) (Ioc 0 T) p
        hM₁_pos.le hM₂_pos.le
      exact ⟨L, hL⟩)
    (fun k x _ ↦ lvReaction_continuousOn p k x)
    (fun _ _ ↦ continuousOn_const)
    (fun k x hx ↦ by fin_cases k <;> [exact (hcompat x hx).1; exact (hcompat x hx).2])
  refine ⟨w 0, w 1,
    ⟨hw_sol.1 0, hw_sol.1 1,
      fun x hx t ht ↦ ⟨by simpa [lvReaction_zero] using hw_sol.2.1 0 x hx t ht,
      by simpa [lvReaction_one] using hw_sol.2.1 1 x hx t ht⟩,
     fun x hx t ht ↦ ⟨hw_sol.2.2.1 0 x hx t ht, hw_sol.2.2.1 1 x hx t ht⟩,
     fun x ↦ ⟨hw_sol.2.2.2 0 x, hw_sol.2.2.2 1 x⟩⟩,
    fun x t ht ↦ ⟨(hw_ord 0 x t ht).1, (hw_ord 1 x t ht).1⟩,
    ⟨M₁, M₂, hM₁_pos, hM₂_pos, fun x t ht ↦ ⟨by simpa [uBar] using (hw_ord 0 x t ht).2,
      by simpa [uBar] using (hw_ord 1 x t ht).2⟩⟩, ?_⟩
  intro u₁ v₁ hsol₁ x t ht
  have hnn₁ := lvBoundarySol_nonneg D bk p hsol₁ hu₀_nn hv₀_nn
  let T : ℝ := t + 1
  have hT : 0 < T := by linarith
  obtain ⟨M₁', M₂', hM₁'_pos, hM₂'_pos, hM₁_le, hM₂_le, hB⟩ :=
    exists_extended_Icc_bounds hT.le hsol₁.1.1 hsol₁.2.1.1 hM₁_pos hM₂_pos
  let uBar' : Fin 2 → W → ℝ → ℝ := fun k _ _ ↦ if k = 0 then M₁' else M₂'
  have hmin' : (fun k y τ ↦ min (uBar' k y τ) (uUnder k y τ)) = fun _ _ _ ↦ 0 := by
    ext k y τ; dsimp only [uBar', uUnder]; split_ifs <;> simp [hM₁'_pos.le, hM₂'_pos.le]
  have hmax' : (fun k y τ ↦ max (uBar' k y τ) (uUnder k y τ)) = uBar' := by
    ext k y τ; dsimp only [uBar', uUnder]; split_ifs <;> simp [hM₁'_pos.le, hM₂'_pos.le]
  obtain ⟨L', _, hL'⟩ := lvReaction_lipschitzOn (D.interior : Set W) (Ioc 0 T) p
    hM₁'_pos.le hM₂'_pos.le
  obtain ⟨_, _, _, _, _, _, _, huniq⟩ := monotone_iterates_boundary D (fun _ ↦ bk) hT
    (lv_coupledUpperLowerBoundary D bk hbk p hM₁'_pos.le hM₂'_pos.le
      ((le_max_left _ _).trans hM₁_le) ((le_max_left _ _).trans hM₂_le)
      (fun y ↦ ⟨hu₀_nn y, (hu₀_le y).trans hM₁_le⟩)
      (fun y ↦ ⟨hv₀_nn y, (hv₀_le y).trans hM₂_le⟩))
    (by rw [hmin', hmax']; exact hL')
    (fun k y _ ↦ (lvReaction_continuousOn p k y).mono (prod_mono Icc_subset_Ici_self Subset.rfl))
    (fun _ _ ↦ continuousOn_const)
    (fun k y hy ↦ by fin_cases k <;> [exact (hcompat y hy).1; exact (hcompat y hy).2])
  let w₁ : Fin 2 → W → ℝ → ℝ := fun k y τ ↦ if k = 0 then u₁ y τ else v₁ y τ
  have hw₁_ord : ∀ k y, ∀ τ ∈ Icc 0 T, uUnder k y τ ≤ w₁ k y τ ∧ w₁ k y τ ≤ uBar' k y τ := by
    intro k y τ hτ; fin_cases k
    · exact ⟨(hnn₁ y τ hτ.1).1, ((le_abs_self _).trans (hB y τ hτ).1)⟩
    · exact ⟨(hnn₁ y τ hτ.1).2, ((le_abs_self _).trans (hB y τ hτ).2)⟩
  have hw_ord' : ∀ k y, ∀ τ ∈ Icc 0 T, uUnder k y τ ≤ w k y τ ∧ w k y τ ≤ uBar' k y τ := by
    intro k y τ hτ; fin_cases k
    · exact ⟨(hw_ord 0 y τ hτ.1).1,
        (show w 0 y τ ≤ M₁ by simpa [uBar] using (hw_ord 0 y τ hτ.1).2).trans hM₁_le⟩
    · exact ⟨(hw_ord 1 y τ hτ.1).1,
        (show w 1 y τ ≤ M₂ by simpa [uBar] using (hw_ord 1 y τ hτ.1).2).trans hM₂_le⟩
  exact ⟨(huniq w₁ (isParabolicBoundarySol_of_lvBoundarySol D bk p T hsol₁) hw₁_ord 0 x t
      ⟨ht, by linarith⟩).trans
      (huniq w (isParabolicBoundarySol_of_ici D (fun _ ↦ bk) _ _ _ T hw_sol) hw_ord' 0 x t
        ⟨ht, by linarith⟩).symm,
    (huniq w₁ (isParabolicBoundarySol_of_lvBoundarySol D bk p T hsol₁) hw₁_ord 1 x t
      ⟨ht, by linarith⟩).trans
      (huniq w (isParabolicBoundarySol_of_ici D (fun _ ↦ bk) _ _ _ T hw_sol) hw_ord' 1 x t
        ⟨ht, by linarith⟩).symm⟩

private lemma lvBoundarySol_pos_aux {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) (bk : BoundaryKind) (p : LVParams)
    {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D bk p u₀ v₀ u v)
    (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x)
    (hu₀_nt : ∃ x : W, u₀ x ≠ 0) (hv₀_nt : ∃ x : W, v₀ x ≠ 0) :
    ∀ x : W, ∀ t > 0,
      (bk = .dirichlet → x ∈ D.interior → 0 < u x t ∧ 0 < v x t) ∧
      (bk ≠ .dirichlet → 0 < u x t ∧ 0 < v x t) := by
  obtain ⟨x_any, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  intro x t ht
  obtain ⟨Bu, hBu_pos, hBu⟩ :=
    exists_bound_on_Icc ht.le (fun y ↦ (hsol.1.1 y).mono Icc_subset_Ici_self)
  obtain ⟨Bv, hBv_pos, hBv⟩ :=
    exists_bound_on_Icc ht.le (fun y ↦ (hsol.2.1.1 y).mono Icc_subset_Ici_self)
  let h : Fin 2 → Fin 2 → W → ℝ → ℝ := fun k l y τ ↦
    if k = l then
      (if k = 0 then p.b₁ * u y τ + p.c₁ * v y τ - p.a₁
       else p.b₂ * u y τ + p.c₂ * v y τ - p.a₂)
    else 0
  have hbdd := lv_h_bdd_of_bounds (D.interior : Set W) p hBu_pos hBv_pos hBu hBv
  let w : Fin 2 → W → ℝ → ℝ := fun k y τ ↦ if k = 0 then u y τ else v y τ
  have hineq : ∀ k, ∃ u' : W → ℝ → ℝ, ∀ y ∈ D.interior, ∀ τ ∈ Ioc 0 t,
      HasDerivWithinAt (w k y) (u' y τ) (Icc 0 t) τ ∧
      0 ≤ parabolicBoundaryVal D k (u' y τ) (fun z ↦ w k z τ) y +
        ∑ l : Fin 2, h k l y τ * w l y τ := by
    intro k; fin_cases k
    · refine ⟨fun y τ ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ u z τ) y +
          u y τ * (p.a₁ - p.b₁ * u y τ - p.c₁ * v y τ), fun y hy τ hτ ↦ ?_⟩
      refine ⟨(hsol.2.2.1 y hy τ hτ.1).1.hasDerivWithinAt, ?_⟩
      change 0 ≤ parabolicBoundaryVal D 0 _ (fun z ↦ w 0 z τ) y + ∑ l : Fin 2, h 0 l y τ * w l y τ
      rw [Fin.sum_univ_two]; simp [w, h, parabolicBoundaryVal_apply]; linarith
    · refine ⟨fun y τ ↦ D.diff 1 * interiorLaplacian D 1 (fun z ↦ v z τ) y +
          v y τ * (p.a₂ - p.b₂ * u y τ - p.c₂ * v y τ), fun y hy τ hτ ↦ ?_⟩
      refine ⟨(hsol.2.2.1 y hy τ hτ.1).2.hasDerivWithinAt, ?_⟩
      change 0 ≤ parabolicBoundaryVal D 1 _ (fun z ↦ w 1 z τ) y + ∑ l : Fin 2, h 1 l y τ * w l y τ
      rw [Fin.sum_univ_two]; simp [w, h, parabolicBoundaryVal_apply]; linarith
  have hreg : ∀ k, IsTimeC1On (D.interior : Set W) t (w k) := fun k ↦ by
    fin_cases k <;> exact isTimeC1On_of_isTimeC1Ici (by first | exact hsol.1 | exact hsol.2.1)
  have hinit : ∀ k y, 0 ≤ w k y 0 := fun k y ↦ by
    fin_cases k
    · simpa [w, (hsol.2.2.2.2 y).1] using hu₀_nn y
    · simpa [w, (hsol.2.2.2.2 y).2] using hv₀_nn y
  have hbc : ∀ k, ∀ y ∉ D.interior, ∀ τ ∈ Icc 0 t,
      0 ≤ boundaryOp D (fun _ ↦ bk) k (fun z ↦ w k z τ) y := fun k y hy τ hτ ↦ by
    fin_cases k <;>
      [exact (hsol.2.2.2.1 y hy τ hτ.1).1.ge; exact (hsol.2.2.2.1 y hy τ hτ.1).2.ge]
  obtain ⟨xu, hxu⟩ := hu₀_nt
  obtain ⟨xv, hxv⟩ := hv₀_nt
  have hstr0 := strong_max_principle_boundary_gt D (fun _ ↦ bk) ht hbdd
    (fun k l hkl _ _ _ _ ↦ by simp [hkl]) hreg hineq hinit hbc
    0 ⟨xu, by simpa [w, (hsol.2.2.2.2 xu).1] using hxu⟩ x t ⟨ht, le_rfl⟩
  have hstr1 := strong_max_principle_boundary_gt D (fun _ ↦ bk) ht hbdd
    (fun k l hkl _ _ _ _ ↦ by simp [hkl]) hreg hineq hinit hbc
    1 ⟨xv, by simpa [w, (hsol.2.2.2.2 xv).2] using hxv⟩ x t ⟨ht, le_rfl⟩
  exact ⟨fun hd hx ↦ ⟨hstr0.1 hd hx, hstr1.1 hd hx⟩,
    fun hnd ↦ ⟨hstr0.2 hnd, hstr1.2 hnd⟩⟩

/-- Strict positivity on `\bar{Ω} × (0, ∞)` of solutions to the Neumann Lotka–Volterra system
from nontrivial nonnegative initial data. -/
theorem lvBoundarySol_pos_neumann {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) {bk : BoundaryKind} (hbk : bk = .neumannInt)
    (p : LVParams) {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D bk p u₀ v₀ u v)
    (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x)
    (hu₀_nt : ∃ x : W, u₀ x ≠ 0) (hv₀_nt : ∃ x : W, v₀ x ≠ 0) :
    ∀ x : W, ∀ t > 0, 0 < u x t ∧ 0 < v x t := fun x t ht ↦
  (lvBoundarySol_pos_aux D bk p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt x t ht).2 (by simp [hbk])

/-- Strict positivity on `Ω × (0, ∞)` of solutions to the Dirichlet Lotka–Volterra system from
nontrivial nonnegative initial data. -/
theorem lvBoundarySol_pos_dirichlet {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) {bk : BoundaryKind} (hbk : bk = .dirichlet)
    (p : LVParams) {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D bk p u₀ v₀ u v)
    (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x)
    (hu₀_nt : ∃ x : W, u₀ x ≠ 0) (hv₀_nt : ∃ x : W, v₀ x ≠ 0) :
    ∀ x ∈ D.interior, ∀ t > 0, 0 < u x t ∧ 0 < v x t := fun x hx t ht ↦
  (lvBoundarySol_pos_aux D bk p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt x t ht).1 hbk hx

end BoundaryWellPosedness

/-! ### Global Well-Posedness and Positivity on Whole Graphs Without Boundary -/

section WholeWellPosedness

/-- Nonnegativity on `V × [0, ∞)` of every solution to the whole-graph Lotka–Volterra system
with nonnegative initial data `u₀, v₀ ≥ 0`, proved via `weak_max_principle_whole_ge`. -/
theorem lvWholeSol_nonneg {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams) {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (hsol : IsLVWholeSol D p u₀ v₀ u v)
    (hu₀_nn : ∀ x : V, 0 ≤ u₀ x) (hv₀_nn : ∀ x : V, 0 ≤ v₀ x) :
    ∀ x : V, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t := by
  obtain ⟨x_any⟩ := (D.connected 0).nonempty
  have : Nonempty V := ⟨x_any⟩
  intro x t ht
  let T : ℝ := t + 1
  have hT : 0 < T := by linarith
  obtain ⟨Bu, hBu_pos, hBu⟩ :=
    exists_bound_on_Icc hT.le (fun y ↦ (hsol.1.1 y).mono Icc_subset_Ici_self)
  obtain ⟨Bv, hBv_pos, hBv⟩ :=
    exists_bound_on_Icc hT.le (fun y ↦ (hsol.2.1.1 y).mono Icc_subset_Ici_self)
  let h : Fin 2 → Fin 2 → V → ℝ → ℝ := fun k l y τ ↦
    if k = l then
      (if k = 0 then p.b₁ * u y τ + p.c₁ * v y τ - p.a₁
       else p.b₂ * u y τ + p.c₂ * v y τ - p.a₂)
    else 0
  have hbdd : ∃ M₀ : ℝ, ∀ k l, ∀ y : V, ∀ τ ∈ Ioc 0 T, |h k l y τ| ≤ M₀ := by
    obtain ⟨M₀, hM₀⟩ := lv_h_bdd_of_bounds Set.univ p hBu_pos hBv_pos hBu hBv
    exact ⟨M₀, fun k l y τ hτ ↦ hM₀ k l y (mem_univ y) τ hτ⟩
  let w : Fin 2 → V → ℝ → ℝ := fun k y τ ↦ if k = 0 then u y τ else v y τ
  have hineq : ∀ k, ∃ u' : V → ℝ → ℝ, ∀ y : V, ∀ τ ∈ Ioc 0 T,
      HasDerivWithinAt (w k y) (u' y τ) (Icc 0 T) τ ∧
      0 ≤ parabolicWholeVal D k (u' y τ) (fun z ↦ w k z τ) y +
        ∑ l : Fin 2, h k l y τ * w l y τ := by
    intro k; fin_cases k
    · refine ⟨fun y τ ↦ D.diff 0 * wholeLaplacian D 0 (fun z ↦ u z τ) y +
          u y τ * (p.a₁ - p.b₁ * u y τ - p.c₁ * v y τ), fun y τ hτ ↦ ?_⟩
      refine ⟨(hsol.2.2.1 y τ hτ.1).1.hasDerivWithinAt, ?_⟩
      change 0 ≤ parabolicWholeVal D 0 _ (fun z ↦ w 0 z τ) y + ∑ l : Fin 2, h 0 l y τ * w l y τ
      rw [Fin.sum_univ_two]; simp [w, h, parabolicWholeVal_apply]; linarith
    · refine ⟨fun y τ ↦ D.diff 1 * wholeLaplacian D 1 (fun z ↦ v z τ) y +
          v y τ * (p.a₂ - p.b₂ * u y τ - p.c₂ * v y τ), fun y τ hτ ↦ ?_⟩
      refine ⟨(hsol.2.2.1 y τ hτ.1).2.hasDerivWithinAt, ?_⟩
      change 0 ≤ parabolicWholeVal D 1 _ (fun z ↦ w 1 z τ) y + ∑ l : Fin 2, h 1 l y τ * w l y τ
      rw [Fin.sum_univ_two]; simp [w, h, parabolicWholeVal_apply]; linarith
  have hreg : ∀ k, IsTimeC1On Set.univ T (w k) := fun k ↦ by
    fin_cases k <;> exact isTimeC1On_of_isTimeC1Ici (by first | exact hsol.1 | exact hsol.2.1)
  have hinit : ∀ k y, 0 ≤ w k y 0 := fun k y ↦ by
    fin_cases k
    · simpa [w, (hsol.2.2.2 y).1] using hu₀_nn y
    · simpa [w, (hsol.2.2.2 y).2] using hv₀_nn y
  have hw := weak_max_principle_whole_ge D hT hbdd
    (fun k l hkl _ _ _ ↦ by simp [h, hkl]) hreg hineq hinit
  exact ⟨hw 0 x t ⟨ht, by linarith⟩, hw 1 x t ⟨ht, by linarith⟩⟩

/-- Global-in-time existence, unconditional uniqueness, nonnegativity, and uniform upper bounds for
the two-species Lotka–Volterra competition problem on a finite connected graph without boundary. -/
theorem existsUnique_lvWholeSol {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams)
    {u₀ v₀ : V → ℝ} (hu₀_nn : ∀ x : V, 0 ≤ u₀ x) (hv₀_nn : ∀ x : V, 0 ≤ v₀ x) :
    ∃ u v : V → ℝ → ℝ,
      IsLVWholeSol D p u₀ v₀ u v ∧
      (∀ x : V, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      (∃ M₁ M₂ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧ ∀ x : V, ∀ t ≥ 0, u x t ≤ M₁ ∧ v x t ≤ M₂) ∧
      ∀ u₁ v₁ : V → ℝ → ℝ, IsLVWholeSol D p u₀ v₀ u₁ v₁ →
        ∀ x : V, ∀ t ≥ 0, u₁ x t = u x t ∧ v₁ x t = v x t := by
  obtain ⟨x_any⟩ := (D.connected 0).nonempty
  have : Nonempty V := ⟨x_any⟩
  let M₁ : ℝ := max (p.a₁ / p.b₁) (Finset.univ.sup' Finset.univ_nonempty u₀)
  let M₂ : ℝ := max (p.a₂ / p.c₂) (Finset.univ.sup' Finset.univ_nonempty v₀)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (div_pos p.ha₁ p.hb₁) (le_max_left _ _)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le (div_pos p.ha₂ p.hc₂) (le_max_left _ _)
  have hu₀_le : ∀ x : V, u₀ x ≤ M₁ := fun x ↦
    (Finset.le_sup' u₀ (Finset.mem_univ x)).trans (le_max_right _ _)
  have hv₀_le : ∀ x : V, v₀ x ≤ M₂ := fun x ↦
    (Finset.le_sup' v₀ (Finset.mem_univ x)).trans (le_max_right _ _)
  let uBar : Fin 2 → V → ℝ → ℝ := fun k _ _ ↦ if k = 0 then M₁ else M₂
  let uUnder : Fin 2 → V → ℝ → ℝ := fun _ _ _ ↦ 0
  have hmin : (fun k x t ↦ min (uBar k x t) (uUnder k x t)) = fun _ _ _ ↦ 0 := by
    ext k x t; dsimp only [uBar, uUnder]; split_ifs <;> simp [hM₁_pos.le, hM₂_pos.le]
  have hmax : (fun k x t ↦ max (uBar k x t) (uUnder k x t)) = uBar := by
    ext k x t; dsimp only [uBar, uUnder]; split_ifs <;> simp [hM₁_pos.le, hM₂_pos.le]
  obtain ⟨w, hw_sol, hw_ord, _⟩ := existsUnique_parabolic_whole_global D
    (F := fun k x t z ↦ lvReaction p k x t z) (inc := fun _ ↦ ∅)
    (φ := fun k x ↦ if k = 0 then u₀ x else v₀ x)
    (uBar := uBar) (uUnder := uUnder)
    (fun _ _ ↦ lv_coupledUpperLowerWhole D p hM₁_pos.le hM₂_pos.le
      (le_max_left _ _) (le_max_left _ _)
      (fun x ↦ ⟨hu₀_nn x, hu₀_le x⟩) (fun x ↦ ⟨hv₀_nn x, hv₀_le x⟩))
    (fun T _ ↦ by
      rw [hmin, hmax]
      obtain ⟨L, _, hL⟩ := lvReaction_lipschitzOn Set.univ (Ioc 0 T) p hM₁_pos.le hM₂_pos.le
      exact ⟨L, hL⟩)
    (fun k x ↦ lvReaction_continuousOn p k x)
  refine ⟨w 0, w 1,
    ⟨hw_sol.1 0, hw_sol.1 1, fun x t ht ↦ ⟨by simpa [lvReaction_zero] using hw_sol.2.1 0 x t ht,
      by simpa [lvReaction_one] using hw_sol.2.1 1 x t ht⟩,
     fun x ↦ ⟨hw_sol.2.2 0 x, hw_sol.2.2 1 x⟩⟩,
    fun x t ht ↦ ⟨(hw_ord 0 x t ht).1, (hw_ord 1 x t ht).1⟩,
    ⟨M₁, M₂, hM₁_pos, hM₂_pos, fun x t ht ↦ ⟨by simpa [uBar] using (hw_ord 0 x t ht).2,
      by simpa [uBar] using (hw_ord 1 x t ht).2⟩⟩, ?_⟩
  intro u₁ v₁ hsol₁ x t ht
  have hnn₁ := lvWholeSol_nonneg D p hsol₁ hu₀_nn hv₀_nn
  let T : ℝ := t + 1
  have hT : 0 < T := by linarith
  obtain ⟨M₁', M₂', hM₁'_pos, hM₂'_pos, hM₁_le, hM₂_le, hB⟩ :=
    exists_extended_Icc_bounds hT.le hsol₁.1.1 hsol₁.2.1.1 hM₁_pos hM₂_pos
  let uBar' : Fin 2 → V → ℝ → ℝ := fun k _ _ ↦ if k = 0 then M₁' else M₂'
  have hmin' : (fun k y τ ↦ min (uBar' k y τ) (uUnder k y τ)) = fun _ _ _ ↦ 0 := by
    ext k y τ; dsimp only [uBar', uUnder]; split_ifs <;> simp [hM₁'_pos.le, hM₂'_pos.le]
  have hmax' : (fun k y τ ↦ max (uBar' k y τ) (uUnder k y τ)) = uBar' := by
    ext k y τ; dsimp only [uBar', uUnder]; split_ifs <;> simp [hM₁'_pos.le, hM₂'_pos.le]
  obtain ⟨L', _, hL'⟩ := lvReaction_lipschitzOn Set.univ (Ioc 0 T) p hM₁'_pos.le hM₂'_pos.le
  obtain ⟨_, _, _, _, _, _, _, huniq⟩ := monotone_iterates_whole D hT
    (lv_coupledUpperLowerWhole D p hM₁'_pos.le hM₂'_pos.le
      ((le_max_left _ _).trans hM₁_le) ((le_max_left _ _).trans hM₂_le)
      (fun y ↦ ⟨hu₀_nn y, (hu₀_le y).trans hM₁_le⟩)
      (fun y ↦ ⟨hv₀_nn y, (hv₀_le y).trans hM₂_le⟩))
    (by rw [hmin', hmax']; exact hL')
    (fun k y ↦ (lvReaction_continuousOn p k y).mono (prod_mono Icc_subset_Ici_self Subset.rfl))
  let w₁ : Fin 2 → V → ℝ → ℝ := fun k y τ ↦ if k = 0 then u₁ y τ else v₁ y τ
  have hw₁_ord : ∀ k y, ∀ τ ∈ Icc 0 T, uUnder k y τ ≤ w₁ k y τ ∧ w₁ k y τ ≤ uBar' k y τ := by
    intro k y τ hτ; fin_cases k
    · exact ⟨(hnn₁ y τ hτ.1).1, ((le_abs_self _).trans (hB y τ hτ).1)⟩
    · exact ⟨(hnn₁ y τ hτ.1).2, ((le_abs_self _).trans (hB y τ hτ).2)⟩
  have hw_ord' : ∀ k y, ∀ τ ∈ Icc 0 T, uUnder k y τ ≤ w k y τ ∧ w k y τ ≤ uBar' k y τ := by
    intro k y τ hτ; fin_cases k
    · exact ⟨(hw_ord 0 y τ hτ.1).1,
        (show w 0 y τ ≤ M₁ by simpa [uBar] using (hw_ord 0 y τ hτ.1).2).trans hM₁_le⟩
    · exact ⟨(hw_ord 1 y τ hτ.1).1,
        (show w 1 y τ ≤ M₂ by simpa [uBar] using (hw_ord 1 y τ hτ.1).2).trans hM₂_le⟩
  exact ⟨(huniq w₁ (isParabolicWholeSol_of_lvWholeSol D p T hsol₁) hw₁_ord 0 x t
      ⟨ht, by linarith⟩).trans
      (huniq w (isParabolicWholeSol_of_ici D _ _ T hw_sol) hw_ord' 0 x t ⟨ht, by linarith⟩).symm,
    (huniq w₁ (isParabolicWholeSol_of_lvWholeSol D p T hsol₁) hw₁_ord 1 x t
      ⟨ht, by linarith⟩).trans
      (huniq w (isParabolicWholeSol_of_ici D _ _ T hw_sol) hw_ord' 1 x t ⟨ht, by linarith⟩).symm⟩

/-- Strict positivity on `V × (0, ∞)` of solutions to the whole-graph Lotka–Volterra system
from nontrivial nonnegative initial data. -/
theorem lvWholeSol_pos {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams) {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (hsol : IsLVWholeSol D p u₀ v₀ u v)
    (hu₀_nn : ∀ x : V, 0 ≤ u₀ x) (hv₀_nn : ∀ x : V, 0 ≤ v₀ x)
    (hu₀_nt : ∃ x : V, u₀ x ≠ 0) (hv₀_nt : ∃ x : V, v₀ x ≠ 0) :
    ∀ x : V, ∀ t > 0, 0 < u x t ∧ 0 < v x t := by
  obtain ⟨x_any⟩ := (D.connected 0).nonempty
  have : Nonempty V := ⟨x_any⟩
  intro x t ht
  obtain ⟨Bu, hBu_pos, hBu⟩ :=
    exists_bound_on_Icc ht.le (fun y ↦ (hsol.1.1 y).mono Icc_subset_Ici_self)
  obtain ⟨Bv, hBv_pos, hBv⟩ :=
    exists_bound_on_Icc ht.le (fun y ↦ (hsol.2.1.1 y).mono Icc_subset_Ici_self)
  let h : Fin 2 → Fin 2 → V → ℝ → ℝ := fun k l y τ ↦
    if k = l then
      (if k = 0 then p.b₁ * u y τ + p.c₁ * v y τ - p.a₁
       else p.b₂ * u y τ + p.c₂ * v y τ - p.a₂)
    else 0
  have hbdd : ∃ M₀ : ℝ, ∀ k l, ∀ y : V, ∀ τ ∈ Ioc 0 t, |h k l y τ| ≤ M₀ := by
    obtain ⟨M₀, hM₀⟩ := lv_h_bdd_of_bounds Set.univ p hBu_pos hBv_pos hBu hBv
    exact ⟨M₀, fun k l y τ hτ ↦ hM₀ k l y (mem_univ y) τ hτ⟩
  let w : Fin 2 → V → ℝ → ℝ := fun k y τ ↦ if k = 0 then u y τ else v y τ
  have hineq : ∀ k, ∃ u' : V → ℝ → ℝ, ∀ y : V, ∀ τ ∈ Ioc 0 t,
      HasDerivWithinAt (w k y) (u' y τ) (Icc 0 t) τ ∧
      0 ≤ parabolicWholeVal D k (u' y τ) (fun z ↦ w k z τ) y +
        ∑ l : Fin 2, h k l y τ * w l y τ := by
    intro k; fin_cases k
    · refine ⟨fun y τ ↦ D.diff 0 * wholeLaplacian D 0 (fun z ↦ u z τ) y +
          u y τ * (p.a₁ - p.b₁ * u y τ - p.c₁ * v y τ), fun y τ hτ ↦ ?_⟩
      refine ⟨(hsol.2.2.1 y τ hτ.1).1.hasDerivWithinAt, ?_⟩
      change 0 ≤ parabolicWholeVal D 0 _ (fun z ↦ w 0 z τ) y + ∑ l : Fin 2, h 0 l y τ * w l y τ
      rw [Fin.sum_univ_two]; simp [w, h, parabolicWholeVal_apply]; linarith
    · refine ⟨fun y τ ↦ D.diff 1 * wholeLaplacian D 1 (fun z ↦ v z τ) y +
          v y τ * (p.a₂ - p.b₂ * u y τ - p.c₂ * v y τ), fun y τ hτ ↦ ?_⟩
      refine ⟨(hsol.2.2.1 y τ hτ.1).2.hasDerivWithinAt, ?_⟩
      change 0 ≤ parabolicWholeVal D 1 _ (fun z ↦ w 1 z τ) y + ∑ l : Fin 2, h 1 l y τ * w l y τ
      rw [Fin.sum_univ_two]; simp [w, h, parabolicWholeVal_apply]; linarith
  have hreg : ∀ k, IsTimeC1On Set.univ t (w k) := fun k ↦ by
    fin_cases k <;> exact isTimeC1On_of_isTimeC1Ici (by first | exact hsol.1 | exact hsol.2.1)
  have hinit : ∀ k y, 0 ≤ w k y 0 := fun k y ↦ by
    fin_cases k
    · simpa [w, (hsol.2.2.2 y).1] using hu₀_nn y
    · simpa [w, (hsol.2.2.2 y).2] using hv₀_nn y
  obtain ⟨xu, hxu⟩ := hu₀_nt
  obtain ⟨xv, hxv⟩ := hv₀_nt
  exact ⟨strong_max_principle_whole_gt D ht hbdd (fun k l hkl _ _ _ ↦ by simp [h, hkl])
      hreg hineq hinit 0 ⟨xu, by simpa [w, (hsol.2.2.2 xu).1] using hxu⟩ x t ⟨ht, le_rfl⟩,
    strong_max_principle_whole_gt D ht hbdd (fun k l hkl _ _ _ ↦ by simp [h, hkl])
      hreg hineq hinit 1 ⟨xv, by simpa [w, (hsol.2.2.2 xv).2] using hxv⟩ x t ⟨ht, le_rfl⟩⟩

end WholeWellPosedness

/-! ### Uniform Asymptotic Upper Bounds via Single-Species Logistic Comparison -/

section LogisticUpperBounds

/-- Uniform eventual upper bound `u(x, t) < (a₁ + ε) / b₁` and `v(x, t) < (a₂ + ε) / c₂` on
`\bar{Ω}` for nontrivial nonnegative solutions of the Neumann Lotka–Volterra system. -/
theorem eventually_lvBoundarySol_lt_add {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) {bk : BoundaryKind} (hbk : bk = .neumannInt)
    (p : LVParams) {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D bk p u₀ v₀ u v)
    (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x)
    (hu₀_nt : ∃ x : W, u₀ x ≠ 0) (hv₀_nt : ∃ x : W, v₀ x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ ≥ 0, ∀ x : W, ∀ t ≥ t₀,
      u x t < (p.a₁ + ε) / p.b₁ ∧ v x t < (p.a₂ + ε) / p.c₂ := by
  have hnn := lvBoundarySol_nonneg D bk p hsol hu₀_nn hv₀_nn
  obtain ⟨x_any, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  have hu₀_bc : ∀ x ∉ D.interior, boundaryOp D (fun _ ↦ bk) 0 u₀ x = 0 := fun x hx ↦ by
    have heq : (fun y ↦ u y 0) = u₀ := funext fun y ↦ (hsol.2.2.2.2 y).1
    simpa [heq] using (hsol.2.2.2.1 x hx 0 (mem_Ici.mpr le_rfl)).1
  have hv₀_bc : ∀ x ∉ D.interior, boundaryOp D (fun _ ↦ bk) 1 v₀ x = 0 := fun x hx ↦ by
    have heq : (fun y ↦ v y 0) = v₀ := funext fun y ↦ (hsol.2.2.2.2 y).2
    simpa [heq] using (hsol.2.2.2.1 x hx 0 (mem_Ici.mpr le_rfl)).2
  obtain ⟨U, hU_sol, hU_nn, ⟨MU, _, hMU⟩, _⟩ :=
    existsUnique_neumannLogisticSol D (fun _ ↦ bk) 0 (Or.inl hbk) p.ha₁ p.hb₁ hu₀_nn hu₀_bc
  obtain ⟨V, hV_sol, hV_nn, ⟨MV, _, hMV⟩, _⟩ :=
    existsUnique_neumannLogisticSol D (fun _ ↦ bk) 1 (Or.inl hbk) p.ha₂ p.hc₂ hv₀_nn hv₀_bc
  obtain ⟨hU_reg, hU_pde, hU_bc, hU_0⟩ := isNeumannLogisticSol_iff.mp hU_sol
  obtain ⟨hV_reg, hV_pde, hV_bc, hV_0⟩ := isNeumannLogisticSol_iff.mp hV_sol
  have hu_le_U : ∀ x : W, ∀ t ≥ 0, u x t ≤ U x t :=
    scalar_comparison_boundary_Ici D (fun _ ↦ bk) 0 le_rfl
      (f := fun _ _ s ↦ s * (p.a₁ - p.b₁ * s)) (u_sub := u) (u_sup := U)
      (fun T hT ↦ by
        obtain ⟨Mu, _, hMu⟩ :=
          exists_bound_on_Icc hT.le (fun y ↦ (hsol.1.1 y).mono Icc_subset_Ici_self)
        refine ⟨p.a₁ + 2 * p.b₁ * max Mu MU, fun y _ τ hτ ↦
          logistic_diff_lipschitz p.ha₁.le p.hb₁.le (hnn y τ hτ.1.le).1
            (((le_abs_self _).trans (hMu y τ (Ioc_subset_Icc_self hτ))).trans (le_max_left _ _))
            (hU_nn y τ hτ.1.le) ((hMU y τ hτ.1.le).trans (le_max_right _ _))⟩)
      hsol.1 hU_reg
      ⟨fun y τ ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ u z τ) y +
          u y τ * (p.a₁ - p.b₁ * u y τ - p.c₁ * v y τ),
        fun y hy τ hτ ↦ ⟨(hsol.2.2.1 y hy τ hτ).1, by
          rw [parabolicBoundaryVal_apply]
          have h1 : 0 ≤ u y τ * (p.c₁ * v y τ) :=
            mul_nonneg (hnn y τ (mem_Ioi.mp hτ).le).1
              (mul_nonneg p.hc₁.le (hnn y τ (mem_Ioi.mp hτ).le).2)
          linarith⟩⟩
      ⟨fun y τ ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ U z τ) y +
          U y τ * (p.a₁ - p.b₁ * U y τ),
        fun y hy τ hτ ↦ ⟨hU_pde y hy τ hτ, by rw [parabolicBoundaryVal_apply]; linarith⟩⟩
      (fun z hz τ hτ ↦ by rw [(hsol.2.2.2.1 z hz τ hτ).1, hU_bc z hz τ hτ])
      (fun y ↦ by rw [(hsol.2.2.2.2 y).1, hU_0 y])
  have hv_le_V : ∀ x : W, ∀ t ≥ 0, v x t ≤ V x t :=
    scalar_comparison_boundary_Ici D (fun _ ↦ bk) 1 le_rfl
      (f := fun _ _ s ↦ s * (p.a₂ - p.c₂ * s)) (u_sub := v) (u_sup := V)
      (fun T hT ↦ by
        obtain ⟨Mv, _, hMv⟩ :=
          exists_bound_on_Icc hT.le (fun y ↦ (hsol.2.1.1 y).mono Icc_subset_Ici_self)
        refine ⟨p.a₂ + 2 * p.c₂ * max Mv MV, fun y _ τ hτ ↦
          logistic_diff_lipschitz p.ha₂.le p.hc₂.le (hnn y τ hτ.1.le).2
            (((le_abs_self _).trans (hMv y τ (Ioc_subset_Icc_self hτ))).trans (le_max_left _ _))
            (hV_nn y τ hτ.1.le) ((hMV y τ hτ.1.le).trans (le_max_right _ _))⟩)
      hsol.2.1 hV_reg
      ⟨fun y τ ↦ D.diff 1 * interiorLaplacian D 1 (fun z ↦ v z τ) y +
          v y τ * (p.a₂ - p.b₂ * u y τ - p.c₂ * v y τ),
        fun y hy τ hτ ↦ ⟨(hsol.2.2.1 y hy τ hτ).2, by
          rw [parabolicBoundaryVal_apply]
          have h1 : 0 ≤ v y τ * (p.b₂ * u y τ) :=
            mul_nonneg (hnn y τ (mem_Ioi.mp hτ).le).2
              (mul_nonneg p.hb₂.le (hnn y τ (mem_Ioi.mp hτ).le).1)
          linarith⟩⟩
      ⟨fun y τ ↦ D.diff 1 * interiorLaplacian D 1 (fun z ↦ V z τ) y +
          V y τ * (p.a₂ - p.c₂ * V y τ),
        fun y hy τ hτ ↦ ⟨hV_pde y hy τ hτ, by rw [parabolicBoundaryVal_apply]; linarith⟩⟩
      (fun z hz τ hτ ↦ by rw [(hsol.2.2.2.1 z hz τ hτ).2, hV_bc z hz τ hτ])
      (fun y ↦ by rw [(hsol.2.2.2.2 y).2, hV_0 y])
  exact uniform_eventually_lt_of_tendsto hu_le_U hv_le_V
    (tendsto_neumannLogisticSol_atTop D (fun _ ↦ bk) 0 (Or.inl hbk)
      p.ha₁ p.hb₁ hu₀_nn hu₀_nt hU_sol hU_nn)
    (tendsto_neumannLogisticSol_atTop D (fun _ ↦ bk) 1 (Or.inl hbk)
      p.ha₂ p.hc₂ hv₀_nn hv₀_nt hV_sol hV_nn)
    (div_lt_div_of_pos_right (lt_add_of_pos_right _ hε) p.hb₁)
    (div_lt_div_of_pos_right (lt_add_of_pos_right _ hε) p.hc₂)

/-- Uniform eventual upper bound `u(x, t) < (a₁ + ε) / b₁` and `v(x, t) < (a₂ + ε) / c₂` on `V`
for nontrivial nonnegative solutions of the whole-graph Lotka–Volterra system. -/
theorem eventually_lvWholeSol_lt_add {V : Type*} [Fintype V]
    (D : WholeGraphData V 2) (p : LVParams) {u₀ v₀ : V → ℝ} {u v : V → ℝ → ℝ}
    (hsol : IsLVWholeSol D p u₀ v₀ u v)
    (hu₀_nn : ∀ x : V, 0 ≤ u₀ x) (hv₀_nn : ∀ x : V, 0 ≤ v₀ x)
    (hu₀_nt : ∃ x : V, u₀ x ≠ 0) (hv₀_nt : ∃ x : V, v₀ x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ ≥ 0, ∀ x : V, ∀ t ≥ t₀,
      u x t < (p.a₁ + ε) / p.b₁ ∧ v x t < (p.a₂ + ε) / p.c₂ := by
  have hnn := lvWholeSol_nonneg D p hsol hu₀_nn hv₀_nn
  obtain ⟨x_any⟩ := (D.connected 0).nonempty
  have : Nonempty V := ⟨x_any⟩
  obtain ⟨U, hU_sol, hU_nn, ⟨MU, _, hMU⟩, _⟩ :=
    existsUnique_wholeLogisticSol D 0 p.ha₁ p.hb₁ hu₀_nn
  obtain ⟨Wsol, hW_sol, hW_nn, ⟨MW, _, hMW⟩, _⟩ :=
    existsUnique_wholeLogisticSol D 1 p.ha₂ p.hc₂ hv₀_nn
  obtain ⟨hU_reg, hU_pde, hU_0⟩ := isWholeLogisticSol_iff.mp hU_sol
  obtain ⟨hW_reg, hW_pde, hW_0⟩ := isWholeLogisticSol_iff.mp hW_sol
  have hu_le_U : ∀ x : V, ∀ t ≥ 0, u x t ≤ U x t :=
    scalar_comparison_whole_Ici D 0 le_rfl
      (f := fun _ _ s ↦ s * (p.a₁ - p.b₁ * s)) (u_sub := u) (u_sup := U)
      (fun T hT ↦ by
        obtain ⟨Mu, _, hMu⟩ :=
          exists_bound_on_Icc hT.le (fun y ↦ (hsol.1.1 y).mono Icc_subset_Ici_self)
        refine ⟨p.a₁ + 2 * p.b₁ * max Mu MU, fun y τ hτ ↦
          logistic_diff_lipschitz p.ha₁.le p.hb₁.le (hnn y τ hτ.1.le).1
            (((le_abs_self _).trans (hMu y τ (Ioc_subset_Icc_self hτ))).trans (le_max_left _ _))
            (hU_nn y τ hτ.1.le) ((hMU y τ hτ.1.le).trans (le_max_right _ _))⟩)
      hsol.1 hU_reg
      ⟨fun y τ ↦ D.diff 0 * wholeLaplacian D 0 (fun z ↦ u z τ) y +
          u y τ * (p.a₁ - p.b₁ * u y τ - p.c₁ * v y τ),
        fun y τ hτ ↦ ⟨(hsol.2.2.1 y τ hτ).1, by
          rw [parabolicWholeVal_apply]
          have h1 : 0 ≤ u y τ * (p.c₁ * v y τ) :=
            mul_nonneg (hnn y τ (mem_Ioi.mp hτ).le).1
              (mul_nonneg p.hc₁.le (hnn y τ (mem_Ioi.mp hτ).le).2)
          linarith⟩⟩
      ⟨fun y τ ↦ D.diff 0 * wholeLaplacian D 0 (fun z ↦ U z τ) y +
          U y τ * (p.a₁ - p.b₁ * U y τ),
        fun y τ hτ ↦ ⟨hU_pde y τ hτ, by rw [parabolicWholeVal_apply]; linarith⟩⟩
      (fun y ↦ by rw [(hsol.2.2.2 y).1, hU_0 y])
  have hv_le_W : ∀ x : V, ∀ t ≥ 0, v x t ≤ Wsol x t :=
    scalar_comparison_whole_Ici D 1 le_rfl
      (f := fun _ _ s ↦ s * (p.a₂ - p.c₂ * s)) (u_sub := v) (u_sup := Wsol)
      (fun T hT ↦ by
        obtain ⟨Mv, _, hMv⟩ :=
          exists_bound_on_Icc hT.le (fun y ↦ (hsol.2.1.1 y).mono Icc_subset_Ici_self)
        refine ⟨p.a₂ + 2 * p.c₂ * max Mv MW, fun y τ hτ ↦
          logistic_diff_lipschitz p.ha₂.le p.hc₂.le (hnn y τ hτ.1.le).2
            (((le_abs_self _).trans (hMv y τ (Ioc_subset_Icc_self hτ))).trans (le_max_left _ _))
            (hW_nn y τ hτ.1.le) ((hMW y τ hτ.1.le).trans (le_max_right _ _))⟩)
      hsol.2.1 hW_reg
      ⟨fun y τ ↦ D.diff 1 * wholeLaplacian D 1 (fun z ↦ v z τ) y +
          v y τ * (p.a₂ - p.b₂ * u y τ - p.c₂ * v y τ),
        fun y τ hτ ↦ ⟨(hsol.2.2.1 y τ hτ).2, by
          rw [parabolicWholeVal_apply]
          have h1 : 0 ≤ v y τ * (p.b₂ * u y τ) :=
            mul_nonneg (hnn y τ (mem_Ioi.mp hτ).le).2
              (mul_nonneg p.hb₂.le (hnn y τ (mem_Ioi.mp hτ).le).1)
          linarith⟩⟩
      ⟨fun y τ ↦ D.diff 1 * wholeLaplacian D 1 (fun z ↦ Wsol z τ) y +
          Wsol y τ * (p.a₂ - p.c₂ * Wsol y τ),
        fun y τ hτ ↦ ⟨hW_pde y τ hτ, by rw [parabolicWholeVal_apply]; linarith⟩⟩
      (fun y ↦ by rw [(hsol.2.2.2 y).2, hW_0 y])
  exact uniform_eventually_lt_of_tendsto hu_le_U hv_le_W
    (tendsto_wholeLogisticSol_atTop D 0 p.ha₁ p.hb₁ hu₀_nn hu₀_nt hU_sol hU_nn)
    (tendsto_wholeLogisticSol_atTop D 1 p.ha₂ p.hc₂ hv₀_nn hv₀_nt hW_sol hW_nn)
    (div_lt_div_of_pos_right (lt_add_of_pos_right _ hε) p.hb₁)
    (div_lt_div_of_pos_right (lt_add_of_pos_right _ hε) p.hc₂)

end LogisticUpperBounds

/-! ### Counterexamples Justifying Boundary Compatibility and Interior Nontriviality -/

section Counterexamples

/-- Concrete two-vertex Dirichlet graph `W = Fin 2` (`Ω = {0}`, `∂Ω = {1}`) for counterexamples. -/
noncomputable def twoVertexDirichletGraph : BoundaryGraphData (Fin 2) 2 :=
  let w : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x ≠ y then 1 else 0
  have hw : WeightedGraph.IsGraphWeight w := by
    rw [WeightedGraph.isGraphWeight_finite_iff]
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
    · fin_cases x <;> fin_cases y <;> norm_num [w]
    · fin_cases x <;> fin_cases y <;> norm_num [w]
    · fin_cases x <;> norm_num [w]
  { interior := {0}
    interior_nonempty := ⟨0, by decide⟩
    boundary_nonempty := ⟨1, by decide⟩
    weight := fun _ ↦ w
    meas := fun _ _ ↦ 1
    diff := fun _ ↦ 1
    isWeight := fun _ ↦ hw
    meas_pos := fun _ _ ↦ zero_lt_one
    diff_pos := fun _ ↦ zero_lt_one
    boundary_adj := fun _ z hz ↦ by
      fin_cases z
      · exact absurd (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))) hz
      · exact ⟨0, by decide, by norm_num [w]⟩
    interior_connected := fun _ ↦ by
      have : Nonempty ({0} : Finset (Fin 2)) := ⟨⟨0, by decide⟩⟩
      refine ⟨fun a b ↦ ?_⟩
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;> simp at ha hb ⊢ }

/-- **Counterexample to Dirichlet existence without `t = 0` compatibility
(`Theorem \ref{sx}` `sy1019.tex:584–590`, `Theorem \ref{1.1}` `sy1019.tex:182–188`)**:
under `C(\bar{Ω}_T)` and `u = 0` on `∂Ω × [0, T]`, if `u₀(z) ≠ 0` at a boundary vertex `z ∉ Ω`
(here `u₀ ≡ 1`, `v₀ ≡ 0`), no `IsLVBoundarySol` exists because `u(z, 0) = u₀(z) = 1` contradicts
`u(z, 0) = 0`. -/
theorem counterexample_dirichlet_without_compat :
    let p : LVParams := ⟨1, 1, 1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one,
      zero_lt_one, zero_lt_one, zero_lt_one⟩
    let u₀ : Fin 2 → ℝ := fun _ ↦ 1
    let v₀ : Fin 2 → ℝ := fun _ ↦ 0
    (∀ x, 0 ≤ u₀ x) ∧ (∀ x, 0 ≤ v₀ x) ∧
      ¬ ∃ u v : Fin 2 → ℝ → ℝ, IsLVBoundarySol twoVertexDirichletGraph .dirichlet p u₀ v₀ u v := by
  intro p u₀ v₀
  refine ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun ⟨u, v, hsol⟩ ↦ ?_⟩
  have h1out : (1 : Fin 2) ∉ twoVertexDirichletGraph.interior := by decide
  have hbc : boundaryOp twoVertexDirichletGraph (fun _ ↦ .dirichlet) 0 (fun y ↦ u y 0) 1 = 0 :=
    (hsol.2.2.2.1 1 h1out 0 (mem_Ici.mpr le_rfl)).1
  rw [boundaryOp_dirichlet _ rfl] at hbc
  have hinit : u 1 0 = u₀ 1 := (hsol.2.2.2.2 1).1
  linarith

/-- **Counterexample to boundary-supported `u₀` under Dirichlet conditions
(`Theorem \ref{m1}` `sy1019.tex:226–233`, Section 4.3 `sy1019.tex:1049–1051`)**:
if `u₀ ≥ 0` vanishes on the interior `Ω` and is nonzero only at a boundary vertex `z ∈ ∂Ω`
(here `u₀ 0 = 0`, `u₀ 1 = 1`), then `u₀ ≢ 0` on `\bar{Ω}` yet no Dirichlet solution
`IsLVBoundarySol` exists (and even for any interior Dirichlet ODE solution on `Ω`, `u ≡ 0` on `Ω`
converging to `s₁ > 0`). Thus `u₀ = 0` on `∂Ω` (`hu₀_bc`) is required in `Theorem \ref{m1}` so that
`∃ x, u₀ x ≠ 0` forces interior nontriviality. -/
theorem counterexample_dirichlet_boundary_only_support :
    let p : LVParams := ⟨2, 1, 1, 1, 1, 1, zero_lt_two, zero_lt_one, zero_lt_one,
      zero_lt_one, zero_lt_one, zero_lt_one⟩
    let u₀ : Fin 2 → ℝ := fun x ↦ if x = 0 then 0 else 1
    let v₀ : Fin 2 → ℝ := fun _ ↦ 0
    (∀ x, 0 ≤ u₀ x) ∧ (∀ x, 0 ≤ v₀ x) ∧ (∃ x : Fin 2, u₀ x ≠ 0) ∧
      (∀ x ∈ twoVertexDirichletGraph.interior, u₀ x = 0) ∧
      ¬ ∃ u v : Fin 2 → ℝ → ℝ, IsLVBoundarySol twoVertexDirichletGraph .dirichlet p u₀ v₀ u v := by
  intro p u₀ v₀
  refine ⟨fun x ↦ by fin_cases x <;> norm_num [u₀], fun _ ↦ le_rfl, ⟨1, by norm_num [u₀]⟩,
    fun x hx ↦ by
      have hx0 : x = 0 := by fin_cases x <;> simp_all [twoVertexDirichletGraph]
      simp [hx0, u₀],
    fun ⟨u, v, hsol⟩ ↦ ?_⟩
  have h1out : (1 : Fin 2) ∉ twoVertexDirichletGraph.interior := by decide
  have hbc : boundaryOp twoVertexDirichletGraph (fun _ ↦ .dirichlet) 0 (fun y ↦ u y 0) 1 = 0 :=
    (hsol.2.2.2.1 1 h1out 0 (mem_Ici.mpr le_rfl)).1
  rw [boundaryOp_dirichlet _ rfl] at hbc
  have hinit : u 1 0 = u₀ 1 := (hsol.2.2.2.2 1).1
  norm_num [u₀] at hinit
  linarith

end Counterexamples

end Papers.arxiv_2209_13327
