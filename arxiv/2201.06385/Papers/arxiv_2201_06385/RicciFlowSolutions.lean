/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Renaud Lambiotte,
   "Discrete curvature on graphs from the effective resistance", arXiv:2201.06385 (v3),
   https://arxiv.org/abs/2201.06385v3, DOI: https://doi.org/10.1088/2632-072x/ac730d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06385.ExamplesAndSymmetry
public import Papers.arxiv_2201_06385.RicciFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Exact Resistance Ricci Flow Trajectories and Finite-Time Blowup (`arXiv:2201.06385v3`, §5.2)

Formalization of the exact closed-form resistance Ricci flow trajectories, finite-time blowup
analyses, and concrete witnesses for Section 5.2 Examples 1 and 2 (node-transitive graphs and path
graphs) of Devriendt & Lambiotte, *Discrete curvature on graphs from the effective resistance*
(`main_arXiv.tex`, `arXiv:2201.06385v3`), proved under standard Lean axioms.

## Main declarations

- **Node-transitive Ricci flow, closed-form solution & blowup (§5.2 Example 1)**:
  `Papers.arxiv_2201_06385.nodeTransitive_resistanceRicciFlowRHS_of_ne`,
  `Papers.arxiv_2201_06385.nodeTransitive_laplacianRicciFlowRHS`,
  `Papers.arxiv_2201_06385.not_nodeTransitive_resistanceRicciFlowRHS_eq_neg_two_div_card`,
  `Papers.arxiv_2201_06385.nodeTransitiveLaplacianFlow`,
  `Papers.arxiv_2201_06385.isUnit_one_sub_smul_of_posSemidef`,
  `Papers.arxiv_2201_06385.nodeTransitiveLaplacianFlow_eq_inv_mul`,
  `Papers.arxiv_2201_06385.hasDerivAt_nodeTransitiveLaplacianFlow`,
  `Papers.arxiv_2201_06385.tendsto_norm_nodeTransitiveLaplacianFlow_mulVec_atTop`.
- **Path-graph exact Ricci flow, blowup & node-merging collapse (§5.2 Example 2)**:
  `Papers.arxiv_2201_06385.pathGraph_linkWeightRicciFlowRHS_of_ne`,
  `Papers.arxiv_2201_06385.pathRicciFlowWeight`,
  `Papers.arxiv_2201_06385.pathRicciFlow_supportGraph`,
  `Papers.arxiv_2201_06385.hasDerivAt_pathRicciFlow_laplacianMatrix`,
  `Papers.arxiv_2201_06385.tendsto_pathRicciFlowWeight_atTop`,
  `Papers.arxiv_2201_06385.tendsto_pathRicciFlow_effectiveResistance_zero`,
  `Papers.arxiv_2201_06385.pathTwo_linkWeightRicciFlowRHS_of_ne`,
  `Papers.arxiv_2201_06385.pathTwoRicciFlowWeight`,
  `Papers.arxiv_2201_06385.hasDerivAt_pathTwoRicciFlow_laplacianMatrix`.
- **Intended-domain & errata witnesses**:
  `Papers.arxiv_2201_06385.exists_K3_ricciFlow_and_errata_witness`,
  `Papers.arxiv_2201_06385.exists_P4_ricciFlow_witness`.

## Source correspondence

`main_arXiv.tex` (§5.2 Examples 1–2, L512–523):
node-transitive simplification `dQ/dt = (2 / n) Q²`, closed-form solution
`Q(t) = [I - (2 / n) t Q₀]⁺ Q₀` for `t < n / (2 μ_max(Q₀))`, and finite-time divergence as
`t → n / (2 μ_max)` (L512–516); path-graph end-link ODE `dc/dt = c²`, closed-form solution
`c(t) = c₀ / (1 - c₀ t)` for `t < 1 / c₀`, finite-time divergence `c(t) → +∞`, and effective
resistance collapse `ω(t) → 0` as `t → 1 / c₀` (L518–522), plus the `2`-node path `dc/dt = 2 c²`.

## Formalization Notes

Line 512 (Example 1, node-transitive graphs) substitutes `p_i = 1 / n` into
`dω_{ij}/dt = -2(p_i + p_j)` (Equation (13)) and writes
`dω_{ij}/dt = -2 / n` instead of `dω_{ij}/dt = -2(1 / n + 1 / n) = -4 / n` (the immediately
following Laplacian ODE `dQ/dt = 2 Q² / n` and closed-form solution `[I - (2/n) t Q_0]⁺ Q_0` on
lines 512–515 are unaffected, as they come directly from `2 Q diag(p) Q = (2 / n) Q²`). On `K_3`
(`n = 3`), `-4 / 3 ≠ -2 / 3`
(`Papers.arxiv_2201_06385.not_nodeTransitive_resistanceRicciFlowRHS_eq_neg_two_div_card`).
-/

public section

namespace Papers.arxiv_2201_06385

open Filter Topology ElectricalNetwork
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise

section MatrixDerivHelpers

private lemma hasDerivAt_matrix_iff {V : Type*} [Finite V] {M : ℝ → Matrix V V ℝ}
    {M' : Matrix V V ℝ} {t₀ : ℝ} :
    HasDerivAt M M' t₀ ↔ ∀ i j : V, HasDerivAt (fun t ↦ M t i j) (M' i j) t₀ := by
  cases nonempty_fintype V
  refine (hasDerivAt_iff_tendsto (f := M) (f' := M') (x := t₀)).trans ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · rw [hasDerivAt_iff_tendsto]; refine squeeze_zero (fun _ ↦ by positivity) (fun t ↦ ?_) h
    exact mul_le_mul_of_nonneg_left
      (Matrix.norm_apply_le_norm (M t - M t₀ - (t - t₀) • M')) (by positivity)
  · have hsum0 (s : Finset V) (f : V → ℝ → ℝ) (hf : ∀ a ∈ s, Tendsto (f a) (𝓝 t₀) (𝓝 0)) :
        Tendsto (fun x' ↦ ∑ a ∈ s, f a x') (𝓝 t₀) (𝓝 0) := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        simp_rw [Finset.sum_cons]; simpa using (hf a (Finset.mem_cons_self a s)).add
          (ih fun b hb ↦ hf b (Finset.mem_cons.mpr (Or.inr hb)))
    have hsum : Tendsto (fun x' ↦ ∑ i : V, ∑ j : V,
        ‖x' - t₀‖⁻¹ * ‖M x' i j - M t₀ i j - (x' - t₀) • M' i j‖) (𝓝 t₀) (𝓝 0) :=
      hsum0 Finset.univ _ fun i _ ↦ hsum0 Finset.univ _ fun j _ ↦ hasDerivAt_iff_tendsto.mp (h i j)
    refine squeeze_zero (fun _ ↦ by positivity) (fun x' ↦ ?_) hsum
    simp_rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Matrix.norm_le_iff (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _)]
    exact fun a b ↦ (Finset.single_le_sum (f := fun j ↦ ‖(M x' - M t₀ - (x' - t₀) • M') a j‖)
      (fun j _ ↦ norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j : V, ‖(M x' - M t₀ - (x' - t₀) • M') i j‖)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Finset.mem_univ a))

private lemma differentiableAt_matrix_iff {V : Type*} [Finite V] {M : ℝ → Matrix V V ℝ} {t₀ : ℝ} :
    DifferentiableAt ℝ M t₀ ↔ ∀ i j : V, DifferentiableAt ℝ (fun t ↦ M t i j) t₀ := by
  cases nonempty_fintype V
  exact ⟨fun h i j ↦ ((hasDerivAt_matrix_iff.mp h.hasDerivAt) i j).differentiableAt,
    fun h ↦ (hasDerivAt_matrix_iff.mpr fun i j ↦ (h i j).hasDerivAt).differentiableAt⟩

variable {V : Type*} [Fintype V]

private lemma hasDerivAt_matrix_mul {A B : ℝ → Matrix V V ℝ} {A' B' : Matrix V V ℝ} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hB : HasDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B t₀ + A t₀ * B') t₀ := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢; intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)

private lemma differentiableAt_det [DecidableEq V] {A : ℝ → Matrix V V ℝ} {t₀ : ℝ}
    (hA : DifferentiableAt ℝ A t₀) : DifferentiableAt ℝ (fun t ↦ (A t).det) t₀ := by
  have hent := differentiableAt_matrix_iff.mp hA
  rw [show (fun t ↦ (A t).det) = fun t ↦
      ∑ σ : Equiv.Perm V, (Equiv.Perm.sign σ : ℝ) * ∏ i : V, A t (σ i) i from funext fun t ↦ by
    rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (DifferentiableAt.fun_finsetProd fun i _ ↦ hent (σ i) i).const_mul _

private lemma differentiableAt_matrix_inv [DecidableEq V] {A : ℝ → Matrix V V ℝ} {t₀ : ℝ}
    (hA : DifferentiableAt ℝ A t₀) (hu : IsUnit (A t₀)) :
    DifferentiableAt ℝ (fun t ↦ (A t)⁻¹) t₀ := by
  have hent := differentiableAt_matrix_iff.mp hA
  have hdet0 : (A t₀).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (A t₀)).mp hu).ne_zero
  rw [differentiableAt_matrix_iff]; intro i j
  have hadj : DifferentiableAt ℝ (fun t ↦ (A t).adjugate i j) t₀ := by
    rw [show (fun t ↦ (A t).adjugate i j) =
        fun t ↦ ((A t).updateRow j (Pi.single i (1 : ℝ))).det from
      funext fun t ↦ Matrix.adjugate_apply (A t) i j]
    refine differentiableAt_det (differentiableAt_matrix_iff.mpr fun a b ↦ ?_)
    by_cases haj : a = j
    · subst haj; simp [Matrix.updateRow_self, differentiableAt_const]
    · simp [Matrix.updateRow_ne haj, hent a b]
  rw [show (fun t ↦ (A t)⁻¹ i j) = fun t ↦ ((A t).det)⁻¹ * (A t).adjugate i j from
    funext fun t ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact ((differentiableAt_det hA).inv hdet0).mul hadj

private lemma hasDerivAt_matrix_inv [DecidableEq V] {A : ℝ → Matrix V V ℝ} {A' : Matrix V V ℝ}
    {t₀ : ℝ} (hA : HasDerivAt A A' t₀) (hu : IsUnit (A t₀)) :
    HasDerivAt (fun t ↦ (A t)⁻¹) (-(A t₀)⁻¹ * A' * (A t₀)⁻¹) t₀ := by
  have hdet_u : IsUnit (A t₀).det := (Matrix.isUnit_iff_isUnit_det (A t₀)).mp hu
  have hd_inv := (differentiableAt_matrix_inv hA.differentiableAt hu).hasDerivAt
  have hev_one : (fun t ↦ A t * (A t)⁻¹) =ᶠ[𝓝 t₀] fun _ ↦ (1 : Matrix V V ℝ) := by
    filter_upwards [(differentiableAt_det hA.differentiableAt).continuousAt.eventually_ne
      hdet_u.ne_zero] with t ht
    exact Matrix.mul_nonsing_inv (A t) (Ne.isUnit ht)
  have hB : A t₀ * deriv (fun t ↦ (A t)⁻¹) t₀ = -(A' * (A t₀)⁻¹) :=
    eq_neg_of_add_eq_zero_right ((hasDerivAt_matrix_mul hA hd_inv).unique
      ((hasDerivAt_const t₀ (1 : Matrix V V ℝ)).congr_of_eventuallyEq hev_one))
  have hsol : deriv (fun t ↦ (A t)⁻¹) t₀ = -(A t₀)⁻¹ * A' * (A t₀)⁻¹ := by
    rw [← Matrix.one_mul (deriv _ t₀), ← Matrix.nonsing_inv_mul _ hdet_u, Matrix.mul_assoc, hB,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
  rwa [← hsol]

end MatrixDerivHelpers

/-! ### 1. Node-Transitive Graphs, Closed-Form Solution, and Finite-Time Blowup (§5.2 Example 1) -/

private lemma tendsto_const_div_one_sub_mul_atTop {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ c / (1 - b * t)) (𝓝[<] (1 / b)) atTop := by
  let g : ℝ → ℝ := fun t ↦ 1 - b * t
  have hg0 : g (1 / b) = 0 := by dsimp only [g]; rw [mul_one_div_cancel hb.ne', sub_self]
  have hg_pos : ∀ t ∈ Set.Iio (1 / b), 0 < g t := fun t ht ↦ by
    have h1 := (lt_div_iff₀ hb).mp (show t < 1 / b from ht); dsimp only [g]; linarith
  have hg_cont : Continuous g := continuous_const.sub (continuous_const.mul continuous_id')
  have hg_tendsto : Tendsto g (𝓝[<] (1 / b)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g
      (by simpa only [hg0] using (hg_cont.tendsto (1 / b)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall hg_pos)
  exact (Filter.Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hg_tendsto)).congr
    fun t ↦ by simp [g, div_eq_mul_inv]

private lemma connected_and_vt_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧ (⊤ : SimpleGraph (Fin 3)).IsVertexTransitive := by
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, SimpleGraph.isVertexTransitive_iff.mpr fun u v ↦
    ⟨{ toEquiv := Equiv.swap u v, map_rel_iff' := ?_ }, Equiv.swap_apply_left u v⟩⟩
  · by_cases huv : u = v <;> [subst huv; exact SimpleGraph.Adj.reachable huv]; exact .rfl
  · intro a b; simp only [SimpleGraph.top_adj]; exact (Equiv.swap u v).injective.ne_iff

section NodeTransitiveFlow

variable {V : Type*} [Fintype V]

/-- Repaired off-diagonal resistance Ricci flow velocity on a connected vertex-transitive graph
with uniform positive link weight `c`: `dω_{ij}/dt = -4 / |V|` for all `i ≠ j`. -/
theorem nodeTransitive_resistanceRicciFlowRHS_of_ne {G : SimpleGraph V} (hconn : G.Connected)
    (hvt : G.IsVertexTransitive) {c : ℝ} (hc : 0 < c) {i j : V} (hij : i ≠ j) :
    resistanceRicciFlowRHS (weightedResistorNetwork G (fun _ ↦ c)) i j =
      -4 / (Fintype.card V : ℝ) := by
  rw [resistanceRicciFlowRHS_of_ne _ hij,
    nodeCurvature_eq_inv_card_of_isVertexTransitive hconn hvt hc i,
    nodeCurvature_eq_inv_card_of_isVertexTransitive hconn hvt hc j]; ring

/-- On a connected vertex-transitive graph with uniform positive link weight `c`, the Laplacian
Ricci flow simplifies to `dQ/dt = (2 / |V|) Q²`. -/
theorem nodeTransitive_laplacianRicciFlowRHS [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) {c : ℝ} (hc : 0 < c) :
    laplacianRicciFlowRHS (weightedResistorNetwork G (fun _ ↦ c)) =
      (2 / (Fintype.card V : ℝ)) •
        ((weightedResistorNetwork G (fun _ ↦ c)).laplacianMatrix ^ 2) := by
  set N₀ := weightedResistorNetwork G (fun _ ↦ c)
  have hdiag : Matrix.diagonal (nodeCurvature N₀) =
      (1 / (Fintype.card V : ℝ)) • (1 : Matrix V V ℝ) := by
    ext a b; by_cases hab : a = b
    · subst hab; dsimp only [N₀]
      simp [nodeCurvature_eq_inv_card_of_isVertexTransitive hconn hvt hc a, one_div]
    · simp [hab]
  rw [laplacianRicciFlowRHS_def, weightedLaplacianFlowRHS_def, hdiag, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, sq, smul_smul]; congr 1; ring

/-- Disproof of the `-2 / |V|` off-diagonal velocity formula on connected vertex-transitive graphs,
witnessed on `K_3 = (⊤ : SimpleGraph (Fin 3))` (`-4 / 3 ≠ -2 / 3`). -/
theorem not_nodeTransitive_resistanceRicciFlowRHS_eq_neg_two_div_card :
    ¬ (∀ (G : SimpleGraph (Fin 3)), G.Connected → G.IsVertexTransitive →
      ∀ i j : Fin 3, i ≠ j →
        resistanceRicciFlowRHS (weightedResistorNetwork G (fun _ ↦ 1)) i j =
          -2 / (Fintype.card (Fin 3) : ℝ)) := by
  intro hall; obtain ⟨hconn, hvt⟩ := connected_and_vt_top_fin3
  have hval := hall ⊤ hconn hvt 0 1 (by decide)
  rw [nodeTransitive_resistanceRicciFlowRHS_of_ne hconn hvt one_pos (by decide),
    Fintype.card_fin] at hval; norm_num at hval

/-- Closed-form matrix trajectory `Q(t) = [I - (2 / |V|) t Q₀]⁺ Q₀` for node-transitive Laplacian
Ricci flow. -/
noncomputable def nodeTransitiveLaplacianFlow [DecidableEq V] (Q₀ : Matrix V V ℝ) (t : ℝ) :
    Matrix V V ℝ := (1 - (2 / (Fintype.card V : ℝ) * t) • Q₀).hermitianPseudoInverse * Q₀

theorem nodeTransitiveLaplacianFlow_def [DecidableEq V] (Q₀ : Matrix V V ℝ) (t : ℝ) :
    nodeTransitiveLaplacianFlow Q₀ t =
      (1 - (2 / (Fintype.card V : ℝ) * t) • Q₀).hermitianPseudoInverse * Q₀ := by
  unfold nodeTransitiveLaplacianFlow; rfl

@[simp, grind =] theorem nodeTransitiveLaplacianFlow_zero [DecidableEq V] (Q₀ : Matrix V V ℝ) :
    nodeTransitiveLaplacianFlow Q₀ 0 = Q₀ := by
  rw [nodeTransitiveLaplacianFlow_def, mul_zero, zero_smul, sub_zero,
    Matrix.hermitianPseudoInverse_of_isUnit Matrix.isHermitian_one isUnit_one, inv_one,
    Matrix.one_mul]

omit [Fintype V] in
private lemma isHermitian_one_sub_smul [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (r : ℝ) : (1 - r • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- For symmetric positive semidefinite `Q₀` with quadratic-form upper bound `μ`, the matrix
`I - (2 / |V|) t Q₀` is invertible whenever `(2 / |V|) t μ < 1`. -/
theorem isUnit_one_sub_smul_of_posSemidef [DecidableEq V] {Q₀ : Matrix V V ℝ}
    (hQ₀ : Q₀.PosSemidef) {μ t : ℝ} (hμ : ∀ v : V → ℝ, v ⬝ᵥ Q₀.mulVec v ≤ μ * (v ⬝ᵥ v))
    (ht : 2 / (Fintype.card V : ℝ) * t * μ < 1) :
    IsUnit (1 - (2 / (Fintype.card V : ℝ) * t) • Q₀) := by
  refine (Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_one_sub_smul hQ₀.isHermitian _, fun x hx ↦ ?_⟩).isUnit
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hx_pos : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  set s := 2 / (Fintype.card V : ℝ) * t
  by_cases hs : 0 ≤ s
  · have hle : s * (x ⬝ᵥ Q₀.mulVec x) ≤ (s * μ) * (x ⬝ᵥ x) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hμ x) hs
    linarith [mul_lt_mul_of_pos_right ht hx_pos]
  · linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs)
      (by simpa using hQ₀.dotProduct_mulVec_nonneg x : 0 ≤ x ⬝ᵥ Q₀.mulVec x)]

/-- Before finite-time blowup (`(2 / |V|) t μ < 1`), `nodeTransitiveLaplacianFlow Q₀ t` agrees with
the true inverse formula `(I - (2 / |V|) t Q₀)⁻¹ Q₀`. -/
theorem nodeTransitiveLaplacianFlow_eq_inv_mul [DecidableEq V] {Q₀ : Matrix V V ℝ}
    (hQ₀ : Q₀.PosSemidef) {μ t : ℝ} (hμ : ∀ v : V → ℝ, v ⬝ᵥ Q₀.mulVec v ≤ μ * (v ⬝ᵥ v))
    (ht : 2 / (Fintype.card V : ℝ) * t * μ < 1) :
    nodeTransitiveLaplacianFlow Q₀ t = (1 - (2 / (Fintype.card V : ℝ) * t) • Q₀)⁻¹ * Q₀ := by
  rw [nodeTransitiveLaplacianFlow_def,
    Matrix.hermitianPseudoInverse_of_isUnit (isHermitian_one_sub_smul hQ₀.isHermitian _)
      (isUnit_one_sub_smul_of_posSemidef hQ₀ hμ ht)]

/-- For symmetric positive semidefinite `Q₀` and `(2 / |V|) t μ < 1`, `nodeTransitiveLaplacianFlow`
solves the matrix Riccati equation `dQ/dt = (2 / |V|) Q(t)²`. -/
theorem hasDerivAt_nodeTransitiveLaplacianFlow [DecidableEq V] {Q₀ : Matrix V V ℝ}
    (hQ₀ : Q₀.PosSemidef) {μ t : ℝ} (hμ : ∀ v : V → ℝ, v ⬝ᵥ Q₀.mulVec v ≤ μ * (v ⬝ᵥ v))
    (ht : 2 / (Fintype.card V : ℝ) * t * μ < 1) :
    HasDerivAt (nodeTransitiveLaplacianFlow Q₀)
      ((2 / (Fintype.card V : ℝ)) • (nodeTransitiveLaplacianFlow Q₀ t ^ 2)) t := by
  let A : ℝ → Matrix V V ℝ := fun s ↦ 1 - (2 / (Fintype.card V : ℝ) * s) • Q₀
  have hopen : IsOpen {s : ℝ | 2 / (Fintype.card V : ℝ) * s * μ < 1} :=
    isOpen_lt ((continuous_const.mul continuous_id').mul continuous_const) continuous_const
  have hev : (fun s ↦ (A s)⁻¹ * Q₀) =ᶠ[𝓝 t] nodeTransitiveLaplacianFlow Q₀ := by
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact (nodeTransitiveLaplacianFlow_eq_inv_mul hQ₀ hμ hs).symm
  have hdA : HasDerivAt A (-(2 / (Fintype.card V : ℝ)) • Q₀) t := by
    rw [hasDerivAt_matrix_iff]; intro i j
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    simpa only [mul_one, one_mul, zero_sub, neg_mul] using
      (hasDerivAt_const t ((1 : Matrix V V ℝ) i j)).fun_sub
        (((hasDerivAt_id' t).const_mul (2 / (Fintype.card V : ℝ))).mul_const (Q₀ i j))
  have hd_inv := hasDerivAt_matrix_inv hdA (isUnit_one_sub_smul_of_posSemidef hQ₀ hμ ht)
  refine ((hasDerivAt_matrix_mul hd_inv (hasDerivAt_const t Q₀)).congr_of_eventuallyEq
    hev.symm).congr_deriv ?_
  rw [nodeTransitiveLaplacianFlow_eq_inv_mul hQ₀ hμ ht, sq]
  simp only [A, Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul,
    Matrix.smul_mul, smul_neg, neg_smul, neg_neg, Matrix.mul_assoc]

/-- Finite-time blowup of `nodeTransitiveLaplacianFlow`: along any nonzero eigenvector
`Q₀ v = μ v` with `0 < μ`, `‖Q(t) v‖ → +∞` as `t → (|V| / (2 μ))⁻`. -/
theorem tendsto_norm_nodeTransitiveLaplacianFlow_mulVec_atTop [DecidableEq V] {Q₀ : Matrix V V ℝ}
    (hQ₀ : Q₀.IsSymm) {v : V → ℝ} (hv : v ≠ 0) {μ : ℝ} (heig : Q₀.mulVec v = μ • v)
    (hμ : 0 < μ) :
    Tendsto (fun t : ℝ ↦ ‖(nodeTransitiveLaplacianFlow Q₀ t).mulVec v‖)
      (𝓝[<] ((Fintype.card V : ℝ) / (2 * μ))) atTop := by
  have : Nonempty V := by
    by_contra hempty; have := not_nonempty_iff.mp hempty; exact hv (Subsingleton.elim _ _)
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hQ₀_herm : Q₀.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hQ₀.eq]
  have hmulVec (t : ℝ) : (nodeTransitiveLaplacianFlow Q₀ t).mulVec v =
      (μ * (1 - 2 / (Fintype.card V : ℝ) * t * μ)⁻¹) • v := by
    set A := 1 - (2 / (Fintype.card V : ℝ) * t) • Q₀
    have hAeig : Matrix.toEuclideanLin A (WithLp.toLp 2 v) =
        (1 - 2 / (Fintype.card V : ℝ) * t * μ) • WithLp.toLp 2 v := by
      ext i; have hi := congrFun heig i; simp only [Pi.smul_apply, smul_eq_mul] at hi
      change A.mulVec v i = (1 - 2 / (Fintype.card V : ℝ) * t * μ) * v i
      simp only [A, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.smul_apply, hi, smul_eq_mul]; ring
    have hcfc := (isHermitian_one_sub_smul hQ₀_herm _).toEuclideanLin_cfc_apply_of_apply_eq_smul
      (fun x : ℝ ↦ x⁻¹) hAeig
    rw [nodeTransitiveLaplacianFlow_def, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul,
      show A.hermitianPseudoInverse.mulVec v = (1 - 2 / (Fintype.card V : ℝ) * t * μ)⁻¹ • v from by
        rw [Matrix.hermitianPseudoInverse_def]; exact congrArg WithLp.ofLp hcfc, smul_smul]
  simp_rw [hmulVec, norm_smul, Real.norm_eq_abs]
  set b := 2 * μ / (Fintype.card V : ℝ)
  have hb : 0 < b := div_pos (by positivity) hn
  rw [show (Fintype.card V : ℝ) / (2 * μ) = 1 / b by dsimp only [b]; field_simp [hn.ne', hμ.ne']]
  refine (tendsto_const_div_one_sub_mul_atTop (mul_pos hμ (norm_pos_iff.mpr hv)) hb).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hbt : b * t < 1 := by have h1 := (lt_div_iff₀ hb).mp (show t < 1 / b from ht); linarith
  rw [show 1 - 2 / (Fintype.card V : ℝ) * t * μ = 1 - b * t by dsimp only [b]; ring,
    abs_of_pos (mul_pos hμ (inv_pos.mpr (by linarith)))]; ring

end NodeTransitiveFlow

/-! ### 2. Path Graph Exact Ricci Flow and Finite-Time Blowup (§5.2 Example 2) -/

section PathGraphFlow

private lemma isBridge_of_le_pathGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ≤ SimpleGraph.pathGraph n) {i j : Fin n} (hadj : G.Adj i j) : G.IsBridge s(i, j) := by
  have hstep : ∀ {a b : Fin n}, (a : ℕ) + 1 = (b : ℕ) →
      ¬ (G.deleteEdges {s(a, b)}).Reachable a b := by
    intro a b hab ⟨w⟩
    have hwalk : ∀ {u v : Fin n}, (G.deleteEdges {s(a, b)}).Walk u v →
        (u : ℕ) ≤ (a : ℕ) → (v : ℕ) ≤ (a : ℕ) := by
      intro u v p; induction p with
      | nil => exact id
      | @cons u x v hux _ ih =>
        intro hu; obtain ⟨huxG, hne⟩ := SimpleGraph.deleteEdges_adj.mp hux
        rcases SimpleGraph.pathGraph_adj.mp (hG huxG) with h1 | h2
        · refine ih (by by_contra hgt; exact hne (by simp [Fin.ext (show (u : ℕ) = a by omega),
            Fin.ext (show (x : ℕ) = b by omega)]))
        · exact ih (by omega)
    exact absurd (hwalk w le_rfl) (by omega)
  rw [SimpleGraph.isBridge_iff]
  rcases SimpleGraph.pathGraph_adj.mp (hG hadj) with h1 | h2
  · exact hstep h1
  · intro hr; rw [Sym2.eq_swap] at hr; exact hstep h2 hr.symm

private lemma pathGraph_weightedDegree_zero {n : ℕ} (hn : 2 ≤ n) {w : Sym2 (Fin n) → ℝ}
    (hw : ∀ e ∈ (SimpleGraph.pathGraph n).edgeSet, 0 < w e) :
    weightedDegree (weightedResistorNetwork (SimpleGraph.pathGraph n) w) ⟨0, by omega⟩ =
      w s(⟨0, by omega⟩, ⟨1, by omega⟩) := by
  have hadj : (SimpleGraph.pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    simp [SimpleGraph.pathGraph_adj]
  rw [weightedDegree_def, Finset.sum_eq_single ⟨1, by omega⟩]
  · exact weightedResistorNetwork_conductance_of_adj hadj
      (hw _ ((SimpleGraph.pathGraph n).mem_edgeSet.mpr hadj)).le
  · intro j _ hj; refine weightedResistorNetwork_conductance_of_not_adj _ _ fun h ↦ hj (Fin.ext ?_)
    simp only [SimpleGraph.pathGraph_adj] at h; simp; omega
  · simp

private lemma pathGraph_weightedDegree_last {n : ℕ} (hn : 2 ≤ n) {w : Sym2 (Fin n) → ℝ}
    (hw : ∀ e ∈ (SimpleGraph.pathGraph n).edgeSet, 0 < w e) :
    weightedDegree (weightedResistorNetwork (SimpleGraph.pathGraph n) w) ⟨n - 1, by omega⟩ =
      w s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) := by
  have hadj : (SimpleGraph.pathGraph n).Adj ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ := by
    simp [SimpleGraph.pathGraph_adj]; omega
  rw [weightedDegree_def, Finset.sum_eq_single ⟨n - 2, by omega⟩]
  · rw [weightedResistorNetwork_conductance_of_adj hadj
      (hw _ ((SimpleGraph.pathGraph n).mem_edgeSet.mpr hadj)).le, Sym2.eq_swap]
  · intro j _ hj; refine weightedResistorNetwork_conductance_of_not_adj _ _ fun h ↦ hj (Fin.ext ?_)
    simp only [SimpleGraph.pathGraph_adj] at h; simp; omega
  · simp

private lemma pathGraph_adj_of_end {n : ℕ} (hn : 3 ≤ n) {i j : Fin n}
    (he : s(i, j) = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∨
      s(i, j) = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)) :
    (SimpleGraph.pathGraph n).Adj i j := by
  rcases he with he0 | he1
  · rcases Sym2.eq_iff.mp he0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [SimpleGraph.pathGraph_adj]
  · rcases Sym2.eq_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp [SimpleGraph.pathGraph_adj]; omega)

/-- On `SimpleGraph.pathGraph n` (`3 ≤ n`) with positive link weights `w₀`, the link-weight Ricci
flow velocity `linkWeightRicciFlowRHS` equals `w₀(e)²` on the two end links `{0, 1}` and
`{n - 2, n - 1}` and `0` on all other distinct node pairs `i ≠ j`. -/
theorem pathGraph_linkWeightRicciFlowRHS_of_ne {n : ℕ} (hn : 3 ≤ n) {w₀ : Sym2 (Fin n) → ℝ}
    (hw₀ : ∀ e ∈ (SimpleGraph.pathGraph n).edgeSet, 0 < w₀ e) {i j : Fin n} (hij : i ≠ j) :
    linkWeightRicciFlowRHS (weightedResistorNetwork (SimpleGraph.pathGraph n) w₀) i j =
      if s(i, j) = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∨
          s(i, j) = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
        then (w₀ s(i, j)) ^ 2 else 0 := by
  set G := SimpleGraph.pathGraph n; set N := weightedResistorNetwork G w₀
  rw [linkWeightRicciFlowRHS_def]
  have hsum0 : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j),
      N.conductance i k * N.conductance k j * nodeCurvature N k) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [nodeCurvature_pathGraph (by omega) hw₀ k]
    by_cases hk : (k : ℕ) = 0 ∨ (k : ℕ) = n - 1
    · by_cases hik : G.Adj i k
      · by_cases hkj : G.Adj k j
        · exfalso; apply hij; apply Fin.ext
          simp only [G, SimpleGraph.pathGraph_adj] at hik hkj; omega
        · simp [N, weightedResistorNetwork_conductance_of_not_adj G w₀ hkj]
      · simp [N, weightedResistorNetwork_conductance_of_not_adj G w₀ hik]
    · simp [hk]
  rw [hsum0, mul_zero, zero_add]
  have hend_adj {u v : Fin n} (huv : G.Adj u v) (hu : (u : ℕ) = 0 ∨ (u : ℕ) = n - 1) :
      s(u, v) = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∨
        s(u, v) = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) := by
    simp only [G, SimpleGraph.pathGraph_adj] at huv
    rcases hu with hu0 | hun
    · left; rw [Sym2.eq_iff]; left; exact ⟨Fin.ext hu0, Fin.ext (by simp; omega)⟩
    · right; rw [Sym2.eq_iff]; right; exact ⟨Fin.ext hun, Fin.ext (by simp; omega)⟩
  by_cases hadj : G.Adj i j
  · dsimp only [N]
    rw [weightedResistorNetwork_conductance_of_adj hadj (hw₀ _ (G.mem_edgeSet.mpr hadj)).le]
    by_cases he : s(i, j) = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∨
        s(i, j) = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
    · simp only [he, ↓reduceIte]; rcases he with he0 | he1
      · rcases Sym2.eq_iff.mp he0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [skip; rw [Sym2.eq_swap]] <;>
          rw [nodeCurvature_pathGraph (by omega) hw₀, nodeCurvature_pathGraph (by omega) hw₀,
            pathGraph_weightedDegree_zero (by omega) hw₀] <;>
          simp [show ¬ ((1 : ℕ) = n - 1) by omega] <;> ring
      · rcases Sym2.eq_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [skip; rw [Sym2.eq_swap]] <;>
          rw [nodeCurvature_pathGraph (by omega) hw₀, nodeCurvature_pathGraph (by omega) hw₀,
            pathGraph_weightedDegree_last (by omega) hw₀] <;>
          simp [show ¬ (n - 2 = 0) by omega, show ¬ (n - 2 = n - 1) by omega] <;> ring
    · simp only [he, ↓reduceIte]
      have hni : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = n - 1) := fun hi ↦ he (hend_adj hadj hi)
      have hnj : ¬ ((j : ℕ) = 0 ∨ (j : ℕ) = n - 1) := fun hj ↦
        he (Sym2.eq_swap (a := i) (b := j) ▸ hend_adj hadj.symm hj)
      rw [nodeCurvature_pathGraph (by omega) hw₀ i, nodeCurvature_pathGraph (by omega) hw₀ j]
      simp [hni, hnj]
  · simp only [show ¬ (s(i, j) = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∨
        s(i, j) = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)) from
      fun he ↦ hadj (pathGraph_adj_of_end hn he), ↓reduceIte, N,
      weightedResistorNetwork_conductance_of_not_adj G w₀ hadj, mul_zero, zero_mul]

/-- Exact time-evolving link-weight profile on `SimpleGraph.pathGraph n` (`3 ≤ n`): end links
`{0, 1}` and `{n - 2, n - 1}` evolve as `w₀(e) / (1 - w₀(e) t)` while interior links remain `w₀(e)`.
-/
noncomputable def pathRicciFlowWeight (n : ℕ) (hn : 3 ≤ n) (w₀ : Sym2 (Fin n) → ℝ) (t : ℝ)
    (e : Sym2 (Fin n)) : ℝ :=
  if e = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∨ e = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
    then w₀ e / (1 - w₀ e * t) else w₀ e

theorem pathRicciFlowWeight_def (n : ℕ) (hn : 3 ≤ n) (w₀ : Sym2 (Fin n) → ℝ) (t : ℝ)
    (e : Sym2 (Fin n)) : pathRicciFlowWeight n hn w₀ t e =
      if e = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∨ e = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
        then w₀ e / (1 - w₀ e * t) else w₀ e := by unfold pathRicciFlowWeight; rfl

@[simp, grind =] theorem pathRicciFlowWeight_zero (n : ℕ) (hn : 3 ≤ n) (w₀ : Sym2 (Fin n) → ℝ)
    (e : Sym2 (Fin n)) : pathRicciFlowWeight n hn w₀ 0 e = w₀ e := by
  rw [pathRicciFlowWeight_def]; split_ifs <;> simp

private lemma hasDerivAt_neg_riccati_div {c₀ a t : ℝ} (h : 1 - a * c₀ * t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ -(c₀ / (1 - a * c₀ * s))) (-(a * (c₀ / (1 - a * c₀ * t)) ^ 2)) t := by
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 1 - a * c₀ * s) (-(a * c₀)) t := by
    simpa only [mul_one, zero_sub] using
      (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul (a * c₀))
  simp only [div_eq_mul_inv]
  exact (((hd_lin.inv h).const_mul c₀).fun_neg).congr_deriv (by field_simp [h])

private lemma hasDerivAt_laplacian_of_offDiag {n : ℕ} {N : ℝ → ResistorNetwork (Fin n)} {t : ℝ}
    (hne : ∀ {i j : Fin n}, i ≠ j →
      HasDerivAt (fun s ↦ (N s).laplacianMatrix i j) (laplacianRicciFlowRHS (N t) i j) t) :
    HasDerivAt (fun s ↦ (N s).laplacianMatrix) (laplacianRicciFlowRHS (N t)) t := by
  have hdiag (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.mulVec (fun _ ↦ (1 : ℝ)) = 0) (i : Fin n) :
      M i i = -∑ k ∈ Finset.univ.erase i, M i k := by
    have h0 : ∑ k : Fin n, M i k = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hM i
    linarith [Finset.add_sum_erase Finset.univ (fun k ↦ M i k) (Finset.mem_univ i)]
  rw [hasDerivAt_matrix_iff]; intro i j; by_cases hij : i = j
  · subst hij
    rw [show (fun s ↦ (N s).laplacianMatrix i i) =
        fun s ↦ -∑ k ∈ Finset.univ.erase i, (N s).laplacianMatrix i k from
      funext fun s ↦ hdiag _ ((N s).laplacianMatrix_mulVec_const 1) i,
      hdiag _ (laplacianRicciFlowRHS_mulVec_ones (N t)) i]
    exact (HasDerivAt.fun_sum fun k hk ↦ hne (Finset.ne_of_mem_erase hk).symm).fun_neg
  · exact hne hij

private lemma pathRicciFlowWeight_pos {n : ℕ} (hn : 3 ≤ n) {w₀ : Sym2 (Fin n) → ℝ}
    (hw₀ : ∀ e ∈ (SimpleGraph.pathGraph n).edgeSet, 0 < w₀ e) {t : ℝ}
    (ht₀ : w₀ s(⟨0, by omega⟩, ⟨1, by omega⟩) * t < 1)
    (ht₁ : w₀ s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) * t < 1) :
    ∀ e ∈ (SimpleGraph.pathGraph n).edgeSet, 0 < pathRicciFlowWeight n hn w₀ t e := by
  intro e he; rw [pathRicciFlowWeight_def]; split_ifs with hend
  · rcases hend with rfl | rfl <;> exact div_pos (hw₀ _ he) (by linarith)
  · exact hw₀ e he

/-- Before blowup on either end link, the support graph of the evolving path network remains
`SimpleGraph.pathGraph n`. -/
theorem pathRicciFlow_supportGraph {n : ℕ} (hn : 3 ≤ n) {w₀ : Sym2 (Fin n) → ℝ}
    (hw₀ : ∀ e ∈ (SimpleGraph.pathGraph n).edgeSet, 0 < w₀ e) {t : ℝ}
    (ht₀ : w₀ s(⟨0, by omega⟩, ⟨1, by omega⟩) * t < 1)
    (ht₁ : w₀ s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) * t < 1) :
    (weightedResistorNetwork (SimpleGraph.pathGraph n)
      (pathRicciFlowWeight n hn w₀ t)).supportGraph = SimpleGraph.pathGraph n :=
  weightedResistorNetwork_supportGraph _ (pathRicciFlowWeight_pos hn hw₀ ht₀ ht₁)

/-- Exact global-up-to-blowup solution of the nonlinear Laplacian resistance Ricci flow on
`SimpleGraph.pathGraph n` (`3 ≤ n`): for `w₀({0, 1}) t < 1` and `w₀({n - 2, n - 1}) t < 1`, the
network with weights `pathRicciFlowWeight n hn w₀ s` satisfies `dQ/dt = 2 Q(t) diag(p(t)) Q(t)`. -/
theorem hasDerivAt_pathRicciFlow_laplacianMatrix {n : ℕ} (hn : 3 ≤ n) {w₀ : Sym2 (Fin n) → ℝ}
    (hw₀ : ∀ e ∈ (SimpleGraph.pathGraph n).edgeSet, 0 < w₀ e) {t : ℝ}
    (ht₀ : w₀ s(⟨0, by omega⟩, ⟨1, by omega⟩) * t < 1)
    (ht₁ : w₀ s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) * t < 1) :
    HasDerivAt (fun s ↦ (weightedResistorNetwork (SimpleGraph.pathGraph n)
        (pathRicciFlowWeight n hn w₀ s)).laplacianMatrix)
      (laplacianRicciFlowRHS (weightedResistorNetwork (SimpleGraph.pathGraph n)
        (pathRicciFlowWeight n hn w₀ t))) t := by
  let G := SimpleGraph.pathGraph n
  let N : ℝ → ResistorNetwork (Fin n) :=
    fun s ↦ weightedResistorNetwork G (pathRicciFlowWeight n hn w₀ s)
  refine hasDerivAt_laplacian_of_offDiag fun {i j} hij ↦ ?_
  have hopen : IsOpen {s : ℝ | w₀ s(⟨0, by omega⟩, ⟨1, by omega⟩) * s < 1 ∧
      w₀ s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) * s < 1} :=
    (isOpen_lt (continuous_const.mul continuous_id') continuous_const).inter
      (isOpen_lt (continuous_const.mul continuous_id') continuous_const)
  rw [← neg_neg (laplacianRicciFlowRHS (N t) i j), neg_laplacianRicciFlowRHS_of_ne (N t) hij,
    pathGraph_linkWeightRicciFlowRHS_of_ne hn (pathRicciFlowWeight_pos hn hw₀ ht₀ ht₁) hij]
  by_cases hadj : G.Adj i j
  · have hev : (fun s ↦ (N s).laplacianMatrix i j) =ᶠ[𝓝 t]
        fun s ↦ -pathRicciFlowWeight n hn w₀ s s(i, j) := by
      filter_upwards [hopen.mem_nhds ⟨ht₀, ht₁⟩] with s ⟨hs₀, hs₁⟩
      rw [ResistorNetwork.laplacianMatrix_apply_ne _ hij, weightedResistorNetwork_conductance_of_adj
        hadj (pathRicciFlowWeight_pos hn hw₀ hs₀ hs₁ _ (G.mem_edgeSet.mpr hadj)).le]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    by_cases hend : s(i, j) = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∨
        s(i, j) = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
    · simp only [hend, ↓reduceIte, pathRicciFlowWeight_def]
      have hne0 : 1 - 1 * w₀ s(i, j) * t ≠ 0 := by
        rcases hend with h0 | h1 <;> [rw [h0]; rw [h1]] <;> linarith
      simpa only [one_mul] using hasDerivAt_neg_riccati_div hne0
    · simp only [hend, ↓reduceIte, pathRicciFlowWeight_def, neg_zero]
      exact hasDerivAt_const t (-w₀ s(i, j))
  · simp only [show ¬ (s(i, j) = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∨
        s(i, j) = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)) from
      fun he ↦ hadj (pathGraph_adj_of_end hn he), ↓reduceIte, neg_zero]
    rw [show (fun s ↦ (N s).laplacianMatrix i j) = fun _ ↦ 0 from funext fun s ↦ by
      rw [ResistorNetwork.laplacianMatrix_apply_ne _ hij,
        weightedResistorNetwork_conductance_of_not_adj G _ hadj, neg_zero]]
    exact hasDerivAt_const t 0

/-- Finite-time end-link conductance blowup `c(t) → +∞` as `t → (1 / c₀)⁻` on `pathGraph n`
(`3 ≤ n`). -/
theorem tendsto_pathRicciFlowWeight_atTop {n : ℕ} (hn : 3 ≤ n) (w₀ : Sym2 (Fin n) → ℝ)
    {e : Sym2 (Fin n)}
    (he : e = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∨ e = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩))
    (hc₀ : 0 < w₀ e) :
    Tendsto (fun t : ℝ ↦ pathRicciFlowWeight n hn w₀ t e) (𝓝[<] (1 / w₀ e)) atTop :=
  (tendsto_const_div_one_sub_mul_atTop hc₀ hc₀).congr fun t ↦ by
    rw [pathRicciFlowWeight_def]; simp [he]

/-- Effective-resistance collapse `ω_{0,1}(t) → 0` as `t → (1 / w₀({0, 1}))⁻` on `pathGraph n`
(`3 ≤ n`), corresponding to merging the end node `0` with its neighbor `1`. -/
theorem tendsto_pathRicciFlow_effectiveResistance_zero {n : ℕ} (hn : 3 ≤ n)
    (w₀ : Sym2 (Fin n) → ℝ) (hc₀ : 0 < w₀ s(⟨0, by omega⟩, ⟨1, by omega⟩)) :
    Tendsto (fun t : ℝ ↦ (weightedResistorNetwork (SimpleGraph.pathGraph n)
      (pathRicciFlowWeight n hn w₀ t)).effectiveResistance ⟨0, by omega⟩ ⟨1, by omega⟩)
      (𝓝[<] (1 / w₀ s(⟨0, by omega⟩, ⟨1, by omega⟩))) (𝓝 0) := by
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  let e₀ : Sym2 (Fin n) := s(v₀, v₁)
  have hev : (fun t : ℝ ↦ (weightedResistorNetwork (SimpleGraph.pathGraph n)
      (pathRicciFlowWeight n hn w₀ t)).effectiveResistance v₀ v₁) =ᶠ[𝓝[<] (1 / w₀ e₀)]
      fun t ↦ (1 - w₀ e₀ * t) / w₀ e₀ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hlt : w₀ e₀ * t < 1 := by
      have h1 := (lt_div_iff₀ hc₀).mp (show t < 1 / w₀ e₀ from ht); linarith
    set Nt := weightedResistorNetwork (SimpleGraph.pathGraph n) (pathRicciFlowWeight n hn w₀ t)
    have hwt_pos : 0 < pathRicciFlowWeight n hn w₀ t e₀ := by
      rw [pathRicciFlowWeight_def]; simp only [e₀, v₀, v₁, true_or, ↓reduceIte]
      exact div_pos hc₀ (by linarith)
    have hadj_G : (SimpleGraph.pathGraph n).Adj v₀ v₁ := by simp [v₀, v₁, SimpleGraph.pathGraph_adj]
    have hc_Nt : Nt.conductance v₀ v₁ = w₀ e₀ / (1 - w₀ e₀ * t) := by
      rw [weightedResistorNetwork_conductance_of_adj hadj_G hwt_pos.le, pathRicciFlowWeight_def]
      simp [e₀, v₀, v₁]
    have hadj_Nt : Nt.supportGraph.Adj v₀ v₁ := by
      rw [ResistorNetwork.supportGraph_adj, hc_Nt]; exact div_pos hc₀ (by linarith)
    have hle : Nt.supportGraph ≤ SimpleGraph.pathGraph n := fun u v huv ↦ by
      rw [ResistorNetwork.supportGraph_adj] at huv; by_contra hnadj
      rw [weightedResistorNetwork_conductance_of_not_adj _ _ hnadj] at huv; exact lt_irrefl 0 huv
    have hrel := (relativeResistance_eq_one_iff_isBridge hadj_Nt).mpr
      (isBridge_of_le_pathGraph hle hadj_Nt)
    rw [relativeResistance_def, hc_Nt] at hrel
    have hne : 1 - w₀ e₀ * t ≠ 0 := by linarith
    have hmul : Nt.effectiveResistance v₀ v₁ * w₀ e₀ = 1 - w₀ e₀ * t := by
      field_simp [hne] at hrel; linarith
    exact eq_div_of_mul_eq hc₀.ne' hmul
  refine Tendsto.congr' hev.symm ?_
  have hzero : (1 - w₀ e₀ * (1 / w₀ e₀)) / w₀ e₀ = 0 := by
    rw [mul_one_div_cancel hc₀.ne', sub_self, zero_div]
  have hcont : Continuous (fun t : ℝ ↦ (1 - w₀ e₀ * t) / w₀ e₀) :=
    (continuous_const.sub (continuous_const.mul continuous_id')).div_const (w₀ e₀)
  simpa only [hzero] using (hcont.tendsto (1 / w₀ e₀)).mono_left nhdsWithin_le_nhds

private lemma pathGraphTwo_adj_and_edge {i j : Fin 2} (hij : i ≠ j) :
    (SimpleGraph.pathGraph 2).Adj i j ∧ s(i, j) = s(0, 1) := by
  fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj, Sym2.eq_swap]

private lemma pathGraphTwo_eq_of_mem_edgeSet {e : Sym2 (Fin 2)}
    (he : e ∈ (SimpleGraph.pathGraph 2).edgeSet) : e = s(0, 1) := by
  induction e using Sym2.ind with | _ a b =>
  exact (pathGraphTwo_adj_and_edge
    ((SimpleGraph.pathGraph 2).ne_of_adj ((SimpleGraph.pathGraph 2).mem_edgeSet.mp he))).2

/-- On `SimpleGraph.pathGraph 2`, both nodes have curvature `1 / 2` and the single link weight
satisfies `dc/dt = 2 c²`. -/
theorem pathTwo_linkWeightRicciFlowRHS_of_ne {w₀ : Sym2 (Fin 2) → ℝ} (hc₀ : 0 < w₀ s(0, 1))
    {i j : Fin 2} (hij : i ≠ j) :
    linkWeightRicciFlowRHS (weightedResistorNetwork (SimpleGraph.pathGraph 2) w₀) i j =
      2 * (w₀ s(0, 1)) ^ 2 := by
  have hw₀ : ∀ e ∈ (SimpleGraph.pathGraph 2).edgeSet, 0 < w₀ e := fun e he ↦ by
    rwa [pathGraphTwo_eq_of_mem_edgeSet he]
  have hsum : (Finset.univ.filter fun k : Fin 2 ↦ k ≠ i ∧ k ≠ j) = ∅ := by
    ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  obtain ⟨hadj, hsij⟩ := pathGraphTwo_adj_and_edge hij
  rw [linkWeightRicciFlowRHS_def, hsum, Finset.sum_empty, mul_zero, zero_add,
    weightedResistorNetwork_conductance_of_adj hadj (hsij ▸ hc₀.le), hsij]
  have hp0 : nodeCurvature (weightedResistorNetwork (SimpleGraph.pathGraph 2) w₀) 0 = 1 / 2 := by
    simpa using nodeCurvature_pathGraph (by decide) hw₀ 0
  have hp1 : nodeCurvature (weightedResistorNetwork (SimpleGraph.pathGraph 2) w₀) 1 = 1 / 2 := by
    simpa using nodeCurvature_pathGraph (by decide) hw₀ 1
  have hk0 : weightedDegree (weightedResistorNetwork (SimpleGraph.pathGraph 2) w₀) 0 =
      w₀ s(0, 1) := pathGraph_weightedDegree_zero (by decide) hw₀
  have hk1 : weightedDegree (weightedResistorNetwork (SimpleGraph.pathGraph 2) w₀) 1 =
      w₀ s(0, 1) := pathGraph_weightedDegree_last (by decide) hw₀
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij ⊢ <;>
    [exact absurd rfl hij; skip; skip; exact absurd rfl hij] <;> (rw [hp0, hp1, hk0, hk1]; ring)

/-- Exact link-weight profile `c(t) = c₀ / (1 - 2 c₀ t)` solving `dc/dt = 2 c²` on
`SimpleGraph.pathGraph 2`. -/
noncomputable def pathTwoRicciFlowWeight (w₀ : Sym2 (Fin 2) → ℝ) (t : ℝ) (e : Sym2 (Fin 2)) : ℝ :=
  w₀ e / (1 - 2 * w₀ e * t)

theorem pathTwoRicciFlowWeight_def (w₀ : Sym2 (Fin 2) → ℝ) (t : ℝ) (e : Sym2 (Fin 2)) :
    pathTwoRicciFlowWeight w₀ t e = w₀ e / (1 - 2 * w₀ e * t) := by
  unfold pathTwoRicciFlowWeight; rfl

@[simp, grind =] theorem pathTwoRicciFlowWeight_zero (w₀ : Sym2 (Fin 2) → ℝ) (e : Sym2 (Fin 2)) :
    pathTwoRicciFlowWeight w₀ 0 e = w₀ e := by rw [pathTwoRicciFlowWeight_def]; simp

/-- Exact nonlinear Laplacian Ricci flow solution `c(t) = c₀ / (1 - 2 c₀ t)` on `pathGraph 2` for
`2 c₀ t < 1`, together with finite-time blowup as `t → (1 / (2 c₀))⁻`. -/
theorem hasDerivAt_pathTwoRicciFlow_laplacianMatrix {w₀ : Sym2 (Fin 2) → ℝ}
    (hc₀ : 0 < w₀ s(0, 1)) {t : ℝ} (ht : 2 * w₀ s(0, 1) * t < 1) :
    (weightedResistorNetwork (SimpleGraph.pathGraph 2)
        (pathTwoRicciFlowWeight w₀ t)).supportGraph = SimpleGraph.pathGraph 2 ∧
      HasDerivAt (fun s ↦ (weightedResistorNetwork (SimpleGraph.pathGraph 2)
          (pathTwoRicciFlowWeight w₀ s)).laplacianMatrix)
        (laplacianRicciFlowRHS (weightedResistorNetwork (SimpleGraph.pathGraph 2)
          (pathTwoRicciFlowWeight w₀ t))) t ∧
      Tendsto (fun s ↦ pathTwoRicciFlowWeight w₀ s s(0, 1))
        (𝓝[<] (1 / (2 * w₀ s(0, 1)))) atTop := by
  have hw_pos : ∀ {s : ℝ}, 2 * w₀ s(0, 1) * s < 1 →
      ∀ e ∈ (SimpleGraph.pathGraph 2).edgeSet, 0 < pathTwoRicciFlowWeight w₀ s e := fun hs e he ↦ by
    rw [pathGraphTwo_eq_of_mem_edgeSet he, pathTwoRicciFlowWeight_def]
    exact div_pos hc₀ (by linarith)
  refine ⟨weightedResistorNetwork_supportGraph _ (hw_pos ht), ?_,
    (tendsto_const_div_one_sub_mul_atTop hc₀ (mul_pos two_pos hc₀)).congr
      fun s ↦ (pathTwoRicciFlowWeight_def w₀ s s(0, 1)).symm⟩
  refine hasDerivAt_laplacian_of_offDiag fun {i j} hij ↦ ?_
  obtain ⟨hadj, hsij⟩ := pathGraphTwo_adj_and_edge hij
  have hev : (fun s ↦ (weightedResistorNetwork (SimpleGraph.pathGraph 2)
      (pathTwoRicciFlowWeight w₀ s)).laplacianMatrix i j) =ᶠ[𝓝 t]
      fun s ↦ -(w₀ s(0, 1) / (1 - 2 * w₀ s(0, 1) * s)) := by
    filter_upwards [(isOpen_lt (continuous_const.mul continuous_id') continuous_const).mem_nhds ht]
      with s hs
    rw [ResistorNetwork.laplacianMatrix_apply_ne _ hij, weightedResistorNetwork_conductance_of_adj
      hadj (hw_pos hs _ ((SimpleGraph.pathGraph 2).mem_edgeSet.mpr hadj)).le, hsij,
      pathTwoRicciFlowWeight_def]
  have hct_pos : 0 < pathTwoRicciFlowWeight w₀ t s(0, 1) :=
    hw_pos ht _ (hsij ▸ (SimpleGraph.pathGraph 2).mem_edgeSet.mpr hadj)
  rw [← neg_neg (laplacianRicciFlowRHS _ i j), neg_laplacianRicciFlowRHS_of_ne _ hij,
    pathTwo_linkWeightRicciFlowRHS_of_ne hct_pos hij, pathTwoRicciFlowWeight_def]
  exact (hasDerivAt_neg_riccati_div (by linarith)).congr_of_eventuallyEq hev

end PathGraphFlow

/-! ### 3. Intended-Domain Concrete Witnesses (`K_3` and `P_4`) -/

section Witnesses

/-- Concrete `K_3` witness simultaneously verifying the resistance Ricci flow potential `4 / 3`,
strict potential dissipation `< 0`, off-diagonal velocity `-4 / 3 ≠ -2 / 3`, closed-form
matrix Riccati derivative, and finite-time blowup at `t = 1 / 2`. -/
theorem exists_K3_ricciFlow_and_errata_witness :
    let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1)
    N.Connected ∧
      ricciFlowPotential N.laplacianMatrix (resistanceMatrix N) = 4 / 3 ∧
      -(1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, (resistanceRicciFlowRHS N i j) ^ 2 < 0 ∧
      resistanceRicciFlowRHS N 0 1 = -4 / 3 ∧
      resistanceRicciFlowRHS N 0 1 ≠ -2 / 3 ∧
      laplacianRicciFlowRHS N = (2 / 3 : ℝ) • (N.laplacianMatrix ^ 2) ∧
      HasDerivAt (nodeTransitiveLaplacianFlow N.laplacianMatrix)
        ((2 / 3 : ℝ) • (nodeTransitiveLaplacianFlow N.laplacianMatrix 0 ^ 2)) 0 ∧
      Tendsto (fun t : ℝ ↦ ‖(nodeTransitiveLaplacianFlow N.laplacianMatrix t).mulVec ![1, -1, 0]‖)
        (𝓝[<] (1 / 2 : ℝ)) atTop := by
  dsimp only; set N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1)
  obtain ⟨hconnN, _, _, _, _, hnode, hpair, _⟩ := exists_K3_curvature_witness
  obtain ⟨hconnG, hvt⟩ := connected_and_vt_top_fin3
  have hpot : ricciFlowPotential N.laplacianMatrix (resistanceMatrix N) = 4 / 3 := by
    rw [ricciFlowPotential_eq_dotProduct_mulVec hconnN]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, resistanceMatrix_apply,
      nodeCurvatureVec_apply]
    rw [N.effectiveResistance_self, (hpair 0 1 (by decide)).1, (hpair 0 2 (by decide)).1,
      (hpair 1 0 (by decide)).1, (hpair 1 2 (by decide)).1, (hpair 2 0 (by decide)).1,
      (hpair 2 1 (by decide)).1, (hnode 0).2.2, (hnode 1).2.2, (hnode 2).2.2]; norm_num
  have hvel : resistanceRicciFlowRHS N 0 1 = -4 / 3 := by
    simpa [N] using nodeTransitive_resistanceRicciFlowRHS_of_ne hconnG hvt one_pos
      (show (0 : Fin 3) ≠ 1 by decide)
  have hlap : laplacianRicciFlowRHS N = (2 / 3 : ℝ) • (N.laplacianMatrix ^ 2) := by
    simpa [N] using nodeTransitive_laplacianRicciFlowRHS hconnG hvt one_pos
  have hL (i j : Fin 3) : N.laplacianMatrix i j = if i = j then 2 else -1 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, N.laplacianMatrix_apply_diag, ← weightedDegree_def]
      exact (hnode i).2.1
    · simp only [hij, ↓reduceIte, N.laplacianMatrix_apply_ne hij, neg_inj]
      exact weightedResistorNetwork_conductance_of_adj (hij : (⊤ : SimpleGraph (Fin 3)).Adj i j)
        zero_le_one
  have hbound (v : Fin 3 → ℝ) : v ⬝ᵥ N.laplacianMatrix.mulVec v ≤ 3 * (v ⬝ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hL]
    norm_num; nlinarith [sq_nonneg (v 0 + v 1 + v 2)]
  have hd0 := hasDerivAt_nodeTransitiveLaplacianFlow N.posSemidef_laplacianMatrix hbound
    (t := 0) (by norm_num)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hd0
  have heig : N.laplacianMatrix.mulVec ![1, -1, 0] = (3 : ℝ) • ![1, -1, 0] := by
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hL, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> norm_num
  have hv_ne : (![1, -1, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  have hblow := tendsto_norm_nodeTransitiveLaplacianFlow_mulVec_atTop N.laplacianMatrix_transpose
    hv_ne heig (by norm_num : (0 : ℝ) < 3)
  rw [show (Fintype.card (Fin 3) : ℝ) / (2 * 3) = 1 / 2 by norm_num] at hblow
  exact ⟨hconnN, hpot, ricciFlowPotential_deriv_neg_of_connected hconnN (by decide), hvel,
    by rw [hvel]; norm_num, hlap, hd0, hblow⟩

/-- Concrete `P_4` (`SimpleGraph.pathGraph 4`) witness verifying the end-link velocity `1`, zero
interior and non-edge velocities, nonlinear Ricci flow ODE at `t = 1 / 2`, end-link blowup as
`t → 1⁻`, and effective-resistance collapse `ω_{0,1}(t) → 0` as `t → 1⁻`. -/
theorem exists_P4_ricciFlow_witness :
    let h34 : 3 ≤ 4 := by decide
    let w₀ : Sym2 (Fin 4) → ℝ := fun _ ↦ 1
    let N_P4 : ℝ → ResistorNetwork (Fin 4) :=
      fun t ↦ weightedResistorNetwork (SimpleGraph.pathGraph 4) (pathRicciFlowWeight 4 h34 w₀ t)
    (N_P4 0).Connected ∧
      linkWeightRicciFlowRHS (N_P4 0) 0 1 = 1 ∧
      linkWeightRicciFlowRHS (N_P4 0) 1 2 = 0 ∧
      linkWeightRicciFlowRHS (N_P4 0) 0 2 = 0 ∧
      pathRicciFlowWeight 4 h34 w₀ (1 / 2) s(0, 1) = 2 ∧
      HasDerivAt (fun s ↦ (N_P4 s).laplacianMatrix) (laplacianRicciFlowRHS (N_P4 (1 / 2)))
        (1 / 2) ∧
      Tendsto (fun t ↦ pathRicciFlowWeight 4 h34 w₀ t s(0, 1)) (𝓝[<] 1) atTop ∧
      Tendsto (fun t ↦ (N_P4 t).effectiveResistance 0 1) (𝓝[<] 1) (𝓝 0) := by
  have h34 : 3 ≤ 4 := by decide
  let w₀ : Sym2 (Fin 4) → ℝ := fun _ ↦ 1
  have hw₀ : ∀ e ∈ (SimpleGraph.pathGraph 4).edgeSet, 0 < w₀ e := fun _ _ ↦ one_pos
  have hN0 : weightedResistorNetwork (SimpleGraph.pathGraph 4) (pathRicciFlowWeight 4 h34 w₀ 0) =
      weightedResistorNetwork (SimpleGraph.pathGraph 4) w₀ := by
    congr 1; ext e; exact pathRicciFlowWeight_zero 4 h34 w₀ e
  have hconnP4 : (SimpleGraph.pathGraph 4).Connected := SimpleGraph.Connected.mk fun u v ↦ by
    have h01 : (SimpleGraph.pathGraph 4).Reachable 0 1 :=
      SimpleGraph.Adj.reachable (by simp [SimpleGraph.pathGraph_adj])
    have h12 : (SimpleGraph.pathGraph 4).Reachable 1 2 :=
      SimpleGraph.Adj.reachable (by simp [SimpleGraph.pathGraph_adj])
    have h23 : (SimpleGraph.pathGraph 4).Reachable 2 3 :=
      SimpleGraph.Adj.reachable (by simp [SimpleGraph.pathGraph_adj])
    have h0 (x : Fin 4) : (SimpleGraph.pathGraph 4).Reachable 0 x := by
      fin_cases x <;> [exact .rfl; exact h01; exact h01.trans h12; exact (h01.trans h12).trans h23]
    exact (h0 u).symm.trans (h0 v)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hN0]; exact (weightedResistorNetwork_connected_iff _ hw₀).mpr hconnP4
  · rw [hN0, pathGraph_linkWeightRicciFlowRHS_of_ne h34 hw₀ (by decide)]; norm_num [w₀]
  · rw [hN0, pathGraph_linkWeightRicciFlowRHS_of_ne h34 hw₀ (by decide)]; simp
  · rw [hN0, pathGraph_linkWeightRicciFlowRHS_of_ne h34 hw₀ (by decide)]; simp
  · rw [pathRicciFlowWeight_def]; norm_num [w₀]
  · exact hasDerivAt_pathRicciFlow_laplacianMatrix h34 hw₀ (by norm_num [w₀]) (by norm_num [w₀])
  · simpa only [Fin.zero_eta, Fin.mk_one, w₀, div_one] using
      tendsto_pathRicciFlowWeight_atTop h34 w₀ (Or.inl rfl) one_pos
  · have h := tendsto_pathRicciFlow_effectiveResistance_zero h34 w₀ one_pos
    rw [Fin.zero_eta, Fin.mk_one, show 1 / w₀ s(0, 1) = (1 : ℝ) by norm_num [w₀]] at h
    exact h

end Witnesses

attribute [nolint defsWithUnderscore]
  nodeTransitiveLaplacianFlow pathRicciFlowWeight pathTwoRicciFlowWeight

end Papers.arxiv_2201_06385

end
