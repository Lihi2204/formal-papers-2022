module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xu Xu, Chao Zheng, "A new proof for global rigidity of vertex scaling on polyhedral surfaces",
arXiv:2204.08172 (arXiv:2204.08172v1), https://arxiv.org/abs/2204.08172. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Geometry.DiscreteConformal.EuclideanExtension
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Analysis.Analytic.Submanifold.Basic

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Analytic.Submanifold.Graph
import TauCeti.Analysis.Analytic.Submanifold.Transport

/-!
# Euclidean Vertex-Scaling Admissible Space, Circumcenter Geometry, and Angle Extensions

Formalizes the single-triangle Euclidean vertex-scaling admissible space theory and angle extension
of Section 5 of Xu Xu and Chao Zheng, *A new proof for global rigidity of vertex scaling on
polyhedral surfaces* (`arXiv:2204.08172v1`): $\Omega^E_{ijk}(\widetilde{l}) \subseteq \mathbb{R}^3$,
$\Omega^E_{ijk} \subseteq \mathbb{R}^3_{>0} \times \mathbb{R}^3$, the Heron quadratic criterion
$Q^E > 0$, the sign functions $h^E_q$ and degenerate sign trichotomy, the planar circumcenter
signed-distance formula, the closed real-analytic-graph degenerate regions $V_\alpha$,
contractibility and simple connectedness of $\Omega^E_{ijk}(\widetilde{l})$, path-connectedness of
$\Omega^E_{ijk}$, and the continuous extension $\widetilde{\alpha}_i : \mathbb{R}^3 \to [0, \pi]$.

## Main declarations

- `Papers.arxiv_2204_08172.euclidScalingEtaVec`,
  `Papers.arxiv_2204_08172.euclidScalingEdgeLen`,
  `Papers.arxiv_2204_08172.euclidAdmissibleSpace`,
  `Papers.arxiv_2204_08172.euclidParamAdmissibleSpace`: vertex-scaling weights, scaled edge
  lengths, admissible spaces, openness, shift invariance, and bridges to `euclidEdgeLen`,
  `EuclidTriStructCond`, and `IsEuclidTriAdmissible`.
- `Papers.arxiv_2204_08172.euclidQuadraticQ`,
  `Papers.arxiv_2204_08172.heron_prod_euclidScalingEdgeLen_eq`,
  `Papers.arxiv_2204_08172.euclidHeronSq_eq_exp_mul_euclidQuadraticQ`,
  `Papers.arxiv_2204_08172.mem_euclidAdmissibleSpace_iff_euclidQuadraticQ_pos`,
  `Papers.arxiv_2204_08172.euclidSignH`,
  `Papers.arxiv_2204_08172.euclidQuadraticQ_eq_sum_signH`,
  `Papers.arxiv_2204_08172.not_two_euclidSignH_nonpos`,
  `Papers.arxiv_2204_08172.existsUnique_euclidSignH_neg_of_degen`: quadratic criterion $Q^E > 0$,
  linear sign functions $h^E_q$, and degenerate sign trichotomy.
- `Papers.arxiv_2204_08172.exists_planar_realization_euclidScaling`,
  `Papers.arxiv_2204_08172.existsUnique_circumcenter_of_planar_realization`,
  `Papers.arxiv_2204_08172.euclidEdgeSubmodule`,
  `Papers.arxiv_2204_08172.euclidEdgeLineProj`,
  `Papers.arxiv_2204_08172.euclidEdgeInwardNormal`,
  `Papers.arxiv_2204_08172.euclidCircumEdgeSignedDist`,
  `Papers.arxiv_2204_08172.euclidPlanarArea`,
  `Papers.arxiv_2204_08172.euclidPlanarArea_eq_base_mul_height`,
  `Papers.arxiv_2204_08172.abs_euclidCircumEdgeSignedDist_eq_dist_proj`,
  `Papers.arxiv_2204_08172.euclidCircumEdgeSignedDist_eq_euclidSignH`: planar realizations in
  `EuclideanSpace ℝ (Fin 2)`, unique circumcenter, orthogonal-projection signed distance to edges,
  Euclidean triangle area, and the signed-distance identity for $h^E_i$.
- `Papers.arxiv_2204_08172.euclidDegenRegionV`, `Papers.arxiv_2204_08172.euclidThreshU`,
  `Papers.arxiv_2204_08172.mem_euclidDegenRegionV_iff_le_threshU`,
  `Papers.arxiv_2204_08172.mem_frontier_euclidDegenRegionV_iff`,
  `Papers.arxiv_2204_08172.analyticOnNhd_euclidThreshU`,
  `Papers.arxiv_2204_08172.isAnalyticSubmanifold_frontier_euclidDegenRegionV`,
  `Papers.arxiv_2204_08172.not_compl_euclidAdmissibleSpace_eq_printed_formula_witness`: closed
  degenerate regions $V_q$, sharp real-analytic threshold graphs, $2$-dimensional real-analytic
  boundary submanifolds, and counterexample witness for the printed threshold display.
- `Papers.arxiv_2204_08172.euclidTriangleIneqCone`,
  `Papers.arxiv_2204_08172.euclidAdmissibleHomeomorphCone`,
  `Papers.arxiv_2204_08172.euclidAdmissibleSpace_nonempty`,
  `Papers.arxiv_2204_08172.contractibleSpace_euclidAdmissibleSpace`,
  `Papers.arxiv_2204_08172.simplyConnectedSpace_euclidAdmissibleSpace`,
  `Papers.arxiv_2204_08172.isSimplyConnected_euclidAdmissibleSpace`,
  `Papers.arxiv_2204_08172.compl_euclidAdmissibleSpace_eq_iUnion`,
  `Papers.arxiv_2204_08172.euclidDegenRegionV_pairwise_disjoint`,
  `Papers.arxiv_2204_08172.isClosed_euclidDegenRegionV`,
  `Papers.arxiv_2204_08172.isPathConnected_euclidParamAdmissibleSpace`,
  `Papers.arxiv_2204_08172.isConnected_euclidParamAdmissibleSpace`: homeomorphism onto the open
  convex triangle-inequality cone, contractibility, simple connectedness, and connectedness of
  $\Omega^E_{ijk}$.
- `Papers.arxiv_2204_08172.euclidScalingAngleExt`,
  `Papers.arxiv_2204_08172.euclidScalingAngleExt_eq_euclidAngleExt`,
  `Papers.arxiv_2204_08172.continuous_euclidScalingAngleExt`,
  `Papers.arxiv_2204_08172.euclidScalingAngleExt_sum_eq_pi`: global continuous extension of
  Euclidean inner angles and global $\pi$ angle-sum identity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.08172v1`), Section 5
(, lines 581--647 and 688--691):
- $\Omega^E_{ijk}(\widetilde{l})$ and $\Omega^E_{ijk}$ (`main.tex:584-594`):
  `euclidScalingEtaVec`, `euclidScalingEdgeLen`, `euclidAdmissibleSpace`,
  `euclidParamAdmissibleSpace`.
- Lemma  (`main.tex:595-603`): `euclidQuadraticQ`,
  `heron_prod_euclidScalingEdgeLen_eq`, `euclidHeronSq_eq_exp_mul_euclidQuadraticQ`,
  `mem_euclidAdmissibleSpace_iff_euclidQuadraticQ_pos`.
- Equations  and Lemma
  (`main.tex:604-623`): `euclidSignH`, `euclidQuadraticQ_eq_sum_signH`,
  `not_two_euclidSignH_nonpos`, `existsUnique_euclidSignH_neg_of_degen`.
- Remark  (`main.tex:624-636`):
  `exists_planar_realization_euclidScaling`, `existsUnique_circumcenter_of_planar_realization`,
  `euclidCircumEdgeSignedDist`, `euclidPlanarArea`, `abs_euclidCircumEdgeSignedDist_eq_dist_proj`,
  `euclidCircumEdgeSignedDist_eq_euclidSignH`.
- Theorem  and its corollary (`main.tex:638-646`):
  `euclidDegenRegionV`, `euclidThreshU`, `mem_euclidDegenRegionV_iff_le_threshU`,
  `mem_frontier_euclidDegenRegionV_iff`, `analyticOnNhd_euclidThreshU`,
  `isAnalyticSubmanifold_frontier_euclidDegenRegionV`, `isClosed_euclidDegenRegionV`,
  `euclidDegenRegionV_pairwise_disjoint`, `compl_euclidAdmissibleSpace_eq_iUnion`,
  `euclidAdmissibleSpace_nonempty`, `contractibleSpace_euclidAdmissibleSpace`,
  `simplyConnectedSpace_euclidAdmissibleSpace`, `isSimplyConnected_euclidAdmissibleSpace`,
  `isPathConnected_euclidParamAdmissibleSpace`, `isConnected_euclidParamAdmissibleSpace`.
- Lemma  (`main.tex:688-690`): `euclidScalingAngleExt`,
  `euclidScalingAngleExt_eq_euclidAngleExt`, `continuous_euclidScalingAngleExt`,
  `euclidScalingAngleExt_sum_eq_pi`.

## Formalization Notes

In `arXiv:2204.08172v1`, Theorem  (`main.tex:643`) prints
$V_i = \{(u_i, u_j, u_k) \in \mathbb{R}^3 \mid u_i \le -\ln(\widetilde{l}_j^2 e^{-u_j}
+ \widetilde{l}_k^2 e^{-u_k}) + 2\ln\widetilde{l}_i\}$, omitting the cross term
$2 \widetilde{l}_j \widetilde{l}_k e^{-(u_j + u_k)/2}$ inside the logarithm. Solving
$l_j + l_k \le l_i$ gives
$u_i \le -2\ln(\widetilde{l}_j e^{-u_j / 2} + \widetilde{l}_k e^{-u_k / 2}) + 2\ln\widetilde{l}_i
= -\ln((\widetilde{l}_j e^{-u_j / 2} + \widetilde{l}_k e^{-u_k / 2})^2) + 2\ln\widetilde{l}_i$
(`euclidThreshU`, `euclidThreshU_eq_neg_log_sq`, `mem_euclidDegenRegionV_iff_le_threshU`). The
printed inequality characterizes the right/obtuse locus $h^E_i \le 0$
(`euclidSignH_nonpos_iff_le_printed_bound`), which meets $\Omega^E_{ijk}(\widetilde{l})$ on
$\widetilde{l} = (1, 1, 1)$ at $u = (-\ln 2, 0, 0)$
(`not_compl_euclidAdmissibleSpace_eq_printed_formula_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2204_08172

open DiscreteConformal Set Filter
open scoped Topology RealInnerProductSpace

/-! ### 1. Euclidean Vertex-Scaling Weights, Edge Lengths, and Admissible Spaces -/

private lemma fin3_add_one_add_one (k : Fin 3) : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
private lemma fin3_add_one_add_two (k : Fin 3) : k + 1 + 2 = k := by fin_cases k <;> rfl
private lemma fin3_add_two_add_one (k : Fin 3) : k + 2 + 1 = k := by fin_cases k <;> rfl
private lemma fin3_add_two_add_two (k : Fin 3) : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl

private lemma fin3_triple_eq (a b c : Fin 3) (h1 : b ≠ a) (h2 : c ≠ a) (h3 : b ≠ c) :
    (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by
  revert a b c; decide

private lemma perm_fin3_pair (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (σ (k + 1) = σ k + 1 ∧ σ (k + 2) = σ k + 2) ∨
      (σ (k + 1) = σ k + 2 ∧ σ (k + 2) = σ k + 1) :=
  fin3_triple_eq (σ k) (σ (k + 1)) (σ (k + 2))
    (fun h ↦ by have := σ.injective h; fin_cases k <;> cases this)
    (fun h ↦ by have := σ.injective h; fin_cases k <;> cases this)
    (fun h ↦ by have := σ.injective h; fin_cases k <;> cases this)

/-- Euclidean vertex-scaling edge-weight vector $\eta_k(\widetilde{l}) = \widetilde{l}_k^2 / 2$
matching `DiscreteConformal.euclidEdgeLen (fun _ ↦ 0)`. -/
noncomputable def euclidScalingEtaVec (ltilde : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k ↦ ltilde k ^ 2 / 2

lemma euclidScalingEtaVec_def (ltilde : Fin 3 → ℝ) :
    euclidScalingEtaVec ltilde = fun k ↦ ltilde k ^ 2 / 2 := rfl
@[simp, grind =] lemma euclidScalingEtaVec_apply (ltilde : Fin 3 → ℝ) (k : Fin 3) :
    euclidScalingEtaVec ltilde k = ltilde k ^ 2 / 2 := rfl
lemma euclidScalingEtaVec_comp_perm (σ : Equiv.Perm (Fin 3)) (ltilde : Fin 3 → ℝ) :
    euclidScalingEtaVec (ltilde ∘ σ) = euclidScalingEtaVec ltilde ∘ σ := rfl

/-- Euclidean vertex-scaling edge length $l_k = \widetilde{l}_k e^{(u_{k+1} + u_{k+2}) / 2}$
opposite vertex `k : Fin 3`. -/
noncomputable def euclidScalingEdgeLen (ltilde u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  ltilde k * Real.exp ((u (k + 1) + u (k + 2)) / 2)

lemma euclidScalingEdgeLen_def (ltilde u : Fin 3 → ℝ) (k : Fin 3) :
    euclidScalingEdgeLen ltilde u k = ltilde k * Real.exp ((u (k + 1) + u (k + 2)) / 2) := rfl

@[simp, grind =] lemma euclidScalingEdgeLen_zero (ltilde : Fin 3 → ℝ) (k : Fin 3) :
    euclidScalingEdgeLen ltilde 0 k = ltilde k := by
  rw [euclidScalingEdgeLen_def, Pi.zero_apply, Pi.zero_apply, add_zero, zero_div, Real.exp_zero,
    mul_one]

@[simp, grind =] lemma euclidScalingEdgeLen_comp_perm (σ : Equiv.Perm (Fin 3))
    (ltilde u : Fin 3 → ℝ) (k : Fin 3) :
    euclidScalingEdgeLen (ltilde ∘ σ) (u ∘ σ) k = euclidScalingEdgeLen ltilde u (σ k) := by
  simp only [euclidScalingEdgeLen_def, Function.comp_apply]
  rcases perm_fin3_pair σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, add_comm]]

lemma euclidScalingEdgeLen_add_const (ltilde u : Fin 3 → ℝ) (c : ℝ) (k : Fin 3) :
    euclidScalingEdgeLen ltilde (fun i ↦ u i + c) k =
      Real.exp c * euclidScalingEdgeLen ltilde u k := by
  rw [euclidScalingEdgeLen_def, euclidScalingEdgeLen_def,
    show (u (k + 1) + c + (u (k + 2) + c)) / 2 = c + (u (k + 1) + u (k + 2)) / 2 by ring,
    Real.exp_add]; ring

lemma euclidScalingEdgeLen_pos {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) (u : Fin 3 → ℝ)
    (k : Fin 3) : 0 < euclidScalingEdgeLen ltilde u k :=
  mul_pos (hl k) (Real.exp_pos _)

lemma euclidScalingEdgeLen_sq (ltilde u : Fin 3 → ℝ) (k : Fin 3) :
    euclidScalingEdgeLen ltilde u k ^ 2 =
      euclidEdgeLenSq (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u k := by
  rw [euclidScalingEdgeLen_def, euclidEdgeLenSq_def, euclidScalingEtaVec_apply, mul_pow,
    ← Real.exp_nat_mul, Nat.cast_ofNat,
    show 2 * ((u (k + 1) + u (k + 2)) / 2) = u (k + 1) + u (k + 2) by ring]; ring

/-- Bridge from `euclidScalingEdgeLen` to `DiscreteConformal.euclidEdgeLen` for `ε ≡ 0` and
`η = euclidScalingEtaVec ltilde` whenever `∀ k, 0 ≤ ltilde k`. -/
lemma euclidScalingEdgeLen_eq_euclidEdgeLen {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 ≤ ltilde k)
    (u : Fin 3 → ℝ) (k : Fin 3) :
    euclidScalingEdgeLen ltilde u k =
      euclidEdgeLen (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u k := by
  have hnn : 0 ≤ euclidScalingEdgeLen ltilde u k := mul_nonneg (hl k) (Real.exp_pos _).le
  rw [euclidEdgeLen_def, ← euclidScalingEdgeLen_sq, Real.sqrt_sq hnn]

/-- For strictly positive initial edge lengths `∀ k, 0 < ltilde k`, the Euclidean vertex-scaling
weights `(ε ≡ 0, euclidScalingEtaVec ltilde)` satisfy `DiscreteConformal.EuclidTriStructCond`. -/
theorem euclidTriStructCond_euclidScaling {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    EuclidTriStructCond (fun _ ↦ 0) (euclidScalingEtaVec ltilde) := by
  rw [euclidTriStructCond_iff]
  refine ⟨fun _ ↦ Or.inl rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hk := hl k; simp only [zero_mul, zero_add, euclidScalingEtaVec_apply]; positivity
  · simp only [zero_mul, zero_add, euclidScalingEtaVec_apply]; positivity

/-- Single-triangle Euclidean admissible space $\Omega^E_{ijk}(\widetilde{l}) \subseteq
\mathbb{R}^3$ of discrete conformal factors `u : Fin 3 → ℝ` satisfying all three strict triangle
inequalities for `euclidScalingEdgeLen ltilde u`. -/
def euclidAdmissibleSpace (ltilde : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {u | ∀ k : Fin 3, euclidScalingEdgeLen ltilde u k <
    euclidScalingEdgeLen ltilde u (k + 1) + euclidScalingEdgeLen ltilde u (k + 2)}

lemma euclidAdmissibleSpace_def (ltilde : Fin 3 → ℝ) :
    euclidAdmissibleSpace ltilde =
      {u | ∀ k : Fin 3, euclidScalingEdgeLen ltilde u k <
        euclidScalingEdgeLen ltilde u (k + 1) + euclidScalingEdgeLen ltilde u (k + 2)} := rfl
@[simp, grind =] lemma mem_euclidAdmissibleSpace {ltilde u : Fin 3 → ℝ} :
    u ∈ euclidAdmissibleSpace ltilde ↔
      ∀ k : Fin 3, euclidScalingEdgeLen ltilde u k <
        euclidScalingEdgeLen ltilde u (k + 1) + euclidScalingEdgeLen ltilde u (k + 2) := Iff.rfl

/-- Parameterized Euclidean admissible space $\Omega^E_{ijk} \subseteq \mathbb{R}^3_{>0} \times
\mathbb{R}^3$ of pairs `(ltilde, u)` with `∀ k, 0 < ltilde k` and
`u ∈ euclidAdmissibleSpace ltilde`. -/
def euclidParamAdmissibleSpace : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | (∀ k : Fin 3, 0 < p.1 k) ∧ p.2 ∈ euclidAdmissibleSpace p.1}

lemma euclidParamAdmissibleSpace_def :
    euclidParamAdmissibleSpace =
      {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        (∀ k : Fin 3, 0 < p.1 k) ∧ p.2 ∈ euclidAdmissibleSpace p.1} := rfl
@[simp, grind =] lemma mem_euclidParamAdmissibleSpace {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} :
    p ∈ euclidParamAdmissibleSpace ↔ (∀ k : Fin 3, 0 < p.1 k) ∧ p.2 ∈ euclidAdmissibleSpace p.1 :=
  Iff.rfl

/-- Bridge: for `∀ k, 0 < ltilde k`, membership in `euclidAdmissibleSpace ltilde` is equivalent to
`DiscreteConformal.IsEuclidTriAdmissible (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u`. -/
theorem mem_euclidAdmissibleSpace_iff_isEuclidTriAdmissible {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) {u : Fin 3 → ℝ} :
    u ∈ euclidAdmissibleSpace ltilde ↔
      IsEuclidTriAdmissible (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u := by
  rw [mem_euclidAdmissibleSpace, isEuclidTriAdmissible_iff]
  have hs := (euclidTriStructCond_euclidScaling hl).edgeLenSq_pos u
  have hlen : ∀ k, euclidEdgeLen (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u k =
      euclidScalingEdgeLen ltilde u k := fun k ↦
    (euclidScalingEdgeLen_eq_euclidEdgeLen (fun a ↦ (hl a).le) u k).symm
  simp only [hs, forall_const, true_and, hlen]

/-- Invariance of `euclidAdmissibleSpace` under uniform conformal shifts
$u \mapsto u + c\mathbf{1}$. -/
theorem mem_euclidAdmissibleSpace_add_const (ltilde u : Fin 3 → ℝ) (c : ℝ) :
    (fun i ↦ u i + c) ∈ euclidAdmissibleSpace ltilde ↔ u ∈ euclidAdmissibleSpace ltilde := by
  simp only [mem_euclidAdmissibleSpace, euclidScalingEdgeLen_add_const, ← mul_add]
  exact forall_congr' fun _ ↦ mul_lt_mul_iff_right₀ (Real.exp_pos c)

lemma mem_euclidAdmissibleSpace_comp_perm (σ : Equiv.Perm (Fin 3)) (ltilde u : Fin 3 → ℝ) :
    (u ∘ σ) ∈ euclidAdmissibleSpace (ltilde ∘ σ) ↔ u ∈ euclidAdmissibleSpace ltilde := by
  simp only [mem_euclidAdmissibleSpace, euclidScalingEdgeLen_comp_perm]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have hk := h (σ.symm k)
    rcases perm_fin3_pair σ (σ.symm k) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Equiv.apply_symm_apply] at hk h1 h2
    · rwa [h1, h2] at hk
    · rw [h1, h2, add_comm] at hk; exact hk
  · rcases perm_fin3_pair σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [rw [h1, h2]; rw [h1, h2, add_comm]] <;> exact h (σ k)

/-- If `ltilde` satisfies the strict triangle inequalities, then `0 ∈ euclidAdmissibleSpace
ltilde`. -/
lemma zero_mem_euclidAdmissibleSpace {ltilde : Fin 3 → ℝ}
    (htri : ∀ k : Fin 3, ltilde k < ltilde (k + 1) + ltilde (k + 2)) :
    (0 : Fin 3 → ℝ) ∈ euclidAdmissibleSpace ltilde := fun k ↦ by
  simpa [euclidScalingEdgeLen_zero] using htri k

private lemma continuous_euclidScalingEdgeLen_pair (k : Fin 3) :
    Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ euclidScalingEdgeLen p.1 p.2 k :=
  ((continuous_apply k).comp continuous_fst).mul <|
    Real.continuous_exp.comp ((((continuous_apply (k + 1)).comp continuous_snd).add
      ((continuous_apply (k + 2)).comp continuous_snd)).div_const 2)

/-- The single-triangle Euclidean admissible space `euclidAdmissibleSpace ltilde` is open in
`Fin 3 → ℝ`. -/
theorem isOpen_euclidAdmissibleSpace (ltilde : Fin 3 → ℝ) :
    IsOpen (euclidAdmissibleSpace ltilde) := by
  have hcont : ∀ k : Fin 3, Continuous (fun u : Fin 3 → ℝ ↦ euclidScalingEdgeLen ltilde u k) :=
    fun k ↦ (continuous_euclidScalingEdgeLen_pair k).comp (continuous_const.prodMk continuous_id)
  rw [show euclidAdmissibleSpace ltilde =
      ⋂ k : Fin 3, {u | euclidScalingEdgeLen ltilde u k <
        euclidScalingEdgeLen ltilde u (k + 1) + euclidScalingEdgeLen ltilde u (k + 2)} by
    ext u; simp [mem_euclidAdmissibleSpace]]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_lt (hcont k) ((hcont (k + 1)).add (hcont (k + 2)))

/-- The parameterized Euclidean admissible space `euclidParamAdmissibleSpace` is open in
`(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
theorem isOpen_euclidParamAdmissibleSpace : IsOpen euclidParamAdmissibleSpace := by
  have hpos : IsOpen {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∀ k : Fin 3, 0 < p.1 k} := by
    rw [show {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∀ k : Fin 3, 0 < p.1 k} =
        ⋂ k : Fin 3, {p | 0 < p.1 k} by ext p; simp]
    exact isOpen_iInter_of_finite fun k ↦
      isOpen_lt continuous_const ((continuous_apply k).comp continuous_fst)
  have htri : IsOpen {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | p.2 ∈ euclidAdmissibleSpace p.1} := by
    rw [show {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | p.2 ∈ euclidAdmissibleSpace p.1} =
        ⋂ k : Fin 3, {p | euclidScalingEdgeLen p.1 p.2 k <
          euclidScalingEdgeLen p.1 p.2 (k + 1) + euclidScalingEdgeLen p.1 p.2 (k + 2)} by
      ext p; simp [mem_euclidAdmissibleSpace]]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_lt (continuous_euclidScalingEdgeLen_pair k)
      ((continuous_euclidScalingEdgeLen_pair _).add (continuous_euclidScalingEdgeLen_pair _))
  exact hpos.inter htri

/-! ### 2. Quadratic Form `Q^E`, Sign Functions `h^E_q`, and Degenerate Sign Trichotomy -/

/-- The Euclidean quadratic form $Q^E(\widetilde{l}, u) = -\widetilde{l}_0^4 \xi_0^2
- \widetilde{l}_1^4 \xi_1^2 - \widetilde{l}_2^4 \xi_2^2 + 2 \widetilde{l}_0^2 \widetilde{l}_1^2
\xi_0 \xi_1 + 2 \widetilde{l}_0^2 \widetilde{l}_2^2 \xi_0 \xi_2
+ 2 \widetilde{l}_1^2 \widetilde{l}_2^2 \xi_1 \xi_2$, where $\xi_k = e^{-u_k}$. -/
noncomputable def euclidQuadraticQ (ltilde u : Fin 3 → ℝ) : ℝ :=
  -(ltilde 0 ^ 4 * Real.exp (-u 0) ^ 2) - ltilde 1 ^ 4 * Real.exp (-u 1) ^ 2 -
    ltilde 2 ^ 4 * Real.exp (-u 2) ^ 2 +
    2 * ltilde 0 ^ 2 * ltilde 1 ^ 2 * Real.exp (-u 0) * Real.exp (-u 1) +
    2 * ltilde 0 ^ 2 * ltilde 2 ^ 2 * Real.exp (-u 0) * Real.exp (-u 2) +
    2 * ltilde 1 ^ 2 * ltilde 2 ^ 2 * Real.exp (-u 1) * Real.exp (-u 2)

lemma euclidQuadraticQ_def (ltilde u : Fin 3 → ℝ) :
    euclidQuadraticQ ltilde u =
      -(ltilde 0 ^ 4 * Real.exp (-u 0) ^ 2) - ltilde 1 ^ 4 * Real.exp (-u 1) ^ 2 -
        ltilde 2 ^ 4 * Real.exp (-u 2) ^ 2 +
        2 * ltilde 0 ^ 2 * ltilde 1 ^ 2 * Real.exp (-u 0) * Real.exp (-u 1) +
        2 * ltilde 0 ^ 2 * ltilde 2 ^ 2 * Real.exp (-u 0) * Real.exp (-u 2) +
        2 * ltilde 1 ^ 2 * ltilde 2 ^ 2 * Real.exp (-u 1) * Real.exp (-u 2) := rfl

@[simp, grind =] lemma euclidQuadraticQ_perm (σ : Equiv.Perm (Fin 3)) (ltilde u : Fin 3 → ℝ) :
    euclidQuadraticQ (ltilde ∘ σ) (u ∘ σ) = euclidQuadraticQ ltilde u := by
  simp only [euclidQuadraticQ_def, Function.comp_apply]
  have h01 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  revert h01 h02 h12; generalize σ 0 = a, σ 1 = b, σ 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> intros <;>
    (try contradiction) <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

private lemma euclidScalingEdgeLen_sq_eq_exp_xi (ltilde u : Fin 3 → ℝ) (k : Fin 3) :
    euclidScalingEdgeLen ltilde u k ^ 2 =
      Real.exp (u 0 + u 1 + u 2) * (ltilde k ^ 2 * Real.exp (-u k)) := by
  rw [euclidScalingEdgeLen_def, mul_pow, mul_left_comm, ← Real.exp_nat_mul, Nat.cast_ofNat,
    ← Real.exp_add]; congr 2
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> ring

/-- Four-factor Heron perimeter product identity for Euclidean vertex-scaled edge lengths:
$(l_0 + l_1 + l_2)(l_0 + l_1 - l_2)(l_0 - l_1 + l_2)(-l_0 + l_1 + l_2) = e^{2(u_0 + u_1 + u_2)}
Q^E(\widetilde{l}, u)$. -/
theorem heron_prod_euclidScalingEdgeLen_eq (ltilde u : Fin 3 → ℝ) :
    let l := euclidScalingEdgeLen ltilde u
    (l 0 + l 1 + l 2) * (l 0 + l 1 - l 2) * (l 0 - l 1 + l 2) * (-l 0 + l 1 + l 2) =
      Real.exp (2 * (u 0 + u 1 + u 2)) * euclidQuadraticQ ltilde u := by
  dsimp only
  set l := euclidScalingEdgeLen ltilde u
  have hpoly : (l 0 + l 1 + l 2) * (l 0 + l 1 - l 2) * (l 0 - l 1 + l 2) * (-l 0 + l 1 + l 2) =
      2 * l 0 ^ 2 * l 1 ^ 2 + 2 * l 0 ^ 2 * l 2 ^ 2 + 2 * l 1 ^ 2 * l 2 ^ 2 -
        (l 0 ^ 2) ^ 2 - (l 1 ^ 2) ^ 2 - (l 2 ^ 2) ^ 2 := by ring
  have hexp2 : Real.exp (2 * (u 0 + u 1 + u 2)) = Real.exp (u 0 + u 1 + u 2) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [hpoly, hexp2, euclidScalingEdgeLen_sq_eq_exp_xi ltilde u 0,
    euclidScalingEdgeLen_sq_eq_exp_xi ltilde u 1, euclidScalingEdgeLen_sq_eq_exp_xi ltilde u 2,
    euclidQuadraticQ_def]; ring

/-- Bridge between `DiscreteConformal.euclidHeronSq` and `euclidQuadraticQ`:
`euclidHeronSq (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u = e^{2(u_0 + u_1 + u_2)} Q^E / 4`. -/
theorem euclidHeronSq_eq_exp_mul_euclidQuadraticQ (ltilde u : Fin 3 → ℝ) :
    euclidHeronSq (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u =
      Real.exp (2 * (u 0 + u 1 + u 2)) * euclidQuadraticQ ltilde u / 4 := by
  have hexp2 : Real.exp (2 * (u 0 + u 1 + u 2)) = Real.exp (u 0 + u 1 + u 2) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [euclidHeronSq_eq_of_index _ _ _ 0, hexp2,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    ← euclidScalingEdgeLen_sq, ← euclidScalingEdgeLen_sq, ← euclidScalingEdgeLen_sq,
    euclidScalingEdgeLen_sq_eq_exp_xi ltilde u 0, euclidScalingEdgeLen_sq_eq_exp_xi ltilde u 1,
    euclidScalingEdgeLen_sq_eq_exp_xi ltilde u 2, euclidQuadraticQ_def]; ring

/-- Quadratic characterization of the Euclidean vertex-scaling admissible space: for positive
initial lengths `∀ k, 0 < ltilde k`, `u ∈ euclidAdmissibleSpace ltilde` holds if and only if
`0 < euclidQuadraticQ ltilde u`. -/
theorem mem_euclidAdmissibleSpace_iff_euclidQuadraticQ_pos {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) {u : Fin 3 → ℝ} :
    u ∈ euclidAdmissibleSpace ltilde ↔ 0 < euclidQuadraticQ ltilde u := by
  rw [mem_euclidAdmissibleSpace_iff_isEuclidTriAdmissible hl,
    isEuclidTriAdmissible_iff_heronSq_pos, euclidHeronSq_eq_exp_mul_euclidQuadraticQ]
  have hs := (euclidTriStructCond_euclidScaling hl).edgeLenSq_pos u
  have hexp : 0 < Real.exp (2 * (u 0 + u 1 + u 2)) := Real.exp_pos _
  simp only [hs, forall_const, true_and]
  exact ⟨fun h ↦ pos_of_mul_pos_right (by linarith) hexp.le, fun h ↦ by positivity⟩

/-- Linear sign function $h^E_q(\widetilde{l}, u) = -\widetilde{l}_q^4 \xi_q
+ \widetilde{l}_q^2 \widetilde{l}_{q+1}^2 \xi_{q+1}
+ \widetilde{l}_q^2 \widetilde{l}_{q+2}^2 \xi_{q+2}$ at vertex `q : Fin 3`, where
$\xi_a = e^{-u_a}$. -/
noncomputable def euclidSignH (ltilde u : Fin 3 → ℝ) (q : Fin 3) : ℝ :=
  -(ltilde q ^ 4 * Real.exp (-u q)) +
    ltilde q ^ 2 * ltilde (q + 1) ^ 2 * Real.exp (-u (q + 1)) +
    ltilde q ^ 2 * ltilde (q + 2) ^ 2 * Real.exp (-u (q + 2))

lemma euclidSignH_def (ltilde u : Fin 3 → ℝ) (q : Fin 3) :
    euclidSignH ltilde u q =
      -(ltilde q ^ 4 * Real.exp (-u q)) +
        ltilde q ^ 2 * ltilde (q + 1) ^ 2 * Real.exp (-u (q + 1)) +
        ltilde q ^ 2 * ltilde (q + 2) ^ 2 * Real.exp (-u (q + 2)) := rfl

@[simp, grind =] lemma euclidSignH_perm (σ : Equiv.Perm (Fin 3)) (ltilde u : Fin 3 → ℝ)
    (q : Fin 3) : euclidSignH (ltilde ∘ σ) (u ∘ σ) q = euclidSignH ltilde u (σ q) := by
  simp only [euclidSignH_def, Function.comp_apply]
  rcases perm_fin3_pair σ q with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; (rw [h1, h2]; ring)]

/-- Decomposition of $Q^E$ in terms of $h^E_0, h^E_1, h^E_2$:
$Q^E(\widetilde{l}, u) = \sum_{q : \mathrm{Fin}\, 3} \xi_q h^E_q(\widetilde{l}, u)$. -/
theorem euclidQuadraticQ_eq_sum_signH (ltilde u : Fin 3 → ℝ) :
    euclidQuadraticQ ltilde u = ∑ q : Fin 3, Real.exp (-u q) * euclidSignH ltilde u q := by
  rw [Fin.sum_univ_three, euclidQuadraticQ_def, euclidSignH_def, euclidSignH_def, euclidSignH_def]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]; ring

/-- At most one of $h^E_0, h^E_1, h^E_2$ can be nonpositive whenever `∀ k, 0 < ltilde k`. -/
lemma not_two_euclidSignH_nonpos {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) (u : Fin 3 → ℝ)
    {r s : Fin 3} (hrs : r ≠ s) (hr : euclidSignH ltilde u r ≤ 0)
    (hs : euclidSignH ltilde u s ≤ 0) : False := by
  have hdiv : ∀ a : Fin 3, euclidSignH ltilde u a ≤ 0 →
      ltilde (a + 1) ^ 2 * Real.exp (-u (a + 1)) + ltilde (a + 2) ^ 2 * Real.exp (-u (a + 2)) ≤
        ltilde a ^ 2 * Real.exp (-u a) := fun a ha ↦ by
    rw [euclidSignH_def] at ha
    have hfac : ltilde a ^ 2 * (ltilde (a + 1) ^ 2 * Real.exp (-u (a + 1)) +
        ltilde (a + 2) ^ 2 * Real.exp (-u (a + 2)) - ltilde a ^ 2 * Real.exp (-u a)) ≤ 0 := by
      linarith
    linarith [nonpos_of_mul_nonpos_right hfac (pow_pos (hl a) 2)]
  have h1 := hdiv r hr; have h2 := hdiv s hs
  have hp0 := mul_pos (pow_pos (hl 0) 2) (Real.exp_pos (-u 0))
  have hp1 := mul_pos (pow_pos (hl 1) 2) (Real.exp_pos (-u 1))
  have hp2 := mul_pos (pow_pos (hl 2) 2) (Real.exp_pos (-u 2))
  revert hrs h1 h2
  fin_cases r <;> fin_cases s <;> intro hrs h1 h2 <;> (try exact absurd rfl hrs) <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h1 h2 <;> linarith

/-- For positive initial edge lengths `∀ k, 0 < ltilde k` and any degenerate conformal factor
`u ∉ euclidAdmissibleSpace ltilde`, there is a unique vertex `q : Fin 3` such that
`euclidSignH ltilde u q < 0` and `0 < euclidSignH ltilde u r` for all `r ≠ q`. -/
theorem existsUnique_euclidSignH_neg_of_degen {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    {u : Fin 3 → ℝ} (hdeg : u ∉ euclidAdmissibleSpace ltilde) :
    ∃! q : Fin 3, euclidSignH ltilde u q < 0 ∧
      ∀ r : Fin 3, r ≠ q → 0 < euclidSignH ltilde u r := by
  have hQ : euclidQuadraticQ ltilde u ≤ 0 :=
    not_lt.mp ((mem_euclidAdmissibleSpace_iff_euclidQuadraticQ_pos hl).not.mp hdeg)
  rw [euclidQuadraticQ_eq_sum_signH, Fin.sum_univ_three] at hQ
  have hex : ∃ q : Fin 3, euclidSignH ltilde u q < 0 := by
    by_contra! hall
    have h0 : Real.exp (-u 0) * euclidSignH ltilde u 0 = 0 := by
      nlinarith [hall 0, hall 1, hall 2, Real.exp_pos (-u 0), Real.exp_pos (-u 1),
        Real.exp_pos (-u 2)]
    have h1 : Real.exp (-u 1) * euclidSignH ltilde u 1 = 0 := by
      nlinarith [hall 0, hall 1, hall 2, Real.exp_pos (-u 0), Real.exp_pos (-u 1),
        Real.exp_pos (-u 2)]
    exact not_two_euclidSignH_nonpos hl u (by decide : (0 : Fin 3) ≠ 1)
      ((mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne').le
      ((mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne').le
  obtain ⟨q, hq⟩ := hex
  refine ⟨q, ⟨hq, fun r hrq ↦ by
    by_contra! hrle; exact not_two_euclidSignH_nonpos hl u hrq hrle hq.le⟩, fun p ⟨hp, _⟩ ↦ ?_⟩
  by_contra hpq; exact not_two_euclidSignH_nonpos hl u hpq hp.le hq.le

/-! ### 3. Planar Realizations, Circumcenter Signed Distance, and Area Identity -/

private noncomputable def perp2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v.ofLp 1, v.ofLp 0]

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma inner_perp2_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, perp2 v⟫ = 0 := by
  rw [inner_fin2]; simp [perp2]; ring

private lemma norm_perp2 (v : EuclideanSpace ℝ (Fin 2)) : ‖perp2 v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [norm_sq_fin2, norm_sq_fin2]; simp [perp2]; ring)

private lemma lagrange_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ ^ 2 + ⟪u, perp2 v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_fin2, inner_fin2, norm_sq_fin2, norm_sq_fin2]; simp [perp2]; ring

private lemma decomp_fin2 {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w = (⟪w, e⟫ / ‖e‖ ^ 2) • e + (⟪w, perp2 e⟫ / ‖e‖ ^ 2) • perp2 e := by
  have hne : e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2 ≠ 0 := by
    rw [← norm_sq_fin2]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  refine PiLp.ext fun j ↦ ?_
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    inner_fin2, norm_sq_fin2]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, perp2, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;> field_simp [hne] <;> ring

/-- Every admissible conformal factor `u ∈ euclidAdmissibleSpace ltilde` (`∀ k, 0 < ltilde k`)
admits an isometric planar realization `P : Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_planar_realization_euclidScaling {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    {u : Fin 3 → ℝ} (hu : u ∈ euclidAdmissibleSpace ltilde) :
    ∃ P : Fin 3 → EuclideanSpace ℝ (Fin 2),
      ∀ i : Fin 3, dist (P (i + 1)) (P (i + 2)) = euclidScalingEdgeLen ltilde u i := by
  have hadm := (mem_euclidAdmissibleSpace_iff_isEuclidTriAdmissible hl).mp hu
  set l := euclidScalingEdgeLen ltilde u
  set H := euclidHeronSq (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u
  have hl2 := euclidScalingEdgeLen_pos hl u 2
  have hH_pos : 0 < H := hadm.heronSq_pos
  have hH_eq : 4 * H = 2 * l 0 ^ 2 * l 1 ^ 2 + 2 * l 0 ^ 2 * l 2 ^ 2 + 2 * l 1 ^ 2 * l 2 ^ 2 -
      l 0 ^ 4 - l 1 ^ 4 - l 2 ^ 4 := by
    dsimp [H]; rw [euclidHeronSq_eq_of_index _ _ _ 0,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      ← euclidScalingEdgeLen_sq, ← euclidScalingEdgeLen_sq, ← euclidScalingEdgeLen_sq]; ring
  set x₂ := (l 1 ^ 2 + l 2 ^ 2 - l 0 ^ 2) / (2 * l 2); set y₂ := Real.sqrt H / l 2
  let P : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ match i with
    | 0 => WithLp.toLp 2 ![0, 0] | 1 => WithLp.toLp 2 ![l 2, 0] | 2 => WithLp.toLp 2 ![x₂, y₂]
  have hx : 2 * l 2 * x₂ = l 1 ^ 2 + l 2 ^ 2 - l 0 ^ 2 :=
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hl2.ne')
  have hy2 : (l 2 * y₂) ^ 2 = H := by rw [mul_div_cancel₀ _ hl2.ne', Real.sq_sqrt hH_pos.le]
  have hx2y2 : x₂ ^ 2 + y₂ ^ 2 = l 1 ^ 2 :=
    mul_left_cancel₀ (by positivity : 4 * l 2 ^ 2 ≠ 0)
      (by linear_combination (2 * l 2 * x₂ + (l 1 ^ 2 + l 2 ^ 2 - l 0 ^ 2)) * hx + 4 * hy2 + hH_eq)
  refine ⟨P, fun i ↦ (sq_eq_sq₀ dist_nonneg (euclidScalingEdgeLen_pos hl u i).le).mp ?_⟩
  rw [dist_eq_norm, norm_sq_fin2]
  fin_cases i
  · change (l 2 - x₂) ^ 2 + (0 - y₂) ^ 2 = l 0 ^ 2; linarith
  · change (x₂ - 0) ^ 2 + (y₂ - 0) ^ 2 = l 1 ^ 2; linarith
  · change (0 - l 2) ^ 2 + (0 - 0) ^ 2 = l 2 ^ 2; ring

/-- Direction submodule $\mathbb{R} \cdot (P_{i+2} - P_{i+1})$ of the edge opposite vertex
`i : Fin 3`. -/
noncomputable def euclidEdgeSubmodule (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ (P (i + 2) - P (i + 1))

lemma euclidEdgeSubmodule_def (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    euclidEdgeSubmodule P i = ℝ ∙ (P (i + 2) - P (i + 1)) := rfl

/-- Orthogonal projection of `X : EuclideanSpace ℝ (Fin 2)` onto the affine line through
`P (i + 1)` and `P (i + 2)`, given by `P (i + 1) + (euclidEdgeSubmodule P i).starProjection
(X - P (i + 1))`. -/
noncomputable def euclidEdgeLineProj (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3)
    (X : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  P (i + 1) + (euclidEdgeSubmodule P i).starProjection (X - P (i + 1))

lemma euclidEdgeLineProj_def (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3)
    (X : EuclideanSpace ℝ (Fin 2)) :
    euclidEdgeLineProj P i X =
      P (i + 1) + (euclidEdgeSubmodule P i).starProjection (X - P (i + 1)) := rfl

/-- Inward unit normal to the edge through `P (i + 1)` and `P (i + 2)` pointing toward vertex
`P i`, defined by normalizing `P i - euclidEdgeLineProj P i (P i)`. -/
noncomputable def euclidEdgeInwardNormal (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  NormedSpace.normalize (P i - euclidEdgeLineProj P i (P i))

lemma euclidEdgeInwardNormal_def (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    euclidEdgeInwardNormal P i = NormedSpace.normalize (P i - euclidEdgeLineProj P i (P i)) := rfl

/-- Signed Euclidean distance $h_{jk, i}$ from `C` to the line through `P (i + 1)` and `P (i + 2)`,
normalized to be positive on the side containing `P i`, zero on the line, and negative on the
opposite side. -/
noncomputable def euclidCircumEdgeSignedDist (P : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (C : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) : ℝ :=
  ⟪C - P (i + 1), euclidEdgeInwardNormal P i⟫

lemma euclidCircumEdgeSignedDist_def (P : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (C : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    euclidCircumEdgeSignedDist P C i = ⟪C - P (i + 1), euclidEdgeInwardNormal P i⟫ := rfl

/-- Euclidean area $S = \frac{1}{2}|(P_1 - P_0)_x (P_2 - P_0)_y - (P_1 - P_0)_y (P_2 - P_0)_x|$ of
the planar triangle with vertices `P : Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclidPlanarArea (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |(P 1 - P 0).ofLp 0 * (P 2 - P 0).ofLp 1 - (P 1 - P 0).ofLp 1 * (P 2 - P 0).ofLp 0| / 2

lemma euclidPlanarArea_def (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    euclidPlanarArea P =
      |(P 1 - P 0).ofLp 0 * (P 2 - P 0).ofLp 1 - (P 1 - P 0).ofLp 1 * (P 2 - P 0).ofLp 0| / 2 :=
  rfl

private lemma abs_inner_perp2_edge_eq_two_area (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    |⟪P i - P (i + 1), perp2 (P (i + 2) - P (i + 1))⟫| = 2 * euclidPlanarArea P := by
  rw [inner_fin2, euclidPlanarArea_def, mul_div_cancel₀ _ two_ne_zero]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
      perp2, WithLp.ofLp_toLp, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> exact congrArg abs (by ring)

private lemma sub_euclidEdgeLineProj_eq (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3)
    (he : P (i + 2) - P (i + 1) ≠ 0) (X : EuclideanSpace ℝ (Fin 2)) :
    X - euclidEdgeLineProj P i X =
      (⟪X - P (i + 1), perp2 (P (i + 2) - P (i + 1))⟫ / ‖P (i + 2) - P (i + 1)‖ ^ 2) •
        perp2 (P (i + 2) - P (i + 1)) := by
  set e := P (i + 2) - P (i + 1); set w := X - P (i + 1)
  set u₁ := (⟪w, e⟫ / ‖e‖ ^ 2) • e; set u₂ := (⟪w, perp2 e⟫ / ‖e‖ ^ 2) • perp2 e
  have hw : w = u₁ + u₂ := decomp_fin2 he w
  have hu₁ : u₁ ∈ euclidEdgeSubmodule P i :=
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
  have hstar : ((euclidEdgeSubmodule P i).starProjection w : EuclideanSpace ℝ (Fin 2)) = u₁ :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hu₁ fun z hz ↦ by
      rw [euclidEdgeSubmodule_def, Submodule.mem_span_singleton] at hz
      obtain ⟨r, rfl⟩ := hz
      change ⟪w - u₁, r • e⟫ = 0
      rw [show w - u₁ = u₂ by rw [hw]; abel, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm e (perp2 e), inner_perp2_self, mul_zero, mul_zero]
  rw [euclidEdgeLineProj_def, show X - (P (i + 1) + (euclidEdgeSubmodule P i).starProjection w) =
    w - (euclidEdgeSubmodule P i).starProjection w by dsimp [w]; abel, hstar, hw]; abel

/-- The projection `euclidEdgeLineProj P i X` belongs to `affineSpan ℝ {P (i + 1), P (i + 2)}` and
`X - euclidEdgeLineProj P i X` is orthogonal to `P (i + 2) - P (i + 1)`. -/
theorem euclidEdgeLineProj_mem_and_orth (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3)
    (X : EuclideanSpace ℝ (Fin 2)) :
    euclidEdgeLineProj P i X ∈ affineSpan ℝ {P (i + 1), P (i + 2)} ∧
      ⟪X - euclidEdgeLineProj P i X, P (i + 2) - P (i + 1)⟫ = 0 := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (Submodule.starProjection_apply_mem (euclidEdgeSubmodule P i) (X - P (i + 1)))
  refine ⟨?_, ?_⟩
  · have hlm : P (i + 1) + t • (P (i + 2) - P (i + 1)) =
        AffineMap.lineMap (P (i + 1)) (P (i + 2)) t := by
      simp [AffineMap.lineMap_apply_module', add_comm]
    rw [euclidEdgeLineProj_def, ← ht, hlm]
    exact AffineMap.lineMap_mem t (mem_affineSpan ℝ (Set.mem_insert _ _))
      (mem_affineSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [euclidEdgeLineProj_def,
      show X - (P (i + 1) + (euclidEdgeSubmodule P i).starProjection (X - P (i + 1))) =
        (X - P (i + 1)) - (euclidEdgeSubmodule P i).starProjection (X - P (i + 1)) by abel]
    exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.mem_span_singleton_self _)

/-- Base-times-altitude formula: for any planar realization `P` with nonzero edge opposite vertex
`i`, `euclidPlanarArea P` equals half the base length times the altitude distance from `P i` to
`euclidEdgeLineProj P i (P i)`. -/
theorem euclidPlanarArea_eq_base_mul_height {P : Fin 3 → EuclideanSpace ℝ (Fin 2)} {i : Fin 3}
    (he : P (i + 2) - P (i + 1) ≠ 0) :
    euclidPlanarArea P =
      dist (P (i + 1)) (P (i + 2)) * dist (P i) (euclidEdgeLineProj P i (P i)) / 2 := by
  have hne : ‖P (i + 2) - P (i + 1)‖ ≠ 0 := norm_ne_zero_iff.mpr he
  rw [dist_comm (P (i + 1)), dist_eq_norm, dist_eq_norm, sub_euclidEdgeLineProj_eq P i he (P i),
    norm_smul, norm_perp2, Real.norm_eq_abs, abs_div, abs_pow, abs_norm,
    abs_inner_perp2_edge_eq_two_area]
  field_simp [hne]

/-- For any planar realization `P` of Euclidean vertex-scaled edge lengths, `euclidPlanarArea P`
equals $\frac{1}{2}\sqrt{\mathrm{euclidHeronSq}}$. -/
theorem euclidPlanarArea_eq_half_sqrt_heronSq {ltilde u : Fin 3 → ℝ}
    {P : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ i : Fin 3, dist (P (i + 1)) (P (i + 2)) = euclidScalingEdgeLen ltilde u i) :
    euclidPlanarArea P =
      Real.sqrt (euclidHeronSq (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u) / 2 := by
  set l := euclidScalingEdgeLen ltilde u
  have hd0 : ‖P 2 - P 1‖ = l 0 := by rw [← dist_eq_norm, dist_comm]; exact hP 0
  have hd1 : ‖P 0 - P 2‖ = l 1 := by rw [← dist_eq_norm, dist_comm]; exact hP 1
  have hd2 : ‖P 0 - P 1‖ = l 2 := by rw [← dist_eq_norm]; exact hP 2
  have hinner : ⟪P 0 - P 1, P 2 - P 1⟫ = (l 2 ^ 2 + l 0 ^ 2 - l 1 ^ 2) / 2 := by
    have hsub : (P 0 - P 1) - (P 2 - P 1) = P 0 - P 2 := by abel
    have hnorm := norm_sub_sq_real (P 0 - P 1) (P 2 - P 1)
    rw [hsub, hd0, hd1, hd2] at hnorm; linarith
  have hlag := lagrange_fin2 (P 0 - P 1) (P 2 - P 1)
  rw [hd2, hd0, hinner] at hlag
  have hsq : (2 * euclidPlanarArea P) ^ 2 =
      euclidHeronSq (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u := by
    rw [← abs_inner_perp2_edge_eq_two_area P 0,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, sq_abs,
      euclidHeronSq_eq_of_index _ _ _ 0,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      ← euclidScalingEdgeLen_sq, ← euclidScalingEdgeLen_sq, ← euclidScalingEdgeLen_sq]
    change ⟪P 0 - P 1, perp2 (P 2 - P 1)⟫ ^ 2 =
      (2 * l 0 ^ 2 * l 1 ^ 2 + 2 * l 0 ^ 2 * l 2 ^ 2 + 2 * l 1 ^ 2 * l 2 ^ 2 -
        (l 0 ^ 2) ^ 2 - (l 1 ^ 2) ^ 2 - (l 2 ^ 2) ^ 2) / 4
    linear_combination hlag
  have hnn : 0 ≤ 2 * euclidPlanarArea P := by rw [euclidPlanarArea_def]; positivity
  linarith [Real.sqrt_sq hnn, congrArg Real.sqrt hsq]

lemma euclidPlanarArea_pos {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    {u : Fin 3 → ℝ} (hu : u ∈ euclidAdmissibleSpace ltilde)
    {P : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ i : Fin 3, dist (P (i + 1)) (P (i + 2)) = euclidScalingEdgeLen ltilde u i) :
    0 < euclidPlanarArea P := by
  rw [euclidPlanarArea_eq_half_sqrt_heronSq hP]
  exact half_pos (Real.sqrt_pos.mpr
    ((mem_euclidAdmissibleSpace_iff_isEuclidTriAdmissible hl).mp hu).heronSq_pos)

private lemma inwardNormal_props {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    {u : Fin 3 → ℝ} (hu : u ∈ euclidAdmissibleSpace ltilde)
    {P : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ i : Fin 3, dist (P (i + 1)) (P (i + 2)) = euclidScalingEdgeLen ltilde u i)
    (i : Fin 3) :
    ‖euclidEdgeInwardNormal P i‖ = 1 ∧
      ⟪P (i + 2) - P (i + 1), euclidEdgeInwardNormal P i⟫ = 0 ∧
      ⟪P i - P (i + 1), euclidEdgeInwardNormal P i⟫ =
        2 * euclidPlanarArea P / euclidScalingEdgeLen ltilde u i ∧
      ∀ C : EuclideanSpace ℝ (Fin 2),
        C - euclidEdgeLineProj P i C =
          euclidCircumEdgeSignedDist P C i • euclidEdgeInwardNormal P i := by
  have he_norm : ‖P (i + 2) - P (i + 1)‖ = euclidScalingEdgeLen ltilde u i := by
    rw [← dist_eq_norm, dist_comm]; exact hP i
  have hl_pos := euclidScalingEdgeLen_pos hl u i
  have he_ne : P (i + 2) - P (i + 1) ≠ 0 := norm_ne_zero_iff.mp (he_norm.symm ▸ hl_pos.ne')
  have h1 : ‖P (i + 2) - P (i + 1)‖ ≠ 0 := norm_ne_zero_iff.mpr he_ne
  set Δ := ⟪P i - P (i + 1), perp2 (P (i + 2) - P (i + 1))⟫
  have hΔ_abs : |Δ| = 2 * euclidPlanarArea P := abs_inner_perp2_edge_eq_two_area P i
  have hS_pos := euclidPlanarArea_pos hl hu hP
  have hΔ_ne : Δ ≠ 0 := abs_ne_zero.mp (hΔ_abs.symm ▸ (by positivity))
  have h2 : |Δ| ≠ 0 := abs_ne_zero.mpr hΔ_ne
  have hsq : Δ ^ 2 = |Δ| ^ 2 := (sq_abs Δ).symm
  have hPi_proj : P i - euclidEdgeLineProj P i (P i) =
      (Δ / ‖P (i + 2) - P (i + 1)‖ ^ 2) • perp2 (P (i + 2) - P (i + 1)) :=
    sub_euclidEdgeLineProj_eq P i he_ne (P i)
  have hPi_ne : P i - euclidEdgeLineProj P i (P i) ≠ 0 := by
    rw [hPi_proj]
    exact smul_ne_zero (div_ne_zero hΔ_ne (pow_ne_zero 2 h1))
      (norm_ne_zero_iff.mp ((norm_perp2 _).trans he_norm ▸ hl_pos.ne'))
  have hn_eq : euclidEdgeInwardNormal P i =
      (Δ / (|Δ| * ‖P (i + 2) - P (i + 1)‖)) • perp2 (P (i + 2) - P (i + 1)) := by
    rw [euclidEdgeInwardNormal_def, NormedSpace.normalize, hPi_proj, norm_smul, norm_perp2,
      Real.norm_eq_abs, abs_div, abs_pow, abs_norm, smul_smul]
    congr 1; field_simp [h1, h2]
  refine ⟨NormedSpace.norm_normalize hPi_ne, ?_, ?_, fun C ↦ ?_⟩
  · rw [hn_eq, inner_smul_right, inner_perp2_self, mul_zero]
  · rw [hn_eq, inner_smul_right,
      show ⟪P i - P (i + 1), perp2 (P (i + 2) - P (i + 1))⟫ = Δ from rfl, he_norm, ← hΔ_abs]
    field_simp [h2, hl_pos.ne']; linear_combination hsq
  · rw [sub_euclidEdgeLineProj_eq P i he_ne C, euclidCircumEdgeSignedDist_def, hn_eq,
      inner_smul_right, smul_smul]
    congr 1; field_simp [h1, h2]
    linear_combination -⟪C - P (i + 1), perp2 (P (i + 2) - P (i + 1))⟫ * hsq

/-- The inward normal `euclidEdgeInwardNormal P i` is a unit vector orthogonal to
`P (i + 2) - P (i + 1)` with strictly positive inner product against `P i - P (i + 1)`. -/
theorem norm_and_inner_euclidEdgeInwardNormal {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    {u : Fin 3 → ℝ} (hu : u ∈ euclidAdmissibleSpace ltilde)
    {P : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ i : Fin 3, dist (P (i + 1)) (P (i + 2)) = euclidScalingEdgeLen ltilde u i)
    (i : Fin 3) :
    ‖euclidEdgeInwardNormal P i‖ = 1 ∧
      ⟪P (i + 2) - P (i + 1), euclidEdgeInwardNormal P i⟫ = 0 ∧
      0 < ⟪P i - P (i + 1), euclidEdgeInwardNormal P i⟫ := by
  obtain ⟨h1, h2, h3, _⟩ := inwardNormal_props hl hu hP i
  exact ⟨h1, h2, h3 ▸ div_pos (mul_pos two_pos (euclidPlanarArea_pos hl hu hP))
    (euclidScalingEdgeLen_pos hl u i)⟩

/-- The absolute value of `euclidCircumEdgeSignedDist P C i` equals the Euclidean distance from `C`
to its orthogonal projection `euclidEdgeLineProj P i C` onto the line through `P (i + 1)` and
`P (i + 2)`. -/
theorem abs_euclidCircumEdgeSignedDist_eq_dist_proj {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) {u : Fin 3 → ℝ} (hu : u ∈ euclidAdmissibleSpace ltilde)
    {P : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ i : Fin 3, dist (P (i + 1)) (P (i + 2)) = euclidScalingEdgeLen ltilde u i)
    (C : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    |euclidCircumEdgeSignedDist P C i| = dist C (euclidEdgeLineProj P i C) := by
  obtain ⟨hn_norm, _, _, hproj⟩ := inwardNormal_props hl hu hP i
  rw [dist_eq_norm, hproj C, norm_smul, Real.norm_eq_abs, hn_norm, mul_one]

private lemma circumcenter_eq_iff {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    {u : Fin 3 → ℝ} (hu : u ∈ euclidAdmissibleSpace ltilde)
    {P : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ i : Fin 3, dist (P (i + 1)) (P (i + 2)) = euclidScalingEdgeLen ltilde u i)
    (i : Fin 3) (C : EuclideanSpace ℝ (Fin 2)) :
    let l := euclidScalingEdgeLen ltilde u
    dist C (P i) = dist C (P (i + 1)) ∧ dist C (P (i + 1)) = dist C (P (i + 2)) ↔
      C = P (i + 1) + (1 / 2 : ℝ) • (P (i + 2) - P (i + 1)) +
        (l i * (l (i + 1) ^ 2 + l (i + 2) ^ 2 - l i ^ 2) / (8 * euclidPlanarArea P)) •
          euclidEdgeInwardNormal P i := by
  intro l
  obtain ⟨hn_norm, hn_orth, hn_vert, hproj⟩ := inwardNormal_props hl hu hP i
  set e := P (i + 2) - P (i + 1); set v := P i - P (i + 1)
  set n := euclidEdgeInwardNormal P i; set S := euclidPlanarArea P
  set h_val := l i * (l (i + 1) ^ 2 + l (i + 2) ^ 2 - l i ^ 2) / (8 * S)
  have he_norm : ‖e‖ = l i := by rw [← dist_eq_norm, dist_comm]; exact hP i
  have hv_norm : ‖v‖ = l (i + 2) := by
    dsimp [v]; rw [← dist_eq_norm]
    simpa [fin3_add_two_add_one, fin3_add_two_add_two] using hP (i + 2)
  have hve_norm : ‖v - e‖ = l (i + 1) := by
    rw [show v - e = P i - P (i + 2) by dsimp [v, e]; abel, ← dist_eq_norm, dist_comm]
    simpa [fin3_add_one_add_one, fin3_add_one_add_two] using hP (i + 1)
  have hli_pos : 0 < l i := euclidScalingEdgeLen_pos hl u i
  have hS_pos : 0 < S := euclidPlanarArea_pos hl hu hP
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (he_norm.symm ▸ hli_pos.ne')
  have hve_inner : 2 * ⟪e, v⟫ = l (i + 2) ^ 2 + l i ^ 2 - l (i + 1) ^ 2 := by
    have hsub := norm_sub_sq_real v e
    rw [hv_norm, he_norm, hve_norm] at hsub; rw [real_inner_comm v e]; linarith
  have hdist_iff : ∀ Q : EuclideanSpace ℝ (Fin 2),
      dist C Q = dist C (P (i + 1)) ↔ 2 * ⟪C - P (i + 1), Q - P (i + 1)⟫ = ‖Q - P (i + 1)‖ ^ 2 :=
    fun Q ↦ by
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
        show C - Q = (C - P (i + 1)) - (Q - P (i + 1)) by abel, norm_sub_sq_real]
      constructor <;> intro h <;> linarith
  refine ⟨fun ⟨h01, h12⟩ ↦ ?_, fun hC ↦ ?_⟩
  · have hc_e : 2 * ⟪C - P (i + 1), e⟫ = ‖e‖ ^ 2 := (hdist_iff (P (i + 2))).mp h12.symm
    have hc_v : 2 * ⟪C - P (i + 1), v⟫ = ‖v‖ ^ 2 := (hdist_iff (P i)).mp h01
    have hw : C - P (i + 1) = (1 / 2 : ℝ) • e + euclidCircumEdgeSignedDist P C i • n := by
      have hp := hproj C; rw [sub_euclidEdgeLineProj_eq P i he_ne C] at hp
      have hdiv : ⟪C - P (i + 1), e⟫ / ‖e‖ ^ 2 = 1 / 2 := by
        have hne : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he_ne)
        field_simp [hne]; linarith
      exact (decomp_fin2 he_ne (C - P (i + 1))).trans (by rw [hdiv, ← hp])
    have hin : 2 * ⟪C - P (i + 1), v⟫ = ⟪e, v⟫ + 2 * euclidCircumEdgeSignedDist P C i * ⟪v, n⟫ := by
      conv_lhs => rw [hw]
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_comm v n]; ring
    have hn_vert' : ⟪v, n⟫ = 2 * S / l i := hn_vert
    rw [hc_v, hv_norm, hn_vert'] at hin
    have hh_eq : euclidCircumEdgeSignedDist P C i = h_val := by
      dsimp [h_val]; field_simp [hli_pos.ne', hS_pos.ne'] at hin ⊢
      linear_combination -2 * hin - l i * hve_inner
    rw [← sub_eq_zero,
      show C - (P (i + 1) + (1 / 2 : ℝ) • e + h_val • n) =
        (C - P (i + 1)) - ((1 / 2 : ℝ) • e + h_val • n) by abel, hw, hh_eq, sub_self]
  · have hsub : C - P (i + 1) = (1 / 2 : ℝ) • e + h_val • n := by rw [hC]; abel
    have hn_vert' : ⟪v, n⟫ = 2 * S / l i := hn_vert
    refine ⟨(hdist_iff (P i)).mpr ?_, eq_comm.mp ((hdist_iff (P (i + 2))).mpr ?_)⟩
    · change 2 * ⟪C - P (i + 1), v⟫ = ‖v‖ ^ 2
      rw [hsub, hv_norm, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_comm v n, hn_vert']
      dsimp [h_val]; field_simp [hli_pos.ne', hS_pos.ne']; linarith
    · change 2 * ⟪C - P (i + 1), e⟫ = ‖e‖ ^ 2
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm e n, hn_orth]; ring

/-- Every planar realization `P` of an admissible Euclidean scaled triangle admits a unique
circumcenter `C : EuclideanSpace ℝ (Fin 2)` equidistant from `P 0`, `P 1`, and `P 2`. -/
theorem existsUnique_circumcenter_of_planar_realization {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) {u : Fin 3 → ℝ} (hu : u ∈ euclidAdmissibleSpace ltilde)
    {P : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ i : Fin 3, dist (P (i + 1)) (P (i + 2)) = euclidScalingEdgeLen ltilde u i) :
    ∃! C : EuclideanSpace ℝ (Fin 2),
      dist C (P 0) = dist C (P 1) ∧ dist C (P 1) = dist C (P 2) := by
  have hiff := circumcenter_eq_iff hl hu hP 0
  dsimp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at hiff
  exact ⟨_, (hiff _).mpr rfl, fun C hC ↦ (hiff C).mp hC⟩

/-- Circumcenter signed-distance formula: for any isometric planar realization `P` of an admissible
Euclidean scaled triangle with circumcenter `C` (`dist C (P 0) = dist C (P 1)` and
`dist C (P 1) = dist C (P 2)`), the signed distance from `C` to edge `{i + 1, i + 2}` satisfies
$$h_{jk, i} = \frac{\xi_i^{-1} \xi_{i+1}^{-3/2} \xi_{i+2}^{-3/2}}{8 S \widetilde{l}_i} h^E_i,$$
where $\xi_a = e^{-u_a}$ and $S = \mathrm{euclidPlanarArea}\, P$ is the Euclidean area of
$\triangle P_0 P_1 P_2$. -/
theorem euclidCircumEdgeSignedDist_eq_euclidSignH {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) {u : Fin 3 → ℝ} (hu : u ∈ euclidAdmissibleSpace ltilde)
    {P : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ i : Fin 3, dist (P (i + 1)) (P (i + 2)) = euclidScalingEdgeLen ltilde u i)
    {C : EuclideanSpace ℝ (Fin 2)}
    (hC01 : dist C (P 0) = dist C (P 1)) (hC12 : dist C (P 1) = dist C (P 2)) (i : Fin 3) :
    let ξ : Fin 3 → ℝ := fun a ↦ Real.exp (-u a)
    euclidCircumEdgeSignedDist P C i =
      ((ξ i)⁻¹ * ξ (i + 1) ^ (-(3 / 2 : ℝ)) * ξ (i + 2) ^ (-(3 / 2 : ℝ)) /
        (8 * euclidPlanarArea P * ltilde i)) * euclidSignH ltilde u i := by
  intro ξ
  obtain ⟨hn_norm, hn_orth, _, _⟩ := inwardNormal_props hl hu hP i
  have hCi : dist C (P i) = dist C (P (i + 1)) ∧ dist C (P (i + 1)) = dist C (P (i + 2)) := by
    fin_cases i <;> dsimp <;> exact ⟨by linarith, by linarith⟩
  have hC := (circumcenter_eq_iff hl hu hP i C).mp hCi
  set l := euclidScalingEdgeLen ltilde u; set S := euclidPlanarArea P
  have hS_pos : 0 < S := euclidPlanarArea_pos hl hu hP
  have hh : euclidCircumEdgeSignedDist P C i =
      l i * (l (i + 1) ^ 2 + l (i + 2) ^ 2 - l i ^ 2) / (8 * S) := by
    rw [euclidCircumEdgeSignedDist_def,
      show C - P (i + 1) = (1 / 2 : ℝ) • (P (i + 2) - P (i + 1)) +
        (l i * (l (i + 1) ^ 2 + l (i + 2) ^ 2 - l i ^ 2) / (8 * S)) • euclidEdgeInwardNormal P i by
          rw [hC]; abel,
      inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      hn_orth, real_inner_self_eq_norm_sq, hn_norm]; ring
  set E := (ξ i)⁻¹ * ξ (i + 1) ^ (-(3 / 2 : ℝ)) * ξ (i + 2) ^ (-(3 / 2 : ℝ))
  have hE_eq : E = Real.exp (u i + 3 / 2 * u (i + 1) + 3 / 2 * u (i + 2)) := by
    dsimp [E, ξ]
    rw [Real.exp_neg (u i), inv_inv, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hnum_id : l i * (l (i + 1) ^ 2 + l (i + 2) ^ 2 - l i ^ 2) * ltilde i =
      E * euclidSignH ltilde u i := by
    dsimp [l]
    rw [euclidScalingEdgeLen_sq_eq_exp_xi, euclidScalingEdgeLen_sq_eq_exp_xi,
      euclidScalingEdgeLen_sq_eq_exp_xi, euclidScalingEdgeLen_def, euclidSignH_def, hE_eq]
    have hexp_lhs : Real.exp ((u (i + 1) + u (i + 2)) / 2) * Real.exp (u 0 + u 1 + u 2) =
        Real.exp (u i + 3 / 2 * u (i + 1) + 3 / 2 * u (i + 2)) := by
      rw [← Real.exp_add]; congr 1
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> ring
    calc ltilde i * Real.exp ((u (i + 1) + u (i + 2)) / 2) *
          (Real.exp (u 0 + u 1 + u 2) * (ltilde (i + 1) ^ 2 * Real.exp (-u (i + 1))) +
            Real.exp (u 0 + u 1 + u 2) * (ltilde (i + 2) ^ 2 * Real.exp (-u (i + 2))) -
            Real.exp (u 0 + u 1 + u 2) * (ltilde i ^ 2 * Real.exp (-u i))) * ltilde i
        = (Real.exp ((u (i + 1) + u (i + 2)) / 2) * Real.exp (u 0 + u 1 + u 2)) *
            (-(ltilde i ^ 4 * Real.exp (-u i)) +
              ltilde i ^ 2 * ltilde (i + 1) ^ 2 * Real.exp (-u (i + 1)) +
              ltilde i ^ 2 * ltilde (i + 2) ^ 2 * Real.exp (-u (i + 2))) := by ring
      _ = _ := by rw [hexp_lhs]
  change euclidCircumEdgeSignedDist P C i = (E / (8 * S * ltilde i)) * euclidSignH ltilde u i
  rw [hh]; have hli0 : ltilde i ≠ 0 := (hl i).ne'
  field_simp [hS_pos.ne', hli0]; linear_combination hnum_id

/-! ### 4. Degenerate Regions `V_q`, Repaired Threshold Graph, Counterexample, and Topology -/

/-- Degenerate region $V_q(\widetilde{l}) = \{u \in \mathbb{R}^3 \mid l_{q+1}(u) + l_{q+2}(u)
\le l_q(u)\}$ opposite vertex `q : Fin 3`. -/
def euclidDegenRegionV (ltilde : Fin 3 → ℝ) (q : Fin 3) : Set (Fin 3 → ℝ) :=
  {u | euclidScalingEdgeLen ltilde u (q + 1) + euclidScalingEdgeLen ltilde u (q + 2) ≤
    euclidScalingEdgeLen ltilde u q}

lemma euclidDegenRegionV_def (ltilde : Fin 3 → ℝ) (q : Fin 3) :
    euclidDegenRegionV ltilde q =
      {u | euclidScalingEdgeLen ltilde u (q + 1) + euclidScalingEdgeLen ltilde u (q + 2) ≤
        euclidScalingEdgeLen ltilde u q} := rfl
@[simp, grind =] lemma mem_euclidDegenRegionV {ltilde u : Fin 3 → ℝ} {q : Fin 3} :
    u ∈ euclidDegenRegionV ltilde q ↔
      euclidScalingEdgeLen ltilde u (q + 1) + euclidScalingEdgeLen ltilde u (q + 2) ≤
        euclidScalingEdgeLen ltilde u q := Iff.rfl

/-- Bridge: for `∀ k, 0 ≤ ltilde k`, `euclidDegenRegionV ltilde q` coincides with
`DiscreteConformal.euclidDegenRegion (fun _ ↦ 0) (euclidScalingEtaVec ltilde) q`. -/
theorem euclidDegenRegionV_eq_euclidDegenRegion {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 ≤ ltilde k)
    (q : Fin 3) :
    euclidDegenRegionV ltilde q =
      euclidDegenRegion (fun _ ↦ 0) (euclidScalingEtaVec ltilde) q := by
  ext u
  simp only [mem_euclidDegenRegionV, mem_euclidDegenRegion_iff,
    euclidScalingEdgeLen_eq_euclidEdgeLen hl]

/-- Sharp boundary threshold function
$\varphi^E_q(x, y) = -2 \ln(\widetilde{l}_{q+1} e^{-x / 2} + \widetilde{l}_{q+2} e^{-y / 2})
+ 2 \ln \widetilde{l}_q$ cutting out $V_q(\widetilde{l}) = \{u \mid u_q \le
\varphi^E_q(u_{q+1}, u_{q+2})\}$. -/
noncomputable def euclidThreshU (ltilde : Fin 3 → ℝ) (q : Fin 3) (x y : ℝ) : ℝ :=
  -2 * Real.log (ltilde (q + 1) * Real.exp (-x / 2) + ltilde (q + 2) * Real.exp (-y / 2)) +
    2 * Real.log (ltilde q)

lemma euclidThreshU_def (ltilde : Fin 3 → ℝ) (q : Fin 3) (x y : ℝ) :
    euclidThreshU ltilde q x y =
      -2 * Real.log (ltilde (q + 1) * Real.exp (-x / 2) + ltilde (q + 2) * Real.exp (-y / 2)) +
        2 * Real.log (ltilde q) := rfl

/-- Squared-logarithm form of `euclidThreshU`, making explicit the cross term
$2 \widetilde{l}_{q+1} \widetilde{l}_{q+2} e^{-(x + y)/2}$ omitted in `main.tex:643`. -/
theorem euclidThreshU_eq_neg_log_sq {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (q : Fin 3) (x y : ℝ) :
    euclidThreshU ltilde q x y =
      -Real.log ((ltilde (q + 1) * Real.exp (-x / 2) + ltilde (q + 2) * Real.exp (-y / 2)) ^ 2) +
        2 * Real.log (ltilde q) := by
  have hpos : 0 < ltilde (q + 1) * Real.exp (-x / 2) + ltilde (q + 2) * Real.exp (-y / 2) := by
    have := hl (q + 1); have := hl (q + 2); positivity
  rw [euclidThreshU_def, Real.log_pow, Nat.cast_ofNat]; ring

private lemma euclidScalingEdgeLen_eq_exp_sum_mul (ltilde u : Fin 3 → ℝ) (k : Fin 3) :
    euclidScalingEdgeLen ltilde u k =
      Real.exp ((u 0 + u 1 + u 2) / 2) * (ltilde k * Real.exp (-u k / 2)) := by
  rw [euclidScalingEdgeLen_def, mul_left_comm, ← Real.exp_add]; congr 2
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> ring

/-- Graph-inequality characterization of $V_q(\widetilde{l})$: for `∀ k, 0 < ltilde k`,
`u ∈ euclidDegenRegionV ltilde q` holds if and only if
`u q ≤ euclidThreshU ltilde q (u (q + 1)) (u (q + 2))`. -/
theorem mem_euclidDegenRegionV_iff_le_threshU {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (q : Fin 3) (u : Fin 3 → ℝ) :
    u ∈ euclidDegenRegionV ltilde q ↔
      u q ≤ euclidThreshU ltilde q (u (q + 1)) (u (q + 2)) := by
  rw [mem_euclidDegenRegionV, euclidScalingEdgeLen_eq_exp_sum_mul ltilde u (q + 1),
    euclidScalingEdgeLen_eq_exp_sum_mul ltilde u (q + 2),
    euclidScalingEdgeLen_eq_exp_sum_mul ltilde u q, ← mul_add,
    mul_le_mul_iff_right₀ (Real.exp_pos _)]
  set S := ltilde (q + 1) * Real.exp (-u (q + 1) / 2) + ltilde (q + 2) * Real.exp (-u (q + 2) / 2)
  have hS : 0 < S := by dsimp [S]; have := hl (q + 1); have := hl (q + 2); positivity
  have hq : 0 < ltilde q := hl q
  rw [← div_le_iff₀' hq, ← Real.log_le_log_iff (div_pos hS hq) (Real.exp_pos _),
    Real.log_div hS.ne' hq.ne', Real.log_exp, euclidThreshU_def]
  change Real.log S - Real.log (ltilde q) ≤ -u q / 2 ↔
    u q ≤ -2 * Real.log S + 2 * Real.log (ltilde q)
  constructor <;> intro h <;> linarith

/-- Bridge: for `∀ k, 0 < ltilde k`, the explicit threshold `euclidThreshU` agrees with
`DiscreteConformal.euclidDegenThreshold (fun _ ↦ 0) (euclidScalingEtaVec ltilde) q`. -/
theorem euclidThreshU_eq_euclidDegenThreshold {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (q : Fin 3) (x y : ℝ) :
    euclidThreshU ltilde q x y =
      euclidDegenThreshold (fun _ ↦ 0) (euclidScalingEtaVec ltilde) q x y := by
  have hcond := euclidTriStructCond_euclidScaling hl
  have hA : 0 < euclidDegenCoeff (fun _ ↦ 0) (euclidScalingEtaVec ltilde) q := by
    rw [euclidDegenCoeff_def]; simp only [mul_zero, sub_zero, euclidScalingEtaVec_apply]
    have hq := hl q; positivity
  let mkU : ℝ → Fin 3 → ℝ := fun t a ↦ if a = q then t else if a = q + 1 then x else y
  have hne1 : q + 1 ≠ q := by fin_cases q <;> decide
  have hne2 : q + 2 ≠ q := by fin_cases q <;> decide
  have hne21 : q + 2 ≠ q + 1 := by fin_cases q <;> decide
  have hiff : ∀ t : ℝ, t ≤ euclidThreshU ltilde q x y ↔
      t ≤ euclidDegenThreshold (fun _ ↦ 0) (euclidScalingEtaVec ltilde) q x y := fun t ↦ by
    have h1 := mem_euclidDegenRegionV_iff_le_threshU hl q (mkU t)
    have h2 := mem_euclidDegenRegion_iff_le_threshold hcond hA (mkU t)
    rw [euclidDegenRegionV_eq_euclidDegenRegion (fun k ↦ (hl k).le)] at h1
    simpa [mkU, hne1, hne2, hne21] using h1.symm.trans h2
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Frontier characterization of `euclidDegenRegionV ltilde q`: a point `u` lies on
`frontier (euclidDegenRegionV ltilde q)` if and only if
`u q = euclidThreshU ltilde q (u (q + 1)) (u (q + 2))`. -/
theorem mem_frontier_euclidDegenRegionV_iff {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (q : Fin 3) (u : Fin 3 → ℝ) :
    u ∈ frontier (euclidDegenRegionV ltilde q) ↔
      u q = euclidThreshU ltilde q (u (q + 1)) (u (q + 2)) := by
  have hcond := euclidTriStructCond_euclidScaling hl
  have hA : 0 < euclidDegenCoeff (fun _ ↦ 0) (euclidScalingEtaVec ltilde) q := by
    rw [euclidDegenCoeff_def]; simp only [mul_zero, sub_zero, euclidScalingEtaVec_apply]
    have hq := hl q; positivity
  rw [euclidDegenRegionV_eq_euclidDegenRegion (fun k ↦ (hl k).le),
    mem_frontier_euclidDegenRegion_iff hcond hA, euclidThreshU_eq_euclidDegenThreshold hl]

private lemma analyticAt_comp_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (hx : 0 < f x) :
    AnalyticAt ℝ (fun z ↦ Real.log (f z)) x :=
  (analyticAt_log hx).comp hf

/-- Real-analyticity of the boundary graph function `p ↦ euclidThreshU ltilde q (p 0) (p 1)` on all
of `Fin 2 → ℝ` for positive initial edge lengths `∀ k, 0 < ltilde k`. -/
theorem analyticOnNhd_euclidThreshU {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) (q : Fin 3) :
    AnalyticOnNhd ℝ (fun p : Fin 2 → ℝ ↦ euclidThreshU ltilde q (p 0) (p 1)) Set.univ := by
  intro p _
  let pr := fun i : Fin 2 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have he0 : AnalyticAt ℝ (fun v : Fin 2 → ℝ ↦ Real.exp (-v 0 / 2)) p :=
    (analyticAt_const (v := (-1 / 2 : ℝ)) |>.mul ((pr 0).analyticAt p)).rexp'.congr
      (Eventually.of_forall fun v ↦ by
        simp only [pr, Pi.mul_apply, ContinuousLinearMap.proj_apply]; congr 1; ring)
  have he1 : AnalyticAt ℝ (fun v : Fin 2 → ℝ ↦ Real.exp (-v 1 / 2)) p :=
    (analyticAt_const (v := (-1 / 2 : ℝ)) |>.mul ((pr 1).analyticAt p)).rexp'.congr
      (Eventually.of_forall fun v ↦ by
        simp only [pr, Pi.mul_apply, ContinuousLinearMap.proj_apply]; congr 1; ring)
  have hsum : AnalyticAt ℝ (fun v : Fin 2 → ℝ ↦
      ltilde (q + 1) * Real.exp (-v 0 / 2) + ltilde (q + 2) * Real.exp (-v 1 / 2)) p :=
    (analyticAt_const.mul he0).add (analyticAt_const.mul he1)
  have hpos : 0 < ltilde (q + 1) * Real.exp (-p 0 / 2) + ltilde (q + 2) * Real.exp (-p 1 / 2) := by
    have := hl (q + 1); have := hl (q + 2); positivity
  exact (analyticAt_const.mul (analyticAt_comp_log hsum hpos)).add analyticAt_const

/-- Each boundary `frontier (euclidDegenRegionV ltilde q)` is a `2`-dimensional real-analytic
submanifold of `Fin 3 → ℝ` (realized as the graph of `euclidThreshU ltilde q`). -/
theorem isAnalyticSubmanifold_frontier_euclidDegenRegionV {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) (q : Fin 3) :
    TauCeti.IsAnalyticSubmanifold 2 (frontier (euclidDegenRegionV ltilde q)) := by
  let f : (Fin 2 → ℝ) → ℝ := fun p ↦ euclidThreshU ltilde q (p 0) (p 1)
  have hbase : TauCeti.IsAnalyticSubmanifold 2 (Set.univ : Set (Fin 2 → ℝ)) :=
    isOpen_univ.isAnalyticSubmanifold Set.univ_nonempty
  have hgraph : TauCeti.IsAnalyticSubmanifold 2
      {v : Fin 3 → ℝ | Fin.tail v ∈ (Set.univ : Set (Fin 2 → ℝ)) ∧ v 0 = f (Fin.tail v)} :=
    hbase.graph ((analyticOnNhd_euclidThreshU hl q).analyticOnSubmanifold hbase)
  let σ : Equiv.Perm (Fin 3) := match q with
    | 0 => 1 | 1 => Equiv.swap 0 1 * Equiv.swap 1 2 | 2 => Equiv.swap 0 2 * Equiv.swap 1 2
  have hσ0 : σ 0 = q := by fin_cases q <;> decide
  have hσ1 : σ 1 = q + 1 := by fin_cases q <;> decide
  have hσ2 : σ 2 = q + 2 := by fin_cases q <;> decide
  have hpre : (fun x : Fin 3 → ℝ ↦ x ∘ σ) ⁻¹'
      {v : Fin 3 → ℝ | Fin.tail v ∈ (Set.univ : Set (Fin 2 → ℝ)) ∧ v 0 = f (Fin.tail v)} =
      frontier (euclidDegenRegionV ltilde q) := by
    ext u
    simp only [mem_preimage, mem_ofPred_eq, mem_univ, true_and, Function.comp_apply,
      mem_frontier_euclidDegenRegionV_iff hl, hσ0, f, Fin.tail, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, hσ1, hσ2]
  rw [← hpre]; exact hgraph.preimage_comp_equiv σ

/-- Each degenerate region `euclidDegenRegionV ltilde q` is closed in `Fin 3 → ℝ`. -/
theorem isClosed_euclidDegenRegionV (ltilde : Fin 3 → ℝ) (q : Fin 3) :
    IsClosed (euclidDegenRegionV ltilde q) := by
  have hcont : ∀ k : Fin 3, Continuous (fun u : Fin 3 → ℝ ↦ euclidScalingEdgeLen ltilde u k) :=
    fun k ↦ (continuous_euclidScalingEdgeLen_pair k).comp (continuous_const.prodMk continuous_id)
  exact isClosed_le ((hcont (q + 1)).add (hcont (q + 2))) (hcont q)

/-- The degenerate regions `euclidDegenRegionV ltilde q` (`q : Fin 3`) are pairwise disjoint
whenever `∀ k, 0 < ltilde k`. -/
theorem euclidDegenRegionV_pairwise_disjoint {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    Pairwise fun p q : Fin 3 ↦
      Disjoint (euclidDegenRegionV ltilde p) (euclidDegenRegionV ltilde q) := fun p q hpq ↦ by
  dsimp only
  rw [euclidDegenRegionV_eq_euclidDegenRegion (fun k ↦ (hl k).le),
    euclidDegenRegionV_eq_euclidDegenRegion (fun k ↦ (hl k).le)]
  exact euclidDegenRegion_pairwise_disjoint (euclidTriStructCond_euclidScaling hl) hpq

/-- Complement decomposition: the set of degenerate Euclidean conformal factors equals
`⋃ q : Fin 3, euclidDegenRegionV ltilde q`. -/
theorem compl_euclidAdmissibleSpace_eq_iUnion (ltilde : Fin 3 → ℝ) :
    (euclidAdmissibleSpace ltilde)ᶜ = ⋃ q : Fin 3, euclidDegenRegionV ltilde q := by
  ext u
  simp only [mem_compl_iff, mem_euclidAdmissibleSpace, not_forall, not_lt, mem_iUnion,
    mem_euclidDegenRegionV]

/-- Exact locus of the printed inequality from `main.tex:643`: for `∀ k, 0 < ltilde k`,
$u_q \le -\ln(\widetilde{l}_{q+1}^2 e^{-u_{q+1}} + \widetilde{l}_{q+2}^2 e^{-u_{q+2}})
+ 2\ln\widetilde{l}_q$ characterizes $h^E_q(\widetilde{l}, u) \le 0$ (right or obtuse angle at $q$)
rather than triangle degeneration. -/
theorem euclidSignH_nonpos_iff_le_printed_bound {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (q : Fin 3) (u : Fin 3 → ℝ) :
    euclidSignH ltilde u q ≤ 0 ↔
      u q ≤ -Real.log (ltilde (q + 1) ^ 2 * Real.exp (-u (q + 1)) +
        ltilde (q + 2) ^ 2 * Real.exp (-u (q + 2))) + 2 * Real.log (ltilde q) := by
  set M := ltilde (q + 1) ^ 2 * Real.exp (-u (q + 1)) + ltilde (q + 2) ^ 2 * Real.exp (-u (q + 2))
  have hM : 0 < M := by dsimp [M]; have := hl (q + 1); have := hl (q + 2); positivity
  have hq : 0 < ltilde q := hl q; have hq2 : 0 < ltilde q ^ 2 := pow_pos hq 2
  rw [euclidSignH_def]
  change -(ltilde q ^ 4 * Real.exp (-u q)) + ltilde q ^ 2 * ltilde (q + 1) ^ 2 *
      Real.exp (-u (q + 1)) + ltilde q ^ 2 * ltilde (q + 2) ^ 2 * Real.exp (-u (q + 2)) ≤ 0 ↔
    u q ≤ -Real.log M + 2 * Real.log (ltilde q)
  have hlin : (-(ltilde q ^ 4 * Real.exp (-u q)) + ltilde q ^ 2 * ltilde (q + 1) ^ 2 *
      Real.exp (-u (q + 1)) + ltilde q ^ 2 * ltilde (q + 2) ^ 2 * Real.exp (-u (q + 2)) ≤ 0) ↔
      M / ltilde q ^ 2 ≤ Real.exp (-u q) := by
    rw [div_le_iff₀ hq2]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hfac : ltilde q ^ 2 * (M - Real.exp (-u q) * ltilde q ^ 2) ≤ 0 := by dsimp [M]; linarith
      linarith [nonpos_of_mul_nonpos_right hfac hq2]
    · have hmul := mul_nonpos_of_nonneg_of_nonpos hq2.le (sub_nonpos.mpr h)
      dsimp [M] at hmul; linarith
  rw [hlin, ← Real.log_le_log_iff (div_pos hM hq2) (Real.exp_pos _),
    Real.log_div hM.ne' hq2.ne', Real.log_pow, Nat.cast_ofNat, Real.log_exp]
  constructor <;> intro h <;> linarith

/-- Counterexample witness to the printed formula in `main.tex:643`: on the nondegenerate
equilateral Euclidean triangle `ltilde = (1, 1, 1)`, the conformal factor `u = (-ln 2, 0, 0)` lies
in `euclidAdmissibleSpace ltilde` (realizing the nondegenerate right isosceles triangle with side
lengths `1, 1/√2, 1/√2`), yet satisfies the printed inequality
`u 0 ≤ -Real.log (ltilde 1 ^ 2 * Real.exp (-u 1) + ltilde 2 ^ 2 * Real.exp (-u 2))
+ 2 * Real.log (ltilde 0)`. -/
theorem not_compl_euclidAdmissibleSpace_eq_printed_formula_witness :
    let ltilde : Fin 3 → ℝ := fun _ ↦ 1
    let u : Fin 3 → ℝ := ![-Real.log 2, 0, 0]
    (∀ k : Fin 3, 0 < ltilde k) ∧
      (∀ k : Fin 3, ltilde k < ltilde (k + 1) + ltilde (k + 2)) ∧
      u ∈ euclidAdmissibleSpace ltilde ∧
      u 0 ≤ -Real.log (ltilde 1 ^ 2 * Real.exp (-u 1) + ltilde 2 ^ 2 * Real.exp (-u 2)) +
        2 * Real.log (ltilde 0) ∧
      (euclidAdmissibleSpace ltilde)ᶜ ≠
        ⋃ q : Fin 3, {v : Fin 3 → ℝ | v q ≤
          -Real.log (ltilde (q + 1) ^ 2 * Real.exp (-v (q + 1)) +
            ltilde (q + 2) ^ 2 * Real.exp (-v (q + 2))) + 2 * Real.log (ltilde q)} := by
  intro ltilde u
  have hl : ∀ k : Fin 3, 0 < ltilde k := fun _ ↦ zero_lt_one
  have htri : ∀ k : Fin 3, ltilde k < ltilde (k + 1) + ltilde (k + 2) := fun _ ↦ by
    norm_num [ltilde]
  have hu_adm : u ∈ euclidAdmissibleSpace ltilde := by
    rw [mem_euclidAdmissibleSpace_iff_euclidQuadraticQ_pos hl, euclidQuadraticQ_def]
    simp only [ltilde, u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_neg,
      Real.exp_log two_pos, neg_zero, Real.exp_zero]; norm_num
  have hu_printed : u 0 ≤ -Real.log (ltilde 1 ^ 2 * Real.exp (-u 1) +
      ltilde 2 ^ 2 * Real.exp (-u 2)) + 2 * Real.log (ltilde 0) := by
    simp only [ltilde, u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_zero,
      Real.exp_zero, Real.log_one]; norm_num
  refine ⟨hl, htri, hu_adm, hu_printed, fun heq ↦ ?_⟩
  have hmem : u ∈ (euclidAdmissibleSpace ltilde)ᶜ := heq ▸ mem_iUnion.mpr ⟨0, hu_printed⟩
  exact hmem hu_adm

/-- Open convex cone $\mathcal{C} = \{y \in \mathbb{R}^3 \mid \forall k,\, y_k < y_{k+1}
+ y_{k+2}\}$ of positive triples satisfying all three strict triangle inequalities. -/
def euclidTriangleIneqCone : Set (Fin 3 → ℝ) :=
  {y | ∀ k : Fin 3, y k < y (k + 1) + y (k + 2)}

lemma euclidTriangleIneqCone_def :
    euclidTriangleIneqCone = {y : Fin 3 → ℝ | ∀ k : Fin 3, y k < y (k + 1) + y (k + 2)} := rfl
@[simp, grind =] lemma mem_euclidTriangleIneqCone {y : Fin 3 → ℝ} :
    y ∈ euclidTriangleIneqCone ↔ ∀ k : Fin 3, y k < y (k + 1) + y (k + 2) := Iff.rfl

lemma pos_of_mem_euclidTriangleIneqCone {y : Fin 3 → ℝ} (hy : y ∈ euclidTriangleIneqCone)
    (k : Fin 3) : 0 < y k := by
  have h1 := hy (k + 1); have h2 := hy (k + 2)
  rw [fin3_add_one_add_one, fin3_add_one_add_two] at h1
  rw [fin3_add_two_add_one, fin3_add_two_add_two] at h2; linarith

lemma convex_euclidTriangleIneqCone : Convex ℝ euclidTriangleIneqCone := by
  intro y hy z hz a b ha hb hab k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp only [zero_mul, one_mul, zero_add]; exact hz k
  · linarith [mul_lt_mul_of_pos_left (hy k) ha_pos, mul_le_mul_of_nonneg_left (hz k).le hb]

lemma euclidTriangleIneqCone_nonempty : euclidTriangleIneqCone.Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ by norm_num⟩

lemma neg_two_mul_log_div_mem_euclidAdmissibleSpace {ltilde y : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) (hy : y ∈ euclidTriangleIneqCone) :
    (fun k ↦ -2 * Real.log (y k / ltilde k)) ∈ euclidAdmissibleSpace ltilde := fun k ↦ by
  set w : Fin 3 → ℝ := fun a ↦ -2 * Real.log (y a / ltilde a)
  have hyk : ∀ a : Fin 3, ltilde a * Real.exp (-w a / 2) = y a := fun a ↦ by
    dsimp [w]
    have hpos := div_pos (pos_of_mem_euclidTriangleIneqCone hy a) (hl a)
    rw [show -(-2 * Real.log (y a / ltilde a)) / 2 = Real.log (y a / ltilde a) by ring,
      Real.exp_log hpos, mul_div_cancel₀ _ (hl a).ne']
  change euclidScalingEdgeLen ltilde w k <
    euclidScalingEdgeLen ltilde w (k + 1) + euclidScalingEdgeLen ltilde w (k + 2)
  rw [euclidScalingEdgeLen_eq_exp_sum_mul ltilde w k,
    euclidScalingEdgeLen_eq_exp_sum_mul ltilde w (k + 1),
    euclidScalingEdgeLen_eq_exp_sum_mul ltilde w (k + 2), hyk, hyk, hyk]
  linarith [mul_lt_mul_of_pos_left (hy k) (Real.exp_pos ((w 0 + w 1 + w 2) / 2))]

/-- Explicit homeomorphism $u \mapsto (\widetilde{l}_k e^{-u_k / 2})_k$ from
`euclidAdmissibleSpace ltilde` onto the open convex cone `euclidTriangleIneqCone`. -/
noncomputable def euclidAdmissibleHomeomorphCone {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    euclidAdmissibleSpace ltilde ≃ₜ euclidTriangleIneqCone where
  toFun u := ⟨fun k ↦ ltilde k * Real.exp (-u.1 k / 2), fun k ↦ by
    have hk := u.2 k
    simp only [euclidScalingEdgeLen_eq_exp_sum_mul, ← mul_add,
      mul_lt_mul_iff_right₀ (Real.exp_pos _)] at hk
    exact hk⟩
  invFun y := ⟨fun k ↦ -2 * Real.log (y.1 k / ltilde k),
    neg_two_mul_log_div_mem_euclidAdmissibleSpace hl y.2⟩
  left_inv u := Subtype.ext <| funext fun k ↦ by
    dsimp only; rw [mul_div_cancel_left₀ _ (hl k).ne', Real.log_exp]; ring
  right_inv y := Subtype.ext <| funext fun k ↦ by
    dsimp only
    have hpos := div_pos (pos_of_mem_euclidTriangleIneqCone y.2 k) (hl k)
    rw [show -(-2 * Real.log (y.1 k / ltilde k)) / 2 = Real.log (y.1 k / ltilde k) by ring,
      Real.exp_log hpos, mul_div_cancel₀ _ (hl k).ne']
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun k ↦
    continuous_const.mul (Real.continuous_exp.comp
      ((continuous_neg.comp ((continuous_apply k).comp continuous_subtype_val)).div_const 2))) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun k ↦
    continuous_const.mul (Continuous.log
      (((continuous_apply k).comp continuous_subtype_val).div_const (ltilde k))
      fun y ↦ (div_pos (pos_of_mem_euclidTriangleIneqCone y.2 k) (hl k)).ne')) _

lemma euclidAdmissibleHomeomorphCone_coe_apply {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) (u : euclidAdmissibleSpace ltilde) (k : Fin 3) :
    (euclidAdmissibleHomeomorphCone hl u : Fin 3 → ℝ) k = ltilde k * Real.exp (-u.1 k / 2) := rfl

lemma euclidAdmissibleHomeomorphCone_symm_coe_apply {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) (y : euclidTriangleIneqCone) (k : Fin 3) :
    ((euclidAdmissibleHomeomorphCone hl).symm y : Fin 3 → ℝ) k =
      -2 * Real.log (y.1 k / ltilde k) := rfl

/-- For any strictly positive initial edge lengths `∀ k, 0 < ltilde k`, the Euclidean admissible
space `euclidAdmissibleSpace ltilde` is nonempty. -/
theorem euclidAdmissibleSpace_nonempty {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    (euclidAdmissibleSpace ltilde).Nonempty := by
  obtain ⟨y, hy⟩ := euclidTriangleIneqCone_nonempty
  exact ⟨_, neg_two_mul_log_div_mem_euclidAdmissibleSpace hl hy⟩

/-- For any strictly positive initial edge lengths `∀ k, 0 < ltilde k`, the Euclidean admissible
space `euclidAdmissibleSpace ltilde` is contractible. -/
theorem contractibleSpace_euclidAdmissibleSpace {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    ContractibleSpace (euclidAdmissibleSpace ltilde) := by
  have : ContractibleSpace euclidTriangleIneqCone :=
    convex_euclidTriangleIneqCone.contractibleSpace euclidTriangleIneqCone_nonempty
  exact (euclidAdmissibleHomeomorphCone hl).contractibleSpace

/-- For any strictly positive initial edge lengths `∀ k, 0 < ltilde k`, `euclidAdmissibleSpace
ltilde` is a simply connected space. -/
theorem simplyConnectedSpace_euclidAdmissibleSpace {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    SimplyConnectedSpace (euclidAdmissibleSpace ltilde) :=
  let _ : ContractibleSpace (euclidAdmissibleSpace ltilde) :=
    contractibleSpace_euclidAdmissibleSpace hl
  SimplyConnectedSpace.ofContractible _

/-- For any strictly positive initial edge lengths `∀ k, 0 < ltilde k`, `IsSimplyConnected
(euclidAdmissibleSpace ltilde)`. -/
theorem isSimplyConnected_euclidAdmissibleSpace {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    IsSimplyConnected (euclidAdmissibleSpace ltilde) :=
  simplyConnectedSpace_euclidAdmissibleSpace hl

/-- The parameterized Euclidean admissible space `euclidParamAdmissibleSpace` is path-connected. -/
theorem isPathConnected_euclidParamAdmissibleSpace :
    IsPathConnected euclidParamAdmissibleSpace := by
  let l₁ : Fin 3 → ℝ := fun _ ↦ 1
  have hl₁ : ∀ k : Fin 3, 0 < l₁ k := fun _ ↦ zero_lt_one
  have hbase : (l₁, (0 : Fin 3 → ℝ)) ∈ euclidParamAdmissibleSpace :=
    ⟨hl₁, zero_mem_euclidAdmissibleSpace fun _ ↦ by norm_num [l₁]⟩
  refine ⟨(l₁, 0), hbase, fun ⟨ltilde, u⟩ ⟨hl, hu⟩ ↦ ?_⟩
  let lpath : unitInterval → Fin 3 → ℝ := fun t k ↦ (1 - (t : ℝ)) * ltilde k + (t : ℝ) * 1
  have hlpath_pos : ∀ (t : unitInterval) (k : Fin 3), 0 < lpath t k := fun t k ↦ by
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · simp only [lpath, ← h0, sub_zero, one_mul, zero_mul, add_zero]; exact hl k
    · linarith [mul_nonneg (sub_nonneg.mpr t.2.2) (hl k).le]
  let δ : unitInterval → Fin 3 → ℝ := fun t k ↦ Real.log (ltilde k / lpath t k)
  let upath : unitInterval → Fin 3 → ℝ := fun t a ↦ u a + δ t (a + 1) + δ t (a + 2) - δ t a
  have hlen_const : ∀ (t : unitInterval) (k : Fin 3),
      euclidScalingEdgeLen (lpath t) (upath t) k = euclidScalingEdgeLen ltilde u k := fun t k ↦ by
    rw [euclidScalingEdgeLen_def, euclidScalingEdgeLen_def]
    have hsum : (upath t (k + 1) + upath t (k + 2)) / 2 =
        (u (k + 1) + u (k + 2)) / 2 + δ t k := by
      simp only [upath]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> ring
    rw [hsum, Real.exp_add, mul_comm (Real.exp _) (Real.exp (δ t k)), ← mul_assoc]; congr 1
    rw [show Real.exp (δ t k) = ltilde k / lpath t k from
      Real.exp_log (div_pos (hl k) (hlpath_pos t k))]
    field_simp [(hlpath_pos t k).ne']
  have hcont_l : Continuous lpath := continuous_pi fun _ ↦
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hcont_δ : ∀ k : Fin 3, Continuous (fun t : unitInterval ↦ δ t k) := fun k ↦
    Continuous.log (continuous_const.div ((continuous_apply k).comp hcont_l)
      fun t ↦ (hlpath_pos t k).ne') fun t ↦ (div_pos (hl k) (hlpath_pos t k)).ne'
  have hcont_u : Continuous upath := continuous_pi fun a ↦
    ((continuous_const.add (hcont_δ (a + 1))).add (hcont_δ (a + 2))).sub (hcont_δ a)
  have hu1_mem : upath 1 ∈ euclidAdmissibleSpace l₁ := fun k ↦ by
    have hl1_eq : lpath 1 = l₁ := funext fun _ ↦ by simp [lpath, l₁]
    simpa only [← hl1_eq, hlen_const 1] using hu k
  obtain ⟨γ_u, hγ_u⟩ := (isSimplyConnected_euclidAdmissibleSpace hl₁).isPathConnected.joinedIn
    0 hbase.2 (upath 1) hu1_mem
  let γ₁ : Path (l₁, (0 : Fin 3 → ℝ)) (l₁, upath 1) :=
    ⟨⟨fun t ↦ (l₁, γ_u t), continuous_const.prodMk γ_u.continuous⟩, by simp, by simp⟩
  let γ₂ : Path (l₁, upath 1) (ltilde, u) :=
    ⟨⟨fun t ↦ (lpath (unitInterval.symm t), upath (unitInterval.symm t)),
      (hcont_l.comp unitInterval.continuous_symm).prodMk
        (hcont_u.comp unitInterval.continuous_symm)⟩,
      Prod.ext (funext fun _ ↦ by simp [lpath, l₁]) (by simp),
      Prod.ext (funext fun _ ↦ by simp [lpath])
        (funext fun a ↦ by simp [upath, δ, lpath, (hl _).ne'])⟩
  have hγ₂ : ∀ s : unitInterval,
      γ₂ s = (lpath (unitInterval.symm s), upath (unitInterval.symm s)) := fun _ ↦ rfl
  refine ⟨γ₁.trans γ₂, fun t ↦ ?_⟩
  rw [Path.trans_apply]; split_ifs with ht
  · exact ⟨hl₁, hγ_u _⟩
  · rw [hγ₂]; exact ⟨hlpath_pos _, fun k ↦ by simpa only [hlen_const _] using hu k⟩

/-- The parameterized Euclidean admissible space `euclidParamAdmissibleSpace` is connected. -/
theorem isConnected_euclidParamAdmissibleSpace : IsConnected euclidParamAdmissibleSpace :=
  isPathConnected_euclidParamAdmissibleSpace.isConnected

/-! ### 5. Continuous Extension of Euclidean Inner Angles -/

/-- Extended Euclidean interior angle $\widetilde{\alpha}_i : \mathbb{R}^3 \to [0, \pi]$ for
Euclidean vertex scaling with initial metric `ltilde`: equals `euclidAngle` on
`euclidAdmissibleSpace ltilde`, `Real.pi` on `euclidDegenRegionV ltilde i`, and `0` elsewhere. -/
noncomputable def euclidScalingAngleExt (ltilde u : Fin 3 → ℝ) (i : Fin 3) : ℝ := by
  classical
  exact if u ∈ euclidAdmissibleSpace ltilde then
      euclidAngle (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u i
    else if u ∈ euclidDegenRegionV ltilde i then Real.pi else 0

lemma euclidScalingAngleExt_def (ltilde u : Fin 3 → ℝ) (i : Fin 3)
    [Decidable (u ∈ euclidAdmissibleSpace ltilde)] [Decidable (u ∈ euclidDegenRegionV ltilde i)] :
    euclidScalingAngleExt ltilde u i =
      if u ∈ euclidAdmissibleSpace ltilde then
        euclidAngle (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u i
      else if u ∈ euclidDegenRegionV ltilde i then Real.pi else 0 := by
  classical unfold euclidScalingAngleExt; split_ifs <;> rfl

@[grind =] lemma euclidScalingAngleExt_of_mem_admissible {ltilde u : Fin 3 → ℝ}
    (hu : u ∈ euclidAdmissibleSpace ltilde) (i : Fin 3) :
    euclidScalingAngleExt ltilde u i =
      euclidAngle (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u i := by
  classical unfold euclidScalingAngleExt; exact ite_eq_left hu

lemma euclidScalingAngleExt_of_mem_degenRegionV {ltilde u : Fin 3 → ℝ} {i : Fin 3}
    (hu : u ∈ euclidDegenRegionV ltilde i) :
    euclidScalingAngleExt ltilde u i = Real.pi := by
  have hnot : u ∉ euclidAdmissibleSpace ltilde := fun hadm ↦
    not_lt_of_ge (mem_euclidDegenRegionV.mp hu) (hadm i)
  classical unfold euclidScalingAngleExt; rw [ite_eq_right hnot, ite_eq_left hu]

lemma euclidScalingAngleExt_of_mem_degenRegionV_of_ne {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    {u : Fin 3 → ℝ} {q i : Fin 3} (hu : u ∈ euclidDegenRegionV ltilde q) (hne : i ≠ q) :
    euclidScalingAngleExt ltilde u i = 0 := by
  have hnot : u ∉ euclidAdmissibleSpace ltilde := fun hadm ↦
    not_lt_of_ge (mem_euclidDegenRegionV.mp hu) (hadm q)
  have hni : u ∉ euclidDegenRegionV ltilde i := fun hi ↦
    Set.disjoint_left.mp (euclidDegenRegionV_pairwise_disjoint hl hne) hi hu
  classical unfold euclidScalingAngleExt; rw [ite_eq_right hnot, ite_eq_right hni]

@[simp, grind =] lemma euclidScalingAngleExt_perm (σ : Equiv.Perm (Fin 3))
    (ltilde u : Fin 3 → ℝ) (i : Fin 3) :
    euclidScalingAngleExt (ltilde ∘ σ) (u ∘ σ) i = euclidScalingAngleExt ltilde u (σ i) := by
  have hV : (u ∘ σ) ∈ euclidDegenRegionV (ltilde ∘ σ) i ↔
      u ∈ euclidDegenRegionV ltilde (σ i) := by
    simp only [mem_euclidDegenRegionV, euclidScalingEdgeLen_comp_perm]
    rcases perm_fin3_pair σ i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, add_comm]]
  have hε : ((fun _ : Fin 3 ↦ (0 : ℝ)) ∘ σ) = fun _ ↦ 0 := rfl
  have hangle : euclidAngle (fun _ ↦ 0) (euclidScalingEtaVec (ltilde ∘ σ)) (u ∘ σ) i =
      euclidAngle (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u (σ i) := by
    rw [euclidScalingEtaVec_comp_perm, ← hε, euclidAngle_comp_perm, hε]
  classical
  rw [euclidScalingAngleExt_def, euclidScalingAngleExt_def, mem_euclidAdmissibleSpace_comp_perm,
    hV, hangle]

/-- Uniform shift invariance of `euclidScalingAngleExt` under $u \mapsto u + c\mathbf{1}$. -/
theorem euclidScalingAngleExt_add_const (ltilde u : Fin 3 → ℝ) (c : ℝ) (i : Fin 3) :
    euclidScalingAngleExt ltilde (fun j ↦ u j + c) i = euclidScalingAngleExt ltilde u i := by
  have hV : (fun j ↦ u j + c) ∈ euclidDegenRegionV ltilde i ↔ u ∈ euclidDegenRegionV ltilde i := by
    simp only [mem_euclidDegenRegionV, euclidScalingEdgeLen_add_const, ← mul_add]
    exact mul_le_mul_iff_right₀ (Real.exp_pos c)
  classical
  rw [euclidScalingAngleExt_def, euclidScalingAngleExt_def, mem_euclidAdmissibleSpace_add_const,
    hV, congrFun (euclidAngle_add_const (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u c) i]

/-- Bridge: for positive initial lengths `∀ k, 0 < ltilde k`, `euclidScalingAngleExt ltilde u i`
coincides globally with
`DiscreteConformal.euclidAngleExt (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u i`. -/
theorem euclidScalingAngleExt_eq_euclidAngleExt {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (u : Fin 3 → ℝ) (i : Fin 3) :
    euclidScalingAngleExt ltilde u i =
      euclidAngleExt (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u i := by
  classical
  rw [euclidScalingAngleExt_def, euclidAngleExt_def,
    mem_euclidAdmissibleSpace_iff_isEuclidTriAdmissible hl,
    euclidDegenRegionV_eq_euclidDegenRegion (fun k ↦ (hl k).le)]

/-- For any strictly positive initial edge lengths `∀ k, 0 < ltilde k`, the extended Euclidean
inner angle `u ↦ euclidScalingAngleExt ltilde u i` is continuous on all of `Fin 3 → ℝ`. -/
theorem continuous_euclidScalingAngleExt {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (i : Fin 3) : Continuous (fun u : Fin 3 → ℝ ↦ euclidScalingAngleExt ltilde u i) := by
  have hfun : (fun u : Fin 3 → ℝ ↦ euclidScalingAngleExt ltilde u i) =
      fun u ↦ euclidAngleExt (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u i :=
    funext fun u ↦ euclidScalingAngleExt_eq_euclidAngleExt hl u i
  rw [hfun]
  exact continuous_euclidAngleExt (euclidTriStructCond_euclidScaling hl) i

/-- Global angle-sum identity: for positive initial edge lengths `∀ k, 0 < ltilde k`, the sum of
the three extended Euclidean inner angles equals $\pi$ at every `u : Fin 3 → ℝ`. -/
theorem euclidScalingAngleExt_sum_eq_pi {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (u : Fin 3 → ℝ) : ∑ i : Fin 3, euclidScalingAngleExt ltilde u i = Real.pi := by
  simp_rw [euclidScalingAngleExt_eq_euclidAngleExt hl]
  exact euclidAngleExt_sum_eq_pi (euclidTriStructCond_euclidScaling hl) u

end Papers.arxiv_2204_08172
