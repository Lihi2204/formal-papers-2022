module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xu Xu, Chao Zheng, "A new proof for global rigidity of vertex scaling on polyhedral surfaces",
arXiv:2204.08172 (arXiv:2204.08172v1), https://arxiv.org/abs/2204.08172. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Geometry.DiscreteConformal.HyperbolicExtension
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Analysis.Analytic.Submanifold.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Analytic.Submanifold.Graph
import TauCeti.Analysis.Analytic.Submanifold.Transport

/-!
# Hyperbolic Vertex-Scaling Admissible Space, Analytic Boundaries, and Angle Extensions

Formalizes Section 2 of Xu Xu and Chao Zheng, *A new proof for global rigidity of vertex scaling
on polyhedral surfaces* (`arXiv:2204.08172v1`): the single-triangle hyperbolic vertex-scaling
admissible space $\Omega^H_{ijk}(\widetilde{l}) \subseteq \mathbb{R}^3$, its parameterized union
$\Omega^H_{ijk} \subseteq \mathbb{R}^3_{>0} \times \mathbb{R}^3$, the quadratic criterion $Q > 0$,
the sign decomposition $h_i, h_j, h_k$, the closed analytic-graph degenerate regions $V_\alpha$,
contractibility and simple connectedness of $\Omega^H_{ijk}(\widetilde{l})$, path-connectedness of
$\Omega^H_{ijk}$, the global continuous extension $\widetilde{\alpha}_i : \mathbb{R}^3 \to [0, \pi]$
of the hyperbolic interior angles, Vinberg's area identity, and boundary derivative blowup.

## Main declarations

- `Papers.arxiv_2204_08172.hyperScalingEtaVec`, `Papers.arxiv_2204_08172.hyperScalingEdgeLen`:
  vertex-scaling edge weights $\eta_k = 2 \sinh^2(\widetilde{l}_k / 2)$ and scaled edge lengths,
  bridged to `DiscreteConformal.hyperCoshEdgeLen`, `DiscreteConformal.hyperEdgeLen`, and
  `DiscreteConformal.HyperTriStructCond`.
- `Papers.arxiv_2204_08172.hyperAdmissibleSpace`,
  `Papers.arxiv_2204_08172.hyperParamAdmissibleSpace`: single-triangle and parameterized
  admissible spaces, openness, and bridge to `IsHyperTriAdmissible`.
- `Papers.arxiv_2204_08172.hyperQuadraticQ`,
  `Papers.arxiv_2204_08172.sinh_half_perimeter_prod_eq`,
  `Papers.arxiv_2204_08172.hyperGramDet_eq_four_mul_exp_mul_hyperQuadraticQ`,
  `Papers.arxiv_2204_08172.mem_hyperAdmissibleSpace_iff_hyperQuadraticQ_pos`: quadratic criterion
  $Q(\widetilde{l}, u) > 0$ and half-perimeter $\sinh$ / Gram identities.
- `Papers.arxiv_2204_08172.hyperSignH`, `Papers.arxiv_2204_08172.hyperQuadraticQ_eq_sum_signH`,
  `Papers.arxiv_2204_08172.existsUnique_hyperSignH_neg_of_degen`: linear sign functions $h_i$ and
  the "one negative, two positive" degeneracy lemma.
- `Papers.arxiv_2204_08172.hyperThreshDen`, `Papers.arxiv_2204_08172.hyperThreshU`,
  `Papers.arxiv_2204_08172.hyperDegenRegionV`,
  `Papers.arxiv_2204_08172.mem_hyperDegenRegionV_iff_le_threshU`,
  `Papers.arxiv_2204_08172.hyperDegenRegionV_eq_hyperDegenRegion`,
  `Papers.arxiv_2204_08172.analyticOnNhd_hyperThreshU`,
  `Papers.arxiv_2204_08172.isAnalyticSubmanifold_frontier_hyperDegenRegionV`: explicit threshold
  graphs, real-analyticity on $\mathbb{R}^2$, and $2$-dimensional analytic submanifold boundaries.
- `Papers.arxiv_2204_08172.hyperAdmissibleSpace_nonempty`,
  `Papers.arxiv_2204_08172.contractibleSpace_hyperAdmissibleSpace`,
  `Papers.arxiv_2204_08172.simplyConnectedSpace_hyperAdmissibleSpace`,
  `Papers.arxiv_2204_08172.isSimplyConnected_hyperAdmissibleSpace`,
  `Papers.arxiv_2204_08172.compl_hyperAdmissibleSpace_eq_iUnion`,
  `Papers.arxiv_2204_08172.hyperDegenRegionV_pairwise_disjoint`,
  `Papers.arxiv_2204_08172.isClosed_hyperDegenRegionV`: topology and complement decomposition.
- `Papers.arxiv_2204_08172.isPathConnected_hyperParamAdmissibleSpace`,
  `Papers.arxiv_2204_08172.isConnected_hyperParamAdmissibleSpace`: connectedness of
  $\Omega^H_{ijk}$.
- `Papers.arxiv_2204_08172.hyperScalingAngleExt`,
  `Papers.arxiv_2204_08172.continuous_hyperScalingAngleExt`,
  `Papers.arxiv_2204_08172.hyperScalingAngleExt_eq_hyperAngleExt`,
  `Papers.arxiv_2204_08172.tan_quarter_hyperArea_sq_eq_tanh_prod`,
  `Papers.arxiv_2204_08172.tan_quarter_hyperArea_sq_eq_hyperQuadraticQ_div`,
  `Papers.arxiv_2204_08172.not_tan_quarter_hyperArea_sq_eq_div_64_witness`,
  `Papers.arxiv_2204_08172.fderiv_hyperAngle_offDiag_eq_signH`,
  `Papers.arxiv_2204_08172.tendsto_fderiv_hyperAngle_offDiag_atTop_of_frontier`,
  `Papers.arxiv_2204_08172.fderiv_hyperArea_single_eq`,
  `Papers.arxiv_2204_08172.tendsto_fderiv_hyperArea_atTop_of_frontier`,
  `Papers.arxiv_2204_08172.tendsto_fderiv_hyperAngle_diag_atBot_of_frontier`: angle extension,
  repaired Vinberg area formula (and factor-`64` counterexample), and boundary derivative blowup.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.08172v1`), Section 2:
- Definitions of $\Omega^H_{ijk}(\widetilde{l})$ and $\Omega^H_{ijk}$: `hyperAdmissibleSpace`,
  `hyperParamAdmissibleSpace`.
- Lemma : `hyperQuadraticQ`, `sinh_half_perimeter_prod_eq`,
  `hyperGramDet_eq_four_mul_exp_mul_hyperQuadraticQ`,
  `mem_hyperAdmissibleSpace_iff_hyperQuadraticQ_pos`.
- Equations  and Lemma : `hyperSignH`,
  `hyperQuadraticQ_eq_sum_signH`, `existsUnique_hyperSignH_neg_of_degen`.
- Theorem : `hyperThreshU`, `hyperDegenRegionV`,
  `analyticOnNhd_hyperThreshU`, `isAnalyticSubmanifold_frontier_hyperDegenRegionV`,
  `hyperAdmissibleSpace_nonempty`, `contractibleSpace_hyperAdmissibleSpace`,
  `simplyConnectedSpace_hyperAdmissibleSpace`, `isSimplyConnected_hyperAdmissibleSpace`,
  `compl_hyperAdmissibleSpace_eq_iUnion`, `hyperDegenRegionV_pairwise_disjoint`,
  `isClosed_hyperDegenRegionV`.
- Corollary :
  `isPathConnected_hyperParamAdmissibleSpace`, `isConnected_hyperParamAdmissibleSpace`.
- Lemma  and closing Remark: `hyperScalingAngleExt`,
  `continuous_hyperScalingAngleExt`, `fderiv_hyperAngle_offDiag_eq_signH`,
  `tan_quarter_hyperArea_sq_eq_tanh_prod`, `tan_quarter_hyperArea_sq_eq_hyperQuadraticQ_div`,
  `tendsto_fderiv_hyperAngle_offDiag_atTop_of_frontier`, `fderiv_hyperArea_single_eq`,
  `tendsto_fderiv_hyperArea_atTop_of_frontier`, `tendsto_fderiv_hyperAngle_diag_atBot_of_frontier`.

## Formalization Notes

In `arXiv:2204.08172v1`, the proof of Lemma  displays
$\tan^2(S/4) = \xi_i^{-2}\xi_j^{-2}\xi_k^{-2} Q /
(64 \cosh^2\frac{p}{2}\cosh^2\frac{p-l_i}{2}\cosh^2\frac{p-l_j}{2}\cosh^2\frac{p-l_k}{2})$.
Since $\sinh(x) = 2\sinh(x/2)\cosh(x/2)$ introduces $2^4 = 16$ across the four half-perimeter
factors, the denominator constant is `16`, not `64`
(`tan_quarter_hyperArea_sq_eq_hyperQuadraticQ_div`,
`not_tan_quarter_hyperArea_sq_eq_div_64_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2204_08172

open DiscreteConformal Set Filter
open scoped Topology

/-! ### 1. Hyperbolic Vertex-Scaling Weights, Edge Lengths, and Bridges -/

/-- Hyperbolic vertex-scaling edge-weight vector $\eta_k(\widetilde{l}) = 2\sinh^2(\widetilde{l}_k
/ 2)$ matching `DiscreteConformal.hyperCoshEdgeLen (fun _ ↦ 0)`. -/
noncomputable def hyperScalingEtaVec (ltilde : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2

lemma hyperScalingEtaVec_def (ltilde : Fin 3 → ℝ) :
    hyperScalingEtaVec ltilde = fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2 := rfl

@[simp, grind =] lemma hyperScalingEtaVec_apply (ltilde : Fin 3 → ℝ) (k : Fin 3) :
    hyperScalingEtaVec ltilde k = 2 * Real.sinh (ltilde k / 2) ^ 2 := rfl

/-- Hyperbolic vertex-scaling edge length $l_k = 2 \mathrm{arsinh}(\sinh(\widetilde{l}_k / 2)
e^{(u_i + u_j) / 2})$ opposite vertex `k : Fin 3` (with `{i, j} = {triNext k, triPrev k}`). -/
noncomputable def hyperScalingEdgeLen (ltilde u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  2 * Real.arsinh (Real.sinh (ltilde k / 2) * Real.exp ((u (triNext k) + u (triPrev k)) / 2))

lemma hyperScalingEdgeLen_def (ltilde u : Fin 3 → ℝ) (k : Fin 3) :
    hyperScalingEdgeLen ltilde u k =
      2 * Real.arsinh
        (Real.sinh (ltilde k / 2) * Real.exp ((u (triNext k) + u (triPrev k)) / 2)) := rfl

@[simp, grind =] lemma sinh_half_hyperScalingEdgeLen (ltilde u : Fin 3 → ℝ) (k : Fin 3) :
    Real.sinh (hyperScalingEdgeLen ltilde u k / 2) =
      Real.sinh (ltilde k / 2) * Real.exp ((u (triNext k) + u (triPrev k)) / 2) := by
  rw [hyperScalingEdgeLen_def, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]

@[simp, grind =] lemma hyperScalingEdgeLen_zero (ltilde : Fin 3 → ℝ) (k : Fin 3) :
    hyperScalingEdgeLen ltilde 0 k = ltilde k := by
  rw [hyperScalingEdgeLen_def]
  simp only [Pi.zero_apply, add_zero, zero_div, Real.exp_zero, mul_one, Real.arsinh_sinh]
  ring

@[simp, grind =] lemma hyperScalingEdgeLen_perm (σ : Equiv.Perm (Fin 3)) (ltilde u : Fin 3 → ℝ)
    (k : Fin 3) :
    hyperScalingEdgeLen (ltilde ∘ σ) (u ∘ σ) k = hyperScalingEdgeLen ltilde u (σ k) := by
  simp only [hyperScalingEdgeLen_def, Function.comp_apply]
  rcases unordered_triNext_triPrev_perm σ k with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp, add_comm]

lemma hyperScalingEdgeLen_pos {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) (u : Fin 3 → ℝ)
    (k : Fin 3) : 0 < hyperScalingEdgeLen ltilde u k := by
  rw [hyperScalingEdgeLen_def]
  exact mul_pos two_pos (Real.arsinh_pos_iff.mpr
    (mul_pos (Real.sinh_pos_iff.mpr (half_pos (hl k))) (Real.exp_pos _)))

lemma cosh_hyperScalingEdgeLen (ltilde u : Fin 3 → ℝ) (k : Fin 3) :
    Real.cosh (hyperScalingEdgeLen ltilde u k) =
      hyperCoshEdgeLen (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u k := by
  set lk := hyperScalingEdgeLen ltilde u k
  have hdouble : Real.cosh lk = 1 + 2 * Real.sinh (lk / 2) ^ 2 := by
    have h1 := Real.cosh_two_mul (lk / 2); have h2 := Real.cosh_sq_sub_sinh_sq (lk / 2)
    rw [show 2 * (lk / 2) = lk by ring] at h1; linarith
  rw [hdouble, sinh_half_hyperScalingEdgeLen, hyperCoshEdgeLen_def, hyperScalingEtaVec_apply,
    hyperVertexCosh_zero, hyperVertexCosh_zero, hyperVertexSinh_zero, hyperVertexSinh_zero,
    mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
    show 2 * ((u (triNext k) + u (triPrev k)) / 2) = u (triNext k) + u (triPrev k) by ring,
    Real.exp_add]; ring

/-- Bridge from `hyperScalingEdgeLen` to `DiscreteConformal.hyperEdgeLen` for `ε ≡ 0` and
`η = hyperScalingEtaVec ltilde`, when `0 ≤ ltilde k`. -/
lemma hyperScalingEdgeLen_eq_hyperEdgeLen {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 ≤ ltilde k)
    (u : Fin 3 → ℝ) (k : Fin 3) :
    hyperScalingEdgeLen ltilde u k =
      hyperEdgeLen (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u k := by
  rw [hyperEdgeLen_def, ← cosh_hyperScalingEdgeLen]
  have hs := Real.sinh_nonneg_iff.mpr (div_nonneg (hl k) zero_le_two)
  exact (Real.arcosh_cosh <| mul_nonneg zero_le_two <|
    Real.arsinh_nonneg_iff.mpr (mul_nonneg hs (Real.exp_pos _).le)).symm

/-- For strictly positive initial edge lengths `∀ k, 0 < ltilde k`, the vertex-scaling weights
`(ε ≡ 0, hyperScalingEtaVec ltilde)` satisfy `DiscreteConformal.HyperTriStructCond`. -/
theorem hyperTriStructCond_hyperScaling {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    HyperTriStructCond (fun _ ↦ 0) (hyperScalingEtaVec ltilde) :=
  HyperTriStructCond.of_mul_pos_and_face_nonneg (fun _ ↦ Or.inl rfl)
    (fun k ↦ by
      simp only [zero_mul, zero_add, hyperScalingEtaVec_apply]
      have := Real.sinh_pos_iff.mpr (half_pos (hl k)); positivity)
    (fun k ↦ by simp only [zero_mul, zero_add, hyperScalingEtaVec_apply]; positivity)

lemma one_lt_hyperCoshEdgeLen_hyperScaling {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (u : Fin 3 → ℝ) (k : Fin 3) :
    1 < hyperCoshEdgeLen (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u k :=
  (hyperTriStructCond_hyperScaling hl).one_lt_hyperCoshEdgeLen (fun _ h ↦ absurd h zero_ne_one) k

/-! ### 2. Admissible Space `Ω^H_{ijk}(ltilde)` and Parameterized Space `Ω^H_{ijk}` -/

/-- Single-triangle admissible space $\Omega^H_{ijk}(\widetilde{l}) \subseteq \mathbb{R}^3$ of
hyperbolic discrete conformal factors `u : Fin 3 → ℝ` for which `hyperScalingEdgeLen ltilde u`
satisfies all three strict triangle inequalities. -/
def hyperAdmissibleSpace (ltilde : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {u | ∀ k : Fin 3,
    hyperScalingEdgeLen ltilde u k <
      hyperScalingEdgeLen ltilde u (triNext k) + hyperScalingEdgeLen ltilde u (triPrev k)}

lemma hyperAdmissibleSpace_def (ltilde : Fin 3 → ℝ) :
    hyperAdmissibleSpace ltilde =
      {u | ∀ k : Fin 3,
        hyperScalingEdgeLen ltilde u k <
          hyperScalingEdgeLen ltilde u (triNext k) + hyperScalingEdgeLen ltilde u (triPrev k)} :=
  rfl

@[simp, grind =] lemma mem_hyperAdmissibleSpace {ltilde u : Fin 3 → ℝ} :
    u ∈ hyperAdmissibleSpace ltilde ↔
      ∀ k : Fin 3,
        hyperScalingEdgeLen ltilde u k <
          hyperScalingEdgeLen ltilde u (triNext k) + hyperScalingEdgeLen ltilde u (triPrev k) :=
  Iff.rfl

/-- Parameterized admissible space $\Omega^H_{ijk} \subseteq \mathbb{R}^3_{>0} \times \mathbb{R}^3$
of pairs `(ltilde, u)` with `∀ k, 0 < ltilde k` and `u ∈ hyperAdmissibleSpace ltilde`. -/
def hyperParamAdmissibleSpace : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | (∀ k : Fin 3, 0 < p.1 k) ∧ p.2 ∈ hyperAdmissibleSpace p.1}

lemma hyperParamAdmissibleSpace_def :
    hyperParamAdmissibleSpace =
      {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        (∀ k : Fin 3, 0 < p.1 k) ∧ p.2 ∈ hyperAdmissibleSpace p.1} := rfl

@[simp, grind =] lemma mem_hyperParamAdmissibleSpace {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} :
    p ∈ hyperParamAdmissibleSpace ↔ (∀ k : Fin 3, 0 < p.1 k) ∧ p.2 ∈ hyperAdmissibleSpace p.1 :=
  Iff.rfl

/-- Bridge: for `∀ k, 0 < ltilde k`, membership in `hyperAdmissibleSpace ltilde` is equivalent to
`DiscreteConformal.IsHyperTriAdmissible (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u`. -/
theorem mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) {u : Fin 3 → ℝ} :
    u ∈ hyperAdmissibleSpace ltilde ↔
      IsHyperTriAdmissible (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u := by
  rw [mem_hyperAdmissibleSpace, isHyperTriAdmissible_iff]
  have hparam : HyperParamValid (fun _ ↦ 0) u := fun _ h ↦ absurd h zero_ne_one
  have hc := one_lt_hyperCoshEdgeLen_hyperScaling hl u
  have hlen : ∀ k, hyperEdgeLen (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u k =
      hyperScalingEdgeLen ltilde u k := fun k ↦
    (hyperScalingEdgeLen_eq_hyperEdgeLen (fun a ↦ (hl a).le) u k).symm
  simp only [hparam, hc, forall_const, true_and, hlen]

/-- If `ltilde` itself satisfies the strict triangle inequalities, then `0 ∈ hyperAdmissibleSpace
ltilde`. -/
lemma zero_mem_hyperAdmissibleSpace {ltilde : Fin 3 → ℝ}
    (htri : ∀ k : Fin 3, ltilde k < ltilde (triNext k) + ltilde (triPrev k)) :
    (0 : Fin 3 → ℝ) ∈ hyperAdmissibleSpace ltilde := by
  intro k; simpa [hyperScalingEdgeLen_zero] using htri k

private lemma continuous_hyperScalingEdgeLen_pair (k : Fin 3) :
    Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ hyperScalingEdgeLen p.1 p.2 k :=
  continuous_const.mul <| Real.continuous_arsinh.comp <|
    (Real.continuous_sinh.comp (((continuous_apply k).comp continuous_fst).div_const 2)).mul <|
      Real.continuous_exp.comp ((((continuous_apply (triNext k)).comp continuous_snd).add
        ((continuous_apply (triPrev k)).comp continuous_snd)).div_const 2)

/-- The single-triangle admissible space `hyperAdmissibleSpace ltilde` is open in `Fin 3 → ℝ`. -/
theorem isOpen_hyperAdmissibleSpace (ltilde : Fin 3 → ℝ) :
    IsOpen (hyperAdmissibleSpace ltilde) := by
  have hcont : ∀ k : Fin 3, Continuous (fun u : Fin 3 → ℝ ↦ hyperScalingEdgeLen ltilde u k) :=
    fun k ↦ (continuous_hyperScalingEdgeLen_pair k).comp (continuous_const.prodMk continuous_id)
  rw [show hyperAdmissibleSpace ltilde =
      ⋂ k : Fin 3, {u | hyperScalingEdgeLen ltilde u k <
        hyperScalingEdgeLen ltilde u (triNext k) + hyperScalingEdgeLen ltilde u (triPrev k)} by
    ext u; simp [mem_hyperAdmissibleSpace]]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_lt (hcont k) ((hcont (triNext k)).add (hcont _))

/-- The parameterized admissible space `hyperParamAdmissibleSpace` is open in
`(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
theorem isOpen_hyperParamAdmissibleSpace : IsOpen hyperParamAdmissibleSpace := by
  have hpos : IsOpen {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∀ k : Fin 3, 0 < p.1 k} := by
    rw [show {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∀ k : Fin 3, 0 < p.1 k} =
        ⋂ k : Fin 3, {p | 0 < p.1 k} by ext p; simp]
    exact isOpen_iInter_of_finite fun k ↦
      isOpen_lt continuous_const ((continuous_apply k).comp continuous_fst)
  have htri : IsOpen {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | p.2 ∈ hyperAdmissibleSpace p.1} := by
    rw [show {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | p.2 ∈ hyperAdmissibleSpace p.1} =
        ⋂ k : Fin 3, {p | hyperScalingEdgeLen p.1 p.2 k <
          hyperScalingEdgeLen p.1 p.2 (triNext k) + hyperScalingEdgeLen p.1 p.2 (triPrev k)} by
      ext p; simp [mem_hyperAdmissibleSpace]]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_lt (continuous_hyperScalingEdgeLen_pair k)
      ((continuous_hyperScalingEdgeLen_pair _).add (continuous_hyperScalingEdgeLen_pair _))
  exact hpos.inter htri

/-! ### 3. Quadratic Form `Q` and Triangle-Inequality Characterization -/

/-- The quadratic function $Q(\widetilde{l}, u) = -S_0^4 \xi_0^2 - S_1^4 \xi_1^2 - S_2^4 \xi_2^2
+ 2 S_0^2 S_1^2 \xi_0 \xi_1 + 2 S_0^2 S_2^2 \xi_0 \xi_2 + 2 S_1^2 S_2^2 \xi_1 \xi_2
+ 4 S_0^2 S_1^2 S_2^2$, where $S_k = \sinh(\widetilde{l}_k / 2)$ and $\xi_k = e^{-u_k}$. -/
noncomputable def hyperQuadraticQ (ltilde u : Fin 3 → ℝ) : ℝ :=
  -(Real.sinh (ltilde 0 / 2) ^ 4 * Real.exp (-u 0) ^ 2) -
    Real.sinh (ltilde 1 / 2) ^ 4 * Real.exp (-u 1) ^ 2 -
    Real.sinh (ltilde 2 / 2) ^ 4 * Real.exp (-u 2) ^ 2 +
    2 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 1 / 2) ^ 2 * Real.exp (-u 0) *
      Real.exp (-u 1) +
    2 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 2 / 2) ^ 2 * Real.exp (-u 0) *
      Real.exp (-u 2) +
    2 * Real.sinh (ltilde 1 / 2) ^ 2 * Real.sinh (ltilde 2 / 2) ^ 2 * Real.exp (-u 1) *
      Real.exp (-u 2) +
    4 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 1 / 2) ^ 2 * Real.sinh (ltilde 2 / 2) ^ 2

lemma hyperQuadraticQ_def (ltilde u : Fin 3 → ℝ) :
    hyperQuadraticQ ltilde u =
      -(Real.sinh (ltilde 0 / 2) ^ 4 * Real.exp (-u 0) ^ 2) -
        Real.sinh (ltilde 1 / 2) ^ 4 * Real.exp (-u 1) ^ 2 -
        Real.sinh (ltilde 2 / 2) ^ 4 * Real.exp (-u 2) ^ 2 +
        2 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 1 / 2) ^ 2 * Real.exp (-u 0) *
          Real.exp (-u 1) +
        2 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 2 / 2) ^ 2 * Real.exp (-u 0) *
          Real.exp (-u 2) +
        2 * Real.sinh (ltilde 1 / 2) ^ 2 * Real.sinh (ltilde 2 / 2) ^ 2 * Real.exp (-u 1) *
          Real.exp (-u 2) +
        4 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 1 / 2) ^ 2 *
          Real.sinh (ltilde 2 / 2) ^ 2 := rfl

@[simp, grind =] lemma hyperQuadraticQ_perm (σ : Equiv.Perm (Fin 3)) (ltilde u : Fin 3 → ℝ) :
    hyperQuadraticQ (ltilde ∘ σ) (u ∘ σ) = hyperQuadraticQ ltilde u := by
  simp only [hyperQuadraticQ_def, Function.comp_apply]
  have h01 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  revert h01 h02 h12; generalize σ 0 = a, σ 1 = b, σ 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> intros <;>
    (try contradiction) <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- Exact Gram-determinant relation between `hyperGramDet` and `hyperQuadraticQ`:
`hyperGramDet (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u = 4 * e^{2(u₀ + u₁ + u₂)} * Q`. -/
theorem hyperGramDet_eq_four_mul_exp_mul_hyperQuadraticQ (ltilde u : Fin 3 → ℝ) :
    hyperGramDet (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u =
      4 * Real.exp (2 * (u 0 + u 1 + u 2)) * hyperQuadraticQ ltilde u := by
  rw [hyperGramDet_def, hyperQuadraticQ_def]
  simp only [hyperCoshEdgeLen_def, hyperScalingEtaVec_apply, hyperVertexCosh_zero,
    hyperVertexSinh_zero, triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two,
    triPrev_two, mul_one]
  have hesum : Real.exp (2 * (u 0 + u 1 + u 2)) =
      Real.exp (u 0) ^ 2 * Real.exp (u 1) ^ 2 * Real.exp (u 2) ^ 2 := by
    rw [show 2 * (u 0 + u 1 + u 2) = (u 0 + u 0) + (u 1 + u 1) + (u 2 + u 2) by ring,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, sq, sq, sq]
  rw [hesum, Real.exp_neg, Real.exp_neg, Real.exp_neg]
  have hne0 : Real.exp (u 0) ≠ 0 := (Real.exp_pos _).ne'
  have hne1 : Real.exp (u 1) ≠ 0 := (Real.exp_pos _).ne'
  have hne2 : Real.exp (u 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp; ring

/-- Four-factor half-perimeter $\sinh$ product identity: the product of $\sinh((l_0 + l_1 + l_2)/2)$
and its three cyclic half-perimeter differences equals $\xi_0^{-2}\xi_1^{-2}\xi_2^{-2}
Q(\widetilde{l}, u)$. -/
theorem sinh_half_perimeter_prod_eq (ltilde u : Fin 3 → ℝ) :
    let l := hyperScalingEdgeLen ltilde u
    Real.sinh ((l 0 + l 1 + l 2) / 2) * Real.sinh ((l 0 + l 1 - l 2) / 2) *
        Real.sinh ((l 0 - l 1 + l 2) / 2) * Real.sinh ((-l 0 + l 1 + l 2) / 2) =
      Real.exp (2 * (u 0 + u 1 + u 2)) * hyperQuadraticQ ltilde u := by
  dsimp only
  have h1 := hyperGram_cosh_eq_sinh_prod (hyperScalingEdgeLen ltilde u)
  rw [cosh_hyperScalingEdgeLen, cosh_hyperScalingEdgeLen, cosh_hyperScalingEdgeLen,
    ← hyperGramDet_def, hyperGramDet_eq_four_mul_exp_mul_hyperQuadraticQ] at h1
  linarith

/-- Quadratic characterization of the hyperbolic vertex-scaling admissible space: for positive
initial lengths `∀ k, 0 < ltilde k`, `u ∈ hyperAdmissibleSpace ltilde` if and only if
`0 < hyperQuadraticQ ltilde u`. -/
theorem mem_hyperAdmissibleSpace_iff_hyperQuadraticQ_pos {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) {u : Fin 3 → ℝ} :
    u ∈ hyperAdmissibleSpace ltilde ↔ 0 < hyperQuadraticQ ltilde u := by
  rw [mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible hl,
    isHyperTriAdmissible_iff_hyperGramDet_pos, hyperGramDet_eq_four_mul_exp_mul_hyperQuadraticQ]
  have hparam : HyperParamValid (fun _ ↦ 0) u := fun _ h ↦ absurd h zero_ne_one
  have hc := one_lt_hyperCoshEdgeLen_hyperScaling hl u
  have hfac : 0 < 4 * Real.exp (2 * (u 0 + u 1 + u 2)) := by positivity
  simp only [hparam, hc, forall_const, true_and, mul_pos_iff_of_pos_left hfac]

/-! ### 4. Sign Functions `h_i` and Degenerate Sign Trichotomy -/

/-- Linear sign function $h_q(\widetilde{l}, u) = -S_q^4 \xi_q + S_q^2 S_j^2 \xi_j
+ S_q^2 S_k^2 \xi_k$ at vertex `q : Fin 3`, where $S_a = \sinh(\widetilde{l}_a / 2)$ and
$\xi_a = e^{-u_a}$. -/
noncomputable def hyperSignH (ltilde u : Fin 3 → ℝ) (q : Fin 3) : ℝ :=
  -(Real.sinh (ltilde q / 2) ^ 4 * Real.exp (-u q)) +
    Real.sinh (ltilde q / 2) ^ 2 * Real.sinh (ltilde (triNext q) / 2) ^ 2 *
      Real.exp (-u (triNext q)) +
    Real.sinh (ltilde q / 2) ^ 2 * Real.sinh (ltilde (triPrev q) / 2) ^ 2 *
      Real.exp (-u (triPrev q))

lemma hyperSignH_def (ltilde u : Fin 3 → ℝ) (q : Fin 3) :
    hyperSignH ltilde u q =
      -(Real.sinh (ltilde q / 2) ^ 4 * Real.exp (-u q)) +
        Real.sinh (ltilde q / 2) ^ 2 * Real.sinh (ltilde (triNext q) / 2) ^ 2 *
          Real.exp (-u (triNext q)) +
        Real.sinh (ltilde q / 2) ^ 2 * Real.sinh (ltilde (triPrev q) / 2) ^ 2 *
          Real.exp (-u (triPrev q)) := rfl

@[simp, grind =] lemma hyperSignH_perm (σ : Equiv.Perm (Fin 3)) (ltilde u : Fin 3 → ℝ)
    (q : Fin 3) : hyperSignH (ltilde ∘ σ) (u ∘ σ) q = hyperSignH ltilde u (σ q) := by
  simp only [hyperSignH_def, Function.comp_apply]
  rcases unordered_triNext_triPrev_perm σ q with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp]; ring

/-- Decomposition of $Q$ in terms of $h_0, h_1, h_2$:
$Q = \sum_{q : \mathrm{Fin}\, 3} \xi_q h_q + 4 S_0^2 S_1^2 S_2^2$. -/
theorem hyperQuadraticQ_eq_sum_signH (ltilde u : Fin 3 → ℝ) :
    hyperQuadraticQ ltilde u =
      (∑ q : Fin 3, Real.exp (-u q) * hyperSignH ltilde u q) +
        4 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 1 / 2) ^ 2 *
          Real.sinh (ltilde 2 / 2) ^ 2 := by
  rw [Fin.sum_univ_three, hyperQuadraticQ_def, hyperSignH_def, hyperSignH_def, hyperSignH_def]
  simp only [triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two]
  ring

/-- At most one of $h_0, h_1, h_2$ can be nonpositive whenever `∀ k, 0 < ltilde k`. -/
lemma not_two_hyperSignH_nonpos {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) (u : Fin 3 → ℝ)
    {r s : Fin 3} (hrs : r ≠ s) (hr : hyperSignH ltilde u r ≤ 0)
    (hs : hyperSignH ltilde u s ≤ 0) : False := by
  set S : Fin 3 → ℝ := fun a ↦ Real.sinh (ltilde a / 2)
  set ξ : Fin 3 → ℝ := fun a ↦ Real.exp (-u a)
  have hS : ∀ a, 0 < S a := fun a ↦ Real.sinh_pos_iff.mpr (half_pos (hl a))
  have hdiv : ∀ a, hyperSignH ltilde u a ≤ 0 →
      S a ^ 2 * ξ a ≥ S (triNext a) ^ 2 * ξ (triNext a) + S (triPrev a) ^ 2 * ξ (triPrev a) := by
    intro a ha; rw [hyperSignH_def] at ha
    have hfac : S a ^ 2 * (S (triNext a) ^ 2 * ξ (triNext a) + S (triPrev a) ^ 2 * ξ (triPrev a) -
        S a ^ 2 * ξ a) ≤ 0 := by linarith
    linarith [nonpos_of_mul_nonpos_right hfac (pow_pos (hS a) 2)]
  have h1 := hdiv r hr; have h2 := hdiv s hs
  have ht_pos : 0 < S (triOther r s) ^ 2 * ξ (triOther r s) :=
    mul_pos (pow_pos (hS _) 2) (Real.exp_pos _)
  have hsum : (S (triNext r) ^ 2 * ξ (triNext r) + S (triPrev r) ^ 2 * ξ (triPrev r)) +
      (S (triNext s) ^ 2 * ξ (triNext s) + S (triPrev s) ^ 2 * ξ (triPrev s)) =
      S r ^ 2 * ξ r + S s ^ 2 * ξ s + 2 * (S (triOther r s) ^ 2 * ξ (triOther r s)) := by
    revert hrs
    fin_cases r <;> fin_cases s <;> intro hrs <;> (try exact absurd rfl hrs) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, triNext_zero, triPrev_zero,
        triNext_one, triPrev_one, triNext_two, triPrev_two,
        show triOther 0 1 = 2 from rfl, show triOther 0 2 = 1 from rfl,
        show triOther 1 0 = 2 from rfl, show triOther 1 2 = 0 from rfl,
        show triOther 2 0 = 1 from rfl, show triOther 2 1 = 0 from rfl] <;> ring
  linarith

/-- For positive initial lengths `∀ k, 0 < ltilde k` and any degenerate conformal factor
`u ∉ hyperAdmissibleSpace ltilde`, exactly one of $h_0, h_1, h_2$ is negative and the other two are
strictly positive. -/
theorem existsUnique_hyperSignH_neg_of_degen {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    {u : Fin 3 → ℝ} (hdeg : u ∉ hyperAdmissibleSpace ltilde) :
    ∃! q : Fin 3, hyperSignH ltilde u q < 0 ∧ ∀ r : Fin 3, r ≠ q → 0 < hyperSignH ltilde u r := by
  have hQ : hyperQuadraticQ ltilde u ≤ 0 :=
    not_lt.mp ((mem_hyperAdmissibleSpace_iff_hyperQuadraticQ_pos hl).not.mp hdeg)
  rw [hyperQuadraticQ_eq_sum_signH] at hQ
  have hS0 := Real.sinh_pos_iff.mpr (half_pos (hl 0))
  have hS1 := Real.sinh_pos_iff.mpr (half_pos (hl 1))
  have hS2 := Real.sinh_pos_iff.mpr (half_pos (hl 2))
  have hconst : 0 < 4 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 1 / 2) ^ 2 *
      Real.sinh (ltilde 2 / 2) ^ 2 := by positivity
  have hsum_neg : ∑ q : Fin 3, Real.exp (-u q) * hyperSignH ltilde u q < 0 := by linarith
  have hex : ∃ q : Fin 3, hyperSignH ltilde u q < 0 := by
    by_contra! hall
    have hnn : 0 ≤ ∑ q : Fin 3, Real.exp (-u q) * hyperSignH ltilde u q :=
      Finset.sum_nonneg fun q _ ↦ mul_nonneg (Real.exp_pos _).le (hall q)
    linarith
  obtain ⟨q, hq⟩ := hex
  refine ⟨q, ⟨hq, fun r hrq ↦ by
    by_contra! hrle; exact not_two_hyperSignH_nonpos hl u hrq hrle hq.le⟩, fun p ⟨hp, _⟩ ↦ ?_⟩
  by_contra hpq; exact not_two_hyperSignH_nonpos hl u hpq hp.le hq.le

/-! ### 5. Explicit Threshold Graph, Degenerate Regions `V_q`, and Real-Analyticity -/

/-- Positive denominator $-B_q + \sqrt{\Delta_q}$ in the quadratic threshold formula for vertex
`q : Fin 3` and neighbor conformal factors `(x, y)`. -/
noncomputable def hyperThreshDen (ltilde : Fin 3 → ℝ) (q : Fin 3) (x y : ℝ) : ℝ :=
  2 * Real.sinh (ltilde q / 2) ^ 2 *
    (Real.sinh (ltilde (triNext q) / 2) ^ 2 * Real.exp (-x) +
      Real.sinh (ltilde (triPrev q) / 2) ^ 2 * Real.exp (-y)) +
  Real.sqrt (16 * Real.sinh (ltilde q / 2) ^ 4 * Real.sinh (ltilde (triNext q) / 2) ^ 2 *
      Real.sinh (ltilde (triPrev q) / 2) ^ 2 * Real.exp (-x) * Real.exp (-y) +
    16 * Real.sinh (ltilde q / 2) ^ 6 * Real.sinh (ltilde (triNext q) / 2) ^ 2 *
      Real.sinh (ltilde (triPrev q) / 2) ^ 2)

lemma hyperThreshDen_def (ltilde : Fin 3 → ℝ) (q : Fin 3) (x y : ℝ) :
    hyperThreshDen ltilde q x y =
      2 * Real.sinh (ltilde q / 2) ^ 2 *
        (Real.sinh (ltilde (triNext q) / 2) ^ 2 * Real.exp (-x) +
          Real.sinh (ltilde (triPrev q) / 2) ^ 2 * Real.exp (-y)) +
      Real.sqrt (16 * Real.sinh (ltilde q / 2) ^ 4 * Real.sinh (ltilde (triNext q) / 2) ^ 2 *
          Real.sinh (ltilde (triPrev q) / 2) ^ 2 * Real.exp (-x) * Real.exp (-y) +
        16 * Real.sinh (ltilde q / 2) ^ 6 * Real.sinh (ltilde (triNext q) / 2) ^ 2 *
          Real.sinh (ltilde (triPrev q) / 2) ^ 2) := rfl

lemma hyperThreshDen_pos {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) (q : Fin 3)
    (x y : ℝ) : 0 < hyperThreshDen ltilde q x y := by
  have hSq := Real.sinh_pos_iff.mpr (half_pos (hl q))
  have hSj := Real.sinh_pos_iff.mpr (half_pos (hl (triNext q)))
  have hSk := Real.sinh_pos_iff.mpr (half_pos (hl (triPrev q)))
  rw [hyperThreshDen_def]; positivity

/-- Quadratic-formula threshold function $\varphi_q(x, y) = \log(2 A_q / (-B_q + \sqrt{\Delta_q}))$
giving the upper bound on $u_q$ in the degenerate region $V_q$ as a function of
$(x, y) = (u_{\mathrm{next}(q)}, u_{\mathrm{prev}(q)})$. -/
noncomputable def hyperThreshU (ltilde : Fin 3 → ℝ) (q : Fin 3) (x y : ℝ) : ℝ :=
  Real.log (2 * Real.sinh (ltilde q / 2) ^ 4 / hyperThreshDen ltilde q x y)

lemma hyperThreshU_def (ltilde : Fin 3 → ℝ) (q : Fin 3) (x y : ℝ) :
    hyperThreshU ltilde q x y =
      Real.log (2 * Real.sinh (ltilde q / 2) ^ 4 / hyperThreshDen ltilde q x y) := rfl

/-- Degenerate region $V_q(\widetilde{l}) = \{u \in \mathbb{R}^3 \mid \xi_q \ge (-B_q +
\sqrt{\Delta_q}) / (2 A_q)\}$ corresponding to vertex `q : Fin 3`. -/
def hyperDegenRegionV (ltilde : Fin 3 → ℝ) (q : Fin 3) : Set (Fin 3 → ℝ) :=
  {u | hyperThreshDen ltilde q (u (triNext q)) (u (triPrev q)) /
    (2 * Real.sinh (ltilde q / 2) ^ 4) ≤ Real.exp (-u q)}

lemma hyperDegenRegionV_def (ltilde : Fin 3 → ℝ) (q : Fin 3) :
    hyperDegenRegionV ltilde q =
      {u | hyperThreshDen ltilde q (u (triNext q)) (u (triPrev q)) /
        (2 * Real.sinh (ltilde q / 2) ^ 4) ≤ Real.exp (-u q)} := rfl

@[simp, grind =] lemma mem_hyperDegenRegionV {ltilde u : Fin 3 → ℝ} {q : Fin 3} :
    u ∈ hyperDegenRegionV ltilde q ↔
      hyperThreshDen ltilde q (u (triNext q)) (u (triPrev q)) /
        (2 * Real.sinh (ltilde q / 2) ^ 4) ≤ Real.exp (-u q) := Iff.rfl

/-- Graph-inequality characterization of $V_q$: for `∀ k, 0 < ltilde k`, `u ∈ hyperDegenRegionV
ltilde q` holds if and only if `u q ≤ hyperThreshU ltilde q (u (triNext q)) (u (triPrev q))`. -/
theorem mem_hyperDegenRegionV_iff_le_threshU {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (q : Fin 3) (u : Fin 3 → ℝ) :
    u ∈ hyperDegenRegionV ltilde q ↔
      u q ≤ hyperThreshU ltilde q (u (triNext q)) (u (triPrev q)) := by
  have hSq := Real.sinh_pos_iff.mpr (half_pos (hl q))
  have hA_pos : 0 < 2 * Real.sinh (ltilde q / 2) ^ 4 := by positivity
  have hR_pos := hyperThreshDen_pos hl q (u (triNext q)) (u (triPrev q))
  rw [mem_hyperDegenRegionV, hyperThreshU_def]
  conv_rhs => rw [← Real.exp_le_exp, Real.exp_log (div_pos hA_pos hR_pos)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hA_pos (Real.exp_pos (u q)), le_div_iff₀ hR_pos]
  constructor <;> intro h <;> linarith

/-- Every point of `hyperDegenRegionV ltilde q` satisfies `hyperQuadraticQ ltilde u ≤ 0` and
`hyperSignH ltilde u q < 0`, and conversely. -/
lemma mem_hyperDegenRegionV_iff_quad_and_sign {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (q : Fin 3) (u : Fin 3 → ℝ) :
    u ∈ hyperDegenRegionV ltilde q ↔
      hyperQuadraticQ ltilde u ≤ 0 ∧ hyperSignH ltilde u q < 0 := by
  have hSq := Real.sinh_pos_iff.mpr (half_pos (hl q))
  have hSj := Real.sinh_pos_iff.mpr (half_pos (hl (triNext q)))
  have hSk := Real.sinh_pos_iff.mpr (half_pos (hl (triPrev q)))
  set Sq := Real.sinh (ltilde q / 2); set Sj := Real.sinh (ltilde (triNext q) / 2)
  set Sk := Real.sinh (ltilde (triPrev q) / 2)
  set ξq := Real.exp (-u q); set ξj := Real.exp (-u (triNext q))
  set ξk := Real.exp (-u (triPrev q))
  set A := Sq ^ 4; set B := -(2 * Sq ^ 2 * (Sj ^ 2 * ξj + Sk ^ 2 * ξk))
  set Δ := 16 * Sq ^ 4 * Sj ^ 2 * Sk ^ 2 * ξj * ξk + 16 * Sq ^ 6 * Sj ^ 2 * Sk ^ 2
  have hA_pos : 0 < A := by positivity
  have hΔ_pos : 0 < Δ := by positivity
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hcomplete : (2 * A * ξq + B) ^ 2 - Δ = 4 * A * (-hyperQuadraticQ ltilde u) := by
    dsimp only [A, B, Δ, Sq, Sj, Sk, ξq, ξj, ξk]; rw [hyperQuadraticQ_def]
    fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, triNext_zero,
      triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two] <;> ring
  have hh_eq : -(2 * hyperSignH ltilde u q) = 2 * A * ξq + B := by
    dsimp only [A, B, Sq, Sj, Sk, ξq, ξj, ξk]; rw [hyperSignH_def]; ring
  have hden_eq : hyperThreshDen ltilde q (u (triNext q)) (u (triPrev q)) = -B + Real.sqrt Δ := by
    rw [hyperThreshDen_def]; dsimp only [B, Δ, Sq, Sj, Sk, ξj, ξk]; ring
  rw [mem_hyperDegenRegionV, hden_eq]
  change (-B + Real.sqrt Δ) / (2 * A) ≤ ξq ↔
    hyperQuadraticQ ltilde u ≤ 0 ∧ hyperSignH ltilde u q < 0
  rw [div_le_iff₀ (by positivity : 0 < 2 * A)]
  constructor
  · intro hge
    have hlin : Real.sqrt Δ ≤ 2 * A * ξq + B := by linarith
    have hsq_le : Δ ≤ (2 * A * ξq + B) ^ 2 := by
      rw [← Real.sq_sqrt hΔ_pos.le]; exact sq_le_sq' (by linarith) hlin
    exact ⟨by nlinarith, by linarith⟩
  · rintro ⟨hQ, hneg⟩
    have hpos_lin : 0 < 2 * A * ξq + B := by linarith
    have hsqrt_le : Real.sqrt Δ ≤ 2 * A * ξq + B := by
      rw [← Real.sqrt_sq hpos_lin.le]; exact Real.sqrt_le_sqrt (by nlinarith)
    linarith

private lemma hyperSignH_neg_of_edge_ge_sum {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (u : Fin 3 → ℝ) (q : Fin 3)
    (hle : hyperScalingEdgeLen ltilde u (triNext q) +
      hyperScalingEdgeLen ltilde u (triPrev q) ≤ hyperScalingEdgeLen ltilde u q) :
    hyperSignH ltilde u q < 0 := by
  set a := hyperScalingEdgeLen ltilde u (triNext q) / 2
  set b := hyperScalingEdgeLen ltilde u (triPrev q) / 2
  have hsa := Real.sinh_pos_iff.mpr (half_pos (hyperScalingEdgeLen_pos hl u (triNext q)))
  have hsb := Real.sinh_pos_iff.mpr (half_pos (hyperScalingEdgeLen_pos hl u (triPrev q)))
  have hca := Real.one_le_cosh a; have hcb := Real.one_le_cosh b
  have hsinh_add : Real.sinh a ^ 2 + Real.sinh b ^ 2 < Real.sinh (a + b) ^ 2 := by
    rw [Real.sinh_add]
    have h1 := le_mul_of_one_le_right (sq_nonneg (Real.sinh a)) (by nlinarith : 1 ≤ Real.cosh b ^ 2)
    have h2 := le_mul_of_one_le_left (sq_nonneg (Real.sinh b)) (by nlinarith : 1 ≤ Real.cosh a ^ 2)
    have hc : 0 < 2 * (Real.sinh a * Real.cosh b) * (Real.cosh a * Real.sinh b) := by
      have := Real.cosh_pos a; have := Real.cosh_pos b; positivity
    nlinarith [mul_pow (Real.sinh a) (Real.cosh b) 2, mul_pow (Real.cosh a) (Real.sinh b) 2]
  have hle_ab : Real.sinh (a + b) ≤ Real.sinh (hyperScalingEdgeLen ltilde u q / 2) :=
    Real.sinh_le_sinh.mpr (by dsimp [a, b]; linarith)
  have hnn_ab : 0 ≤ Real.sinh (a + b) := by rw [Real.sinh_add]; nlinarith
  have hlt_sq : Real.sinh a ^ 2 + Real.sinh b ^ 2 <
      Real.sinh (hyperScalingEdgeLen ltilde u q / 2) ^ 2 := by nlinarith
  dsimp only [a, b] at hlt_sq; simp only [sinh_half_hyperScalingEdgeLen] at hlt_sq
  have hexp_id : ∀ r : Fin 3, Real.exp ((u (triNext r) + u (triPrev r)) / 2) ^ 2 =
      Real.exp (u 0 + u 1 + u 2) * Real.exp (-u r) := fun r ↦ by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_add]; congr 1
    fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, triNext_zero,
      triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two] <;> ring
  simp only [mul_pow, hexp_id] at hlt_sq
  have hmul : 0 < Real.exp (u 0 + u 1 + u 2) := Real.exp_pos _
  rw [hyperSignH_def]
  nlinarith [pow_pos (Real.sinh_pos_iff.mpr (half_pos (hl q))) 2]

/-- Bridge: for `∀ k, 0 < ltilde k`, `hyperDegenRegionV ltilde q` coincides identically with
`DiscreteConformal.hyperDegenRegion (fun _ ↦ 0) (hyperScalingEtaVec ltilde) q`. -/
theorem hyperDegenRegionV_eq_hyperDegenRegion {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (q : Fin 3) :
    hyperDegenRegionV ltilde q =
      hyperDegenRegion (fun _ ↦ 0) (hyperScalingEtaVec ltilde) q := by
  ext u
  rw [mem_hyperDegenRegionV_iff_quad_and_sign hl, mem_hyperDegenRegion_iff]
  have hparam : HyperParamValid (fun _ ↦ 0) u := fun _ h ↦ absurd h zero_ne_one
  have hlen : ∀ k, hyperEdgeLen (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u k =
      hyperScalingEdgeLen ltilde u k := fun k ↦
    (hyperScalingEdgeLen_eq_hyperEdgeLen (fun a ↦ (hl a).le) u k).symm
  simp only [hparam, true_and, hlen]
  constructor
  · rintro ⟨hQ, hneg⟩
    have hdeg : u ∉ hyperAdmissibleSpace ltilde :=
      (mem_hyperAdmissibleSpace_iff_hyperQuadraticQ_pos hl).not.mpr (not_lt.mpr hQ)
    by_contra hlt; push Not at hlt
    rw [mem_hyperAdmissibleSpace] at hdeg; push Not at hdeg
    obtain ⟨r, hr⟩ := hdeg
    have hrq : r ≠ q := fun heq ↦ by subst heq; linarith
    exact not_two_hyperSignH_nonpos hl u hrq
      (hyperSignH_neg_of_edge_ge_sum hl u r hr).le hneg.le
  · intro hle
    have hdeg : u ∉ hyperAdmissibleSpace ltilde := fun hadm ↦ not_lt_of_ge hle (hadm q)
    exact ⟨not_lt.mp ((mem_hyperAdmissibleSpace_iff_hyperQuadraticQ_pos hl).not.mp hdeg),
      hyperSignH_neg_of_edge_ge_sum hl u q hle⟩

/-- The explicit threshold function `hyperThreshU` equals `hyperDegenThreshU` for `ε ≡ 0` and
`η = hyperScalingEtaVec ltilde`. -/
lemma hyperThreshU_eq_hyperDegenThreshU {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (q : Fin 3) (x y : ℝ) :
    hyperThreshU ltilde q x y =
      hyperDegenThreshU (fun _ ↦ 0) (hyperScalingEtaVec ltilde) q x y := by
  have hcond := hyperTriStructCond_hyperScaling hl
  have hA : 0 < hyperDegenCoeff (fun _ ↦ 0) (hyperScalingEtaVec ltilde) q := by
    rw [hyperDegenCoeff_def]; simp only [mul_zero, sub_zero, hyperScalingEtaVec_apply]
    exact pow_pos (mul_pos two_pos (pow_pos (Real.sinh_pos_iff.mpr (half_pos (hl q))) 2)) 2
  let mkU : ℝ → Fin 3 → ℝ := fun t a ↦ if a = q then t else if a = triNext q then x else y
  have hiff : ∀ t : ℝ, t ≤ hyperThreshU ltilde q x y ↔
      t ≤ hyperDegenThreshU (fun _ ↦ 0) (hyperScalingEtaVec ltilde) q x y := fun t ↦ by
    have h1 := mem_hyperDegenRegionV_iff_le_threshU hl q (mkU t)
    have h2 := mem_hyperDegenRegion_iff_thresh hcond hA (mkU t)
    rw [hyperDegenRegionV_eq_hyperDegenRegion hl] at h1
    have hp : HyperParamValid (fun _ ↦ 0) (mkU t) := fun _ h ↦ absurd h zero_ne_one
    simpa [mkU, hp, triNext_ne_self, triPrev_ne_self, (triNext_ne_triPrev q).symm] using
      h1.symm.trans h2
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

private lemma analyticAt_real_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have heq : Real.sqrt =ᶠ[𝓝 x] fun y ↦ Real.exp ((1 / 2 : ℝ) * Real.log y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hsq : Real.exp ((1 / 2 : ℝ) * Real.log y) ^ 2 = y := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat,
        show (2 : ℝ) * ((1 / 2 : ℝ) * Real.log y) = Real.log y by ring, Real.exp_log hy]
    conv_lhs => rw [← hsq]
    exact Real.sqrt_sq (Real.exp_pos _).le
  exact ((analyticAt_const.mul (analyticAt_log hx)).rexp').congr heq.symm

private lemma analyticAt_comp_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (hx : 0 < f x) :
    AnalyticAt ℝ (fun z ↦ Real.sqrt (f z)) x :=
  (analyticAt_real_sqrt hx).comp hf

private lemma analyticAt_comp_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (hx : 0 < f x) :
    AnalyticAt ℝ (fun z ↦ Real.log (f z)) x :=
  (analyticAt_log hx).comp hf

/-- Real-analyticity of the explicit boundary graph function `p ↦ hyperThreshU ltilde q (p 0) (p 1)`
on all of `Fin 2 → ℝ` for positive initial edge lengths `∀ k, 0 < ltilde k`. -/
theorem analyticOnNhd_hyperThreshU {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) (q : Fin 3) :
    AnalyticOnNhd ℝ (fun p : Fin 2 → ℝ ↦ hyperThreshU ltilde q (p 0) (p 1)) Set.univ := by
  intro p _
  have hSq := Real.sinh_pos_iff.mpr (half_pos (hl q))
  have hSj := Real.sinh_pos_iff.mpr (half_pos (hl (triNext q)))
  have hSk := Real.sinh_pos_iff.mpr (half_pos (hl (triPrev q)))
  let pr := fun i : Fin 2 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have he0 := ((pr 0).analyticAt p).neg.rexp'
  have he1 := ((pr 1).analyticAt p).neg.rexp'
  have hDelta_an : AnalyticAt ℝ (fun v : Fin 2 → ℝ ↦
      16 * Real.sinh (ltilde q / 2) ^ 4 * Real.sinh (ltilde (triNext q) / 2) ^ 2 *
        Real.sinh (ltilde (triPrev q) / 2) ^ 2 * Real.exp (-v 0) * Real.exp (-v 1) +
      16 * Real.sinh (ltilde q / 2) ^ 6 * Real.sinh (ltilde (triNext q) / 2) ^ 2 *
        Real.sinh (ltilde (triPrev q) / 2) ^ 2) p :=
    ((analyticAt_const.mul he0).mul he1).add analyticAt_const
  have hden_an : AnalyticAt ℝ (fun v : Fin 2 → ℝ ↦ hyperThreshDen ltilde q (v 0) (v 1)) p :=
    (analyticAt_const.mul ((analyticAt_const.mul he0).add (analyticAt_const.mul he1))).add
      (analyticAt_comp_sqrt hDelta_an (by positivity))
  have hden_pos := hyperThreshDen_pos hl q (p 0) (p 1)
  have hdiv : AnalyticAt ℝ
      (fun v : Fin 2 → ℝ ↦ 2 * Real.sinh (ltilde q / 2) ^ 4 / hyperThreshDen ltilde q (v 0) (v 1))
      p := analyticAt_const.div hden_an hden_pos.ne'
  exact analyticAt_comp_log hdiv (div_pos (by positivity) hden_pos)

/-- Frontier characterization of `hyperDegenRegionV ltilde q`: a point `u` lies in
`frontier (hyperDegenRegionV ltilde q)` if and only if
`u q = hyperThreshU ltilde q (u (triNext q)) (u (triPrev q))`. -/
theorem mem_frontier_hyperDegenRegionV_iff {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (q : Fin 3) (u : Fin 3 → ℝ) :
    u ∈ frontier (hyperDegenRegionV ltilde q) ↔
      u q = hyperThreshU ltilde q (u (triNext q)) (u (triPrev q)) := by
  have hcond := hyperTriStructCond_hyperScaling hl
  have hA : 0 < hyperDegenCoeff (fun _ ↦ 0) (hyperScalingEtaVec ltilde) q := by
    rw [hyperDegenCoeff_def]; simp only [mul_zero, sub_zero, hyperScalingEtaVec_apply]
    have hSq : 0 < Real.sinh (ltilde q / 2) := Real.sinh_pos_iff.mpr (half_pos (hl q))
    positivity
  rw [hyperDegenRegionV_eq_hyperDegenRegion hl,
    mem_frontier_hyperDegenRegion_iff hcond (fun _ h ↦ absurd h zero_ne_one) hA,
    hyperThreshU_eq_hyperDegenThreshU hl]

/-- Each boundary `frontier (hyperDegenRegionV ltilde q)` is a `2`-dimensional real-analytic
submanifold of `Fin 3 → ℝ` (realized as the graph of `hyperThreshU ltilde q`). -/
theorem isAnalyticSubmanifold_frontier_hyperDegenRegionV {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) (q : Fin 3) :
    TauCeti.IsAnalyticSubmanifold 2 (frontier (hyperDegenRegionV ltilde q)) := by
  let f : (Fin 2 → ℝ) → ℝ := fun p ↦ hyperThreshU ltilde q (p 0) (p 1)
  have hbase : TauCeti.IsAnalyticSubmanifold 2 (Set.univ : Set (Fin 2 → ℝ)) :=
    isOpen_univ.isAnalyticSubmanifold Set.univ_nonempty
  have hgraph : TauCeti.IsAnalyticSubmanifold 2
      {v : Fin 3 → ℝ | Fin.tail v ∈ (Set.univ : Set (Fin 2 → ℝ)) ∧ v 0 = f (Fin.tail v)} :=
    hbase.graph ((analyticOnNhd_hyperThreshU hl q).analyticOnSubmanifold hbase)
  let σ : Equiv.Perm (Fin 3) := match q with
    | 0 => 1 | 1 => Equiv.swap 0 1 * Equiv.swap 1 2 | 2 => Equiv.swap 0 2 * Equiv.swap 1 2
  have hσ0 : σ 0 = q := by fin_cases q <;> decide
  have hσ1 : σ 1 = triNext q := by fin_cases q <;> decide
  have hσ2 : σ 2 = triPrev q := by fin_cases q <;> decide
  have hpre : (fun x : Fin 3 → ℝ ↦ x ∘ σ) ⁻¹'
      {v : Fin 3 → ℝ | Fin.tail v ∈ (Set.univ : Set (Fin 2 → ℝ)) ∧ v 0 = f (Fin.tail v)} =
      frontier (hyperDegenRegionV ltilde q) := by
    ext u
    simp only [mem_preimage, mem_ofPred_eq, mem_univ, true_and, Function.comp_apply,
      mem_frontier_hyperDegenRegionV_iff hl, hσ0, f, Fin.tail, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, hσ1, hσ2]
  rw [← hpre]; exact hgraph.preimage_comp_equiv σ

/-! ### 6. Nonemptiness, Contractibility, Simple Connectedness, and Complement -/

/-- Each degenerate region `hyperDegenRegionV ltilde q` is closed in `Fin 3 → ℝ`. -/
theorem isClosed_hyperDegenRegionV {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) (q : Fin 3) :
    IsClosed (hyperDegenRegionV ltilde q) := by
  let proj2 : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun u i ↦ if i = 0 then u (triNext q) else u (triPrev q)
  have hproj2 : Continuous proj2 := continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_apply (triNext q); exact continuous_apply (triPrev q)]
  have hcont : Continuous (fun u : Fin 3 → ℝ ↦
      hyperThreshU ltilde q (u (triNext q)) (u (triPrev q))) :=
    (analyticOnNhd_hyperThreshU hl q).continuousOn.comp_continuous hproj2 fun _ ↦ mem_univ _
  rw [show hyperDegenRegionV ltilde q =
      {u : Fin 3 → ℝ | u q ≤ hyperThreshU ltilde q (u (triNext q)) (u (triPrev q))} by
    ext u; exact mem_hyperDegenRegionV_iff_le_threshU hl q u]
  exact isClosed_le (continuous_apply q) hcont

/-- The degenerate regions `hyperDegenRegionV ltilde q` (`q : Fin 3`) are pairwise disjoint. -/
theorem hyperDegenRegionV_pairwise_disjoint {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    Pairwise fun p q : Fin 3 ↦
      Disjoint (hyperDegenRegionV ltilde p) (hyperDegenRegionV ltilde q) := by
  intro p q hpq
  rw [hyperDegenRegionV_eq_hyperDegenRegion hl, hyperDegenRegionV_eq_hyperDegenRegion hl]
  exact hyperDegenRegion_pairwise_disjoint (hyperTriStructCond_hyperScaling hl) hpq

/-- Complement decomposition: for positive initial lengths `∀ k, 0 < ltilde k`, the set of
degenerate conformal factors equals `⋃ q : Fin 3, hyperDegenRegionV ltilde q`. -/
theorem compl_hyperAdmissibleSpace_eq_iUnion {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    (hyperAdmissibleSpace ltilde)ᶜ = ⋃ q : Fin 3, hyperDegenRegionV ltilde q := by
  ext u; simp only [mem_compl_iff, mem_iUnion]
  constructor
  · intro hdeg
    obtain ⟨q, ⟨hq, _⟩, _⟩ := existsUnique_hyperSignH_neg_of_degen hl hdeg
    have hQ : hyperQuadraticQ ltilde u ≤ 0 :=
      not_lt.mp ((mem_hyperAdmissibleSpace_iff_hyperQuadraticQ_pos hl).not.mp hdeg)
    exact ⟨q, (mem_hyperDegenRegionV_iff_quad_and_sign hl q u).mpr ⟨hQ, hq⟩⟩
  · rintro ⟨q, hq⟩
    have hQ := ((mem_hyperDegenRegionV_iff_quad_and_sign hl q u).mp hq).1
    exact (mem_hyperAdmissibleSpace_iff_hyperQuadraticQ_pos hl).not.mpr (not_lt.mpr hQ)

private noncomputable def hyperQuadXi (ltilde ξ : Fin 3 → ℝ) : ℝ :=
  -(Real.sinh (ltilde 0 / 2) ^ 4 * ξ 0 ^ 2) - Real.sinh (ltilde 1 / 2) ^ 4 * ξ 1 ^ 2 -
    Real.sinh (ltilde 2 / 2) ^ 4 * ξ 2 ^ 2 +
    2 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 1 / 2) ^ 2 * ξ 0 * ξ 1 +
    2 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 2 / 2) ^ 2 * ξ 0 * ξ 2 +
    2 * Real.sinh (ltilde 1 / 2) ^ 2 * Real.sinh (ltilde 2 / 2) ^ 2 * ξ 1 * ξ 2 +
    4 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 1 / 2) ^ 2 * Real.sinh (ltilde 2 / 2) ^ 2

private lemma hyperQuadXi_exp_neg (ltilde u : Fin 3 → ℝ) :
    hyperQuadXi ltilde (fun k ↦ Real.exp (-u k)) = hyperQuadraticQ ltilde u := rfl

private lemma hyperQuadXi_smul (ltilde ξ : Fin 3 → ℝ) (t : ℝ) :
    hyperQuadXi ltilde (t • ξ) =
      t ^ 2 * hyperQuadXi ltilde ξ +
        (1 - t ^ 2) * (4 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 1 / 2) ^ 2 *
          Real.sinh (ltilde 2 / 2) ^ 2) := by
  simp only [hyperQuadXi, Pi.smul_apply, smul_eq_mul]; ring

private lemma hyperQuadXi_pos_of_small {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    ∃ r > 0, ∀ ξ : Fin 3 → ℝ, (∀ k, 0 < ξ k ∧ ξ k < r) → 0 < hyperQuadXi ltilde ξ := by
  have hS0 := Real.sinh_pos_iff.mpr (half_pos (hl 0))
  have hS1 := Real.sinh_pos_iff.mpr (half_pos (hl 1))
  have hS2 := Real.sinh_pos_iff.mpr (half_pos (hl 2))
  set M : ℝ := Real.sinh (ltilde 0 / 2) ^ 4 + Real.sinh (ltilde 1 / 2) ^ 4 +
    Real.sinh (ltilde 2 / 2) ^ 4
  set c : ℝ := 4 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 1 / 2) ^ 2 *
    Real.sinh (ltilde 2 / 2) ^ 2
  have hM : 0 < M := by positivity
  have hc : 0 < c := by positivity
  refine ⟨Real.sqrt (c / M), Real.sqrt_pos.mpr (div_pos hc hM), fun ξ hξ ↦ ?_⟩
  have hsq : ∀ k, ξ k ^ 2 < c / M := fun k ↦ by
    have hlt := mul_self_lt_mul_self (hξ k).1.le (hξ k).2
    rwa [Real.mul_self_sqrt (div_pos hc hM).le, ← sq] at hlt
  have hneg_bd : Real.sinh (ltilde 0 / 2) ^ 4 * ξ 0 ^ 2 + Real.sinh (ltilde 1 / 2) ^ 4 * ξ 1 ^ 2 +
      Real.sinh (ltilde 2 / 2) ^ 4 * ξ 2 ^ 2 < c := by
    have h0 := mul_lt_mul_of_pos_left (hsq 0) (pow_pos hS0 4)
    have h1 := mul_lt_mul_of_pos_left (hsq 1) (pow_pos hS1 4)
    have h2 := mul_lt_mul_of_pos_left (hsq 2) (pow_pos hS2 4)
    have hsum : M * (c / M) = c := mul_div_cancel₀ c hM.ne'
    dsimp [M] at hsum; linarith
  have hξ0 := (hξ 0).1; have hξ1 := (hξ 1).1; have hξ2 := (hξ 2).1
  rw [hyperQuadXi]
  linarith [show 0 < 2 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 1 / 2) ^ 2 *
      ξ 0 * ξ 1 by positivity,
    show 0 < 2 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 2 / 2) ^ 2 *
      ξ 0 * ξ 2 by positivity,
    show 0 < 2 * Real.sinh (ltilde 1 / 2) ^ 2 * Real.sinh (ltilde 2 / 2) ^ 2 *
      ξ 1 * ξ 2 by positivity]

/-- For any strictly positive initial edge lengths `∀ k, 0 < ltilde k`, the admissible space
`hyperAdmissibleSpace ltilde` is nonempty. -/
theorem hyperAdmissibleSpace_nonempty {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    (hyperAdmissibleSpace ltilde).Nonempty := by
  obtain ⟨r, hr, hsmall⟩ := hyperQuadXi_pos_of_small hl
  refine ⟨fun _ ↦ -Real.log (r / 2), (mem_hyperAdmissibleSpace_iff_hyperQuadraticQ_pos hl).mpr ?_⟩
  rw [← hyperQuadXi_exp_neg]
  exact hsmall _ fun _ ↦ by
    rw [neg_neg, Real.exp_log (half_pos hr)]; exact ⟨half_pos hr, half_lt_self hr⟩

/-- For any strictly positive initial edge lengths `∀ k, 0 < ltilde k`, the admissible space
`hyperAdmissibleSpace ltilde` is contractible. -/
theorem contractibleSpace_hyperAdmissibleSpace {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    ContractibleSpace (hyperAdmissibleSpace ltilde) := by
  obtain ⟨r, hr, hsmall⟩ := hyperQuadXi_pos_of_small hl
  have hS0 := Real.sinh_pos_iff.mpr (half_pos (hl 0))
  have hS1 := Real.sinh_pos_iff.mpr (half_pos (hl 1))
  have hS2 := Real.sinh_pos_iff.mpr (half_pos (hl 2))
  have hc_pos : 0 < 4 * Real.sinh (ltilde 0 / 2) ^ 2 * Real.sinh (ltilde 1 / 2) ^ 2 *
      Real.sinh (ltilde 2 / 2) ^ 2 := by positivity
  let Ωξ : Set (Fin 3 → ℝ) := {ξ | (∀ k, 0 < ξ k) ∧ 0 < hyperQuadXi ltilde ξ}
  have hinv_mem : ∀ ξ : Ωξ, (fun k ↦ -Real.log (ξ.1 k)) ∈ hyperAdmissibleSpace ltilde := fun ξ ↦ by
    rw [mem_hyperAdmissibleSpace_iff_hyperQuadraticQ_pos hl, ← hyperQuadXi_exp_neg]
    convert ξ.2.2 using 2; ext k; rw [neg_neg, Real.exp_log (ξ.2.1 k)]
  let e : hyperAdmissibleSpace ltilde ≃ₜ Ωξ :=
    { toFun := fun u ↦ ⟨fun k ↦ Real.exp (-u.1 k), fun k ↦ Real.exp_pos _,
        (mem_hyperAdmissibleSpace_iff_hyperQuadraticQ_pos hl).mp u.2⟩
      invFun := fun ξ ↦ ⟨fun k ↦ -Real.log (ξ.1 k), hinv_mem ξ⟩
      left_inv := fun u ↦ Subtype.ext <| funext fun k ↦ by simp only [Real.log_exp, neg_neg]
      right_inv := fun ξ ↦ Subtype.ext <| funext fun k ↦ by simp [Real.exp_log (ξ.2.1 k)]
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun k ↦
        Real.continuous_exp.comp (continuous_neg.comp ((continuous_apply k).comp
          continuous_subtype_val))) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun k ↦
        continuous_neg.comp (Continuous.log ((continuous_apply k).comp continuous_subtype_val)
          fun ξ ↦ (ξ.2.1 k).ne')) hinv_mem }
  suffices hΩξ : ContractibleSpace Ωξ from e.contractibleSpace
  let lam : (Fin 3 → ℝ) → ℝ := fun ξ ↦ min 1 ((r / 2) / (1 + ξ 0 + ξ 1 + ξ 2))
  have hlam_pos : ∀ ξ : Ωξ, 0 < lam ξ.1 := fun ξ ↦
    lt_min zero_lt_one (div_pos (half_pos hr) (by linarith [ξ.2.1 0, ξ.2.1 1, ξ.2.1 2]))
  have hlam_le_one : ∀ ξ : Ωξ, lam ξ.1 ≤ 1 := fun _ ↦ min_le_left _ _
  have hlam_cont : Continuous (fun ξ : Ωξ ↦ lam ξ.1) := by
    have hc := fun i : Fin 3 ↦ (continuous_apply i).comp (continuous_subtype_val (p := (· ∈ Ωξ)))
    exact continuous_const.min (continuous_const.div
      (((continuous_const.add (hc 0)).add (hc 1)).add (hc 2))
      fun ξ ↦ by linarith [ξ.2.1 0, ξ.2.1 1, ξ.2.1 2])
  have hlam_box : ∀ ξ : Ωξ, ∀ k : Fin 3, 0 < lam ξ.1 * ξ.1 k ∧ lam ξ.1 * ξ.1 k < r := fun ξ k ↦ by
    refine ⟨mul_pos (hlam_pos ξ) (ξ.2.1 k), ?_⟩
    have h0 := ξ.2.1 0; have h1 := ξ.2.1 1; have h2 := ξ.2.1 2
    have hsum : 0 < 1 + ξ.1 0 + ξ.1 1 + ξ.1 2 := by linarith
    have hk_lt : ξ.1 k < 1 + ξ.1 0 + ξ.1 1 + ξ.1 2 := by fin_cases k <;> dsimp <;> linarith
    have hle : lam ξ.1 * ξ.1 k ≤ ((r / 2) / (1 + ξ.1 0 + ξ.1 1 + ξ.1 2)) * ξ.1 k :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (ξ.2.1 k).le
    have hlt : ((r / 2) / (1 + ξ.1 0 + ξ.1 1 + ξ.1 2)) * ξ.1 k < r / 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hsum]; exact mul_lt_mul_of_pos_left hk_lt (half_pos hr)
    linarith
  let ξ₀ : Ωξ := ⟨fun _ ↦ r / 2, fun _ ↦ half_pos hr,
    hsmall _ fun _ ↦ ⟨half_pos hr, half_lt_self hr⟩⟩
  let Hfun : unitInterval × Ωξ → Fin 3 → ℝ := fun p ↦
    let s : ℝ := p.1; let ξ := p.2
    if s ≤ 1 / 2 then (1 - 2 * s + 2 * s * lam ξ.1) • ξ.1
    else (2 - 2 * s) • (lam ξ.1 • ξ.1) + (2 * s - 1) • ξ₀.1
  have hH_mem : ∀ p : unitInterval × Ωξ, Hfun p ∈ Ωξ := by
    rintro ⟨⟨s, hs0, hs1⟩, ξ⟩; dsimp only [Hfun]
    split_ifs with hle
    · set μ : ℝ := 1 - 2 * s + 2 * s * lam ξ.1
      have hμ_pos : 0 < μ := by
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · simp [μ]
        · linarith [mul_pos (show 0 < 2 * s by linarith) (hlam_pos ξ)]
      have hμ_le : μ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (hlam_le_one ξ) (show 0 ≤ 2 * s by linarith); linarith
      refine ⟨fun k ↦ mul_pos hμ_pos (ξ.2.1 k), ?_⟩
      rw [hyperQuadXi_smul]
      have h1 : 0 < μ ^ 2 * hyperQuadXi ltilde ξ.1 := mul_pos (pow_pos hμ_pos 2) ξ.2.2
      have h2 : 0 ≤ (1 - μ ^ 2) * (4 * Real.sinh (ltilde 0 / 2) ^ 2 *
          Real.sinh (ltilde 1 / 2) ^ 2 * Real.sinh (ltilde 2 / 2) ^ 2) :=
        mul_nonneg (by nlinarith) hc_pos.le
      linarith
    · push Not at hle
      have hbox : ∀ k, 0 < ((2 - 2 * s) • (lam ξ.1 • ξ.1) + (2 * s - 1) • ξ₀.1) k ∧
          ((2 - 2 * s) • (lam ξ.1 • ξ.1) + (2 * s - 1) • ξ₀.1) k < r := fun k ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ξ₀]
        have h1 := hlam_box ξ k; exact ⟨by nlinarith, by nlinarith⟩
      exact ⟨fun k ↦ (hbox k).1, hsmall _ hbox⟩
  have hH_cont : Continuous Hfun := by
    have hcs : Continuous (fun p : unitInterval × Ωξ ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hcξ : Continuous (fun p : unitInterval × Ωξ ↦ p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hcl : Continuous (fun p : unitInterval × Ωξ ↦ lam p.2.1) :=
      hlam_cont.comp continuous_snd
    refine Continuous.if_le
      (((continuous_const.sub (continuous_const.mul hcs)).add
        ((continuous_const.mul hcs).mul hcl)).smul hcξ)
      (((continuous_const.sub (continuous_const.mul hcs)).smul (hcl.smul hcξ)).add
        (((continuous_const.mul hcs).sub continuous_const).smul continuous_const))
      hcs continuous_const fun p hp ↦ ?_
    ext k; simp only [hp, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨ξ₀, ⟨⟨⟨fun p ↦ ⟨Hfun p, hH_mem p⟩, hH_cont.subtype_mk _⟩, fun ξ ↦ ?_, fun ξ ↦ ?_⟩⟩⟩
  · apply Subtype.ext; ext k; simp [Hfun]
  · apply Subtype.ext; ext k
    change Hfun (1, ξ) k = ξ₀.1 k
    have hnot : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by rw [Set.Icc.coe_one]; norm_num
    simp only [Hfun, ite_eq_right hnot, Set.Icc.coe_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- For any strictly positive initial edge lengths `∀ k, 0 < ltilde k`, `hyperAdmissibleSpace
ltilde` is a simply connected space. -/
theorem simplyConnectedSpace_hyperAdmissibleSpace {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    SimplyConnectedSpace (hyperAdmissibleSpace ltilde) :=
  let _ : ContractibleSpace (hyperAdmissibleSpace ltilde) :=
    contractibleSpace_hyperAdmissibleSpace hl
  SimplyConnectedSpace.ofContractible _

/-- For any strictly positive initial edge lengths `∀ k, 0 < ltilde k`, `IsSimplyConnected
(hyperAdmissibleSpace ltilde)`. -/
theorem isSimplyConnected_hyperAdmissibleSpace {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    IsSimplyConnected (hyperAdmissibleSpace ltilde) :=
  simplyConnectedSpace_hyperAdmissibleSpace hl

/-! ### 7. Connectedness of the Parameterized Admissible Space -/

/-- The parameterized admissible space `hyperParamAdmissibleSpace` is path-connected. -/
theorem isPathConnected_hyperParamAdmissibleSpace :
    IsPathConnected hyperParamAdmissibleSpace := by
  let l₁ : Fin 3 → ℝ := fun _ ↦ 1
  have hl₁ : ∀ k : Fin 3, 0 < l₁ k := fun _ ↦ zero_lt_one
  have hbase : (l₁, (0 : Fin 3 → ℝ)) ∈ hyperParamAdmissibleSpace :=
    ⟨hl₁, zero_mem_hyperAdmissibleSpace fun _ ↦ by norm_num [l₁]⟩
  refine ⟨(l₁, 0), hbase, fun ⟨ltilde, u⟩ ⟨hl, hu⟩ ↦ ?_⟩
  let lpath : unitInterval → Fin 3 → ℝ := fun t k ↦ (1 - (t : ℝ)) * ltilde k + (t : ℝ) * 1
  have hlpath_pos : ∀ (t : unitInterval) (k : Fin 3), 0 < lpath t k := fun t k ↦ by
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · simp only [lpath, ← h0, sub_zero, one_mul, zero_mul, add_zero]; exact hl k
    · linarith [mul_nonneg (sub_nonneg.mpr t.2.2) (hl k).le]
  let δ : unitInterval → Fin 3 → ℝ := fun t k ↦
    Real.log (Real.sinh (ltilde k / 2) / Real.sinh (lpath t k / 2))
  let upath : unitInterval → Fin 3 → ℝ := fun t a ↦
    u a + δ t (triNext a) + δ t (triPrev a) - δ t a
  have hlen_const : ∀ (t : unitInterval) (k : Fin 3),
      hyperScalingEdgeLen (lpath t) (upath t) k = hyperScalingEdgeLen ltilde u k := fun t k ↦ by
    rw [hyperScalingEdgeLen_def, hyperScalingEdgeLen_def]; congr 2
    have hsum : (upath t (triNext k) + upath t (triPrev k)) / 2 =
        (u (triNext k) + u (triPrev k)) / 2 + δ t k := by
      simp only [upath]; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two] <;> ring
    rw [hsum, Real.exp_add, mul_comm (Real.exp _) (Real.exp (δ t k)), ← mul_assoc]; congr 1
    have hs1 := Real.sinh_pos_iff.mpr (half_pos (hl k))
    have hs2 := Real.sinh_pos_iff.mpr (half_pos (hlpath_pos t k))
    rw [show Real.exp (δ t k) = Real.sinh (ltilde k / 2) / Real.sinh (lpath t k / 2) from
      Real.exp_log (div_pos hs1 hs2)]; field_simp
  have hcont_l : Continuous lpath := continuous_pi fun _ ↦
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hcont_δ : ∀ k : Fin 3, Continuous (fun t : unitInterval ↦ δ t k) := fun k ↦
    Continuous.log (continuous_const.div
      (Real.continuous_sinh.comp (((continuous_apply k).comp hcont_l).div_const 2))
      fun t ↦ (Real.sinh_pos_iff.mpr (half_pos (hlpath_pos t k))).ne') fun t ↦
      (div_pos (Real.sinh_pos_iff.mpr (half_pos (hl k)))
        (Real.sinh_pos_iff.mpr (half_pos (hlpath_pos t k)))).ne'
  have hcont_u : Continuous upath := continuous_pi fun a ↦
    ((continuous_const.add (hcont_δ (triNext a))).add (hcont_δ (triPrev a))).sub (hcont_δ a)
  have hu1_mem : upath 1 ∈ hyperAdmissibleSpace l₁ := fun k ↦ by
    have hl1_eq : lpath 1 = l₁ := funext fun _ ↦ by simp [lpath, l₁]
    simpa only [← hl1_eq, hlen_const 1] using hu k
  obtain ⟨γ_u, hγ_u⟩ := (isSimplyConnected_hyperAdmissibleSpace hl₁).isPathConnected.joinedIn
    0 hbase.2 (upath 1) hu1_mem
  let γ₁ : Path (l₁, (0 : Fin 3 → ℝ)) (l₁, upath 1) :=
    ⟨⟨fun t ↦ (l₁, γ_u t), continuous_const.prodMk γ_u.continuous⟩, by simp, by simp⟩
  let γ₂ : Path (l₁, upath 1) (ltilde, u) :=
    ⟨⟨fun t ↦ (lpath (unitInterval.symm t), upath (unitInterval.symm t)),
      (hcont_l.comp unitInterval.continuous_symm).prodMk
        (hcont_u.comp unitInterval.continuous_symm)⟩,
      Prod.ext (funext fun _ ↦ by simp [lpath, l₁]) (by simp),
      Prod.ext (funext fun _ ↦ by simp [lpath]) (funext fun a ↦ by simp [upath, δ, lpath])⟩
  have hγ₂ : ∀ s : unitInterval,
      γ₂ s = (lpath (unitInterval.symm s), upath (unitInterval.symm s)) := fun _ ↦ rfl
  refine ⟨γ₁.trans γ₂, fun t ↦ ?_⟩
  rw [Path.trans_apply]; split_ifs with ht
  · exact ⟨hl₁, hγ_u _⟩
  · rw [hγ₂]; exact ⟨hlpath_pos _, fun k ↦ by simpa only [hlen_const _] using hu k⟩

/-- The parameterized admissible space `hyperParamAdmissibleSpace` is connected. -/
theorem isConnected_hyperParamAdmissibleSpace : IsConnected hyperParamAdmissibleSpace :=
  isPathConnected_hyperParamAdmissibleSpace.isConnected

/-! ### 8. Continuous Angle Extension, Repaired Vinberg Formula, and Boundary Blowup -/

/-- Extended hyperbolic interior angle $\widetilde{\alpha}_i : \mathbb{R}^3 \to [0, \pi]$ for
hyperbolic vertex scaling with initial metric `ltilde`: agrees with `hyperAngle` on
`hyperAdmissibleSpace ltilde`, equals `π` on `hyperDegenRegionV ltilde i`, and `0` elsewhere. -/
noncomputable def hyperScalingAngleExt (ltilde u : Fin 3 → ℝ) (i : Fin 3) : ℝ := by
  classical
  exact if u ∈ hyperAdmissibleSpace ltilde then
      hyperAngle (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u i
    else if u ∈ hyperDegenRegionV ltilde i then Real.pi else 0

lemma hyperScalingAngleExt_def (ltilde u : Fin 3 → ℝ) (i : Fin 3)
    [Decidable (u ∈ hyperAdmissibleSpace ltilde)] [Decidable (u ∈ hyperDegenRegionV ltilde i)] :
    hyperScalingAngleExt ltilde u i =
      if u ∈ hyperAdmissibleSpace ltilde then
        hyperAngle (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u i
      else if u ∈ hyperDegenRegionV ltilde i then Real.pi else 0 := by
  classical unfold hyperScalingAngleExt; split_ifs <;> rfl

@[grind =] lemma hyperScalingAngleExt_of_mem_admissible {ltilde u : Fin 3 → ℝ}
    (hu : u ∈ hyperAdmissibleSpace ltilde) (i : Fin 3) :
    hyperScalingAngleExt ltilde u i = hyperAngle (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u i := by
  classical unfold hyperScalingAngleExt; exact ite_eq_left hu

lemma hyperScalingAngleExt_of_mem_degenRegionV {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    {u : Fin 3 → ℝ} {i : Fin 3} (hu : u ∈ hyperDegenRegionV ltilde i) :
    hyperScalingAngleExt ltilde u i = Real.pi := by
  have hnot : u ∉ hyperAdmissibleSpace ltilde := by
    have hQ := ((mem_hyperDegenRegionV_iff_quad_and_sign hl i u).mp hu).1
    exact (mem_hyperAdmissibleSpace_iff_hyperQuadraticQ_pos hl).not.mpr (not_lt.mpr hQ)
  classical unfold hyperScalingAngleExt; rw [ite_eq_right hnot, ite_eq_left hu]

lemma hyperScalingAngleExt_of_mem_degenRegionV_of_ne {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    {u : Fin 3 → ℝ} {q i : Fin 3} (hu : u ∈ hyperDegenRegionV ltilde q) (hne : i ≠ q) :
    hyperScalingAngleExt ltilde u i = 0 := by
  have hnot : u ∉ hyperAdmissibleSpace ltilde := by
    have hQ := ((mem_hyperDegenRegionV_iff_quad_and_sign hl q u).mp hu).1
    exact (mem_hyperAdmissibleSpace_iff_hyperQuadraticQ_pos hl).not.mpr (not_lt.mpr hQ)
  have hni : u ∉ hyperDegenRegionV ltilde i := fun hi ↦
    Set.disjoint_left.mp (hyperDegenRegionV_pairwise_disjoint hl hne) hi hu
  classical unfold hyperScalingAngleExt; rw [ite_eq_right hnot, ite_eq_right hni]

/-- Bridge: for positive initial lengths `∀ k, 0 < ltilde k`, `hyperScalingAngleExt ltilde u i`
equals `DiscreteConformal.hyperAngleExt (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u i`. -/
theorem hyperScalingAngleExt_eq_hyperAngleExt {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (u : Fin 3 → ℝ) (i : Fin 3) :
    hyperScalingAngleExt ltilde u i =
      hyperAngleExt (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u i := by
  classical
  rw [hyperScalingAngleExt_def, hyperAngleExt_def,
    mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible hl,
    hyperDegenRegionV_eq_hyperDegenRegion hl]

/-- For any strictly positive initial lengths `∀ k, 0 < ltilde k`, the extended inner angle
`u ↦ hyperScalingAngleExt ltilde u i` is continuous on all of `Fin 3 → ℝ`. -/
theorem continuous_hyperScalingAngleExt {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (i : Fin 3) : Continuous (fun u : Fin 3 → ℝ ↦ hyperScalingAngleExt ltilde u i) := by
  have hfun : (fun u : Fin 3 → ℝ ↦ hyperScalingAngleExt ltilde u i) =
      fun u ↦ hyperAngleExt (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u i :=
    funext fun u ↦ hyperScalingAngleExt_eq_hyperAngleExt hl u i
  rw [hfun]
  have hcont := continuousOn_hyperAngleExt (hyperTriStructCond_hyperScaling hl) i
  have huniv : hyperUDom (fun _ : Fin 3 ↦ (0 : ℝ)) = Set.univ := by
    ext u; simp [mem_hyperUDom_iff, hyperParamValid_iff]
  rwa [huniv, continuousOn_univ] at hcont

/-! #### Repaired Vinberg Hyperbolic Area Formula and Factor-`64` Counterexample -/

private lemma cos_sin_half_hyperAngle {ε η u : Fin 3 → ℝ} (hu : IsHyperTriAdmissible ε η u)
    (i : Fin 3) :
    let l := hyperEdgeLen ε η u; let p := (l 0 + l 1 + l 2) / 2
    Real.cos (hyperAngle ε η u i / 2) = Real.sqrt (Real.sinh p * Real.sinh (p - l i) /
      (Real.sinh (l (triNext i)) * Real.sinh (l (triPrev i)))) ∧
    Real.sin (hyperAngle ε η u i / 2) = Real.sqrt
      (Real.sinh (p - l (triNext i)) * Real.sinh (p - l (triPrev i)) /
        (Real.sinh (l (triNext i)) * Real.sinh (l (triPrev i)))) := by
  intro l p
  set j := triNext i; set k := triPrev i; set α := hyperAngle ε η u i
  have hden : 0 < Real.sinh (l j) * Real.sinh (l k) :=
    mul_pos (Real.sinh_pos_iff.mpr (hu.hyperEdgeLen_pos j))
      (Real.sinh_pos_iff.mpr (hu.hyperEdgeLen_pos k))
  have hα_pos := hyperAngle_pos hu i; have hα_lt := hyperAngle_lt_pi hu i
  have hcos_pos : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hα_pos) (by linarith)
  have hcos : Real.cos α = (Real.cosh (l j) * Real.cosh (l k) - Real.cosh (l i)) /
      (Real.sinh (l j) * Real.sinh (l k)) := by rw [hu.cos_hyperAngle i, hyperCosAngle_def]
  have hp1 : p + (p - l i) = l j + l k := by
    dsimp only [p, j, k]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two] <;> ring
  have hp2 : p - (p - l i) = l i := by ring
  have hp3 : (p - l k) + (p - l j) = l i := by
    dsimp only [p, j, k]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two] <;> ring
  have hp4 : (p - l k) - (p - l j) = l j - l k := by ring
  have hdiff1 : Real.cosh (l j + l k) - Real.cosh (l i) =
      2 * Real.sinh p * Real.sinh (p - l i) := by
    have hadd := Real.cosh_add p (p - l i); have hsub := Real.cosh_sub p (p - l i)
    rw [hp1] at hadd; rw [hp2] at hsub; linarith
  have hdiff2 : Real.cosh (l i) - Real.cosh (l j - l k) =
      2 * Real.sinh (p - l j) * Real.sinh (p - l k) := by
    have hadd := Real.cosh_add (p - l k) (p - l j); have hsub := Real.cosh_sub (p - l k) (p - l j)
    rw [hp3] at hadd; rw [hp4] at hsub; linarith
  have hcos_sq : Real.cos (α / 2) ^ 2 =
      Real.sinh p * Real.sinh (p - l i) / (Real.sinh (l j) * Real.sinh (l k)) := by
    have hhalf : Real.cos (α / 2) ^ 2 = (1 + Real.cos α) / 2 := by
      have := Real.cos_two_mul (α / 2); rw [show 2 * (α / 2) = α by ring] at this; linarith
    have hnum : Real.sinh (l j) * Real.sinh (l k) +
        (Real.cosh (l j) * Real.cosh (l k) - Real.cosh (l i)) =
        2 * (Real.sinh p * Real.sinh (p - l i)) := by linarith [Real.cosh_add (l j) (l k)]
    rw [hhalf, hcos, one_add_div hden.ne', hnum]; ring
  have hsin_sq : Real.sin (α / 2) ^ 2 =
      Real.sinh (p - l j) * Real.sinh (p - l k) / (Real.sinh (l j) * Real.sinh (l k)) := by
    have hhalf : Real.sin (α / 2) ^ 2 = (1 - Real.cos α) / 2 := by
      have h1 := Real.cos_two_mul' (α / 2); have h2 := Real.sin_sq_add_cos_sq (α / 2)
      rw [show 2 * (α / 2) = α by ring] at h1; linarith
    have hnum : Real.sinh (l j) * Real.sinh (l k) -
        (Real.cosh (l j) * Real.cosh (l k) - Real.cosh (l i)) =
        2 * (Real.sinh (p - l j) * Real.sinh (p - l k)) := by linarith [Real.cosh_sub (l j) (l k)]
    rw [hhalf, hcos, one_sub_div hden.ne', hnum]; ring
  exact ⟨by rw [← hcos_sq, Real.sqrt_sq hcos_pos.le], by rw [← hsin_sq, Real.sqrt_sq hsin_pos.le]⟩

private lemma vinberg_sinh_identity (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let sp := Real.sinh (2 * (a + b + c))
    let s0 := Real.sinh (2 * a); let s1 := Real.sinh (2 * b); let s2 := Real.sinh (2 * c)
    let sl0 := Real.sinh (2 * (b + c)); let sl1 := Real.sinh (2 * (c + a))
    let sl2 := Real.sinh (2 * (a + b))
    (sl0 * sl1 * sl2 - (sp * (s1 * s2 + s0 * s2 + s0 * s1) - s0 * s1 * s2)) /
      (sl0 * sl1 * sl2 + (sp * (s1 * s2 + s0 * s2 + s0 * s1) - s0 * s1 * s2)) =
      Real.tanh (a + b + c) * Real.tanh a * Real.tanh b * Real.tanh c := by
  intro sp s0 s1 s2 sl0 sl1 sl2
  set X := Real.exp a; set Y := Real.exp b; set Z := Real.exp c
  have hX : 0 < X := Real.exp_pos a
  have hY : 0 < Y := Real.exp_pos b
  have hZ : 0 < Z := Real.exp_pos c
  have hsinh : ∀ t : ℝ, Real.sinh (2 * t) = (Real.exp t ^ 2 - (Real.exp t ^ 2)⁻¹) / 2 := fun t ↦ by
    rw [Real.sinh_eq, Real.exp_neg, two_mul, Real.exp_add, sq]
  have htanh : ∀ t : ℝ, Real.tanh t = (Real.exp t ^ 2 - 1) / (Real.exp t ^ 2 + 1) := fun t ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'; field_simp
  have hsp : sp = ((X * Y * Z) ^ 2 - ((X * Y * Z) ^ 2)⁻¹) / 2 := by
    dsimp [sp]; rw [hsinh, Real.exp_add, Real.exp_add]
  have hsl0 : sl0 = ((Y * Z) ^ 2 - ((Y * Z) ^ 2)⁻¹) / 2 := by dsimp [sl0]; rw [hsinh, Real.exp_add]
  have hsl1 : sl1 = ((Z * X) ^ 2 - ((Z * X) ^ 2)⁻¹) / 2 := by dsimp [sl1]; rw [hsinh, Real.exp_add]
  have hsl2 : sl2 = ((X * Y) ^ 2 - ((X * Y) ^ 2)⁻¹) / 2 := by dsimp [sl2]; rw [hsinh, Real.exp_add]
  have hth_p : Real.tanh (a + b + c) = ((X * Y * Z) ^ 2 - 1) / ((X * Y * Z) ^ 2 + 1) := by
    rw [htanh, Real.exp_add, Real.exp_add]
  have hden_pos : 0 < sl0 * sl1 * sl2 + (sp * (s1 * s2 + s0 * s2 + s0 * s1) - s0 * s1 * s2) := by
    have hsl0_p : 0 < sl0 := Real.sinh_pos_iff.mpr (by linarith)
    have hsl1_p : 0 < sl1 := Real.sinh_pos_iff.mpr (by linarith)
    have hsl2_p : 0 < sl2 := Real.sinh_pos_iff.mpr (by linarith)
    have hsp_gt : s0 < sp := Real.sinh_lt_sinh.mpr (by linarith)
    have hs0_p : 0 < s0 := Real.sinh_pos_iff.mpr (by linarith)
    have hs1_p : 0 < s1 := Real.sinh_pos_iff.mpr (by linarith)
    have hs2_p : 0 < s2 := Real.sinh_pos_iff.mpr (by linarith)
    linarith [show 0 < sl0 * sl1 * sl2 by positivity,
      mul_pos (sub_pos.mpr hsp_gt) (mul_pos hs1_p hs2_p),
      show 0 < sp * (s0 * s2 + s0 * s1) by positivity]
  rw [hth_p, htanh a, htanh b, htanh c, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    div_eq_div_iff hden_pos.ne' (by positivity), hsp, hsl0, hsl1, hsl2]
  dsimp only [s0, s1, s2]; rw [hsinh a, hsinh b, hsinh c]
  field_simp [hX.ne', hY.ne', hZ.ne']; ring

private lemma sqrt_mul_three (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : a * b * c = d ^ 2) : Real.sqrt a * Real.sqrt b * Real.sqrt c = d := by
  rw [← Real.sqrt_mul ha, ← Real.sqrt_mul (mul_nonneg ha hb), h, Real.sqrt_sq hd]

/-- Vinberg's hyperbolic area formula (L'Huilier's theorem in $\mathbb{H}^2$): for any admissible
hyperbolic triangle with side lengths $l_k$ and semiperimeter $p = (l_0 + l_1 + l_2) / 2$,
$\tan^2(S / 4) = \tanh(p / 2) \tanh((p - l_0) / 2) \tanh((p - l_1) / 2) \tanh((p - l_2) / 2)$. -/
theorem tan_quarter_hyperArea_sq_eq_tanh_prod {ε η u : Fin 3 → ℝ}
    (hu : IsHyperTriAdmissible ε η u) :
    let l := hyperEdgeLen ε η u
    let p := (l 0 + l 1 + l 2) / 2
    Real.tan (hyperArea ε η u / 4) ^ 2 =
      Real.tanh (p / 2) * Real.tanh ((p - l 0) / 2) *
        Real.tanh ((p - l 1) / 2) * Real.tanh ((p - l 2) / 2) := by
  intro l p
  have hl_pos : ∀ k, 0 < l k := fun k ↦ hu.hyperEdgeLen_pos k
  have htri : ∀ k, l k < l (triNext k) + l (triPrev k) := hu.2.2
  have hS_pos : 0 < hyperArea ε η u := hyperArea_pos hu
  have hS_lt : hyperArea ε η u < Real.pi := by
    rw [hyperArea_def, Fin.sum_univ_three]
    linarith [hyperAngle_pos hu 0, hyperAngle_pos hu 1, hyperAngle_pos hu 2]
  have hh0 := cos_sin_half_hyperAngle hu 0; have hh1 := cos_sin_half_hyperAngle hu 1
  have hh2 := cos_sin_half_hyperAngle hu 2
  dsimp only [triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two]
    at hh0 hh1 hh2
  have hsub : ∀ k : Fin 3, 0 < (p - l k) / 2 := fun k ↦ by
    have := htri k; dsimp only [p]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, triNext_zero,
      triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two] at this ⊢ <;> linarith
  have hcos_halfS : Real.cos (hyperArea ε η u / 2) =
      (Real.sinh p * (Real.sinh (p - l 1) * Real.sinh (p - l 2) +
          Real.sinh (p - l 0) * Real.sinh (p - l 2) +
          Real.sinh (p - l 0) * Real.sinh (p - l 1)) -
        Real.sinh (p - l 0) * Real.sinh (p - l 1) * Real.sinh (p - l 2)) /
        (Real.sinh (l 0) * Real.sinh (l 1) * Real.sinh (l 2)) := by
    have hS_eq : hyperArea ε η u / 2 = Real.pi / 2 -
        (hyperAngle ε η u 0 / 2 + hyperAngle ε η u 1 / 2 + hyperAngle ε η u 2 / 2) := by
      rw [hyperArea_def, Fin.sum_univ_three]; ring
    rw [hS_eq, Real.cos_pi_div_two_sub, Real.sin_add, Real.sin_add, Real.cos_add,
      hh0.1, hh0.2, hh1.1, hh1.2, hh2.1, hh2.2]
    set sp := Real.sinh p
    set s0 := Real.sinh (p - l 0); set s1 := Real.sinh (p - l 1); set s2 := Real.sinh (p - l 2)
    set sl0 := Real.sinh (l 0); set sl1 := Real.sinh (l 1); set sl2 := Real.sinh (l 2)
    have hsp_p : 0 < sp := Real.sinh_pos_iff.mpr (by
      dsimp only [p]; linarith [hl_pos 0, hl_pos 1, hl_pos 2])
    have hs0_p : 0 < s0 := Real.sinh_pos_iff.mpr (by linarith [hsub 0])
    have hs1_p : 0 < s1 := Real.sinh_pos_iff.mpr (by linarith [hsub 1])
    have hs2_p : 0 < s2 := Real.sinh_pos_iff.mpr (by linarith [hsub 2])
    have hsl0_p := Real.sinh_pos_iff.mpr (hl_pos 0)
    have hsl1_p := Real.sinh_pos_iff.mpr (hl_pos 1)
    have hsl2_p := Real.sinh_pos_iff.mpr (hl_pos 2)
    have ht1 := sqrt_mul_three (s1 * s2 / (sl1 * sl2)) (sp * s1 / (sl2 * sl0))
      (sp * s2 / (sl0 * sl1)) (sp * s1 * s2 / (sl0 * sl1 * sl2))
      (by positivity) (by positivity) (by positivity) (by field_simp)
    have ht2 := sqrt_mul_three (sp * s0 / (sl1 * sl2)) (s2 * s0 / (sl2 * sl0))
      (sp * s2 / (sl0 * sl1)) (sp * s0 * s2 / (sl0 * sl1 * sl2))
      (by positivity) (by positivity) (by positivity) (by field_simp)
    have ht3 := sqrt_mul_three (sp * s0 / (sl1 * sl2)) (sp * s1 / (sl2 * sl0))
      (s0 * s1 / (sl0 * sl1)) (sp * s0 * s1 / (sl0 * sl1 * sl2))
      (by positivity) (by positivity) (by positivity) (by field_simp)
    have ht4 := sqrt_mul_three (s1 * s2 / (sl1 * sl2)) (s2 * s0 / (sl2 * sl0))
      (s0 * s1 / (sl0 * sl1)) (s0 * s1 * s2 / (sl0 * sl1 * sl2))
      (by positivity) (by positivity) (by positivity) (by field_simp)
    rw [add_mul, sub_mul, ht1, ht2, ht3, ht4]; ring
  have hcos_q_pos : 0 < Real.cos (hyperArea ε η u / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have htan_eq : Real.tan (hyperArea ε η u / 4) ^ 2 =
      (1 - Real.cos (hyperArea ε η u / 2)) / (1 + Real.cos (hyperArea ε η u / 2)) := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have h1 := Real.cos_two_mul (hyperArea ε η u / 4)
    have h2 := Real.cos_two_mul' (hyperArea ε η u / 4)
    have h3 := Real.sin_sq_add_cos_sq (hyperArea ε η u / 4)
    rw [show 2 * (hyperArea ε η u / 4) = hyperArea ε η u / 2 by ring] at h1 h2
    have h1p : 1 + Real.cos (hyperArea ε η u / 2) = 2 * Real.cos (hyperArea ε η u / 4) ^ 2 := by
      linarith
    have h1m : 1 - Real.cos (hyperArea ε η u / 2) = 2 * Real.sin (hyperArea ε η u / 4) ^ 2 := by
      linarith
    rw [h1m, h1p]; field_simp [hcos_q_pos.ne']
  rw [htan_eq, hcos_halfS]
  have hvin := vinberg_sinh_identity ((p - l 0) / 2) ((p - l 1) / 2) ((p - l 2) / 2)
    (hsub 0) (hsub 1) (hsub 2)
  dsimp only at hvin
  rw [show (p - l 0) / 2 + (p - l 1) / 2 + (p - l 2) / 2 = p / 2 by dsimp [p]; ring,
    show 2 * (p / 2) = p by ring, show 2 * ((p - l 0) / 2) = p - l 0 by ring,
    show 2 * ((p - l 1) / 2) = p - l 1 by ring, show 2 * ((p - l 2) / 2) = p - l 2 by ring,
    show 2 * ((p - l 1) / 2 + (p - l 2) / 2) = l 0 by dsimp [p]; ring,
    show 2 * ((p - l 2) / 2 + (p - l 0) / 2) = l 1 by dsimp [p]; ring,
    show 2 * ((p - l 0) / 2 + (p - l 1) / 2) = l 2 by dsimp [p]; ring] at hvin
  rw [← hvin]
  have hsl_ne : Real.sinh (l 0) * Real.sinh (l 1) * Real.sinh (l 2) ≠ 0 :=
    (mul_pos (mul_pos (Real.sinh_pos_iff.mpr (hl_pos 0)) (Real.sinh_pos_iff.mpr (hl_pos 1)))
      (Real.sinh_pos_iff.mpr (hl_pos 2))).ne'
  rw [one_sub_div hsl_ne, one_add_div hsl_ne, div_div_div_cancel_right₀ hsl_ne]

/-- Repaired Vinberg area formula in terms of `hyperQuadraticQ` (with the exact denominator factor
`16`, correcting the printed factor `64` in `arXiv:2204.08172v1`): for positive initial lengths
`∀ k, 0 < ltilde k` and `u ∈ hyperAdmissibleSpace ltilde`,
$$\tan^2\frac{S}{4} = \frac{e^{2(u_0 + u_1 + u_2)} Q(\widetilde{l}, u)}
{16 \cosh^2(p / 2)\cosh^2((p - l_0)/2)\cosh^2((p - l_1)/2)\cosh^2((p - l_2)/2)}.$$ -/
theorem tan_quarter_hyperArea_sq_eq_hyperQuadraticQ_div {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) {u : Fin 3 → ℝ} (hu : u ∈ hyperAdmissibleSpace ltilde) :
    let l := hyperScalingEdgeLen ltilde u; let p := (l 0 + l 1 + l 2) / 2
    Real.tan (hyperArea (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u / 4) ^ 2 =
      Real.exp (2 * (u 0 + u 1 + u 2)) * hyperQuadraticQ ltilde u /
        (16 * Real.cosh (p / 2) ^ 2 * Real.cosh ((p - l 0) / 2) ^ 2 *
          Real.cosh ((p - l 1) / 2) ^ 2 * Real.cosh ((p - l 2) / 2) ^ 2) := by
  intro l p
  have hvin := tan_quarter_hyperArea_sq_eq_tanh_prod
    ((mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible hl).mp hu)
  have hlen : hyperEdgeLen (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u = l :=
    funext fun k ↦ (hyperScalingEdgeLen_eq_hyperEdgeLen (fun a ↦ (hl a).le) u k).symm
  dsimp only at hvin; rw [hlen] at hvin
  change Real.tan (hyperArea (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u / 4) ^ 2 =
    Real.tanh (p / 2) * Real.tanh ((p - l 0) / 2) *
      Real.tanh ((p - l 1) / 2) * Real.tanh ((p - l 2) / 2) at hvin
  have hprod := sinh_half_perimeter_prod_eq ltilde u
  dsimp only at hprod
  rw [show (l 0 + l 1 + l 2) / 2 = p from rfl,
    show (l 0 + l 1 - l 2) / 2 = p - l 2 by dsimp [p]; ring,
    show (l 0 - l 1 + l 2) / 2 = p - l 1 by dsimp [p]; ring,
    show (-l 0 + l 1 + l 2) / 2 = p - l 0 by dsimp [p]; ring] at hprod
  have h2s : ∀ x : ℝ, Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := fun x ↦ by
    have := Real.sinh_two_mul (x / 2); rwa [show 2 * (x / 2) = x by ring] at this
  rw [hvin, ← hprod, h2s p, h2s (p - l 2), h2s (p - l 1), h2s (p - l 0),
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos (p / 2)).ne', (Real.cosh_pos ((p - l 0) / 2)).ne',
    (Real.cosh_pos ((p - l 1) / 2)).ne', (Real.cosh_pos ((p - l 2) / 2)).ne']; ring

/-- Counterexample to the printed denominator factor `64` in the Vinberg area display on the
equilateral hyperbolic triangle with `ltilde ≡ 1` and `u ≡ 0`: the genuine admissible triangle has
strictly positive `Q`, so replacing `16` by `64` is strictly false. -/
theorem not_tan_quarter_hyperArea_sq_eq_div_64_witness :
    let ltilde : Fin 3 → ℝ := fun _ ↦ 1
    let u : Fin 3 → ℝ := 0
    let l := hyperScalingEdgeLen ltilde u
    let p := (l 0 + l 1 + l 2) / 2
    (∀ k, 0 < ltilde k) ∧ u ∈ hyperAdmissibleSpace ltilde ∧
      Real.tan (hyperArea (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u / 4) ^ 2 ≠
        Real.exp (2 * (u 0 + u 1 + u 2)) * hyperQuadraticQ ltilde u /
          (64 * Real.cosh (p / 2) ^ 2 * Real.cosh ((p - l 0) / 2) ^ 2 *
            Real.cosh ((p - l 1) / 2) ^ 2 * Real.cosh ((p - l 2) / 2) ^ 2) := by
  intro ltilde u l p
  have hl : ∀ k, 0 < ltilde k := fun _ ↦ zero_lt_one
  have hu : u ∈ hyperAdmissibleSpace ltilde :=
    zero_mem_hyperAdmissibleSpace fun _ ↦ by norm_num [ltilde]
  refine ⟨hl, hu, fun heq ↦ ?_⟩
  have h16 := tan_quarter_hyperArea_sq_eq_hyperQuadraticQ_div hl hu
  dsimp only at h16; rw [h16] at heq
  have hQ_pos := (mem_hyperAdmissibleSpace_iff_hyperQuadraticQ_pos hl).mp hu
  have hnum_pos : 0 < Real.exp (2 * (u 0 + u 1 + u 2)) * hyperQuadraticQ ltilde u := by positivity
  set D := Real.cosh (p / 2) ^ 2 * Real.cosh ((p - l 0) / 2) ^ 2 *
    Real.cosh ((p - l 1) / 2) ^ 2 * Real.cosh ((p - l 2) / 2) ^ 2
  have hD_pos : 0 < D := by
    have := Real.cosh_pos (p / 2); have := Real.cosh_pos ((p - l 0) / 2)
    have := Real.cosh_pos ((p - l 1) / 2); have := Real.cosh_pos ((p - l 2) / 2); positivity
  have h1 : Real.exp (2 * (u 0 + u 1 + u 2)) * hyperQuadraticQ ltilde u / (16 * D) =
      Real.exp (2 * (u 0 + u 1 + u 2)) * hyperQuadraticQ ltilde u / (64 * D) := by
    convert heq using 2 <;> ring
  rw [div_eq_div_iff (by positivity) (by positivity)] at h1
  nlinarith [mul_pos hnum_pos hD_pos]

/-! #### Off-Diagonal Sign Formula and Boundary Derivative Blowup along `∂V_i` -/

private lemma fderiv_hyperAngle_single {ltilde u : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (hu : u ∈ hyperAdmissibleSpace ltilde) (j i : Fin 3) :
    fderiv ℝ (fun v ↦ hyperAngle (fun _ ↦ 0) (hyperScalingEtaVec ltilde) v j) u
        (Pi.single i 1) =
      -hyperTriJacobian (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u j i := by
  have hadm := (mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible hl).mp hu
  rw [(hasFDerivAt_hyperAngle (fun _ ↦ Or.inl rfl) hadm j).fderiv, hyperAngleFDeriv_apply,
    dotProduct_single, mul_one]

/-- Off-diagonal angle partial derivative formula in terms of `hyperSignH`: for `j ≠ i` with
`k = triOther i j`, $\partial \alpha_j / \partial u_i$ is a positive multiple of
`hyperSignH ltilde u k`. -/
theorem fderiv_hyperAngle_offDiag_eq_signH {ltilde u : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (hu : u ∈ hyperAdmissibleSpace ltilde) {i j : Fin 3} (hji : j ≠ i) :
    let k := triOther i j
    fderiv ℝ (fun v ↦ hyperAngle (fun _ ↦ 0) (hyperScalingEtaVec ltilde) v j) u (Pi.single i 1) =
      4 * Real.exp (2 * u i + 2 * u j + u k) * hyperSignH ltilde u k /
        ((hyperCoshEdgeLen (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u k ^ 2 - 1) *
          Real.sqrt (hyperGramDet (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u)) := by
  intro k
  rw [fderiv_hyperAngle_single hl hu j i, hyperTriJacobian_offDiag _ _ _ hji, neg_neg,
    triOther_comm j i, show triOther i j = k from rfl, hyperEdgeWeight_def]
  congr 1
  rw [hyperEdgeWeightNum_def, hyperSignH_def]
  simp only [hyperScalingEtaVec_apply, hyperVertexCosh_zero, hyperVertexSinh_zero,
    zero_mul, zero_add]
  have hk_ends : (triNext k = i ∧ triPrev k = j) ∨ (triNext k = j ∧ triPrev k = i) := by
    dsimp only [k]; revert hji; fin_cases i <;> fin_cases j <;> decide
  have hexp_inv : ∀ a : Fin 3, Real.exp (-u a) = (Real.exp (u a))⁻¹ := fun a ↦ Real.exp_neg (u a)
  have h1 : Real.exp (2 * u i + 2 * u j + u k) =
      Real.exp (u i) ^ 2 * Real.exp (u j) ^ 2 * Real.exp (u k) := by
    rw [show 2 * u i + 2 * u j + u k = (u i + u i) + (u j + u j) + u k by ring,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, sq, sq]
  rw [h1, hexp_inv, hexp_inv, hexp_inv]
  have hi_ne : Real.exp (u i) ≠ 0 := (Real.exp_pos _).ne'
  have hj_ne : Real.exp (u j) ≠ 0 := (Real.exp_pos _).ne'
  have hk_ne : Real.exp (u k) ≠ 0 := (Real.exp_pos _).ne'
  rcases hk_ends with ⟨hn, hp⟩ | ⟨hn, hp⟩ <;> rw [hn, hp] <;> field_simp <;> ring

private lemma hyperAdmissibleSpace_eq_setOf {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    hyperAdmissibleSpace ltilde =
      {u | IsHyperTriAdmissible (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u} := by
  ext u; exact mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible hl

/-- Off-diagonal boundary derivative blowup: as `u ∈ hyperAdmissibleSpace ltilde` approaches a
boundary point `u₀ ∈ frontier (hyperDegenRegionV ltilde i)`, $\partial \alpha_j / \partial u_i$
diverges to $+\infty$ for every `j ≠ i`. -/
theorem tendsto_fderiv_hyperAngle_offDiag_atTop_of_frontier {ltilde u₀ : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) {i j : Fin 3} (hfr : u₀ ∈ frontier (hyperDegenRegionV ltilde i))
    (hji : j ≠ i) :
    Tendsto (fun u ↦ fderiv ℝ (fun v ↦ hyperAngle (fun _ ↦ 0) (hyperScalingEtaVec ltilde) v j) u
        (Pi.single i 1))
      (𝓝[hyperAdmissibleSpace ltilde] u₀) atTop := by
  rw [hyperAdmissibleSpace_eq_setOf hl]
  have hfr' : u₀ ∈ frontier (hyperDegenRegion (fun _ ↦ 0) (hyperScalingEtaVec ltilde) i) := by
    rwa [← hyperDegenRegionV_eq_hyperDegenRegion hl]
  have hbot := tendsto_hyperTriJacobian_offDiag_atBot_of_frontier
    (hyperTriStructCond_hyperScaling hl) (fun _ h ↦ absurd h zero_ne_one) hfr' hji.symm
  have htop : Tendsto (fun u ↦ -hyperTriJacobian (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u j i)
      (𝓝[{u | IsHyperTriAdmissible (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u}] u₀) atTop :=
    (tendsto_neg_atBot_atTop.comp hbot).congr fun u ↦ by
      simp only [Function.comp_apply,
        (hyperTriJacobian_isSymm (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u).apply j i]
  refine htop.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [fderiv_hyperAngle_single hl ((mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible hl).mpr hu)]

/-- Glickenstein–Thomas area partial derivative identity for hyperbolic vertex scaling:
$$\frac{\partial S}{\partial u_i} = \frac{\partial \alpha_j}{\partial u_i}(\cosh l_k - 1)
+ \frac{\partial \alpha_k}{\partial u_i}(\cosh l_j - 1).$$ -/
theorem fderiv_hyperArea_single_eq {ltilde u : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (hu : u ∈ hyperAdmissibleSpace ltilde) (i : Fin 3) :
    fderiv ℝ (fun v ↦ hyperArea (fun _ ↦ 0) (hyperScalingEtaVec ltilde) v) u (Pi.single i 1) =
      fderiv ℝ (fun v ↦ hyperAngle (fun _ ↦ 0) (hyperScalingEtaVec ltilde) v (triNext i)) u
          (Pi.single i 1) * (Real.cosh (hyperScalingEdgeLen ltilde u (triPrev i)) - 1) +
        fderiv ℝ (fun v ↦ hyperAngle (fun _ ↦ 0) (hyperScalingEtaVec ltilde) v (triPrev i)) u
          (Pi.single i 1) * (Real.cosh (hyperScalingEdgeLen ltilde u (triNext i)) - 1) := by
  have hadm := (mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible hl).mp hu
  rw [fderiv_hyperArea_apply (fun _ ↦ Or.inl rfl) hadm,
    fderiv_hyperAngle_single hl hu (triNext i) i, fderiv_hyperAngle_single hl hu (triPrev i) i,
    hyperTriJacobian_offDiag _ _ _ (triNext_ne_self i),
    hyperTriJacobian_offDiag _ _ _ (triPrev_ne_self i),
    show triOther (triNext i) i = triPrev i by fin_cases i <;> decide,
    show triOther (triPrev i) i = triNext i by fin_cases i <;> decide,
    neg_neg, neg_neg, cosh_hyperScalingEdgeLen, cosh_hyperScalingEdgeLen,
    Finset.sum_eq_single i (fun a _ hai ↦ by simp [Pi.single_eq_of_ne hai])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp only [Pi.single_eq_same, mul_one]; ring

/-- Area derivative boundary blowup: as `u ∈ hyperAdmissibleSpace ltilde` approaches a boundary
point `u₀ ∈ frontier (hyperDegenRegionV ltilde i)`, $\partial S / \partial u_i \to +\infty$. -/
theorem tendsto_fderiv_hyperArea_atTop_of_frontier {ltilde u₀ : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) {i : Fin 3} (hfr : u₀ ∈ frontier (hyperDegenRegionV ltilde i)) :
    Tendsto (fun u ↦ fderiv ℝ (fun v ↦ hyperArea (fun _ ↦ 0) (hyperScalingEtaVec ltilde) v) u
        (Pi.single i 1))
      (𝓝[hyperAdmissibleSpace ltilde] u₀) atTop := by
  have hnext := tendsto_fderiv_hyperAngle_offDiag_atTop_of_frontier hl hfr (triNext_ne_self i)
  have hprev := tendsto_fderiv_hyperAngle_offDiag_atTop_of_frontier hl hfr (triPrev_ne_self i)
  have hcont_c : ∀ k : Fin 3, Continuous (fun u : Fin 3 → ℝ ↦
      Real.cosh (hyperScalingEdgeLen ltilde u k) - 1) := fun k ↦
    (Real.continuous_cosh.comp ((continuous_hyperScalingEdgeLen_pair k).comp
      (continuous_const.prodMk continuous_id))).sub continuous_const
  have hpos_c : ∀ k : Fin 3, 0 < Real.cosh (hyperScalingEdgeLen ltilde u₀ k) - 1 := fun k ↦ by
    rw [cosh_hyperScalingEdgeLen]; linarith [one_lt_hyperCoshEdgeLen_hyperScaling hl u₀ k]
  have ht1 := hnext.atTop_mul_pos (hpos_c (triPrev i))
    ((hcont_c (triPrev i)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have ht2 := hprev.atTop_mul_pos (hpos_c (triNext i))
    ((hcont_c (triNext i)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine (tendsto_atTop.mpr fun M ↦ ?_).congr' (by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (fderiv_hyperArea_single_eq hl hu i).symm)
  filter_upwards [tendsto_atTop.mp ht1 M, tendsto_atTop.mp ht2 0] with u hu1 hu2
  linarith

/-- Diagonal boundary derivative blowup: as `u ∈ hyperAdmissibleSpace ltilde` approaches
`u₀ ∈ frontier (hyperDegenRegionV ltilde i)`, $\partial \alpha_i / \partial u_i \to -\infty$. -/
theorem tendsto_fderiv_hyperAngle_diag_atBot_of_frontier {ltilde u₀ : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) {i : Fin 3} (hfr : u₀ ∈ frontier (hyperDegenRegionV ltilde i)) :
    Tendsto (fun u ↦ fderiv ℝ (fun v ↦ hyperAngle (fun _ ↦ 0) (hyperScalingEtaVec ltilde) v i) u
        (Pi.single i 1))
      (𝓝[hyperAdmissibleSpace ltilde] u₀) atBot := by
  rw [hyperAdmissibleSpace_eq_setOf hl]
  have hfr' : u₀ ∈ frontier (hyperDegenRegion (fun _ ↦ 0) (hyperScalingEtaVec ltilde) i) := by
    rwa [← hyperDegenRegionV_eq_hyperDegenRegion hl]
  have hdiag := tendsto_hyperTriJacobian_diag_atTop_of_frontier
    (hyperTriStructCond_hyperScaling hl) (fun _ h ↦ absurd h zero_ne_one) hfr'
  refine (tendsto_neg_atTop_atBot.comp hdiag).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (fderiv_hyperAngle_single hl
    ((mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible hl).mpr hu) i i).symm

end Papers.arxiv_2204_08172
