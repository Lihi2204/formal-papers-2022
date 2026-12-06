module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinzhuang Yi, Shumon Koga, Bogdan Gavrea,
   Nikolay Atanasov, "Control Synthesis for Stability and Safety by Differential Complementarity
   Problem", arXiv:2210.01978 (v3), https://arxiv.org/abs/2210.01978, DOI:
   https://doi.org/10.1109/LCSYS.2022.3228726. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01978.CbfQp
public import Papers.arxiv_2210_01978.DcpControl
public import Papers.arxiv_2210_01978.Equilibria

import Papers.arxiv_2210_01978.LocallyLipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Evaluation Cases 1, 2, and 3: Joint Intended-Domain Non-Vacuity Witnesses

Formalization of all three planar evaluation scenarios from Section VI of *Control Synthesis for
Stability and Safety by Differential Complementarity Problem* (`arXiv:2210.01978v3`), verified
under standard Lean axioms. All three cases jointly satisfy all CLF-CBF-QP and CLF-CBF-DCP
hypotheses, exhibit undesired CBF-QP boundary equilibria, and instantiate the main theorems,
including local ODE existence/uniqueness, safe-set forward invariance, and both opposite-sign
perturbation choices $\pm \mathbf{w}_p$.

## Main declarations

* `Papers.arxiv_2210_01978.evalDrift`, `evalInput`, `evalNominalControl`,
  `evalDrift_locallyLipschitz`, `evalInput_locallyLipschitz`,
  `evalNominalControl_locallyLipschitz`, `evalInput_rank_ge_two`, `evalInput_exists_perturbation`
* `Papers.arxiv_2210_01978.case1Domain`, `case1V`, `case1H`, `case1Wp`, `case1EqPoint`,
  `case1_joint_hypotheses`, `case1_cbfQp_unique_closed_form`, `case1_cbfQp_equilibrium_at_0_6`,
  `case1_dcp_unique_closedForm`, `case1_dcp_eliminates_0_6`, `case1_no_interior_equilibria`,
  `case1_dcp_locallyLipschitz`, `case1_local_equilibria`, `case1_dcp_exists_unique_ode`,
  `case1_dcp_safeSet_forward_invariant`, `case1_negWp_props`
* `Papers.arxiv_2210_01978.case2Domain`, `case2V`, `case2H`, `case2Wp`, `case2EqPoint`,
  `case2_joint_hypotheses`, `case2_cbfQp_unique_closed_form`, `case2_cbfQp_equilibrium`,
  `case2_dcp_unique_closedForm`, `case2_dcp_eliminates_equilibrium`,
  `case2_no_interior_equilibria`, `case2_dcp_locallyLipschitz`, `case2_local_equilibria`,
  `case2_dcp_exists_unique_ode`, `case2_dcp_safeSet_forward_invariant`, `case2_negWp_props`
* `Papers.arxiv_2210_01978.case3Domain`, `case3V`, `case3H`, `case3Wp`, `case3EqPoint`,
  `case3_joint_hypotheses`, `case3_cbfQp_unique_closed_form`, `case3_cbfQp_equilibrium`,
  `case3_dcp_unique_closedForm`, `case3_dcp_eliminates_equilibrium`,
  `case3_no_interior_equilibria`, `case3_dcp_locallyLipschitz`, `case3_local_equilibria`,
  `case3_dcp_exists_unique_ode`, `case3_dcp_safeSet_forward_invariant`, `case3_negWp_props`

## Source correspondence

* `tex/Evaluation.tex` (`arXiv:2210.01978v3`):
  - Section VI planar dynamics $\dot{\mathbf{x}} = \mathbf{x} + \mathbf{u}$
    (`tex/Evaluation.tex:9`): `evalDrift`, `evalInput`, `evalNominalControl`.
  - Evaluation Case 1 (`tex/Evaluation.tex:13`, circular obstacle, boundary equilibrium $(0, 6)$):
    `case1Domain`, `case1V`, `case1H`, `case1Wp`, `case1EqPoint`, and `case1_*` theorems.
  - Evaluation Case 2 (`tex/Evaluation.tex:19`, concave Cassini oval obstacle with radial CLF,
    boundary equilibrium $(0, 3 + \sqrt{41/100}) \approx (0, 3.6403)$, rounded to $(0, 3.65)$ in
    the figure caption at `tex/Evaluation.tex:60`): `case2Domain`, `case2V`, `case2H`, `case2Wp`,
    `case2EqPoint`, and `case2_*` theorems.
  - Evaluation Case 3 (`tex/Evaluation.tex:23`, concave Cassini oval obstacle with non-radial CLF,
    same boundary equilibrium at `tex/Evaluation.tex:60`): `case3Domain`, `case3V`, `case3H`,
    `case3Wp`, `case3EqPoint`, and `case3_*` theorems.
  - Opposite-sign perturbation choices $\pm \mathbf{w}_p$ (`tex/Evaluation.tex:81`):
    `case1_negWp_props`, `case2_negWp_props`, `case3_negWp_props`.

## Formalization notes

None.
-/

public section

open Filter Metric Set Topology VariationalAnalysis
open scoped NNReal

namespace Papers.arxiv_2210_01978

/-! ### Shared Planar System and Helpers -/

section SharedSystem

/-- Drift vector field $\mathbf{f}(\mathbf{x}) = \mathbf{x}$ for the planar evaluation system. -/
def evalDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := x
/-- Definitional unfolding of `evalDrift`. -/
theorem evalDrift_def : evalDrift = fun x ↦ x := by funext x; rw [evalDrift]
/-- Pointwise evaluation of `evalDrift`. -/
@[simp] theorem evalDrift_apply (x : EuclideanSpace ℝ (Fin 2)) : evalDrift x = x := by
  rw [evalDrift]

/-- Control-input matrix $\mathbf{G}(\mathbf{x}) = \mathbf{I}_2$ for the planar system. -/
def evalInput (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
/-- Definitional unfolding of `evalInput`. -/
theorem evalInput_def : evalInput = fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
  by funext x; rw [evalInput]
/-- Pointwise evaluation of `evalInput`. -/
@[simp] theorem evalInput_apply (x u : EuclideanSpace ℝ (Fin 2)) : evalInput x u = u := by
  rw [evalInput, ContinuousLinearMap.id_apply]

/-- Nominal stabilizing feedback controller $\mathbf{r}(\mathbf{x}) = -\frac{3}{2}\mathbf{x}$. -/
noncomputable def evalNominalControl (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -(3 / 2 : ℝ) • x
/-- Definitional unfolding of `evalNominalControl`. -/
theorem evalNominalControl_def : evalNominalControl = fun x ↦ -(3 / 2 : ℝ) • x := by
  funext x; rw [evalNominalControl]
/-- Pointwise evaluation of `evalNominalControl`. -/
@[simp] theorem evalNominalControl_apply (x : EuclideanSpace ℝ (Fin 2)) :
    evalNominalControl x = -(3 / 2 : ℝ) • x := by rw [evalNominalControl]

/-- `evalDrift` is locally Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem evalDrift_locallyLipschitz : LocallyLipschitz evalDrift := by
  rw [evalDrift_def]; exact LipschitzWith.id.locallyLipschitz

/-- `evalInput` is locally Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem evalInput_locallyLipschitz : LocallyLipschitz evalInput := by
  rw [evalInput_def]; exact (LipschitzWith.const _).locallyLipschitz

/-- `evalNominalControl` is locally Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem evalNominalControl_locallyLipschitz : LocallyLipschitz evalNominalControl := by
  rw [evalNominalControl_def]; exact LipschitzWith.locallyLipschitz (K := (3 / 2 : ℝ≥0))
    (lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]; push_cast; norm_num)

/-- At every state `x`, the range of `evalInput x` has dimension `2 ≥ 2`. -/
theorem evalInput_rank_ge_two (x : EuclideanSpace ℝ (Fin 2)) :
    2 ≤ Module.finrank ℝ (LinearMap.range (evalInput x).toLinearMap) := by
  have htop : LinearMap.range (evalInput x).toLinearMap = ⊤ :=
    Submodule.eq_top_iff'.mpr fun v ↦ ⟨v, evalInput_apply x v⟩
  rw [htop, finrank_top, finrank_euclideanSpace_fin]

/-- `evalInput` admits a nonzero safety-preserving perturbation
(`exists_perturbation_of_rank_ge_two`). -/
theorem evalInput_exists_perturbation (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ w_p : EuclideanSpace ℝ (Fin 2), w_p ∈ (LinearMap.ker (evalInput x).toLinearMap)ᗮ ∧
      ODE.lieDerivMap evalInput h x w_p = 0 ∧ evalInput x w_p ≠ 0 :=
  exists_perturbation_of_rank_ge_two h (evalInput_rank_ge_two x)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private lemma toLp_zero (a b : ℝ) : (WithLp.toLp 2 ![a, b] : E2) 0 = a := rfl
private lemma toLp_one (a b : ℝ) : (WithLp.toLp 2 ![a, b] : E2) 1 = b := rfl
private lemma fin2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption
private lemma fin2_norm_sq (x : E2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma fin2_inner (x y : E2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma proj_hasFDerivAt (i : Fin 2) (x : E2) :
    HasFDerivAt (fun y : E2 ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
private lemma proj_contDiff (i : Fin 2) : ContDiff ℝ 1 (fun y : E2 ↦ (y i : ℝ)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_toLp2 {g0 g1 : E2 → ℝ} (hg0 : ContDiff ℝ 1 g0) (hg1 : ContDiff ℝ 1 g1) :
    ContDiff ℝ 1 (fun y ↦ (WithLp.toLp 2 ![g0 y, g1 y] : E2)) := by
  rw [show (fun y ↦ (WithLp.toLp 2 ![g0 y, g1 y] : E2)) =
    fun y ↦ g0 y • WithLp.toLp 2 ![1, 0] + g1 y • WithLp.toLp 2 ![0, 1] from
    funext fun y ↦ fin2_ext (by simp) (by simp)]
  exact (hg0.smul contDiff_const).add (hg1.smul contDiff_const)

private lemma joinedIn_segment {U : Set E2} {p q : E2}
    (hseg : ∀ t : unitInterval, ((1 - (t : ℝ)) • p + (t : ℝ) • q) ∈ U) : JoinedIn U p q :=
  ⟨{ toFun := fun t ↦ (1 - (t : ℝ)) • p + (t : ℝ) • q, source' := by simp, target' := by simp
     continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
       (continuous_subtype_val.smul continuous_const) }, hseg⟩

private lemma isConnected_compl_horizontal {S : Set E2} {c : ℝ}
    (hS_line : ∀ s ∈ S, s 1 = c) (hS_bd : ∀ s ∈ S, s 0 < 10) : IsConnected (Set.univ \ S) := by
  let base : E2 := WithLp.toLp 2 ![0, c + 1]
  have hbase : base ∈ Set.univ \ S := ⟨mem_univ _, fun hs ↦ by
    have h1 := hS_line base hs; rw [toLp_one] at h1; linarith⟩
  have habove : ∀ q : E2, c < q 1 → JoinedIn (Set.univ \ S) q base := fun q hq ↦
    joinedIn_segment fun t ↦ ⟨mem_univ _, fun hs ↦ by
      have h1 := hS_line _ hs; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, toLp_one] at h1
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · rw [← ht] at h1; linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_pos.mpr hq).le]⟩
  refine IsPathConnected.isConnected ⟨base, hbase, fun p hp ↦ (?_ : JoinedIn _ p base).symm⟩
  rcases le_or_gt c (p 1) with hge | hlt
  · let p' : E2 := WithLp.toLp 2 ![p 0, c + 1]
    have h1 : JoinedIn (Set.univ \ S) p p' := joinedIn_segment fun t ↦ ⟨mem_univ _, fun hs ↦ by
      have h1s := hS_line _ hs; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, toLp_one] at h1s
      have ht0 : (t : ℝ) = 0 := by
        nlinarith [t.2.1, mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hge)]
      have heqp : (1 - (t : ℝ)) • p + (t : ℝ) • p' = p := by
        rw [ht0, sub_zero, one_smul, zero_smul, add_zero]
      rw [heqp] at hs; exact hp.2 hs⟩
    exact h1.trans (habove p' (by rw [toLp_one]; linarith))
  · let q1 : E2 := WithLp.toLp 2 ![10, c - 1]; let q2 : E2 := WithLp.toLp 2 ![10, c + 1]
    have h1 : JoinedIn (Set.univ \ S) p q1 := joinedIn_segment fun t ↦ ⟨mem_univ _, fun hs ↦ by
      have h1s := hS_line _ hs; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, toLp_one] at h1s
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · rw [← ht] at h1s; linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_pos.mpr hlt).le]⟩
    have h2 : JoinedIn (Set.univ \ S) q1 q2 := joinedIn_segment fun t ↦ ⟨mem_univ _, fun hs ↦ by
      have h0s := hS_bd _ hs; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, toLp_zero, toLp_zero] at h0s; linarith⟩
    exact (h1.trans h2).trans (habove q2 (by rw [toLp_one]; linarith))

private lemma lieDerivMap_evalInput (φ : E2 → ℝ) (x u : E2) :
    ODE.lieDerivMap evalInput φ x u = inner ℝ (gradient φ x) u := by
  rw [lieDerivMap_eq_inner_gradient, evalInput_apply]
private lemma lieDerivGVec_evalInput (φ : E2 → ℝ) (x : E2) :
    lieDerivGVec evalInput φ x = gradient φ x :=
  ext_inner_right ℝ fun v ↦ by rw [inner_lieDerivGVec, lieDerivMap_evalInput]
private lemma lieDerivMap_evalInput_ne_zero {φ : E2 → ℝ} {x : E2} (hg : gradient φ x ≠ 0) :
    ODE.lieDerivMap evalInput φ x ≠ 0 := by
  rw [ne_eq, ← lieDerivGVec_eq_zero_iff, lieDerivGVec_evalInput]; exact hg
private lemma gradient_eq_of_hasFDerivAt {φ : E2 → ℝ} {x g : E2}
    (hd : HasFDerivAt φ (innerSL ℝ g) x) : gradient φ x = g :=
  ext_inner_right ℝ fun v ↦ by
    rw [gradient, InnerProductSpace.toDual_symm_apply, hd.fderiv, innerSL_apply_apply]

private lemma eval_quadV_grad {V : E2 → ℝ} {a b : ℝ}
    (hV : ∀ x, V x = (1 / 2 : ℝ) * (a * (x 0) ^ 2 + b * (x 1) ^ 2)) (x : E2) :
    gradient V x = WithLp.toLp 2 ![a * x 0, b * x 1] := by
  refine gradient_eq_of_hasFDerivAt ?_
  rw [show V = fun y ↦ (1 / 2 : ℝ) * (a * (y 0) ^ 2 + b * (y 1) ^ 2) from funext hV]
  exact (((((proj_hasFDerivAt 0 x).pow 2).const_mul a).add
    (((proj_hasFDerivAt 1 x).pow 2).const_mul b)).const_mul
    (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [fin2_inner]; ring)

private lemma eval_joint_hypotheses_of_data {D : Set E2} {V h : E2 → ℝ} {w_p g_h v_orth : E2 → E2}
    {a b R : ℝ} (hopen : IsOpen D) (hconn : IsConnected D) (h0D : (0 : E2) ∈ D) (ha : 0 < a)
    (hb : 0 < b) (hV : ∀ x, V x = (1 / 2 : ℝ) * (a * (x 0) ^ 2 + b * (x 1) ^ 2))
    (hsub : Dynamics.safeSet h ⊆ D) (hC1_h : ContDiff ℝ 1 h) (hh0 : 0 < h 0)
    (hgrad_h : ∀ x, gradient h x = g_h x) (hg_h_C1 : ContDiff ℝ 1 g_h)
    (hg_h_ne : ∀ x ∈ D, g_h x ≠ 0) (hwp : ∀ x, w_p x = (‖v_orth x‖)⁻¹ • v_orth x)
    (hv_C1 : ContDiff ℝ 1 v_orth) (hv_ne : ∀ x ∈ D, v_orth x ≠ 0)
    (hv_orth : ∀ x, inner ℝ (g_h x) (v_orth x) = 0) (hbd : ∀ x : E2, h x = 0 → ‖x‖ ≤ R) :
    IsCLF evalDrift evalInput D V id ∧ IsRegularCBFOn evalDrift evalInput D h id ∧
      IsDcpLipschitzRegular D V h id id ∧
      (∀ x ∈ clfNullMarginSet evalDrift V id D, ODE.lieDerivMap evalInput V x ≠ 0) ∧
      (∀ x ∈ D \ {0}, ODE.lieDerivMap evalInput h x (w_p x) = 0 ∧
        evalInput x (w_p x) ≠ 0 ∧ ‖w_p x‖ = 1) ∧
      LocallyLipschitzOn (D \ {0}) w_p ∧ IsCompact (frontier (Dynamics.safeSet h)) ∧
      (∀ x ∈ D \ {0}, evalNominalControl x ∈ clfInputSet evalDrift evalInput V id x) ∧
      LocallyLipschitzOn D evalNominalControl := by
  have hV_eq : V = fun x ↦ (1 / 2 : ℝ) * (a * (x 0) ^ 2 + b * (x 1) ^ 2) := funext hV
  have hC1_V : ContDiff ℝ 1 V := by
    rw [hV_eq]; exact contDiff_const.mul
      ((contDiff_const.mul ((proj_contDiff 0).pow 2)).add
        (contDiff_const.mul ((proj_contDiff 1).pow 2)))
  have hgradV : ∀ x, gradient V x = WithLp.toLp 2 ![a * x 0, b * x 1] := eval_quadV_grad hV
  have hpd : ODE.IsPositiveDefiniteOn V D :=
    ODE.isPositiveDefiniteOn_iff.mpr ⟨by simp [hV], fun x _ hx0 ↦ by
      have hnorm : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
        rw [← fin2_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hx0)
      rw [hV]; rcases eq_or_lt_of_le (sq_nonneg (x 0)) with h0 | h0
      · rw [← h0]; nlinarith [mul_pos hb hnorm]
      · nlinarith [mul_pos ha h0, mul_nonneg hb.le (sq_nonneg (x 1))]⟩
  have hnom : ∀ x ∈ D \ {0}, evalNominalControl x ∈ clfInputSet evalDrift evalInput V id x :=
    fun x _ ↦ by
      rw [mem_clfInputSet_iff, lieDeriv_eq_inner_gradient, lieDerivMap_evalInput, hgradV,
        evalDrift_apply, evalNominalControl_apply, inner_smul_right, fin2_inner, toLp_zero,
        toLp_one, id_eq, hV]; ring_nf; exact le_rfl
  have hCLF : IsCLF evalDrift evalInput D V id := isCLF_iff.mpr ⟨hopen, hconn, h0D, hC1_V, hpd,
    ODE.isClassK_id, fun x hx ↦ (iInf_le (fun u : E2 ↦
      ((Dynamics.lieDeriv evalDrift V x + ODE.lieDerivMap evalInput V x u : ℝ) : EReal))
      (evalNominalControl x)).trans (EReal.coe_le_coe_iff.mpr (mem_clfInputSet_iff.mp (hnom x hx)))⟩
  have hReg : IsRegularCBFOn evalDrift evalInput D h id := by
    refine isRegularCBFOn_iff.mpr ⟨hsub, isCBF_iff.mpr ⟨hC1_h,
      ODE.isExtendedClassK_id, fun x hx ↦ ?_⟩,
      hh0, fun x hx ↦ lieDerivMap_evalInput_ne_zero (by rw [hgrad_h]; exact hg_h_ne x hx)⟩
    simp_rw [← inner_lieDerivGVec]
    have hb' : lieDerivGVec evalInput h x ≠ 0 := by
      rw [lieDerivGVec_evalInput, hgrad_h]; exact hg_h_ne x hx
    have hb2 : ‖lieDerivGVec evalInput h x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb')
    refine le_iSup_affine_iff.mpr ⟨((-id (h x) - Dynamics.lieDeriv evalDrift h x) /
      ‖lieDerivGVec evalInput h x‖ ^ 2) • lieDerivGVec evalInput h x, ?_⟩
    rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hb2]; linarith
  have hgradV_lip : LocallyLipschitzOn (D \ {0}) (gradient V) := by
    rw [funext hgradV]; exact (contDiff_toLp2 (contDiff_const.mul (proj_contDiff 0))
      (contDiff_const.mul (proj_contDiff 1))).locallyLipschitz.locallyLipschitzOn
  have hgradh_lip : LocallyLipschitzOn (D \ {0}) (gradient h) := by
    rw [funext hgrad_h]; exact hg_h_C1.locallyLipschitz.locallyLipschitzOn
  have hRegLip : IsDcpLipschitzRegular D V h id id := isDcpLipschitzRegular_iff.mpr
    ⟨hgradV_lip, hgradh_lip, LipschitzWith.id.locallyLipschitz.locallyLipschitzOn,
      LipschitzWith.id.locallyLipschitz⟩
  have hE : ∀ x ∈ clfNullMarginSet evalDrift V id D, ODE.lieDerivMap evalInput V x ≠ 0 :=
    fun x hx ↦ lieDerivMap_evalInput_ne_zero fun hg0 ↦ by
      rw [hgradV] at hg0
      have hc0 := congrArg (fun v : E2 ↦ v 0) hg0; have hc1 := congrArg (fun v : E2 ↦ v 1) hg0
      rw [toLp_zero, PiLp.zero_apply] at hc0; rw [toLp_one, PiLp.zero_apply] at hc1
      exact (mem_clfNullMarginSet_iff.mp hx).1.2 (fin2_ext
        (by rw [PiLp.zero_apply]; exact (mul_eq_zero.mp hc0).resolve_left ha.ne')
        (by rw [PiLp.zero_apply]; exact (mul_eq_zero.mp hc1).resolve_left hb.ne'))
  have hwp_props : ∀ x ∈ D \ {0}, ODE.lieDerivMap evalInput h x (w_p x) = 0 ∧
      evalInput x (w_p x) ≠ 0 ∧ ‖w_p x‖ = 1 := fun x hx ↦ by
    have hpos : 0 < ‖v_orth x‖ := norm_pos_iff.mpr (hv_ne x hx.1)
    have hunit : ‖w_p x‖ = 1 := by
      rw [hwp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    refine ⟨by rw [hwp, lieDerivMap_evalInput, inner_smul_right, hgrad_h, hv_orth, mul_zero],
      fun h0 ↦ ?_, hunit⟩
    rw [evalInput_apply] at h0; rw [h0, norm_zero] at hunit; norm_num at hunit
  have hwp_lip : LocallyLipschitzOn (D \ {0}) w_p := by
    have hnorm : LocallyLipschitz (norm : E2 → ℝ) := LipschitzWith.locallyLipschitz (K := 1)
      (lipschitzWith_iff_dist_le_mul.mpr fun p q ↦ by
        simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le p q)
    rw [funext hwp]
    refine (locallyLipschitzOn_open_iff (hopen.sdiff isClosed_singleton)).mpr fun x hx ↦ ?_
    have hv_at := hv_C1.locallyLipschitz.locallyLipschitzAt x
    exact locallyLipschitzAt_smul (locallyLipschitzAt_inv_real
      ((hnorm.locallyLipschitzAt (v_orth x)).comp hv_at)
      (norm_ne_zero_iff.mpr (hv_ne x hx.1))) hv_at
  have hcomp : IsCompact (frontier (Dynamics.safeSet h)) := by
    refine Metric.isCompact_of_isClosed_isBounded isClosed_frontier ?_
    rw [Metric.isBounded_iff_subset_closedBall (0 : E2)]
    exact ⟨R, fun x hx ↦ mem_closedBall_zero_iff.mpr
      (hbd x (Dynamics.frontier_safeSet_subset hC1_h.continuous hx))⟩
  exact ⟨hCLF, hReg, hRegLip, hE, hwp_props, hwp_lip, hcomp, hnom,
    evalNominalControl_locallyLipschitz.locallyLipschitzOn⟩

private lemma eval_yAxis_eq_props {D : Set E2} {V h : E2 → ℝ} {w_p : E2 → E2} {x₀ : E2}
    {a b : ℝ} (hb : 0 < b) (y g : ℝ)
    (hJ : IsCLF evalDrift evalInput D V id ∧ IsRegularCBFOn evalDrift evalInput D h id ∧
      IsDcpLipschitzRegular D V h id id ∧
      (∀ x ∈ clfNullMarginSet evalDrift V id D, ODE.lieDerivMap evalInput V x ≠ 0) ∧
      (∀ x ∈ D \ {0}, ODE.lieDerivMap evalInput h x (w_p x) = 0 ∧
        evalInput x (w_p x) ≠ 0 ∧ ‖w_p x‖ = 1) ∧
      LocallyLipschitzOn (D \ {0}) w_p ∧ IsCompact (frontier (Dynamics.safeSet h)) ∧
      (∀ x ∈ D \ {0}, evalNominalControl x ∈ clfInputSet evalDrift evalInput V id x) ∧
      LocallyLipschitzOn D evalNominalControl)
    (hV : ∀ x, V x = (1 / 2 : ℝ) * (a * (x 0) ^ 2 + b * (x 1) ^ 2))
    (hmem : x₀ ∈ D \ {0}) (hx₀ : x₀ = WithLp.toLp 2 ![0, y]) (hy : 0 < y) (hg : 0 < g)
    (hhx₀ : h x₀ = 0) (hgradh : gradient h x₀ = WithLp.toLp 2 ![0, g]) :
    (evalDrift x₀ + evalInput x₀
        (cbfQpControl evalDrift evalInput h id evalNominalControl x₀) = 0) ∧
      (∀ k : ℝ, k ≠ 0 → dcpModifiedClosedLoop evalDrift evalInput V h id id w_p x₀ k ≠ 0) := by
  obtain ⟨hCLF, hReg, _, _, hwp, _, _, hnom_clf, hnom_lip⟩ := hJ
  have hx0 : x₀ 0 = 0 := by rw [hx₀, toLp_zero]
  have hx1 : x₀ 1 = y := by rw [hx₀, toLp_one]
  have hVx₀ : V x₀ = (1 / 2 : ℝ) * (b * y ^ 2) := by rw [hV, hx0, hx1]; ring
  have hgradV : gradient V x₀ = WithLp.toLp 2 ![0, b * y] := by
    rw [eval_quadV_grad hV]; exact fin2_ext (by simp [hx0]) (by simp [hx1])
  refine ⟨(prop_cbfQp_equilibria hCLF hReg evalDrift_locallyLipschitz
      evalInput_locallyLipschitz hnom_lip hnom_clf hmem.1).mpr (Or.inr ⟨?_, ?_, ?_⟩),
    fun k hk heq ↦ ?_⟩
  · exact (hReg.mem_frontier_safeSet_iff hmem.1).mpr hhx₀
  · rw [nominalClosedLoop_apply, evalDrift_apply, evalInput_apply, evalNominalControl_apply,
      hgradh, fin2_inner, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, toLp_zero, toLp_one, hx0, hx1]; nlinarith
  · rw [lieDerivGVec_evalInput, evalInput_apply, nominalClosedLoop_apply, evalDrift_apply,
      evalInput_apply, evalNominalControl_apply, hgradh, fin2_norm_sq, fin2_inner]
    refine fin2_ext (by simp [hx0]) ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0, hx1]
    change y + -(3 / 2 : ℝ) * y =
      ((0 * (0 + -(3 / 2) * 0) + g * (y + -(3 / 2) * y)) / (0 ^ 2 + g ^ 2)) * g
    field_simp [hg.ne']; ring
  · have hFl : clfMargin evalDrift V id x₀ = (3 / 2 : ℝ) * (b * y ^ 2) := by
      rw [clfMargin_apply, lieDeriv_eq_inner_gradient, evalDrift_apply, hgradV, fin2_inner,
        toLp_zero, toLp_one, id_eq, hVx₀, hx0, hx1]; ring
    have hwl_val : ODE.lieDerivMap evalInput V x₀ (naiveWl evalInput V x₀) = -(b ^ 2 * y ^ 2) := by
      rw [naiveWl_apply, map_neg, lieDerivMap_lieDerivGVec, lieDerivGVec_evalInput, hgradV,
        fin2_norm_sq, toLp_zero, toLp_one]; ring
    have hul : dcpNaiveUl evalDrift evalInput V id x₀ = 3 / (2 * b) := by
      have hFl_pos : 0 < clfMargin evalDrift V id x₀ := by rw [hFl]; positivity
      rw [dcpNaiveUl_def, dcpAltUl_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hFl_pos).elim,
        hFl, hwl_val]
      have hby2 : b ^ 2 * y ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb.ne') (pow_ne_zero 2 hy.ne')
      field_simp [hby2]
    have hnum : cbfMargin evalDrift h id x₀ +
        ODE.lieDerivMap evalInput h x₀ (naiveWl evalInput V x₀) * (3 / (2 * b)) =
        -(1 / 2 : ℝ) * y * g := by
      rw [cbfMargin_apply, id_eq, hhx₀, add_zero, lieDeriv_eq_inner_gradient, evalDrift_apply,
        lieDerivMap_evalInput, naiveWl_apply, lieDerivGVec_evalInput, hgradV, hgradh,
        inner_neg_right]
      simp only [fin2_inner, hx0, hx1, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hb.ne']; ring
    have hgh2 : ODE.lieDerivMap evalInput h x₀ (lieDerivGVec evalInput h x₀) = g ^ 2 := by
      rw [lieDerivMap_lieDerivGVec, lieDerivGVec_evalInput, hgradh, fin2_norm_sq,
        toLp_zero, toLp_one]; ring
    have huh : dcpNaiveUh evalDrift evalInput V h id id x₀ = y / (2 * g) := by
      rw [dcpNaiveUh_def, dcpClosedFormUh_def, hul, hnum, hgh2]
      have hsimp : -(-(1 / 2 : ℝ) * y * g / g ^ 2) = y / (2 * g) := by field_simp [hg.ne']
      rw [hsimp, max_eq_left (by positivity)]
    have hFu : dcpUnforcedField evalDrift evalInput V h id id x₀ = 0 := by
      rw [dcpUnforcedField_def, hul, huh, evalDrift_apply, evalInput_apply,
        lieDerivGVec_evalInput, lieDerivGVec_evalInput, hgradV, hgradh]
      refine fin2_ext (by simp [hx0]) ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, hx1]
      change y + ((3 / (2 * b)) * -(b * y) + y / (2 * g) * g) = 0
      field_simp [hb.ne', hg.ne']; ring
    rw [dcpModifiedClosedLoop_eq (hwp x₀ hmem).1, hFu, zero_add, huh] at heq
    rcases smul_eq_zero.mp heq with hc | hG
    · exact (mul_eq_zero.mp hc).elim (by positivity : 0 < y / (2 * g)).ne' hk
    · exact (hwp x₀ hmem).2.1 hG

private lemma dcpModifiedClosedLoop_neg_wp (V h : E2 → ℝ) (w_p : E2 → E2) (x : E2) (k : ℝ) :
    dcpModifiedClosedLoop evalDrift evalInput V h id id (fun y ↦ -w_p y) x k =
      dcpModifiedClosedLoop evalDrift evalInput V h id id w_p x (-k) := by
  simp only [dcpModifiedClosedLoop_def, modifiedWh_def, smul_neg, neg_smul]

private lemma eval_negWp_props {D : Set E2} {V h : E2 → ℝ} {w_p : E2 → E2} {eqPt : E2}
    (hJ : IsCLF evalDrift evalInput D V id ∧ IsRegularCBFOn evalDrift evalInput D h id ∧
      IsDcpLipschitzRegular D V h id id ∧
      (∀ x ∈ clfNullMarginSet evalDrift V id D, ODE.lieDerivMap evalInput V x ≠ 0) ∧
      (∀ x ∈ D \ {0}, ODE.lieDerivMap evalInput h x (w_p x) = 0 ∧
        evalInput x (w_p x) ≠ 0 ∧ ‖w_p x‖ = 1) ∧
      LocallyLipschitzOn (D \ {0}) w_p ∧ IsCompact (frontier (Dynamics.safeSet h)) ∧
      (∀ x ∈ D \ {0}, evalNominalControl x ∈ clfInputSet evalDrift evalInput V id x) ∧
      LocallyLipschitzOn D evalNominalControl)
    (hwp0 : ODE.lieDerivMap evalInput h 0 (w_p 0) = 0)
    (heqElim : ∀ k : ℝ, k ≠ 0 →
      dcpModifiedClosedLoop evalDrift evalInput V h id id w_p eqPt k ≠ 0) :
    (∀ x ∈ D \ {0},
      ODE.lieDerivMap evalInput h x (-w_p x) = 0 ∧
        evalInput x (-w_p x) ≠ 0 ∧ ‖-w_p x‖ = 1) ∧
      LocallyLipschitzOn (D \ {0}) (fun x ↦ -w_p x) ∧
      (∀ k : ℝ, k ≠ 0 →
        dcpModifiedClosedLoop evalDrift evalInput V h id id (fun y ↦ -w_p y) eqPt k ≠ 0) ∧
      (∀ k : ℝ,
        dcpModifiedClosedLoop evalDrift evalInput V h id id (fun y ↦ -w_p y) 0 k = 0) ∧
      (∀ k : ℝ, ∀ x ∈ interior (Dynamics.safeSet h) \ {0},
        dcpModifiedClosedLoop evalDrift evalInput V h id id (fun y ↦ -w_p y) x k ≠ 0) ∧
      (∀ k : ℝ, ∀ x₀ ∈ D \ {0},
        ∃ U : Set E2, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ D \ {0} ∧
          ∃ T > 0, ∃ x : ℝ → E2,
            x 0 = x₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, x t ∈ U) ∧
            (∀ t ∈ Icc (0 : ℝ) T,
              HasDerivWithinAt x
                (dcpModifiedClosedLoop evalDrift evalInput V h id id (fun y ↦ -w_p y) (x t) k)
                (Icc (0 : ℝ) T) t) ∧
            ∀ x' : ℝ → E2,
              x' 0 = x₀ → (∀ t ∈ Icc (0 : ℝ) T, x' t ∈ U) →
              (∀ t ∈ Icc (0 : ℝ) T,
                HasDerivWithinAt x'
                  (dcpModifiedClosedLoop evalDrift evalInput V h id id (fun y ↦ -w_p y) (x' t) k)
                  (Icc (0 : ℝ) T) t) →
              EqOn x' x (Icc (0 : ℝ) T)) ∧
      (∀ k a b : ℝ, a ≤ b → ∀ x : ℝ → E2,
        ContinuousOn x (Icc a b) → x a ∈ Dynamics.safeSet h →
        (∀ t ∈ Ioo a b, x t ∈ D) →
        (∀ t ∈ Ioo a b,
          HasDerivAt x
            (dcpModifiedClosedLoop evalDrift evalInput V h id id (fun y ↦ -w_p y) (x t) k) t) →
        ∀ t ∈ Icc a b, x t ∈ Dynamics.safeSet h) := by
  obtain ⟨hCLF, hReg, hRegLip, hE, hwp, hwp_lip, _, _, _⟩ := hJ
  have hD0_open : IsOpen (D \ {0}) := (isCLF_iff.mp hCLF).1.sdiff isClosed_singleton
  have hneg_orth : ∀ x ∈ D \ {0}, ODE.lieDerivMap evalInput h x (-w_p x) = 0 := fun x hx ↦ by
    rw [map_neg, (hwp x hx).1, neg_zero]
  have hneg_props : ∀ x ∈ D \ {0},
      ODE.lieDerivMap evalInput h x (-w_p x) = 0 ∧
        evalInput x (-w_p x) ≠ 0 ∧ ‖-w_p x‖ = 1 := fun x hx ↦
    ⟨hneg_orth x hx, by rw [map_neg, neg_ne_zero]; exact (hwp x hx).2.1,
      by rw [norm_neg]; exact (hwp x hx).2.2⟩
  have hneg_lip : LocallyLipschitzOn (D \ {0}) (fun x ↦ -w_p x) :=
    (locallyLipschitzOn_open_iff hD0_open).mpr fun x hx ↦
      (locallyLipschitzAt_of_locallyLipschitzOn_open hD0_open hwp_lip hx).neg
  have hneg_wp0 : ODE.lieDerivMap evalInput h 0 (-w_p 0) = 0 := by
    rw [map_neg, hwp0, neg_zero]
  refine ⟨hneg_props, hneg_lip,
    fun k hk ↦ by rw [dcpModifiedClosedLoop_neg_wp]; exact heqElim (-k) (neg_ne_zero.mpr hk),
    fun k ↦ dcpModifiedClosedLoop_zero hCLF hReg (evalDrift_apply 0) hneg_wp0,
    fun k ↦ prop_no_interior_equilibria hCLF hReg hneg_orth,
    fun k x₀ hx₀ ↦ dcpModifiedClosedLoop_exists_unique_ode hCLF hReg evalDrift_locallyLipschitz
      evalInput_locallyLipschitz hRegLip hE hneg_orth hneg_lip k hx₀,
    fun k a b hab x hxCont hxa hxD hxDeriv ↦
      dcpModifiedClosedLoop_safeSet_forward_invariant hCLF hReg (evalDrift_apply 0)
        hneg_orth k hab hxCont hxa hxD hxDeriv⟩

private lemma eval_dcp_locallyLipschitz {D : Set E2} {V h : E2 → ℝ} {w_p : E2 → E2} (k : ℝ)
    (hJ : IsCLF evalDrift evalInput D V id ∧ IsRegularCBFOn evalDrift evalInput D h id ∧
      IsDcpLipschitzRegular D V h id id ∧
      (∀ x ∈ clfNullMarginSet evalDrift V id D, ODE.lieDerivMap evalInput V x ≠ 0) ∧
      (∀ x ∈ D \ {0}, ODE.lieDerivMap evalInput h x (w_p x) = 0 ∧
        evalInput x (w_p x) ≠ 0 ∧ ‖w_p x‖ = 1) ∧
      LocallyLipschitzOn (D \ {0}) w_p ∧ IsCompact (frontier (Dynamics.safeSet h)) ∧
      (∀ x ∈ D \ {0}, evalNominalControl x ∈ clfInputSet evalDrift evalInput V id x) ∧
      LocallyLipschitzOn D evalNominalControl) :
    LocallyLipschitzOn (D \ {0})
      (dcpClosedFormUl evalDrift evalInput V id (naiveWl evalInput V)) ∧
    LocallyLipschitzOn (D \ {0})
      (fun x ↦ dcpClosedFormUh evalDrift evalInput h id (naiveWl evalInput V)
        (fun y ↦ modifiedWh evalInput h w_p y k) x
        (dcpClosedFormUl evalDrift evalInput V id (naiveWl evalInput V) x)) := by
  obtain ⟨hCLF, hReg, hRegLip, hE, hwp, hwp_lip, _, _, _⟩ := hJ
  exact thm_dcp_control_locallyLipschitz hCLF (isCBF_iff.mp (isRegularCBFOn_iff.mp hReg).2.1).1
    evalDrift_locallyLipschitz evalInput_locallyLipschitz hRegLip hE
    (fun _ _ hGne ↦ naiveWl_sign evalInput V hGne)
    (fun y hy ↦ by
      rw [lieDerivG_modifiedWh (hwp y hy).1]
      exact sq_pos_of_pos (norm_pos_iff.mpr (hReg.lieDerivGVec_ne_zero hy.1)))
    (naiveWl_locallyLipschitzOn evalInput_locallyLipschitz hRegLip)
    (modifiedWh_locallyLipschitzOn evalInput_locallyLipschitz hRegLip hwp_lip k)

private lemma eval_local_equilibria {D : Set E2} {V h : E2 → ℝ} {w_p : E2 → E2} {k ν : ℝ}
    (hJ : IsCLF evalDrift evalInput D V id ∧ IsRegularCBFOn evalDrift evalInput D h id ∧
      IsDcpLipschitzRegular D V h id id ∧
      (∀ x ∈ clfNullMarginSet evalDrift V id D, ODE.lieDerivMap evalInput V x ≠ 0) ∧
      (∀ x ∈ D \ {0}, ODE.lieDerivMap evalInput h x (w_p x) = 0 ∧
        evalInput x (w_p x) ≠ 0 ∧ ‖w_p x‖ = 1) ∧
      LocallyLipschitzOn (D \ {0}) w_p ∧ IsCompact (frontier (Dynamics.safeSet h)) ∧
      (∀ x ∈ D \ {0}, evalNominalControl x ∈ clfInputSet evalDrift evalInput V id x) ∧
      LocallyLipschitzOn D evalNominalControl)
    (hν : 0 < ν)
    (hk_empty : dcpActiveBoundarySet evalDrift evalInput V h id id w_p = ∅ → 0 < k)
    (hk : (dcpActiveBoundarySet evalDrift evalInput V h id id w_p).Nonempty →
      sSup ((fun y ↦ ‖dcpUnforcedField evalDrift evalInput V h id id y‖) ''
          dcpActiveBoundarySet evalDrift evalInput V h id id w_p) /
        (ν * sInf ((fun y ↦ ‖evalInput y (w_p y)‖) ''
          dcpActiveBoundarySet evalDrift evalInput V h id id w_p)) < k) :
    ∀ x ∈ D \ {0},
      dcpModifiedClosedLoop evalDrift evalInput V h id id w_p x k = 0 →
        x ∈ dcpResidualEquilibriaSet evalDrift evalInput V h id id w_p ν ∧
          -dcpUnforcedField evalDrift evalInput V h id id x =
            (dcpNaiveUh evalDrift evalInput V h id id x * k) •
              evalInput x (w_p x) := by
  obtain ⟨hCLF, hReg, hRegLip, hE, hwp, hwp_lip, hCompact, _, _⟩ := hJ
  have hwp_cont : ContinuousOn (fun y ↦ evalInput y (w_p y))
      (frontier (Dynamics.safeSet h)) := by
    simpa only [evalInput_apply] using
      hwp_lip.continuousOn.mono hReg.frontier_safeSet_subset_diff_zero
  exact prop_local_equilibria_of_compact_frontier hCLF hReg (fun y hy ↦ (hwp y hy).1)
    (fun y hy ↦ (hwp y hy).2.1) hCompact hwp_cont
    (dcpUnforcedField_continuousOn_frontier hCLF hReg evalDrift_locallyLipschitz
      evalInput_locallyLipschitz hRegLip hE) hν hk_empty hk

end SharedSystem

/-! ### Case 1: Convex Circular Obstacle -/

section Case1

/-- Domain $\mathcal{D}_1 = \mathbb{R}^2 \setminus \{(0, 4)\}$ for Evaluation Case 1. -/
def case1Domain : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ \ {WithLp.toLp 2 ![0, 4]}
/-- Definitional unfolding of `case1Domain`. -/
theorem case1Domain_def : case1Domain = Set.univ \ {WithLp.toLp 2 ![0, 4]} := by rw [case1Domain]

/-- Control Lyapunov function $V_1(\mathbf{x}) = \frac{1}{2}(6x_1^2 + x_2^2)$ for Case 1. -/
noncomputable def case1V (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (6 * (x 0) ^ 2 + (x 1) ^ 2)
/-- Definitional unfolding of `case1V`. -/
theorem case1V_def : case1V = fun x ↦ (1 / 2 : ℝ) * (6 * (x 0) ^ 2 + (x 1) ^ 2) := by
  funext x; rw [case1V]
/-- Pointwise evaluation of `case1V`. -/
@[simp] theorem case1V_apply (x : EuclideanSpace ℝ (Fin 2)) :
    case1V x = (1 / 2 : ℝ) * (6 * (x 0) ^ 2 + (x 1) ^ 2) := by rw [case1V]

/-- Control barrier function $h_1(\mathbf{x}) = x_1^2 + (x_2 - 4)^2 - 4$ for Case 1. -/
def case1H (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0) ^ 2 + (x 1 - 4) ^ 2 - 4
/-- Definitional unfolding of `case1H`. -/
theorem case1H_def : case1H = fun x ↦ (x 0) ^ 2 + (x 1 - 4) ^ 2 - 4 := by funext x; rw [case1H]
/-- Pointwise evaluation of `case1H`. -/
@[simp] theorem case1H_apply (x : EuclideanSpace ℝ (Fin 2)) :
    case1H x = (x 0) ^ 2 + (x 1 - 4) ^ 2 - 4 := by rw [case1H]

/-- Unit orthogonal perturbation vector $\mathbf{w}_{p,1}(\mathbf{x})$ for Case 1. -/
noncomputable def case1Wp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖(WithLp.toLp 2 ![-(x 1 - 4), x 0] : EuclideanSpace ℝ (Fin 2))‖)⁻¹ •
    WithLp.toLp 2 ![-(x 1 - 4), x 0]
/-- Definitional unfolding of `case1Wp`. -/
theorem case1Wp_def : case1Wp = fun x ↦
    (‖(WithLp.toLp 2 ![-(x 1 - 4), x 0] : EuclideanSpace ℝ (Fin 2))‖)⁻¹ •
      WithLp.toLp 2 ![-(x 1 - 4), x 0] := by funext x; rw [case1Wp]
/-- Pointwise evaluation of `case1Wp`. -/
@[simp] theorem case1Wp_apply (x : EuclideanSpace ℝ (Fin 2)) : case1Wp x =
    (‖(WithLp.toLp 2 ![-(x 1 - 4), x 0] : EuclideanSpace ℝ (Fin 2))‖)⁻¹ •
      WithLp.toLp 2 ![-(x 1 - 4), x 0] := by rw [case1Wp]

/-- Undesired CBF-QP boundary equilibrium point $(0, 6)$ for Case 1. -/
def case1EqPoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 6]
/-- Definitional unfolding of `case1EqPoint`. -/
theorem case1EqPoint_def : case1EqPoint = WithLp.toLp 2 ![0, 6] := by rw [case1EqPoint]

private lemma case1H_gradient (x : E2) :
    gradient case1H x = WithLp.toLp 2 ![2 * x 0, 2 * (x 1 - 4)] := by
  refine gradient_eq_of_hasFDerivAt ?_
  have hsub : HasFDerivAt case1H _ x := (((proj_hasFDerivAt 0 x).pow 2).add
    (((proj_hasFDerivAt 1 x).sub (hasFDerivAt_const (4 : ℝ) x)).pow 2)).sub
      (hasFDerivAt_const (4 : ℝ) x)
  exact hsub.congr_fderiv (by ext v; simp [fin2_inner])

private lemma case1_ne_center {x : E2} (hx : x ∈ case1Domain) (h0 : x 0 = 0) (h1 : x 1 = 4) :
    False :=
  hx.2 (mem_singleton_iff.mpr (fin2_ext (by rw [toLp_zero, h0]) (by rw [toLp_one, h1])))

/-- Joint verification of all CLF, regular CBF, Lipschitz regularity, zero-margin, perturbation,
compact-boundary, and nominal stabilizing feedback hypotheses for Evaluation Case 1. -/
theorem case1_joint_hypotheses :
    IsCLF evalDrift evalInput case1Domain case1V id ∧
      IsRegularCBFOn evalDrift evalInput case1Domain case1H id ∧
      IsDcpLipschitzRegular case1Domain case1V case1H id id ∧
      (∀ x ∈ clfNullMarginSet evalDrift case1V id case1Domain,
        ODE.lieDerivMap evalInput case1V x ≠ 0) ∧
      (∀ x ∈ case1Domain \ {0}, ODE.lieDerivMap evalInput case1H x (case1Wp x) = 0 ∧
        evalInput x (case1Wp x) ≠ 0 ∧ ‖case1Wp x‖ = 1) ∧
      LocallyLipschitzOn (case1Domain \ {0}) case1Wp ∧
      IsCompact (frontier (Dynamics.safeSet case1H)) ∧
      (∀ x ∈ case1Domain \ {0},
        evalNominalControl x ∈ clfInputSet evalDrift evalInput case1V id x) ∧
      LocallyLipschitzOn case1Domain evalNominalControl :=
  eval_joint_hypotheses_of_data (R := 6) (isOpen_univ.sdiff isClosed_singleton)
    (isConnected_compl_horizontal (c := 4)
      (fun s hs ↦ by rw [mem_singleton_iff.mp hs, toLp_one])
      (fun s hs ↦ by rw [mem_singleton_iff.mp hs, toLp_zero]; norm_num))
    ⟨mem_univ _, fun h0 ↦ by
      have hc1 := congrArg (fun v : E2 ↦ v 1) (mem_singleton_iff.mp h0)
      rw [PiLp.zero_apply, toLp_one] at hc1; norm_num at hc1⟩
    (a := 6) (by norm_num) one_pos (fun x ↦ by rw [case1V_apply, one_mul])
    (fun x hx ↦ ⟨mem_univ _, fun h0 ↦ by
      have hge : 0 ≤ case1H x := (Dynamics.mem_safeSet_iff case1H x).mp hx
      rw [mem_singleton_iff.mp h0, case1H_apply, toLp_zero, toLp_one] at hge; norm_num at hge⟩)
    ((((proj_contDiff 0).pow 2).add (((proj_contDiff 1).sub contDiff_const).pow 2)).sub
      contDiff_const)
    (by rw [case1H_apply, PiLp.zero_apply, PiLp.zero_apply]; norm_num) case1H_gradient
    (contDiff_toLp2 (contDiff_const.mul (proj_contDiff 0))
      (contDiff_const.mul ((proj_contDiff 1).sub contDiff_const)))
    (fun x hx h0 ↦ by
      have hc0 := congrArg (fun v : E2 ↦ v 0) h0; have hc1 := congrArg (fun v : E2 ↦ v 1) h0
      rw [toLp_zero, PiLp.zero_apply] at hc0; rw [toLp_one, PiLp.zero_apply] at hc1
      exact case1_ne_center hx (by linarith) (by linarith))
    case1Wp_apply (contDiff_toLp2 ((proj_contDiff 1).sub contDiff_const).neg (proj_contDiff 0))
    (fun x hx h0 ↦ by
      have hc0 := congrArg (fun v : E2 ↦ v 0) h0; have hc1 := congrArg (fun v : E2 ↦ v 1) h0
      rw [toLp_zero, PiLp.zero_apply] at hc0; rw [toLp_one, PiLp.zero_apply] at hc1
      exact case1_ne_center hx hc1 (by linarith))
    (fun x ↦ by rw [fin2_inner, toLp_zero, toLp_one, toLp_zero, toLp_one]; ring)
    (fun x hx ↦ by
      rw [case1H_apply] at hx
      have hsq : ‖x‖ ^ 2 ≤ 36 := by rw [fin2_norm_sq]; nlinarith [sq_nonneg (x 1 - 6)]
      nlinarith [norm_nonneg x])

/-- Closed-form CBF-QP existence and uniqueness on `case1Domain`
(`prop_cbfQp_unique_closed_form`). -/
theorem case1_cbfQp_unique_closed_form {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ case1Domain) :
    (∃! u : EuclideanSpace ℝ (Fin 2), Dynamics.IsSafetyFilterMinimizer
        (fun y v ↦ evalDrift y + evalInput y v) case1H 0 id evalNominalControl x u) ∧
      Dynamics.IsSafetyFilterMinimizer (fun y v ↦ evalDrift y + evalInput y v) case1H 0 id
        evalNominalControl x (cbfQpControl evalDrift evalInput case1H id evalNominalControl x) :=
  prop_cbfQp_unique_closed_form evalNominalControl case1_joint_hypotheses.2.1 hx

private lemma case1EqPoint_mem : case1EqPoint ∈ case1Domain \ {0} :=
  ⟨⟨mem_univ _, fun h ↦ by
      have hc1 := congrArg (fun v : E2 ↦ v 1) (mem_singleton_iff.mp h)
      rw [case1EqPoint_def, toLp_one, toLp_one] at hc1; norm_num at hc1⟩,
    fun h ↦ by
      have hc1 := congrArg (fun v : E2 ↦ v 1) h
      rw [case1EqPoint_def, toLp_one, PiLp.zero_apply] at hc1; norm_num at hc1⟩

private lemma case1EqPoint_props :
    (evalDrift case1EqPoint + evalInput case1EqPoint
        (cbfQpControl evalDrift evalInput case1H id evalNominalControl case1EqPoint) = 0) ∧
      (∀ k : ℝ, k ≠ 0 →
        dcpModifiedClosedLoop evalDrift evalInput case1V case1H id id case1Wp case1EqPoint k ≠ 0) :=
  eval_yAxis_eq_props (a := 6) one_pos 6 4 case1_joint_hypotheses
    (fun x ↦ by rw [case1V_apply, one_mul])
    case1EqPoint_mem case1EqPoint_def (by norm_num) (by norm_num)
    (by rw [case1H_apply, case1EqPoint_def, toLp_zero, toLp_one]; norm_num)
    (by rw [case1H_gradient, case1EqPoint_def]; exact fin2_ext (by simp) (by simp; norm_num))

/-- In Case 1, `case1EqPoint = (0, 6)` lies in `case1Domain \ {0}` and is an undesired boundary
equilibrium of the closed-loop CBF-QP controller (via `prop_cbfQp_equilibria`). -/
theorem case1_cbfQp_equilibrium_at_0_6 :
    case1EqPoint ∈ case1Domain \ {0} ∧ evalDrift case1EqPoint + evalInput case1EqPoint
      (cbfQpControl evalDrift evalInput case1H id evalNominalControl case1EqPoint) = 0 :=
  ⟨case1EqPoint_mem, case1EqPoint_props.1⟩

/-- Pointwise existence, uniqueness, and closed-form solution of the CLF-CBF-DCP complementarity
problem on `case1Domain \ {0}` (`thm_dcp_control_unique_closedForm`). -/
theorem case1_dcp_unique_closedForm (k : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ case1Domain \ {0}) :
    (∃! z : Fin 2 → ℝ, Complementarity.IsLCPSolution
        (dcpLcpMatrix evalInput case1V case1H (naiveWl evalInput case1V)
          (fun y ↦ modifiedWh evalInput case1H case1Wp y k) x)
        (dcpLcpOffset evalDrift case1V case1H id id x) z) ∧
      Complementarity.IsLCPSolution
        (dcpLcpMatrix evalInput case1V case1H (naiveWl evalInput case1V)
          (fun y ↦ modifiedWh evalInput case1H case1Wp y k) x)
        (dcpLcpOffset evalDrift case1V case1H id id x)
        ![dcpClosedFormUl evalDrift evalInput case1V id (naiveWl evalInput case1V) x,
          dcpClosedFormUh evalDrift evalInput case1H id (naiveWl evalInput case1V)
            (fun y ↦ modifiedWh evalInput case1H case1Wp y k) x
            (dcpClosedFormUl evalDrift evalInput case1V id (naiveWl evalInput case1V) x)] := by
  obtain ⟨hCLF, hReg, _, hE, hwp, _, _, _, _⟩ := case1_joint_hypotheses
  exact thm_dcp_control_unique_closedForm hCLF hE
    (fun _ _ hGne ↦ naiveWl_sign evalInput case1V hGne)
    (fun y hy ↦ by
      rw [lieDerivG_modifiedWh (hwp y hy).1]
      exact sq_pos_of_pos (norm_pos_iff.mpr (hReg.lieDerivGVec_ne_zero hy.1))) hx

private lemma case1Wp_zero_orth : ODE.lieDerivMap evalInput case1H 0 (case1Wp 0) = 0 := by
  rw [lieDerivMap_evalInput, case1H_gradient, case1Wp_apply, inner_smul_right, fin2_inner,
    toLp_zero, toLp_one, toLp_zero, toLp_one]; ring

/-- In Case 1, the modified CLF-CBF-DCP closed-loop system eliminates the undesired boundary
equilibrium `case1EqPoint = (0, 6)` for every `k ≠ 0` while preserving the origin equilibrium. -/
theorem case1_dcp_eliminates_0_6 (k : ℝ) :
    (k ≠ 0 →
      dcpModifiedClosedLoop evalDrift evalInput case1V case1H id id case1Wp case1EqPoint k ≠ 0) ∧
      dcpModifiedClosedLoop evalDrift evalInput case1V case1H id id case1Wp 0 k = 0 :=
  ⟨case1EqPoint_props.2 k,
    dcpModifiedClosedLoop_zero case1_joint_hypotheses.1 case1_joint_hypotheses.2.1
      (evalDrift_apply 0) case1Wp_zero_orth⟩

/-- In Case 1, the modified CLF-CBF-DCP closed-loop system has no non-origin equilibria in
`interior (Dynamics.safeSet case1H)` (instantiating `prop_no_interior_equilibria`). -/
theorem case1_no_interior_equilibria (k : ℝ) :
    ∀ x ∈ interior (Dynamics.safeSet case1H) \ {0},
      dcpModifiedClosedLoop evalDrift evalInput case1V case1H id id case1Wp x k ≠ 0 :=
  prop_no_interior_equilibria case1_joint_hypotheses.1 case1_joint_hypotheses.2.1
    fun y hy ↦ (case1_joint_hypotheses.2.2.2.2.1 y hy).1

/-- In Case 1, both closed-form CLF-CBF-DCP control magnitudes with `naiveWl` and `modifiedWh` are
locally Lipschitz on `case1Domain \ {0}` for every `k : ℝ` (`thm_dcp_control_locallyLipschitz`). -/
theorem case1_dcp_locallyLipschitz (k : ℝ) :
    LocallyLipschitzOn (case1Domain \ {0})
      (dcpClosedFormUl evalDrift evalInput case1V id (naiveWl evalInput case1V)) ∧
    LocallyLipschitzOn (case1Domain \ {0})
      (fun x ↦ dcpClosedFormUh evalDrift evalInput case1H id (naiveWl evalInput case1V)
        (fun y ↦ modifiedWh evalInput case1H case1Wp y k) x
        (dcpClosedFormUl evalDrift evalInput case1V id (naiveWl evalInput case1V) x)) :=
  eval_dcp_locallyLipschitz k case1_joint_hypotheses

/-- In Case 1, every non-origin modified CLF-CBF-DCP equilibrium lies in `dcpResidualEquilibriaSet`
under the compact-frontier gain threshold (`prop_local_equilibria_of_compact_frontier`). -/
theorem case1_local_equilibria {k ν : ℝ} (hν : 0 < ν)
    (hk_empty : dcpActiveBoundarySet evalDrift evalInput case1V case1H id id case1Wp = ∅ → 0 < k)
    (hk : (dcpActiveBoundarySet evalDrift evalInput case1V case1H id id case1Wp).Nonempty →
      sSup ((fun y ↦ ‖dcpUnforcedField evalDrift evalInput case1V case1H id id y‖) ''
          dcpActiveBoundarySet evalDrift evalInput case1V case1H id id case1Wp) /
        (ν * sInf ((fun y ↦ ‖evalInput y (case1Wp y)‖) ''
          dcpActiveBoundarySet evalDrift evalInput case1V case1H id id case1Wp)) < k) :
    ∀ x ∈ case1Domain \ {0},
      dcpModifiedClosedLoop evalDrift evalInput case1V case1H id id case1Wp x k = 0 →
        x ∈ dcpResidualEquilibriaSet evalDrift evalInput case1V case1H id id case1Wp ν ∧
          -dcpUnforcedField evalDrift evalInput case1V case1H id id x =
            (dcpNaiveUh evalDrift evalInput case1V case1H id id x * k) •
              evalInput x (case1Wp x) :=
  eval_local_equilibria case1_joint_hypotheses hν hk_empty hk

/-- In Case 1, the modified CLF-CBF-DCP closed-loop ODE admits a unique local trajectory
starting from every `x₀ ∈ case1Domain \ {0}` and every gain `k : ℝ`
(`dcpModifiedClosedLoop_exists_unique_ode`). -/
theorem case1_dcp_exists_unique_ode (k : ℝ) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ case1Domain \ {0}) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ case1Domain \ {0} ∧
      ∃ T > 0, ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
        x 0 = x₀ ∧
        (∀ t ∈ Icc (0 : ℝ) T, x t ∈ U) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt x
            (dcpModifiedClosedLoop evalDrift evalInput case1V case1H id id case1Wp (x t) k)
            (Icc (0 : ℝ) T) t) ∧
        ∀ x' : ℝ → EuclideanSpace ℝ (Fin 2),
          x' 0 = x₀ → (∀ t ∈ Icc (0 : ℝ) T, x' t ∈ U) →
          (∀ t ∈ Icc (0 : ℝ) T,
            HasDerivWithinAt x'
              (dcpModifiedClosedLoop evalDrift evalInput case1V case1H id id case1Wp (x' t) k)
              (Icc (0 : ℝ) T) t) →
          EqOn x' x (Icc (0 : ℝ) T) := by
  obtain ⟨hCLF, hReg, hRegLip, hE, hwp, hwp_lip, _, _, _⟩ := case1_joint_hypotheses
  exact dcpModifiedClosedLoop_exists_unique_ode hCLF hReg evalDrift_locallyLipschitz
    evalInput_locallyLipschitz hRegLip hE (fun y hy ↦ (hwp y hy).1) hwp_lip k hx₀

/-- In Case 1, `Dynamics.safeSet case1H` is forward invariant along any modified CLF-CBF-DCP
closed-loop trajectory remaining in `case1Domain` on `(a, b)`
(`dcpModifiedClosedLoop_safeSet_forward_invariant`). -/
theorem case1_dcp_safeSet_forward_invariant (k : ℝ) {a b : ℝ} (hab : a ≤ b)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hxCont : ContinuousOn x (Icc a b))
    (hxa : x a ∈ Dynamics.safeSet case1H) (hxD : ∀ t ∈ Ioo a b, x t ∈ case1Domain)
    (hxDeriv : ∀ t ∈ Ioo a b,
      HasDerivAt x
        (dcpModifiedClosedLoop evalDrift evalInput case1V case1H id id case1Wp (x t) k) t) :
    ∀ t ∈ Icc a b, x t ∈ Dynamics.safeSet case1H := by
  obtain ⟨hCLF, hReg, _, _, hwp, _, _, _, _⟩ := case1_joint_hypotheses
  exact dcpModifiedClosedLoop_safeSet_forward_invariant hCLF hReg (evalDrift_apply 0)
    (fun y hy ↦ (hwp y hy).1) k hab hxCont hxa hxD hxDeriv

/-- In Case 1, the opposite-sign perturbation `fun x ↦ -case1Wp x` likewise satisfies
orthogonality, nonzero actuation, unit norm, local Lipschitz regularity on `case1Domain \ {0}`,
elimination of `case1EqPoint = (0, 6)` for every `k ≠ 0`, preservation of the origin equilibrium,
absence of non-origin interior equilibria, local ODE existence/uniqueness, and safe-set forward
invariance. -/
theorem case1_negWp_props :
    (∀ x ∈ case1Domain \ {0},
      ODE.lieDerivMap evalInput case1H x (-case1Wp x) = 0 ∧
        evalInput x (-case1Wp x) ≠ 0 ∧ ‖-case1Wp x‖ = 1) ∧
      LocallyLipschitzOn (case1Domain \ {0}) (fun x ↦ -case1Wp x) ∧
      (∀ k : ℝ, k ≠ 0 →
        dcpModifiedClosedLoop evalDrift evalInput case1V case1H id id
          (fun y ↦ -case1Wp y) case1EqPoint k ≠ 0) ∧
      (∀ k : ℝ,
        dcpModifiedClosedLoop evalDrift evalInput case1V case1H id id
          (fun y ↦ -case1Wp y) 0 k = 0) ∧
      (∀ k : ℝ, ∀ x ∈ interior (Dynamics.safeSet case1H) \ {0},
        dcpModifiedClosedLoop evalDrift evalInput case1V case1H id id
          (fun y ↦ -case1Wp y) x k ≠ 0) ∧
      (∀ k : ℝ, ∀ x₀ ∈ case1Domain \ {0},
        ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ case1Domain \ {0} ∧
          ∃ T > 0, ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
            x 0 = x₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, x t ∈ U) ∧
            (∀ t ∈ Icc (0 : ℝ) T,
              HasDerivWithinAt x
                (dcpModifiedClosedLoop evalDrift evalInput case1V case1H id id
                  (fun y ↦ -case1Wp y) (x t) k)
                (Icc (0 : ℝ) T) t) ∧
            ∀ x' : ℝ → EuclideanSpace ℝ (Fin 2),
              x' 0 = x₀ → (∀ t ∈ Icc (0 : ℝ) T, x' t ∈ U) →
              (∀ t ∈ Icc (0 : ℝ) T,
                HasDerivWithinAt x'
                  (dcpModifiedClosedLoop evalDrift evalInput case1V case1H id id
                    (fun y ↦ -case1Wp y) (x' t) k)
                  (Icc (0 : ℝ) T) t) →
              EqOn x' x (Icc (0 : ℝ) T)) ∧
      (∀ k a b : ℝ, a ≤ b → ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
        ContinuousOn x (Icc a b) → x a ∈ Dynamics.safeSet case1H →
        (∀ t ∈ Ioo a b, x t ∈ case1Domain) →
        (∀ t ∈ Ioo a b,
          HasDerivAt x
            (dcpModifiedClosedLoop evalDrift evalInput case1V case1H id id
              (fun y ↦ -case1Wp y) (x t) k) t) →
        ∀ t ∈ Icc a b, x t ∈ Dynamics.safeSet case1H) :=
  eval_negWp_props case1_joint_hypotheses case1Wp_zero_orth case1EqPoint_props.2

end Case1

/-! ### Case 2: Concave Cassini Oval Obstacle -/

section Case2

/-- Domain $\mathcal{D}_2 = \mathbb{R}^2 \setminus \{(0, 3), (-2, 3), (2, 3)\}$ for Case 2. -/
def case2Domain : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.univ \ {WithLp.toLp 2 ![0, 3], WithLp.toLp 2 ![-2, 3], WithLp.toLp 2 ![2, 3]}
/-- Definitional unfolding of `case2Domain`. -/
theorem case2Domain_def : case2Domain =
    Set.univ \ {WithLp.toLp 2 ![0, 3], WithLp.toLp 2 ![-2, 3], WithLp.toLp 2 ![2, 3]} := by
  rw [case2Domain]

/-- Control Lyapunov function $V_2(\mathbf{x}) = \frac{1}{2}(x_1^2 + x_2^2)$ for Case 2. -/
noncomputable def case2V (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2)
/-- Definitional unfolding of `case2V`. -/
theorem case2V_def : case2V = fun x ↦ (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) := by
  funext x; rw [case2V]
/-- Pointwise evaluation of `case2V`. -/
@[simp] theorem case2V_apply (x : EuclideanSpace ℝ (Fin 2)) :
    case2V x = (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) := by rw [case2V]

/-- Cassini oval control barrier function
$h_2(\mathbf{x}) = ((x_1 - 2)^2 + (x_2 - 3)^2)((x_1 + 2)^2 + (x_2 - 3)^2) - 2.1^4$ for Case 2. -/
noncomputable def case2H (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((x 0 - 2) ^ 2 + (x 1 - 3) ^ 2) * ((x 0 + 2) ^ 2 + (x 1 - 3) ^ 2) - (21 / 10 : ℝ) ^ 4
/-- Definitional unfolding of `case2H`. -/
theorem case2H_def : case2H = fun x ↦
    ((x 0 - 2) ^ 2 + (x 1 - 3) ^ 2) * ((x 0 + 2) ^ 2 + (x 1 - 3) ^ 2) - (21 / 10 : ℝ) ^ 4 := by
  funext x; rw [case2H]
/-- Pointwise evaluation of `case2H`. -/
@[simp] theorem case2H_apply (x : EuclideanSpace ℝ (Fin 2)) : case2H x =
    ((x 0 - 2) ^ 2 + (x 1 - 3) ^ 2) * ((x 0 + 2) ^ 2 + (x 1 - 3) ^ 2) - (21 / 10 : ℝ) ^ 4 := by
  rw [case2H]

private def case2GradHVec (x : E2) : E2 := WithLp.toLp 2
  ![4 * x 0 * ((x 0) ^ 2 + (x 1 - 3) ^ 2 - 4), 4 * (x 1 - 3) * ((x 0) ^ 2 + (x 1 - 3) ^ 2 + 4)]
private def case2OrthVec (x : E2) : E2 := WithLp.toLp 2
  ![-(4 * (x 1 - 3) * ((x 0) ^ 2 + (x 1 - 3) ^ 2 + 4)), 4 * x 0 * ((x 0) ^ 2 + (x 1 - 3) ^ 2 - 4)]

/-- Unit orthogonal perturbation vector $\mathbf{w}_{p,2}(\mathbf{x})$ for Case 2, obtained by
rotating and normalizing the explicit polynomial gradient $\nabla h_2(\mathbf{x})$. -/
noncomputable def case2Wp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖case2OrthVec x‖)⁻¹ • case2OrthVec x
/-- Definitional unfolding of `case2Wp`. -/
theorem case2Wp_def : case2Wp = fun x ↦
    (‖(WithLp.toLp 2 ![-(4 * (x 1 - 3) * ((x 0) ^ 2 + (x 1 - 3) ^ 2 + 4)),
      4 * x 0 * ((x 0) ^ 2 + (x 1 - 3) ^ 2 - 4)] : EuclideanSpace ℝ (Fin 2))‖)⁻¹ •
    WithLp.toLp 2 ![-(4 * (x 1 - 3) * ((x 0) ^ 2 + (x 1 - 3) ^ 2 + 4)),
      4 * x 0 * ((x 0) ^ 2 + (x 1 - 3) ^ 2 - 4)] := by funext x; rw [case2Wp, case2OrthVec]
/-- Pointwise evaluation of `case2Wp`. -/
@[simp] theorem case2Wp_apply (x : EuclideanSpace ℝ (Fin 2)) : case2Wp x =
    (‖(WithLp.toLp 2 ![-(4 * (x 1 - 3) * ((x 0) ^ 2 + (x 1 - 3) ^ 2 + 4)),
      4 * x 0 * ((x 0) ^ 2 + (x 1 - 3) ^ 2 - 4)] : EuclideanSpace ℝ (Fin 2))‖)⁻¹ •
    WithLp.toLp 2 ![-(4 * (x 1 - 3) * ((x 0) ^ 2 + (x 1 - 3) ^ 2 + 4)),
      4 * x 0 * ((x 0) ^ 2 + (x 1 - 3) ^ 2 - 4)] := by rw [case2Wp, case2OrthVec]

/-- Exact undesired CBF-QP boundary equilibrium point $(0, 3 + \sqrt{41/100})$ for Case 2. -/
noncomputable def case2EqPoint : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 3 + Real.sqrt (41 / 100)]
/-- Definitional unfolding of `case2EqPoint`. -/
theorem case2EqPoint_def : case2EqPoint = WithLp.toLp 2 ![0, 3 + Real.sqrt (41 / 100)] := by
  rw [case2EqPoint]

private lemma case2Wp_eq (x : E2) : case2Wp x = (‖case2OrthVec x‖)⁻¹ • case2OrthVec x := by
  rw [case2Wp]
private lemma case2GradHVec_zero (x : E2) :
    case2GradHVec x 0 = 4 * x 0 * ((x 0) ^ 2 + (x 1 - 3) ^ 2 - 4) := rfl
private lemma case2GradHVec_one (x : E2) :
    case2GradHVec x 1 = 4 * (x 1 - 3) * ((x 0) ^ 2 + (x 1 - 3) ^ 2 + 4) := rfl

private lemma case2H_gradient (x : E2) : gradient case2H x = case2GradHVec x := by
  refine gradient_eq_of_hasFDerivAt ?_
  have hA := (((proj_hasFDerivAt 0 x).sub (hasFDerivAt_const (2 : ℝ) x)).pow 2).add
    (((proj_hasFDerivAt 1 x).sub (hasFDerivAt_const (3 : ℝ) x)).pow 2)
  have hB := (((proj_hasFDerivAt 0 x).add (hasFDerivAt_const (2 : ℝ) x)).pow 2).add
    (((proj_hasFDerivAt 1 x).sub (hasFDerivAt_const (3 : ℝ) x)).pow 2)
  exact ((hA.mul hB).sub (hasFDerivAt_const ((21 / 10 : ℝ) ^ 4) x)).congr_fderiv
    (by ext v; simp [fin2_inner, case2GradHVec_zero, case2GradHVec_one]; ring)

private lemma case2_crit_mem {x : E2}
    (hc0 : 4 * x 0 * ((x 0) ^ 2 + (x 1 - 3) ^ 2 - 4) = 0)
    (hc1 : 4 * (x 1 - 3) * ((x 0) ^ 2 + (x 1 - 3) ^ 2 + 4) = 0) :
    x ∈ ({WithLp.toLp 2 ![0, 3], WithLp.toLp 2 ![-2, 3], WithLp.toLp 2 ![2, 3]} : Set E2) := by
  have hy3 : x 1 = 3 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - 3)]
  rcases mul_eq_zero.mp hc0 with h1 | h2
  · exact Or.inl (fin2_ext (by rw [toLp_zero]; linarith) (by rw [toLp_one]; exact hy3))
  · rcases mul_eq_zero.mp (by nlinarith : (x 0 + 2) * (x 0 - 2) = 0) with h1 | h2
    · exact Or.inr (Or.inl (fin2_ext (by rw [toLp_zero]; linarith) (by rw [toLp_one]; exact hy3)))
    · exact Or.inr (Or.inr (fin2_ext (by rw [toLp_zero]; linarith) (by rw [toLp_one]; exact hy3)))

/-- Joint verification of all CLF, regular CBF, Lipschitz regularity, zero-margin, perturbation,
local Lipschitz perturbation regularity, compact-boundary, and nominal stabilizing feedback
hypotheses for Evaluation Case 2. -/
theorem case2_joint_hypotheses :
    IsCLF evalDrift evalInput case2Domain case2V id ∧
      IsRegularCBFOn evalDrift evalInput case2Domain case2H id ∧
      IsDcpLipschitzRegular case2Domain case2V case2H id id ∧
      (∀ x ∈ clfNullMarginSet evalDrift case2V id case2Domain,
        ODE.lieDerivMap evalInput case2V x ≠ 0) ∧
      (∀ x ∈ case2Domain \ {0}, ODE.lieDerivMap evalInput case2H x (case2Wp x) = 0 ∧
        evalInput x (case2Wp x) ≠ 0 ∧ ‖case2Wp x‖ = 1) ∧
      LocallyLipschitzOn (case2Domain \ {0}) case2Wp ∧
      IsCompact (frontier (Dynamics.safeSet case2H)) ∧
      (∀ x ∈ case2Domain \ {0},
        evalNominalControl x ∈ clfInputSet evalDrift evalInput case2V id x) ∧
      LocallyLipschitzOn case2Domain evalNominalControl := by
  have hr2 : ContDiff ℝ 1 (fun y : E2 ↦ (y 0) ^ 2 + (y 1 - 3) ^ 2) :=
    ((proj_contDiff 0).pow 2).add (((proj_contDiff 1).sub contDiff_const).pow 2)
  have hp0 : ContDiff ℝ 1 (fun y : E2 ↦ 4 * y 0 * ((y 0) ^ 2 + (y 1 - 3) ^ 2 - 4)) :=
    (contDiff_const.mul (proj_contDiff 0)).mul (hr2.sub contDiff_const)
  have hp1 : ContDiff ℝ 1 (fun y : E2 ↦ 4 * (y 1 - 3) * ((y 0) ^ 2 + (y 1 - 3) ^ 2 + 4)) :=
    (contDiff_const.mul ((proj_contDiff 1).sub contDiff_const)).mul (hr2.add contDiff_const)
  have hA : ContDiff ℝ 1 (fun y : E2 ↦ (y 0 - 2) ^ 2 + (y 1 - 3) ^ 2) :=
    (((proj_contDiff 0).sub contDiff_const).pow 2).add
      (((proj_contDiff 1).sub contDiff_const).pow 2)
  have hB : ContDiff ℝ 1 (fun y : E2 ↦ (y 0 + 2) ^ 2 + (y 1 - 3) ^ 2) :=
    (((proj_contDiff 0).add contDiff_const).pow 2).add
      (((proj_contDiff 1).sub contDiff_const).pow 2)
  exact eval_joint_hypotheses_of_data (R := 10)
    (isOpen_univ.sdiff (isClosed_singleton.union (isClosed_singleton.union isClosed_singleton)))
    (isConnected_compl_horizontal (c := 3) (fun s hs ↦ by rcases hs with rfl | rfl | rfl <;> rfl)
      (fun s hs ↦ by rcases hs with rfl | rfl | rfl <;> (rw [toLp_zero]; norm_num)))
    ⟨mem_univ _, fun h0 ↦ by
      rcases h0 with h | h | h <;>
        · have hc1 := congrArg (fun v : E2 ↦ v 1) h; rw [PiLp.zero_apply, toLp_one] at hc1
          norm_num at hc1⟩
    one_pos one_pos (fun x ↦ by rw [case2V_apply, one_mul, one_mul])
    (fun x hx ↦ ⟨mem_univ _, fun h0 ↦ by
      have hge : 0 ≤ case2H x := (Dynamics.mem_safeSet_iff case2H x).mp hx
      rcases h0 with rfl | rfl | rfl <;>
        · rw [case2H_apply, toLp_zero, toLp_one] at hge; norm_num at hge⟩)
    ((hA.mul hB).sub contDiff_const)
    (by rw [case2H_apply, PiLp.zero_apply, PiLp.zero_apply]; norm_num) case2H_gradient
    (contDiff_toLp2 hp0 hp1)
    (fun x hx h0 ↦ by
      have hc0 := congrArg (fun v : E2 ↦ v 0) h0; have hc1 := congrArg (fun v : E2 ↦ v 1) h0
      rw [case2GradHVec_zero, PiLp.zero_apply] at hc0
      rw [case2GradHVec_one, PiLp.zero_apply] at hc1; exact hx.2 (case2_crit_mem hc0 hc1))
    case2Wp_eq (contDiff_toLp2 hp1.neg hp0)
    (fun x hx h0 ↦ by
      have hc0 := congrArg (fun v : E2 ↦ v 0) h0; have hc1 := congrArg (fun v : E2 ↦ v 1) h0
      rw [case2OrthVec, toLp_zero, PiLp.zero_apply] at hc0
      rw [case2OrthVec, toLp_one, PiLp.zero_apply] at hc1
      exact hx.2 (case2_crit_mem hc1 (neg_eq_zero.mp hc0)))
    (fun x ↦ by rw [fin2_inner, case2GradHVec_zero, case2GradHVec_one, case2OrthVec,
      toLp_zero, toLp_one]; ring)
    (fun x hx ↦ by
      rw [case2H_apply] at hx
      have hsmall : (x 0 - 2) ^ 2 + (x 1 - 3) ^ 2 ≤ 5 ∨ (x 0 + 2) ^ 2 + (x 1 - 3) ^ 2 ≤ 5 := by
        by_contra hboth; push Not at hboth; nlinarith
      have hsq : ‖x‖ ^ 2 ≤ 100 := by
        rw [fin2_norm_sq]; rcases hsmall with h1 | h2
        · nlinarith [sq_nonneg (x 0 - 4), sq_nonneg (x 1 - 6)]
        · nlinarith [sq_nonneg (x 0 + 4), sq_nonneg (x 1 - 6)]
      nlinarith [norm_nonneg x])

/-- Closed-form CBF-QP existence and uniqueness on `case2Domain`
(`prop_cbfQp_unique_closed_form`). -/
theorem case2_cbfQp_unique_closed_form {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ case2Domain) :
    (∃! u : EuclideanSpace ℝ (Fin 2), Dynamics.IsSafetyFilterMinimizer
        (fun y v ↦ evalDrift y + evalInput y v) case2H 0 id evalNominalControl x u) ∧
      Dynamics.IsSafetyFilterMinimizer (fun y v ↦ evalDrift y + evalInput y v) case2H 0 id
        evalNominalControl x (cbfQpControl evalDrift evalInput case2H id evalNominalControl x) :=
  prop_cbfQp_unique_closed_form evalNominalControl case2_joint_hypotheses.2.1 hx

private lemma case2EqPoint_mem : case2EqPoint ∈ case2Domain \ {0} := by
  have hs_pos : 0 < Real.sqrt (41 / 100 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨⟨mem_univ _, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · rcases h with h | h | h <;>
      · have hc1 := congrArg (fun v : E2 ↦ v 1) h
        rw [case2EqPoint_def, toLp_one, toLp_one] at hc1; linarith
  · have hc1 := congrArg (fun v : E2 ↦ v 1) h
    rw [case2EqPoint_def, toLp_one, PiLp.zero_apply] at hc1; linarith

private lemma case2EqPoint_props :
    (evalDrift case2EqPoint + evalInput case2EqPoint
        (cbfQpControl evalDrift evalInput case2H id evalNominalControl case2EqPoint) = 0) ∧
      (∀ k : ℝ, k ≠ 0 →
        dcpModifiedClosedLoop evalDrift evalInput case2V case2H id id case2Wp case2EqPoint k ≠ 0) :=
  by
  set s : ℝ := Real.sqrt (41 / 100)
  have hsq : s ^ 2 = 41 / 100 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  exact eval_yAxis_eq_props one_pos (3 + s) (4 * s * (s ^ 2 + 4)) case2_joint_hypotheses
    (fun x ↦ by rw [case2V_apply, one_mul, one_mul]) case2EqPoint_mem case2EqPoint_def
    (by linarith) (by positivity)
    (by rw [case2H_apply, case2EqPoint_def, toLp_zero, toLp_one]
        have hsimp : ((0 - 2) ^ 2 + (3 + s - 3) ^ 2) * ((0 + 2) ^ 2 + (3 + s - 3) ^ 2) =
            (4 + s ^ 2) ^ 2 := by ring
        rw [hsimp, hsq]; norm_num)
    (by rw [case2H_gradient]
        refine fin2_ext ?_ ?_
        · rw [case2GradHVec_zero, case2EqPoint_def, toLp_zero, toLp_zero]; ring
        · rw [case2GradHVec_one, case2EqPoint_def, toLp_zero, toLp_one, toLp_one]; ring)

/-- In Case 2, `case2EqPoint = (0, 3 + √(41/100))` lies in `case2Domain \ {0}` and is an undesired
boundary equilibrium of the closed-loop CBF-QP controller (via `prop_cbfQp_equilibria`). -/
theorem case2_cbfQp_equilibrium :
    case2EqPoint ∈ case2Domain \ {0} ∧ evalDrift case2EqPoint + evalInput case2EqPoint
      (cbfQpControl evalDrift evalInput case2H id evalNominalControl case2EqPoint) = 0 :=
  ⟨case2EqPoint_mem, case2EqPoint_props.1⟩

/-- Pointwise existence, uniqueness, and closed-form solution of the CLF-CBF-DCP complementarity
problem on `case2Domain \ {0}` (`thm_dcp_control_unique_closedForm`). -/
theorem case2_dcp_unique_closedForm (k : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ case2Domain \ {0}) :
    (∃! z : Fin 2 → ℝ, Complementarity.IsLCPSolution
        (dcpLcpMatrix evalInput case2V case2H (naiveWl evalInput case2V)
          (fun y ↦ modifiedWh evalInput case2H case2Wp y k) x)
        (dcpLcpOffset evalDrift case2V case2H id id x) z) ∧
      Complementarity.IsLCPSolution
        (dcpLcpMatrix evalInput case2V case2H (naiveWl evalInput case2V)
          (fun y ↦ modifiedWh evalInput case2H case2Wp y k) x)
        (dcpLcpOffset evalDrift case2V case2H id id x)
        ![dcpClosedFormUl evalDrift evalInput case2V id (naiveWl evalInput case2V) x,
          dcpClosedFormUh evalDrift evalInput case2H id (naiveWl evalInput case2V)
            (fun y ↦ modifiedWh evalInput case2H case2Wp y k) x
            (dcpClosedFormUl evalDrift evalInput case2V id (naiveWl evalInput case2V) x)] := by
  obtain ⟨hCLF, hReg, _, hE, hwp, _, _, _, _⟩ := case2_joint_hypotheses
  exact thm_dcp_control_unique_closedForm hCLF hE
    (fun _ _ hGne ↦ naiveWl_sign evalInput case2V hGne)
    (fun y hy ↦ by
      rw [lieDerivG_modifiedWh (hwp y hy).1]
      exact sq_pos_of_pos (norm_pos_iff.mpr (hReg.lieDerivGVec_ne_zero hy.1))) hx

private lemma case2Wp_zero_orth : ODE.lieDerivMap evalInput case2H 0 (case2Wp 0) = 0 := by
  rw [lieDerivMap_evalInput, case2H_gradient, case2Wp_eq, inner_smul_right, fin2_inner,
    case2GradHVec_zero, case2GradHVec_one, case2OrthVec, toLp_zero, toLp_one]; ring

/-- In Case 2, the modified CLF-CBF-DCP closed-loop system eliminates the undesired boundary
equilibrium `case2EqPoint = (0, 3 + √(41/100))` for every `k ≠ 0` while preserving the origin
equilibrium. -/
theorem case2_dcp_eliminates_equilibrium (k : ℝ) :
    (k ≠ 0 →
      dcpModifiedClosedLoop evalDrift evalInput case2V case2H id id case2Wp case2EqPoint k ≠ 0) ∧
      dcpModifiedClosedLoop evalDrift evalInput case2V case2H id id case2Wp 0 k = 0 :=
  ⟨case2EqPoint_props.2 k,
    dcpModifiedClosedLoop_zero case2_joint_hypotheses.1 case2_joint_hypotheses.2.1
      (evalDrift_apply 0) case2Wp_zero_orth⟩

/-- In Case 2, the modified CLF-CBF-DCP closed-loop system has no non-origin equilibria in
`interior (Dynamics.safeSet case2H)` (instantiating `prop_no_interior_equilibria`). -/
theorem case2_no_interior_equilibria (k : ℝ) :
    ∀ x ∈ interior (Dynamics.safeSet case2H) \ {0},
      dcpModifiedClosedLoop evalDrift evalInput case2V case2H id id case2Wp x k ≠ 0 :=
  prop_no_interior_equilibria case2_joint_hypotheses.1 case2_joint_hypotheses.2.1
    fun y hy ↦ (case2_joint_hypotheses.2.2.2.2.1 y hy).1

/-- In Case 2, both closed-form CLF-CBF-DCP control magnitudes with `naiveWl` and `modifiedWh` are
locally Lipschitz on `case2Domain \ {0}` for every `k : ℝ` (`thm_dcp_control_locallyLipschitz`). -/
theorem case2_dcp_locallyLipschitz (k : ℝ) :
    LocallyLipschitzOn (case2Domain \ {0})
      (dcpClosedFormUl evalDrift evalInput case2V id (naiveWl evalInput case2V)) ∧
    LocallyLipschitzOn (case2Domain \ {0})
      (fun x ↦ dcpClosedFormUh evalDrift evalInput case2H id (naiveWl evalInput case2V)
        (fun y ↦ modifiedWh evalInput case2H case2Wp y k) x
        (dcpClosedFormUl evalDrift evalInput case2V id (naiveWl evalInput case2V) x)) :=
  eval_dcp_locallyLipschitz k case2_joint_hypotheses

/-- In Case 2, every non-origin modified CLF-CBF-DCP equilibrium lies in `dcpResidualEquilibriaSet`
under the compact-frontier gain threshold (`prop_local_equilibria_of_compact_frontier`). -/
theorem case2_local_equilibria {k ν : ℝ} (hν : 0 < ν)
    (hk_empty : dcpActiveBoundarySet evalDrift evalInput case2V case2H id id case2Wp = ∅ → 0 < k)
    (hk : (dcpActiveBoundarySet evalDrift evalInput case2V case2H id id case2Wp).Nonempty →
      sSup ((fun y ↦ ‖dcpUnforcedField evalDrift evalInput case2V case2H id id y‖) ''
          dcpActiveBoundarySet evalDrift evalInput case2V case2H id id case2Wp) /
        (ν * sInf ((fun y ↦ ‖evalInput y (case2Wp y)‖) ''
          dcpActiveBoundarySet evalDrift evalInput case2V case2H id id case2Wp)) < k) :
    ∀ x ∈ case2Domain \ {0},
      dcpModifiedClosedLoop evalDrift evalInput case2V case2H id id case2Wp x k = 0 →
        x ∈ dcpResidualEquilibriaSet evalDrift evalInput case2V case2H id id case2Wp ν ∧
          -dcpUnforcedField evalDrift evalInput case2V case2H id id x =
            (dcpNaiveUh evalDrift evalInput case2V case2H id id x * k) •
              evalInput x (case2Wp x) :=
  eval_local_equilibria case2_joint_hypotheses hν hk_empty hk

/-- In Case 2, the modified CLF-CBF-DCP closed-loop ODE admits a unique local trajectory
starting from every `x₀ ∈ case2Domain \ {0}` and every gain `k : ℝ`
(`dcpModifiedClosedLoop_exists_unique_ode`). -/
theorem case2_dcp_exists_unique_ode (k : ℝ) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ case2Domain \ {0}) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ case2Domain \ {0} ∧
      ∃ T > 0, ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
        x 0 = x₀ ∧
        (∀ t ∈ Icc (0 : ℝ) T, x t ∈ U) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt x
            (dcpModifiedClosedLoop evalDrift evalInput case2V case2H id id case2Wp (x t) k)
            (Icc (0 : ℝ) T) t) ∧
        ∀ x' : ℝ → EuclideanSpace ℝ (Fin 2),
          x' 0 = x₀ → (∀ t ∈ Icc (0 : ℝ) T, x' t ∈ U) →
          (∀ t ∈ Icc (0 : ℝ) T,
            HasDerivWithinAt x'
              (dcpModifiedClosedLoop evalDrift evalInput case2V case2H id id case2Wp (x' t) k)
              (Icc (0 : ℝ) T) t) →
          EqOn x' x (Icc (0 : ℝ) T) := by
  obtain ⟨hCLF, hReg, hRegLip, hE, hwp, hwp_lip, _, _, _⟩ := case2_joint_hypotheses
  exact dcpModifiedClosedLoop_exists_unique_ode hCLF hReg evalDrift_locallyLipschitz
    evalInput_locallyLipschitz hRegLip hE (fun y hy ↦ (hwp y hy).1) hwp_lip k hx₀

/-- In Case 2, `Dynamics.safeSet case2H` is forward invariant along any modified CLF-CBF-DCP
closed-loop trajectory remaining in `case2Domain` on `(a, b)`
(`dcpModifiedClosedLoop_safeSet_forward_invariant`). -/
theorem case2_dcp_safeSet_forward_invariant (k : ℝ) {a b : ℝ} (hab : a ≤ b)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hxCont : ContinuousOn x (Icc a b))
    (hxa : x a ∈ Dynamics.safeSet case2H) (hxD : ∀ t ∈ Ioo a b, x t ∈ case2Domain)
    (hxDeriv : ∀ t ∈ Ioo a b,
      HasDerivAt x
        (dcpModifiedClosedLoop evalDrift evalInput case2V case2H id id case2Wp (x t) k) t) :
    ∀ t ∈ Icc a b, x t ∈ Dynamics.safeSet case2H := by
  obtain ⟨hCLF, hReg, _, _, hwp, _, _, _, _⟩ := case2_joint_hypotheses
  exact dcpModifiedClosedLoop_safeSet_forward_invariant hCLF hReg (evalDrift_apply 0)
    (fun y hy ↦ (hwp y hy).1) k hab hxCont hxa hxD hxDeriv

/-- In Case 2, the opposite-sign perturbation `fun x ↦ -case2Wp x` likewise satisfies
orthogonality, nonzero actuation, unit norm, local Lipschitz regularity on `case2Domain \ {0}`,
elimination of `case2EqPoint` for every `k ≠ 0`, preservation of the origin equilibrium, absence
of non-origin interior equilibria, local ODE existence/uniqueness, and safe-set forward
invariance. -/
theorem case2_negWp_props :
    (∀ x ∈ case2Domain \ {0},
      ODE.lieDerivMap evalInput case2H x (-case2Wp x) = 0 ∧
        evalInput x (-case2Wp x) ≠ 0 ∧ ‖-case2Wp x‖ = 1) ∧
      LocallyLipschitzOn (case2Domain \ {0}) (fun x ↦ -case2Wp x) ∧
      (∀ k : ℝ, k ≠ 0 →
        dcpModifiedClosedLoop evalDrift evalInput case2V case2H id id
          (fun y ↦ -case2Wp y) case2EqPoint k ≠ 0) ∧
      (∀ k : ℝ,
        dcpModifiedClosedLoop evalDrift evalInput case2V case2H id id
          (fun y ↦ -case2Wp y) 0 k = 0) ∧
      (∀ k : ℝ, ∀ x ∈ interior (Dynamics.safeSet case2H) \ {0},
        dcpModifiedClosedLoop evalDrift evalInput case2V case2H id id
          (fun y ↦ -case2Wp y) x k ≠ 0) ∧
      (∀ k : ℝ, ∀ x₀ ∈ case2Domain \ {0},
        ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ case2Domain \ {0} ∧
          ∃ T > 0, ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
            x 0 = x₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, x t ∈ U) ∧
            (∀ t ∈ Icc (0 : ℝ) T,
              HasDerivWithinAt x
                (dcpModifiedClosedLoop evalDrift evalInput case2V case2H id id
                  (fun y ↦ -case2Wp y) (x t) k)
                (Icc (0 : ℝ) T) t) ∧
            ∀ x' : ℝ → EuclideanSpace ℝ (Fin 2),
              x' 0 = x₀ → (∀ t ∈ Icc (0 : ℝ) T, x' t ∈ U) →
              (∀ t ∈ Icc (0 : ℝ) T,
                HasDerivWithinAt x'
                  (dcpModifiedClosedLoop evalDrift evalInput case2V case2H id id
                    (fun y ↦ -case2Wp y) (x' t) k)
                  (Icc (0 : ℝ) T) t) →
              EqOn x' x (Icc (0 : ℝ) T)) ∧
      (∀ k a b : ℝ, a ≤ b → ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
        ContinuousOn x (Icc a b) → x a ∈ Dynamics.safeSet case2H →
        (∀ t ∈ Ioo a b, x t ∈ case2Domain) →
        (∀ t ∈ Ioo a b,
          HasDerivAt x
            (dcpModifiedClosedLoop evalDrift evalInput case2V case2H id id
              (fun y ↦ -case2Wp y) (x t) k) t) →
        ∀ t ∈ Icc a b, x t ∈ Dynamics.safeSet case2H) :=
  eval_negWp_props case2_joint_hypotheses case2Wp_zero_orth case2EqPoint_props.2

end Case2

/-! ### Case 3: Concave Cassini Oval Obstacle with Non-Radial CLF -/

section Case3

/-- Domain $\mathcal{D}_3 = \mathbb{R}^2 \setminus \{(0, 3), (-2, 3), (2, 3)\}$ for Case 3. -/
def case3Domain : Set (EuclideanSpace ℝ (Fin 2)) := case2Domain
/-- Definitional unfolding of `case3Domain`. -/
theorem case3Domain_def : case3Domain = case2Domain := by rw [case3Domain]

/-- Non-radial control Lyapunov function $V_3(\mathbf{x}) = \frac{1}{2}(x_1^2 + 2x_2^2)$ for
Case 3. -/
noncomputable def case3V (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((x 0) ^ 2 + 2 * (x 1) ^ 2)
/-- Definitional unfolding of `case3V`. -/
theorem case3V_def : case3V = fun x ↦ (1 / 2 : ℝ) * ((x 0) ^ 2 + 2 * (x 1) ^ 2) := by
  funext x; rw [case3V]
/-- Pointwise evaluation of `case3V`. -/
@[simp] theorem case3V_apply (x : EuclideanSpace ℝ (Fin 2)) :
    case3V x = (1 / 2 : ℝ) * ((x 0) ^ 2 + 2 * (x 1) ^ 2) := by rw [case3V]

/-- Cassini oval control barrier function for Case 3 (identical to `case2H`). -/
noncomputable def case3H (x : EuclideanSpace ℝ (Fin 2)) : ℝ := case2H x
/-- Definitional unfolding of `case3H`. -/
theorem case3H_def : case3H = case2H := by funext x; rw [case3H]
/-- Pointwise evaluation of `case3H`. -/
@[simp] theorem case3H_apply (x : EuclideanSpace ℝ (Fin 2)) : case3H x = case2H x := by rw [case3H]

/-- Unit orthogonal perturbation vector $\mathbf{w}_{p,3}(\mathbf{x})$ for Case 3 (identical to
`case2Wp`). -/
noncomputable def case3Wp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := case2Wp x
/-- Definitional unfolding of `case3Wp`. -/
theorem case3Wp_def : case3Wp = case2Wp := by funext x; rw [case3Wp]
/-- Pointwise evaluation of `case3Wp`. -/
@[simp] theorem case3Wp_apply (x : EuclideanSpace ℝ (Fin 2)) : case3Wp x = case2Wp x := by
  rw [case3Wp]

/-- Exact undesired CBF-QP boundary equilibrium point $(0, 3 + \sqrt{41/100})$ for Case 3. -/
noncomputable def case3EqPoint : EuclideanSpace ℝ (Fin 2) := case2EqPoint
/-- Definitional unfolding of `case3EqPoint`. -/
theorem case3EqPoint_def : case3EqPoint = case2EqPoint := by rw [case3EqPoint]

/-- Joint verification of all CLF, regular CBF, Lipschitz regularity, zero-margin, perturbation,
local Lipschitz perturbation regularity, compact-boundary, and nominal stabilizing feedback
hypotheses for Evaluation Case 3. -/
theorem case3_joint_hypotheses :
    IsCLF evalDrift evalInput case3Domain case3V id ∧
      IsRegularCBFOn evalDrift evalInput case3Domain case3H id ∧
      IsDcpLipschitzRegular case3Domain case3V case3H id id ∧
      (∀ x ∈ clfNullMarginSet evalDrift case3V id case3Domain,
        ODE.lieDerivMap evalInput case3V x ≠ 0) ∧
      (∀ x ∈ case3Domain \ {0}, ODE.lieDerivMap evalInput case3H x (case3Wp x) = 0 ∧
        evalInput x (case3Wp x) ≠ 0 ∧ ‖case3Wp x‖ = 1) ∧
      LocallyLipschitzOn (case3Domain \ {0}) case3Wp ∧
      IsCompact (frontier (Dynamics.safeSet case3H)) ∧
      (∀ x ∈ case3Domain \ {0},
        evalNominalControl x ∈ clfInputSet evalDrift evalInput case3V id x) ∧
      LocallyLipschitzOn case3Domain evalNominalControl := by
  have hr2 : ContDiff ℝ 1 (fun y : E2 ↦ (y 0) ^ 2 + (y 1 - 3) ^ 2) :=
    ((proj_contDiff 0).pow 2).add (((proj_contDiff 1).sub contDiff_const).pow 2)
  have hp0 : ContDiff ℝ 1 (fun y : E2 ↦ 4 * y 0 * ((y 0) ^ 2 + (y 1 - 3) ^ 2 - 4)) :=
    (contDiff_const.mul (proj_contDiff 0)).mul (hr2.sub contDiff_const)
  have hp1 : ContDiff ℝ 1 (fun y : E2 ↦ 4 * (y 1 - 3) * ((y 0) ^ 2 + (y 1 - 3) ^ 2 + 4)) :=
    (contDiff_const.mul ((proj_contDiff 1).sub contDiff_const)).mul (hr2.add contDiff_const)
  obtain ⟨_, hReg2, _, _, hwp2, hwp_lip2, hcomp2, _, _⟩ := case2_joint_hypotheses
  obtain ⟨hD_open, hD_conn, h0D, _⟩ := isCLF_iff.mp case2_joint_hypotheses.1
  obtain ⟨hsub2, hCBF2, hh02, _⟩ := isRegularCBFOn_iff.mp hReg2
  have hC1_h : ContDiff ℝ 1 case3H := by
    rw [case3H_def]; exact (isCBF_iff.mp hCBF2).1
  have hgrad3H : ∀ x, gradient case3H x = case2GradHVec x := fun x ↦ by
    rw [case3H_def, case2H_gradient]
  refine eval_joint_hypotheses_of_data (R := 10)
    (by rw [case3Domain_def]; exact hD_open) (by rw [case3Domain_def]; exact hD_conn)
    (by rw [case3Domain_def]; exact h0D) (b := 2) one_pos (by norm_num)
    (fun x ↦ by rw [case3V_apply, one_mul])
    (by rw [case3Domain_def, case3H_def]; exact hsub2) hC1_h
    (by rw [case3H_apply]; exact hh02) hgrad3H (contDiff_toLp2 hp0 hp1)
    (fun x hx h0 ↦ by
      rw [case3Domain_def] at hx
      have hc0 := congrArg (fun v : E2 ↦ v 0) h0; have hc1 := congrArg (fun v : E2 ↦ v 1) h0
      rw [case2GradHVec_zero, PiLp.zero_apply] at hc0
      rw [case2GradHVec_one, PiLp.zero_apply] at hc1; exact hx.2 (case2_crit_mem hc0 hc1))
    (fun x ↦ by rw [case3Wp_apply, case2Wp_apply]) (contDiff_toLp2 hp1.neg hp0)
    (fun x hx h0 ↦ by
      rw [case3Domain_def] at hx
      have hc0 := congrArg (fun v : E2 ↦ v 0) h0; have hc1 := congrArg (fun v : E2 ↦ v 1) h0
      rw [toLp_zero, PiLp.zero_apply] at hc0
      rw [toLp_one, PiLp.zero_apply] at hc1
      exact hx.2 (case2_crit_mem hc1 (neg_eq_zero.mp hc0)))
    (fun x ↦ by rw [fin2_inner, case2GradHVec_zero, case2GradHVec_one,
      toLp_zero, toLp_one]; ring)
    (fun x hx ↦ by
      rw [case3H_apply, case2H_apply] at hx
      have hsmall : (x 0 - 2) ^ 2 + (x 1 - 3) ^ 2 ≤ 5 ∨ (x 0 + 2) ^ 2 + (x 1 - 3) ^ 2 ≤ 5 := by
        by_contra hboth; push Not at hboth; nlinarith
      have hsq : ‖x‖ ^ 2 ≤ 100 := by
        rw [fin2_norm_sq]; rcases hsmall with h1 | h2
        · nlinarith [sq_nonneg (x 0 - 4), sq_nonneg (x 1 - 6)]
        · nlinarith [sq_nonneg (x 0 + 4), sq_nonneg (x 1 - 6)]
      nlinarith [norm_nonneg x])

/-- Closed-form CBF-QP existence and uniqueness on `case3Domain`
(`prop_cbfQp_unique_closed_form`). -/
theorem case3_cbfQp_unique_closed_form {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ case3Domain) :
    (∃! u : EuclideanSpace ℝ (Fin 2), Dynamics.IsSafetyFilterMinimizer
        (fun y v ↦ evalDrift y + evalInput y v) case3H 0 id evalNominalControl x u) ∧
      Dynamics.IsSafetyFilterMinimizer (fun y v ↦ evalDrift y + evalInput y v) case3H 0 id
        evalNominalControl x (cbfQpControl evalDrift evalInput case3H id evalNominalControl x) :=
  prop_cbfQp_unique_closed_form evalNominalControl case3_joint_hypotheses.2.1 hx

private lemma case3EqPoint_mem : case3EqPoint ∈ case3Domain \ {0} := by
  rw [case3EqPoint_def, case3Domain_def]; exact case2EqPoint_mem

private lemma case3EqPoint_props :
    (evalDrift case3EqPoint + evalInput case3EqPoint
        (cbfQpControl evalDrift evalInput case3H id evalNominalControl case3EqPoint) = 0) ∧
      (∀ k : ℝ, k ≠ 0 →
        dcpModifiedClosedLoop evalDrift evalInput case3V case3H id id case3Wp case3EqPoint k ≠ 0) :=
  by
  set s : ℝ := Real.sqrt (41 / 100)
  have hsq : s ^ 2 = 41 / 100 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  exact eval_yAxis_eq_props (a := 1) (by norm_num : (0 : ℝ) < 2) (3 + s) (4 * s * (s ^ 2 + 4))
    case3_joint_hypotheses (fun x ↦ by rw [case3V_apply, one_mul]) case3EqPoint_mem
    (by rw [case3EqPoint_def, case2EqPoint_def]) (by linarith) (by positivity)
    (by rw [case3H_apply, case3EqPoint_def, case2H_apply, case2EqPoint_def, toLp_zero, toLp_one]
        have hsimp : ((0 - 2) ^ 2 + (3 + s - 3) ^ 2) * ((0 + 2) ^ 2 + (3 + s - 3) ^ 2) =
            (4 + s ^ 2) ^ 2 := by ring
        rw [hsimp, hsq]; norm_num)
    (by rw [case3H_def, case2H_gradient, case3EqPoint_def]
        refine fin2_ext ?_ ?_
        · rw [case2GradHVec_zero, case2EqPoint_def, toLp_zero, toLp_zero]; ring
        · rw [case2GradHVec_one, case2EqPoint_def, toLp_zero, toLp_one, toLp_one]; ring)

/-- In Case 3, `case3EqPoint = (0, 3 + √(41/100))` lies in `case3Domain \ {0}` and is an undesired
boundary equilibrium of the closed-loop CBF-QP controller (via `prop_cbfQp_equilibria`). -/
theorem case3_cbfQp_equilibrium :
    case3EqPoint ∈ case3Domain \ {0} ∧ evalDrift case3EqPoint + evalInput case3EqPoint
      (cbfQpControl evalDrift evalInput case3H id evalNominalControl case3EqPoint) = 0 :=
  ⟨case3EqPoint_mem, case3EqPoint_props.1⟩

/-- Pointwise existence, uniqueness, and closed-form solution of the CLF-CBF-DCP complementarity
problem on `case3Domain \ {0}` (`thm_dcp_control_unique_closedForm`). -/
theorem case3_dcp_unique_closedForm (k : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ case3Domain \ {0}) :
    (∃! z : Fin 2 → ℝ, Complementarity.IsLCPSolution
        (dcpLcpMatrix evalInput case3V case3H (naiveWl evalInput case3V)
          (fun y ↦ modifiedWh evalInput case3H case3Wp y k) x)
        (dcpLcpOffset evalDrift case3V case3H id id x) z) ∧
      Complementarity.IsLCPSolution
        (dcpLcpMatrix evalInput case3V case3H (naiveWl evalInput case3V)
          (fun y ↦ modifiedWh evalInput case3H case3Wp y k) x)
        (dcpLcpOffset evalDrift case3V case3H id id x)
        ![dcpClosedFormUl evalDrift evalInput case3V id (naiveWl evalInput case3V) x,
          dcpClosedFormUh evalDrift evalInput case3H id (naiveWl evalInput case3V)
            (fun y ↦ modifiedWh evalInput case3H case3Wp y k) x
            (dcpClosedFormUl evalDrift evalInput case3V id (naiveWl evalInput case3V) x)] := by
  obtain ⟨hCLF, hReg, _, hE, hwp, _, _, _, _⟩ := case3_joint_hypotheses
  exact thm_dcp_control_unique_closedForm hCLF hE
    (fun _ _ hGne ↦ naiveWl_sign evalInput case3V hGne)
    (fun y hy ↦ by
      rw [lieDerivG_modifiedWh (hwp y hy).1]
      exact sq_pos_of_pos (norm_pos_iff.mpr (hReg.lieDerivGVec_ne_zero hy.1))) hx

private lemma case3Wp_zero_orth : ODE.lieDerivMap evalInput case3H 0 (case3Wp 0) = 0 := by
  rw [case3H_def, case3Wp_def]; exact case2Wp_zero_orth

/-- In Case 3, the modified CLF-CBF-DCP closed-loop system eliminates the undesired boundary
equilibrium `case3EqPoint = (0, 3 + √(41/100))` for every `k ≠ 0` while preserving the origin
equilibrium. -/
theorem case3_dcp_eliminates_equilibrium (k : ℝ) :
    (k ≠ 0 →
      dcpModifiedClosedLoop evalDrift evalInput case3V case3H id id case3Wp case3EqPoint k ≠ 0) ∧
      dcpModifiedClosedLoop evalDrift evalInput case3V case3H id id case3Wp 0 k = 0 :=
  ⟨case3EqPoint_props.2 k,
    dcpModifiedClosedLoop_zero case3_joint_hypotheses.1 case3_joint_hypotheses.2.1
      (evalDrift_apply 0) case3Wp_zero_orth⟩

/-- In Case 3, the modified CLF-CBF-DCP closed-loop system has no non-origin equilibria in
`interior (Dynamics.safeSet case3H)` (instantiating `prop_no_interior_equilibria`). -/
theorem case3_no_interior_equilibria (k : ℝ) :
    ∀ x ∈ interior (Dynamics.safeSet case3H) \ {0},
      dcpModifiedClosedLoop evalDrift evalInput case3V case3H id id case3Wp x k ≠ 0 :=
  prop_no_interior_equilibria case3_joint_hypotheses.1 case3_joint_hypotheses.2.1
    fun y hy ↦ (case3_joint_hypotheses.2.2.2.2.1 y hy).1

/-- In Case 3, both closed-form CLF-CBF-DCP control magnitudes with `naiveWl` and `modifiedWh` are
locally Lipschitz on `case3Domain \ {0}` for every `k : ℝ` (`thm_dcp_control_locallyLipschitz`). -/
theorem case3_dcp_locallyLipschitz (k : ℝ) :
    LocallyLipschitzOn (case3Domain \ {0})
      (dcpClosedFormUl evalDrift evalInput case3V id (naiveWl evalInput case3V)) ∧
    LocallyLipschitzOn (case3Domain \ {0})
      (fun x ↦ dcpClosedFormUh evalDrift evalInput case3H id (naiveWl evalInput case3V)
        (fun y ↦ modifiedWh evalInput case3H case3Wp y k) x
        (dcpClosedFormUl evalDrift evalInput case3V id (naiveWl evalInput case3V) x)) :=
  eval_dcp_locallyLipschitz k case3_joint_hypotheses

/-- In Case 3, every non-origin modified CLF-CBF-DCP equilibrium lies in `dcpResidualEquilibriaSet`
under the compact-frontier gain threshold (`prop_local_equilibria_of_compact_frontier`). -/
theorem case3_local_equilibria {k ν : ℝ} (hν : 0 < ν)
    (hk_empty : dcpActiveBoundarySet evalDrift evalInput case3V case3H id id case3Wp = ∅ → 0 < k)
    (hk : (dcpActiveBoundarySet evalDrift evalInput case3V case3H id id case3Wp).Nonempty →
      sSup ((fun y ↦ ‖dcpUnforcedField evalDrift evalInput case3V case3H id id y‖) ''
          dcpActiveBoundarySet evalDrift evalInput case3V case3H id id case3Wp) /
        (ν * sInf ((fun y ↦ ‖evalInput y (case3Wp y)‖) ''
          dcpActiveBoundarySet evalDrift evalInput case3V case3H id id case3Wp)) < k) :
    ∀ x ∈ case3Domain \ {0},
      dcpModifiedClosedLoop evalDrift evalInput case3V case3H id id case3Wp x k = 0 →
        x ∈ dcpResidualEquilibriaSet evalDrift evalInput case3V case3H id id case3Wp ν ∧
          -dcpUnforcedField evalDrift evalInput case3V case3H id id x =
            (dcpNaiveUh evalDrift evalInput case3V case3H id id x * k) •
              evalInput x (case3Wp x) := by
  exact eval_local_equilibria case3_joint_hypotheses hν hk_empty hk

/-- In Case 3, the modified CLF-CBF-DCP closed-loop ODE admits a unique local trajectory
starting from every `x₀ ∈ case3Domain \ {0}` and every gain `k : ℝ`
(`dcpModifiedClosedLoop_exists_unique_ode`). -/
theorem case3_dcp_exists_unique_ode (k : ℝ) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ case3Domain \ {0}) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ case3Domain \ {0} ∧
      ∃ T > 0, ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
        x 0 = x₀ ∧
        (∀ t ∈ Icc (0 : ℝ) T, x t ∈ U) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt x
            (dcpModifiedClosedLoop evalDrift evalInput case3V case3H id id case3Wp (x t) k)
            (Icc (0 : ℝ) T) t) ∧
        ∀ x' : ℝ → EuclideanSpace ℝ (Fin 2),
          x' 0 = x₀ → (∀ t ∈ Icc (0 : ℝ) T, x' t ∈ U) →
          (∀ t ∈ Icc (0 : ℝ) T,
            HasDerivWithinAt x'
              (dcpModifiedClosedLoop evalDrift evalInput case3V case3H id id case3Wp (x' t) k)
              (Icc (0 : ℝ) T) t) →
          EqOn x' x (Icc (0 : ℝ) T) := by
  obtain ⟨hCLF, hReg, hRegLip, hE, hwp, hwp_lip, _, _, _⟩ := case3_joint_hypotheses
  exact dcpModifiedClosedLoop_exists_unique_ode hCLF hReg evalDrift_locallyLipschitz
    evalInput_locallyLipschitz hRegLip hE (fun y hy ↦ (hwp y hy).1) hwp_lip k hx₀

/-- In Case 3, `Dynamics.safeSet case3H` is forward invariant along any modified CLF-CBF-DCP
closed-loop trajectory remaining in `case3Domain` on `(a, b)`
(`dcpModifiedClosedLoop_safeSet_forward_invariant`). -/
theorem case3_dcp_safeSet_forward_invariant (k : ℝ) {a b : ℝ} (hab : a ≤ b)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hxCont : ContinuousOn x (Icc a b))
    (hxa : x a ∈ Dynamics.safeSet case3H) (hxD : ∀ t ∈ Ioo a b, x t ∈ case3Domain)
    (hxDeriv : ∀ t ∈ Ioo a b,
      HasDerivAt x
        (dcpModifiedClosedLoop evalDrift evalInput case3V case3H id id case3Wp (x t) k) t) :
    ∀ t ∈ Icc a b, x t ∈ Dynamics.safeSet case3H := by
  obtain ⟨hCLF, hReg, _, _, hwp, _, _, _, _⟩ := case3_joint_hypotheses
  exact dcpModifiedClosedLoop_safeSet_forward_invariant hCLF hReg (evalDrift_apply 0)
    (fun y hy ↦ (hwp y hy).1) k hab hxCont hxa hxD hxDeriv

/-- In Case 3, the opposite-sign perturbation `fun x ↦ -case3Wp x` likewise satisfies
orthogonality, nonzero actuation, unit norm, local Lipschitz regularity on `case3Domain \ {0}`,
elimination of `case3EqPoint` for every `k ≠ 0`, preservation of the origin equilibrium, absence
of non-origin interior equilibria, local ODE existence/uniqueness, and safe-set forward
invariance. -/
theorem case3_negWp_props :
    (∀ x ∈ case3Domain \ {0},
      ODE.lieDerivMap evalInput case3H x (-case3Wp x) = 0 ∧
        evalInput x (-case3Wp x) ≠ 0 ∧ ‖-case3Wp x‖ = 1) ∧
      LocallyLipschitzOn (case3Domain \ {0}) (fun x ↦ -case3Wp x) ∧
      (∀ k : ℝ, k ≠ 0 →
        dcpModifiedClosedLoop evalDrift evalInput case3V case3H id id
          (fun y ↦ -case3Wp y) case3EqPoint k ≠ 0) ∧
      (∀ k : ℝ,
        dcpModifiedClosedLoop evalDrift evalInput case3V case3H id id
          (fun y ↦ -case3Wp y) 0 k = 0) ∧
      (∀ k : ℝ, ∀ x ∈ interior (Dynamics.safeSet case3H) \ {0},
        dcpModifiedClosedLoop evalDrift evalInput case3V case3H id id
          (fun y ↦ -case3Wp y) x k ≠ 0) ∧
      (∀ k : ℝ, ∀ x₀ ∈ case3Domain \ {0},
        ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ case3Domain \ {0} ∧
          ∃ T > 0, ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
            x 0 = x₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, x t ∈ U) ∧
            (∀ t ∈ Icc (0 : ℝ) T,
              HasDerivWithinAt x
                (dcpModifiedClosedLoop evalDrift evalInput case3V case3H id id
                  (fun y ↦ -case3Wp y) (x t) k)
                (Icc (0 : ℝ) T) t) ∧
            ∀ x' : ℝ → EuclideanSpace ℝ (Fin 2),
              x' 0 = x₀ → (∀ t ∈ Icc (0 : ℝ) T, x' t ∈ U) →
              (∀ t ∈ Icc (0 : ℝ) T,
                HasDerivWithinAt x'
                  (dcpModifiedClosedLoop evalDrift evalInput case3V case3H id id
                    (fun y ↦ -case3Wp y) (x' t) k)
                  (Icc (0 : ℝ) T) t) →
              EqOn x' x (Icc (0 : ℝ) T)) ∧
      (∀ k a b : ℝ, a ≤ b → ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
        ContinuousOn x (Icc a b) → x a ∈ Dynamics.safeSet case3H →
        (∀ t ∈ Ioo a b, x t ∈ case3Domain) →
        (∀ t ∈ Ioo a b,
          HasDerivAt x
            (dcpModifiedClosedLoop evalDrift evalInput case3V case3H id id
              (fun y ↦ -case3Wp y) (x t) k) t) →
        ∀ t ∈ Icc a b, x t ∈ Dynamics.safeSet case3H) :=
  eval_negWp_props case3_joint_hypotheses case3Wp_zero_orth case3EqPoint_props.2

end Case3

end Papers.arxiv_2210_01978
