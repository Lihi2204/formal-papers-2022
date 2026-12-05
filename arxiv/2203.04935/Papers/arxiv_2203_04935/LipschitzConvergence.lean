module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mirzaei, Shahram ShahbazPanahi,
   Raviraj Adve, Navaneetha Gopal, "Deep Generative Models for Downlink Channel Estimation in
   FDD Massive MIMO Systems", arXiv:2203.04935 (v1), https://arxiv.org/abs/2203.04935, DOI:
   https://doi.org/10.1109/TSP.2022.3163671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.NumericalAnalysis.NeuralNetwork.Backpropagation
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2203_04935.ChannelGradLipschitz

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Latent Objective Smoothness, Counterexamples, `tanh` Neural Networks, and Convergence

Formalizes §5.1, §6.2.1, and Appendix B (`arXiv:2203.04935v1`): `uplinkLatentObj`,
`uplinkLatentGrad`, repaired Lemma 1 (`hasLipschitzGrad_uplinkLatentObj`), counterexamples,
`C^{1,1}` `Real.tanh` `ANNChain`s (`[8, 10, 12, 14, 15]` witness), and `gdSeq` convergence.
All results use only standard Lean axioms.
-/

noncomputable section
namespace Papers.arxiv_2203_04935
public section
open scoped NNReal RealInnerProductSpace

private theorem le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith
private theorem norm_eq_of_sq {E : Type*} [NormedAddCommGroup E] {x : E} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖x‖ ^ 2 = r ^ 2) : ‖x‖ = r := by nlinarith [norm_nonneg x]
private theorem abs_coord_le_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
private theorem latent_fst_le {d L : ℕ} (p : LatentParam d L) : ‖p.fst‖ ≤ ‖p‖ :=
  le_of_sq (norm_nonneg _) (by rw [norm_sq_latentParam]; linarith [sq_nonneg ‖p.snd‖])
private theorem latent_snd_le {d L : ℕ} (p : LatentParam d L) : ‖p.snd‖ ≤ ‖p‖ :=
  le_of_sq (norm_nonneg _) (by rw [norm_sq_latentParam]; linarith [sq_nonneg ‖p.fst‖])
private theorem norm_sub_le_of_norm_fderiv_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {B : ℝ}
    (hd : Differentiable ℝ f) (hbd : ∀ z, ‖fderiv ℝ f z‖ ≤ B) (x y : E) : ‖f x - f y‖ ≤
    B * ‖x - y‖ := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hd z) (fun z _ ↦ hbd z)
  convex_univ (Set.mem_univ y) (Set.mem_univ x)
private theorem abs_tanh_lt_one_aux (t : ℝ) : |Real.tanh t| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh t, Real.tanh_lt_one t⟩
private theorem abs_deriv_tanh_le_one_aux (t : ℝ) : |deriv Real.tanh t| ≤ 1 := by
  rw [Real.deriv_tanh, abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith [Real.one_le_cosh t]) (by positivity)
private theorem abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦
    (Real.hasDerivAt_tanh u).differentiableAt) (fun u _ ↦ (Real.norm_eq_abs _).trans_le
      (abs_deriv_tanh_le_one_aux u)) convex_univ (Set.mem_univ y) (Set.mem_univ x)
private theorem not_diffAt_of_left_right_deriv {f : ℝ → ℝ} {a b : ℝ}
    (ha : HasDerivWithinAt f a (Set.Ici 0) 0) (hb : HasDerivWithinAt f b (Set.Iic 0) 0)
    (hab : a ≠ b) : ¬ DifferentiableAt ℝ f 0 := fun h ↦ hab <| by
  rw [← ha.derivWithin (uniqueDiffWithinAt_Ici 0), ← hb.derivWithin (uniqueDiffWithinAt_Iic 0),
    h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0),
    h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)]
private theorem sum_fin1_coe {β : Type*} [AddCommMonoid β]
    (f : ↥(Finset.univ : Finset (Fin 1)) → β) : (∑ k, f k) = f ⟨0, Finset.mem_univ 0⟩ :=
  Fintype.sum_eq_single ⟨0, by simp⟩ fun k hk ↦ absurd (Subtype.ext (Fin.eq_zero k.1)) hk
private def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous { toFun := (· i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ by rw [one_mul]; exact PiLp.norm_apply_le v i
private theorem coordCLM_apply {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    coordCLM i v = v i := rfl

/-! ### 1. Latent-Space Objective and Exact Chain-Rule Gradient -/

/-- Latent-space uplink least-squares objective `ℓ(z, φ) = J_up(G(z), φ)`. -/
def uplinkLatentObj {d L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (G : EuclideanSpace ℝ (Fin d) → FreqIndepParam L) (p : LatentParam d L) : ℝ :=
  uplinkLSObjective K_up dBar B lam s y (WithLp.toLp 2 (G p.fst, p.snd))
/-- Definitional unfolding of `uplinkLatentObj`. -/
theorem uplinkLatentObj_def {d L M K : ℕ} (K_up : Finset (Fin K)) :
    (uplinkLatentObj (d := d) (L := L) (M := M) K_up) = fun dBar B lam s y G p ↦
      uplinkLSObjective K_up dBar B lam s y (WithLp.toLp 2 (G p.fst, p.snd)) := by rfl

/-- Exact chain-rule gradient `(Df(z)^* ∇_x J_up, ∇_φ J_up)` of `uplinkLatentObj`. -/
def uplinkLatentGrad {d L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (G : EuclideanSpace ℝ (Fin d) → FreqIndepParam L) (p : LatentParam d L) : LatentParam d L :=
  let gxp := uplinkLSGrad K_up dBar B lam s y (WithLp.toLp 2 (G p.fst, p.snd))
  WithLp.toLp 2 ((fderiv ℝ G p.fst).adjoint gxp.fst, gxp.snd)
/-- Definitional unfolding of `uplinkLatentGrad`. -/
theorem uplinkLatentGrad_def {d L M K : ℕ} (K_up : Finset (Fin K)) :
    (uplinkLatentGrad (d := d) (L := L) (M := M) K_up) = fun dBar B lam s y G p ↦
      let gxp := uplinkLSGrad K_up dBar B lam s y (WithLp.toLp 2 (G p.fst, p.snd))
      WithLp.toLp 2 ((fderiv ℝ G p.fst).adjoint gxp.fst, gxp.snd) := by rfl

section LatentObjAPI
variable {d L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ) (lam : Fin K → ℝ)
  (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
  (G : EuclideanSpace ℝ (Fin d) → FreqIndepParam L)

/-- Evaluation of `uplinkLatentObj`. -/
@[simp, grind =] theorem uplinkLatentObj_apply (p : LatentParam d L) :
    uplinkLatentObj K_up dBar B lam s y G p =
      uplinkLSObjective K_up dBar B lam s y (WithLp.toLp 2 (G p.fst, p.snd)) := by rfl
/-- The latent-space uplink objective is nonnegative. -/
theorem uplinkLatentObj_nonneg (p : LatentParam d L) :
    0 ≤ uplinkLatentObj K_up dBar B lam s y G p := uplinkLSObjective_nonneg K_up dBar B lam s y _
/-- Evaluation of `uplinkLatentGrad`. -/
@[simp, grind =] theorem uplinkLatentGrad_apply (p : LatentParam d L) :
    uplinkLatentGrad K_up dBar B lam s y G p =
      let gxp := uplinkLSGrad K_up dBar B lam s y (WithLp.toLp 2 (G p.fst, p.snd))
      WithLp.toLp 2 ((fderiv ℝ G p.fst).adjoint gxp.fst, gxp.snd) := by rfl
/-- Exact Fréchet derivative of `uplinkLatentObj` when `G` is differentiable at `p.fst`. -/
theorem hasFDerivAt_uplinkLatentObj {p : LatentParam d L} (hG : DifferentiableAt ℝ G p.fst) :
    HasFDerivAt (uplinkLatentObj K_up dBar B lam s y G)
      (innerSL ℝ (uplinkLatentGrad K_up dBar B lam s y G p)) p := by
  let gxp := uplinkLSGrad K_up dBar B lam s y (WithLp.toLp 2 (G p.fst, p.snd))
  let eL := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin L))).toContinuousLinearMap
  refine ((hasGradientAt_uplinkLSObjective K_up dBar B lam s y _).hasFDerivAt.comp p <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.hasFDerivAt.comp p
      ((hG.hasFDerivAt.comp p ((ContinuousLinearMap.fst ℝ _ _).comp eL).hasFDerivAt).prodMk
        ((ContinuousLinearMap.snd ℝ _ _).comp eL).hasFDerivAt)).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    WithLp.prodContinuousLinearEquiv_apply, WithLp.prodContinuousLinearEquiv_symm_apply,
    WithLp.ofLp_fst, WithLp.ofLp_snd, InnerProductSpace.toDual_apply_apply,
    inner_uplinkParam, WithLp.toLp_fst, WithLp.toLp_snd, innerSL_apply_apply,
    uplinkLatentGrad_apply, inner_latentParam, eL]
  exact congrArg (· + ⟪gxp.snd, v.snd⟫) (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
/-- Exact real gradient of `uplinkLatentObj` when `G` is differentiable at `p.fst`. -/
theorem hasGradientAt_uplinkLatentObj {p : LatentParam d L} (hG : DifferentiableAt ℝ G p.fst) :
    HasGradientAt (uplinkLatentObj K_up dBar B lam s y G)
      (uplinkLatentGrad K_up dBar B lam s y G p) p :=
  hasGradientAt_iff_hasFDerivAt.mpr <| (hasFDerivAt_uplinkLatentObj K_up dBar B lam s y G
    hG).congr_fderiv (by ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply])
/-- Equality between Mathlib's `gradient` and `uplinkLatentGrad`. -/
theorem gradient_uplinkLatentObj_eq {p : LatentParam d L} (hG : DifferentiableAt ℝ G p.fst) :
    gradient (uplinkLatentObj K_up dBar B lam s y G) p =
      uplinkLatentGrad K_up dBar B lam s y G p :=
  (hasGradientAt_uplinkLatentObj K_up dBar B lam s y G hG).gradient
end LatentObjAPI

/-! ### 2. Repaired Lipschitz-Gradient Bound on `LatentParam d L` -/

/-- Explicit global Lipschitz constant of `uplinkLatentGrad` on `LatentParam d L`. -/
def uplinkLatentGradLipConst (L : ℕ) {M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (B_α lam_g L_g' : ℝ) : ℝ :=
  L_g' * uplinkLSGradBound (L := L) K_up dBar B lam s y (max B_α 0) +
    (max lam_g 0 + 1) ^ 2 * uplinkLSGradLipConst L K_up dBar B lam s y B_α
/-- Definitional unfolding of `uplinkLatentGradLipConst`. -/
theorem uplinkLatentGradLipConst_def (L : ℕ) {M K : ℕ} (K_up : Finset (Fin K)) :
    (uplinkLatentGradLipConst L (M := M) K_up) = fun dBar B lam s y B_α lam_g L_g' ↦
      L_g' * uplinkLSGradBound (L := L) K_up dBar B lam s y (max B_α 0) +
        (max lam_g 0 + 1) ^ 2 * uplinkLSGradLipConst L K_up dBar B lam s y B_α := by rfl
/-- Evaluation of `uplinkLatentGradLipConst`. -/
@[simp, grind =] theorem uplinkLatentGradLipConst_apply (L : ℕ) {M K : ℕ} (K_up : Finset (Fin K))
    (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (B_α lam_g L_g' : ℝ) :
    uplinkLatentGradLipConst L K_up dBar B lam s y B_α lam_g L_g' =
      L_g' * uplinkLSGradBound (L := L) K_up dBar B lam s y (max B_α 0) +
        (max lam_g 0 + 1) ^ 2 * uplinkLSGradLipConst L K_up dBar B lam s y B_α := by rfl
/-- `uplinkLatentGradLipConst` is nonnegative whenever `0 ≤ L_g'`. -/
theorem uplinkLatentGradLipConst_nonneg (L : ℕ) {M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (B_α lam_g L_g' : ℝ) (hL_g' : 0 ≤ L_g') :
    0 ≤ uplinkLatentGradLipConst L K_up dBar B lam s y B_α lam_g L_g' := by
  have := uplinkLSGradBound_nonneg (L := L) K_up dBar B lam s y (le_max_right B_α 0)
  have := uplinkLSGradLipConst_nonneg L K_up dBar B lam s y B_α
  rw [uplinkLatentGradLipConst_apply]; positivity

/-- Global Lipschitz bound for `uplinkLatentGrad` under `C^{1,1}` and gain-bound hypotheses on
`G`. -/
theorem norm_uplinkLatentGrad_sub_le {d L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (G : EuclideanSpace ℝ (Fin d) → FreqIndepParam L) {B_α lam_g L_g' : ℝ} (hL_g' : 0 ≤ L_g')
    (hGdiff : Differentiable ℝ G) (hGbd : ∀ z (l : Fin L), |(G z) 0 l| ≤ B_α)
    (hGdf : ∀ z, ‖fderiv ℝ G z‖ ≤ lam_g)
    (hGlip : ∀ z₁ z₂, ‖fderiv ℝ G z₁ - fderiv ℝ G z₂‖ ≤ L_g' * ‖z₁ - z₂‖)
    (p₁ p₂ : LatentParam d L) :
    ‖uplinkLatentGrad K_up dBar B lam s y G p₁ -
        uplinkLatentGrad K_up dBar B lam s y G p₂‖ ≤
      uplinkLatentGradLipConst L K_up dBar B lam s y B_α lam_g L_g' * ‖p₁ - p₂‖ := by
  let lam' := max lam_g 0; have hlam' : 0 ≤ lam' := le_max_right _ _
  let xp₁ : UplinkParam L := WithLp.toLp 2 (G p₁.fst, p₁.snd)
  let xp₂ : UplinkParam L := WithLp.toLp 2 (G p₂.fst, p₂.snd)
  let g₁ := uplinkLSGrad K_up dBar B lam s y xp₁; let g₂ := uplinkLSGrad K_up dBar B lam s y xp₂
  let T₁ := fderiv ℝ G p₁.fst; let T₂ := fderiv ℝ G p₂.fst
  have hpfst : ‖p₁.fst - p₂.fst‖ ≤ ‖p₁ - p₂‖ := WithLp.sub_fst p₁ p₂ ▸ latent_fst_le (p₁ - p₂)
  have hGdf' z : ‖fderiv ℝ G z‖ ≤ lam' := (hGdf z).trans (le_max_left _ _)
  have hxp : ‖xp₁ - xp₂‖ ≤ (lam' + 1) * ‖p₁ - p₂‖ := (norm_subvec_le xp₁ xp₂).trans <| by
    simp only [xp₁, xp₂, WithLp.toLp_fst, WithLp.toLp_snd]; linarith
      [(norm_sub_le_of_norm_fderiv_le hGdiff hGdf' p₁.fst p₂.fst).trans (mul_le_mul_of_nonneg_left
        hpfst hlam'), WithLp.sub_snd p₁ p₂ ▸ latent_snd_le (p₁ - p₂)]
  have hg₁ := (norm_fst_le g₁).trans <| norm_uplinkLSGrad_le K_up dBar B lam s y
    (le_max_right B_α 0) (xp := xp₁) fun l ↦ (hGbd p₁.fst l).trans (le_max_left _ _)
  have hLip := uplinkLSGradLipConst_nonneg L K_up dBar B lam s y B_α
  have hg_sub := (norm_uplinkLSGrad_sub_le_const K_up dBar B lam s y B_α xp₁ xp₂ (hGbd p₁.fst)
    (hGbd p₂.fst)).trans (mul_le_mul_of_nonneg_left hxp hLip)
  have hadj (T : EuclideanSpace ℝ (Fin d) →L[ℝ] FreqIndepParam L) v : ‖T.adjoint v‖ ≤ ‖T‖ * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])
  have hA := (hadj (T₁ - T₂) g₁.fst).trans <| mul_le_mul ((hGlip p₁.fst p₂.fst).trans
    (mul_le_mul_of_nonneg_left hpfst hL_g')) hg₁ (norm_nonneg _) (by positivity)
  have hB := (hadj T₂ (g₁.fst - g₂.fst)).trans <|
    mul_le_mul (hGdf' _) (norm_fst_le (g₁ - g₂)) (norm_nonneg _) hlam'
  have hfst : ‖T₁.adjoint g₁.fst - T₂.adjoint g₂.fst‖ ≤ ‖(T₁ - T₂).adjoint g₁.fst‖ +
      ‖T₂.adjoint (g₁.fst - g₂.fst)‖ := (norm_add_le _ _).trans_eq' (congrArg norm <| by
    rw [map_sub ContinuousLinearMap.adjoint T₁ T₂, sub_apply, map_sub, sub_add_sub_cancel])
  dsimp only [lam'] at hA hB hg_sub
  rw [uplinkLatentGrad_apply, uplinkLatentGrad_apply, uplinkLatentGradLipConst_apply]
  refine (norm_subvec_le _ _).trans <| by
    change ‖T₁.adjoint g₁.fst - T₂.adjoint g₂.fst‖ + ‖g₁.snd - g₂.snd‖ ≤ _
    nlinarith [WithLp.sub_snd g₁ g₂ ▸ norm_snd_le (g₁ - g₂), hLip]

/-- Global `TauCeti.HasLipschitzGrad` guarantee for `uplinkLatentObj` under a `C^{1,1}`
gain-bounded generator `G`. -/
theorem hasLipschitzGrad_uplinkLatentObj {d L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (G : EuclideanSpace ℝ (Fin d) → FreqIndepParam L) {B_α lam_g L_g' : ℝ} (hL_g' : 0 ≤ L_g')
    (hGdiff : Differentiable ℝ G) (hGbd : ∀ z (l : Fin L), |(G z) 0 l| ≤ B_α)
    (hGdf : ∀ z, ‖fderiv ℝ G z‖ ≤ lam_g)
    (hGlip : ∀ z₁ z₂, ‖fderiv ℝ G z₁ - fderiv ℝ G z₂‖ ≤ L_g' * ‖z₁ - z₂‖) :
    TauCeti.HasLipschitzGrad (uplinkLatentGradLipConst L K_up dBar B lam s y B_α lam_g L_g')
      (uplinkLatentObj K_up dBar B lam s y G) (uplinkLatentGrad K_up dBar B lam s y G) :=
  ⟨uplinkLatentGradLipConst_nonneg L K_up dBar B lam s y B_α lam_g L_g' hL_g',
   fun p ↦ hasFDerivAt_uplinkLatentObj K_up dBar B lam s y G (hGdiff p.fst),
   norm_uplinkLatentGrad_sub_le K_up dBar B lam s y G hL_g' hGdiff hGbd hGdf hGlip⟩

/-! ### 3. Counterexamples to Unqualified Literal Claims -/

private abbrev unitY1 : ↥(Finset.univ : Finset (Fin 1)) → EuclideanSpace ℂ (Fin 1) :=
  fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
private abbrev e0_8 : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))

private theorem uplinkLSGrad_unit_eval (dBar B : ℝ) (lam : Fin 1 → ℝ) (α ψ : ℝ) :
    let x : FreqIndepParam 1 := WithLp.toLp 2 ![WithLp.toLp 2 fun _ ↦ α, 0, 0]
    let g := uplinkLSGrad (L := 1) (M := 1) (K := 1) Finset.univ dBar B lam (fun _ ↦ 1) unitY1
      (WithLp.toLp 2 (x, WithLp.toLp 2 fun _ ↦ ψ))
    (g.fst 0 0 = (2 * star ((α : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)) - 1) *
        Complex.exp (Complex.I * (ψ : ℂ))).re) ∧
    (g.snd 0 = (2 * star ((α : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)) - 1) *
        (Complex.I * (α : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))).re) := by
  intro x g; constructor <;>
    · dsimp only [g]; rw [uplinkLSGrad_apply, sum_fin1_coe, Fin.sum_univ_one]
      simp [antennaGrad_fst_zero_apply, antennaGrad_snd_apply, uplinkChannelEntry_apply,
        channelPhase_apply, uplinkChannelGrad_apply, x]

/-- Without a gain bound `|α_l| ≤ B_α`, `uplinkLSGrad` fails global Lipschitz continuity even for
`M = 1, K = 1, L = 1`. -/
theorem not_hasLipschitzGrad_uplink_unbounded_alpha (dBar B : ℝ) (lam : Fin 1 → ℝ) :
    ¬ ∃ C_ℓ : ℝ, TauCeti.HasLipschitzGrad C_ℓ
      (uplinkLSObjective (L := 1) (M := 1) (K := 1) Finset.univ dBar B lam (fun _ ↦ 1)
        (fun _ ↦ WithLp.toLp 2 fun _ ↦ 1))
      (uplinkLSGrad (L := 1) (M := 1) (K := 1) Finset.univ dBar B lam (fun _ ↦ 1)
        (fun _ ↦ WithLp.toLp 2 fun _ ↦ 1)) := by
  rintro ⟨C_ℓ, hC⟩; have hC0 : 0 ≤ C_ℓ := hC.nonneg; let α : ℝ := C_ℓ + 1
  let grad := uplinkLSGrad (L := 1) Finset.univ dBar B lam (fun _ ↦ 1) unitY1
  let xα : FreqIndepParam 1 := WithLp.toLp 2 ![WithLp.toLp 2 fun _ ↦ α, 0, 0]
  let xp₁ : UplinkParam 1 := WithLp.toLp 2 (xα, WithLp.toLp 2 fun _ ↦ Real.pi / 2)
  let xp₂ : UplinkParam 1 := WithLp.toLp 2 (xα, 0)
  have hdiff : ‖xp₁ - xp₂‖ = Real.pi / 2 := norm_eq_of_sq Real.pi_div_two_pos.le <| by
    rw [norm_sq_uplinkParam]; simp [xp₁, xp₂, EuclideanSpace.norm_sq_eq]
  have hsnd1 : (grad xp₁).snd 0 = 2 * α := ((uplinkLSGrad_unit_eval dBar B lam α
    (Real.pi / 2)).2).trans <| by simp [mul_comm Complex.I _, Complex.exp_mul_I]
  have hsnd2 : (grad xp₂).snd 0 = 0 := ((uplinkLSGrad_unit_eval dBar B lam α 0).2).trans (by simp)
  have hle2 : 2 * α ≤ ‖grad xp₁ - grad xp₂‖ := by
    simpa [hsnd1, hsnd2, abs_of_nonneg (by positivity : 0 ≤ 2 * α)] using
      (abs_coord_le_norm (grad xp₁ - grad xp₂).snd 0).trans (norm_snd_le _)
  nlinarith [hle2.trans ((hC.lipschitz xp₁ xp₂).trans_eq (by rw [hdiff])), Real.pi_lt_four]

/-- Linear conversion `EuclideanSpace ℝ (Fin (3 * L)) →L[ℝ] FreqIndepParam L`. -/
def vecToFreqIndepCLM (L : ℕ) : EuclideanSpace ℝ (Fin (3 * L)) →L[ℝ] FreqIndepParam L :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 ![WithLp.toLp 2 fun l : Fin L ↦ v ⟨l.1, by omega⟩,
        WithLp.toLp 2 fun l : Fin L ↦ v ⟨L + l.1, by omega⟩,
        WithLp.toLp 2 fun l : Fin L ↦ v ⟨2 * L + l.1, by omega⟩]
      map_add' := fun _ _ ↦ by ext i l; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i l; fin_cases i <;> rfl }
    1 fun v ↦ le_of_sq (by positivity) <| le_of_eq <| by
      rw [one_mul, norm_sq_freqIndepParam, EuclideanSpace.norm_sq_eq]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_sq_eq, paramAlpha_apply,
        paramTau_apply, paramTheta_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      rw [← Fintype.sum_equiv (finCongr (by ring : L + L + L = 3 * L)) _ (fun i ↦ v i ^ 2)
        fun _ ↦ rfl, Fin.sum_univ_add, Fin.sum_univ_add]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> exact Finset.sum_congr rfl fun i _
        ↦ congrArg (v · ^ 2) (Fin.ext <| by simp [two_mul, add_comm])
/-- Definitional unfolding of `vecToFreqIndepCLM`. -/
theorem vecToFreqIndepCLM_def (L : ℕ) :
    (vecToFreqIndepCLM L : EuclideanSpace ℝ (Fin (3 * L)) → FreqIndepParam L) =
      fun v ↦ WithLp.toLp 2 ![WithLp.toLp 2 fun l : Fin L ↦ v ⟨l.1, by omega⟩,
        WithLp.toLp 2 fun l : Fin L ↦ v ⟨L + l.1, by omega⟩,
        WithLp.toLp 2 fun l : Fin L ↦ v ⟨2 * L + l.1, by omega⟩] := by rfl
/-- Evaluation of the first block `α` of `vecToFreqIndepCLM`. -/
@[simp, grind =] theorem vecToFreqIndepCLM_zero (L : ℕ) (v : EuclideanSpace ℝ (Fin (3 * L)))
    (l : Fin L) : (vecToFreqIndepCLM L v) 0 l = v ⟨l.1, by omega⟩ := by rfl
/-- Evaluation of the second block `τ` of `vecToFreqIndepCLM`. -/
@[simp, grind =] theorem vecToFreqIndepCLM_one (L : ℕ) (v : EuclideanSpace ℝ (Fin (3 * L)))
    (l : Fin L) : (vecToFreqIndepCLM L v) 1 l = v ⟨L + l.1, by omega⟩ := by rfl
/-- Evaluation of the third block `θ` of `vecToFreqIndepCLM`. -/
@[simp, grind =] theorem vecToFreqIndepCLM_two (L : ℕ) (v : EuclideanSpace ℝ (Fin (3 * L)))
    (l : Fin L) : (vecToFreqIndepCLM L v) 2 l = v ⟨2 * L + l.1, by omega⟩ := by rfl
/-- The operator norm of `vecToFreqIndepCLM L` is at most `1`. -/
theorem norm_vecToFreqIndepCLM_le (L : ℕ) : ‖vecToFreqIndepCLM L‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Layerwise realization of a `NeuralNetwork.ANNChain` lifted to `EuclideanSpace`. -/
def annChainLayerwiseEuclid {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (c.realizeLayerwise σ x.ofLp)
/-- Definitional unfolding of `annChainLayerwiseEuclid`. -/
theorem annChainLayerwiseEuclid_def {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (σ : ℕ → ℝ → ℝ) :
    annChainLayerwiseEuclid c σ = fun x ↦ WithLp.toLp 2 (c.realizeLayerwise σ x.ofLp) := by rfl
/-- Evaluation of `annChainLayerwiseEuclid`. -/
@[simp, grind =] theorem annChainLayerwiseEuclid_apply {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (σ : ℕ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    annChainLayerwiseEuclid c σ x i = c.realizeLayerwise σ x.ofLp i := by rfl

/-- Activation schedule using Leaky ReLU (slope `0.2`) on hidden layers and `tanh` at output. -/
def leakyReluTanhAct (l : ℕ) : ℝ → ℝ := if l < 3 then Real.leakyRelu (1 / 5 : ℝ) else Real.tanh
/-- Definitional unfolding of `leakyReluTanhAct`. -/
theorem leakyReluTanhAct_def :
    leakyReluTanhAct = fun l ↦ if l < 3 then Real.leakyRelu (1 / 5 : ℝ) else Real.tanh := by rfl
/-- Evaluation of `leakyReluTanhAct`. -/
@[simp, grind =] theorem leakyReluTanhAct_apply (l : ℕ) :
    leakyReluTanhAct l = if l < 3 then Real.leakyRelu (1 / 5 : ℝ) else Real.tanh := by rfl

/-- Concrete four-layer `[8, 10, 12, 14, 15]` `ANNChain` with diagonal unit weights. -/
def leakyReluTanhChain : NeuralNetwork.ANNChain 8 15 :=
  let diag (m n : ℕ) : NeuralNetwork.AffineLayer m n :=
    ⟨Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0, 0⟩
  .cons (diag 8 10) (.cons (diag 10 12) (.cons (diag 12 14) (.single (diag 14 15))))
/-- Definitional unfolding of `leakyReluTanhChain`. -/
theorem leakyReluTanhChain_def :
    leakyReluTanhChain = let diag (m n : ℕ) : NeuralNetwork.AffineLayer m n :=
        ⟨Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0, 0⟩
      .cons (diag 8 10) (.cons (diag 10 12) (.cons (diag 12 14) (.single (diag 14 15)))) := by rfl
/-- The `[8, 10, 12, 14, 15]` dimension tuple of `leakyReluTanhChain`. -/
@[simp, grind =]
theorem leakyReluTanhChain_dims : leakyReluTanhChain.dims = [8, 10, 12, 14, 15] := by rfl

private theorem diagLayer_eval_single {m n : ℕ} [NeZero m] [NeZero n] (t : ℝ) :
    ({ weight := Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0,
       bias := 0 } : NeuralNetwork.AffineLayer m n).eval (Pi.single (0 : Fin m) t) =
      Pi.single (0 : Fin n) t := by
  ext i; simp only [NeuralNetwork.AffineLayer.eval_apply, Pi.zero_apply, add_zero, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (by simp)]
  by_cases hi : i = 0 <;> simp [hi]
private theorem multidimAct_single {n : ℕ} [NeZero n] (a : ℝ → ℝ) (ha : a 0 = 0) (t : ℝ) :
    NeuralNetwork.multidimAct a (Pi.single (0 : Fin n) t) = Pi.single (0 : Fin n) (a t) := by
  ext i; rw [NeuralNetwork.multidimAct_apply]; by_cases hi : i = 0 <;> simp [hi, ha]
private def leakyReluScalar3 (t : ℝ) : ℝ :=
  Real.tanh (Real.leakyRelu (1 / 5) (Real.leakyRelu (1 / 5) (Real.leakyRelu (1 / 5) t)))
private theorem leakyReluTanhEuclid_e0 (t : ℝ) :
    annChainLayerwiseEuclid leakyReluTanhChain leakyReluTanhAct (t • e0_8) =
      WithLp.toLp 2 (Pi.single 0 (leakyReluScalar3 t)) := by
  ext j; rw [annChainLayerwiseEuclid_apply, leakyReluTanhChain_def, show (t • e0_8).ofLp =
    Pi.single 0 t by ext k; simp [Pi.single_apply]]
  simp only [NeuralNetwork.ANNChain.realizeLayerwise_cons, leakyReluTanhAct_apply, Nat.zero_add,
    NeuralNetwork.ANNChain.realizeLayerwise_single, diagLayer_eval_single, Nat.reduceAdd,
    Nat.reduceLT, ↓reduceIte, multidimAct_single _ (Real.leakyRelu_zero _),
    multidimAct_single _ Real.tanh_zero]; rfl
private theorem hasDerivWithinAt_leakyReluScalar3 {c : ℝ} {s : Set ℝ} (h0 : (0 : ℝ) ∈ s)
    (hs : ∀ t ∈ s, leakyReluScalar3 t = Real.tanh (c * t)) :
    HasDerivWithinAt leakyReluScalar3 c s 0 :=
  (((Real.hasDerivAt_tanh (c * 0)).comp (0 : ℝ) ((hasDerivAt_id' 0).const_mul c)).congr_deriv
    (by simp)).hasDerivWithinAt.congr hs (hs 0 h0)
private theorem hasDerivWithinAt_leakyReluScalar3_Ici :
    HasDerivWithinAt leakyReluScalar3 1 (Set.Ici 0) 0 :=
  hasDerivWithinAt_leakyReluScalar3 le_rfl fun t ht ↦ by
    have h1 u (hu : 0 ≤ u) : Real.leakyRelu (1 / 5 : ℝ) u = u :=
      (Real.leakyRelu_def (1 / 5) u).trans (max_eq_left (by linarith))
    rw [leakyReluScalar3, h1 t ht, h1 t ht, h1 t ht, one_mul]
private theorem hasDerivWithinAt_leakyReluScalar3_Iic :
    HasDerivWithinAt leakyReluScalar3 (1 / 125 : ℝ) (Set.Iic 0) 0 :=
  hasDerivWithinAt_leakyReluScalar3 le_rfl fun t (ht : t ≤ 0) ↦ by
    have hs u (hu : u ≤ 0) : Real.leakyRelu (1 / 5 : ℝ) u = 1 / 5 * u :=
      (Real.leakyRelu_def _ _).trans (max_eq_right (by linarith))
    rw [leakyReluScalar3, hs t ht, hs (1 / 5 * t) (by linarith),
      hs (1 / 5 * (1 / 5 * t)) (by linarith)]; ring_nf

/-- The `[8, 10, 12, 14, 15]` LeakyReLU+tanh network fails differentiability at `0` due to the
kink of `Real.leakyRelu (1 / 5)` at `0`. -/
theorem not_differentiable_leakyRelu_tanh_net :
    ¬ Differentiable ℝ (annChainLayerwiseEuclid leakyReluTanhChain leakyReluTanhAct) := fun h ↦
  not_diffAt_of_left_right_deriv hasDerivWithinAt_leakyReluScalar3_Ici
    hasDerivWithinAt_leakyReluScalar3_Iic (by norm_num) <|
      (show (fun t ↦ (annChainLayerwiseEuclid leakyReluTanhChain leakyReluTanhAct (t • e0_8)) 0) =
        leakyReluScalar3 from funext fun t ↦ by rw [leakyReluTanhEuclid_e0]; simp) ▸
      (coordCLM 0).differentiableAt.comp 0 ((h _).comp 0 (differentiableAt_id.smul_const e0_8))

private theorem uplinkLSObjective_unit_single {L : ℕ} [NeZero L] (a : ℝ) :
    uplinkLSObjective (L := L) (M := 1) (K := 1) Finset.univ 1 1 (fun _ ↦ 1) (fun _ ↦ 1) unitY1
      (WithLp.toLp 2 (WithLp.toLp 2 ![WithLp.toLp 2 (Pi.single 0 a), 0, 0], 0)) =
      (1 - a) ^ 2 := by
  trans ‖(1 : ℂ) - (a : ℂ)‖ ^ 2
  · simp [uplinkLSObjective_apply, EuclideanSpace.norm_sq_eq, apply_ite Complex.ofReal]
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `uplinkLatentObj` composed with the `[8, 10, 12, 14, 15]` LeakyReLU+tanh generator cannot
satisfy `TauCeti.HasLipschitzGrad` for any Lipschitz constant or gradient field. -/
theorem not_hasLipschitzGrad_leakyRelu_tanh_uplink :
    ¬ ∃ (C_ℓ : ℝ) (g : LatentParam 8 5 → LatentParam 8 5),
      TauCeti.HasLipschitzGrad C_ℓ
        (uplinkLatentObj (d := 8) (L := 5) (M := 1) (K := 1) Finset.univ 1 1 (fun _ ↦ 1)
          (fun _ ↦ 1) (fun _ ↦ WithLp.toLp 2 fun _ ↦ 1)
          (vecToFreqIndepCLM 5 ∘ annChainLayerwiseEuclid leakyReluTanhChain leakyReluTanhAct))
        g := by
  rintro ⟨C_ℓ, g, hC⟩
  let G := vecToFreqIndepCLM 5 ∘ annChainLayerwiseEuclid leakyReluTanhChain leakyReluTanhAct
  let path : ℝ → LatentParam 8 5 := fun t ↦ t • WithLp.toLp 2 (e0_8, 0)
  have heq : (fun t ↦ uplinkLatentObj Finset.univ 1 1 (fun _ ↦ 1) (fun _ ↦ 1) unitY1 G
      (path t)) = fun t ↦ (1 - leakyReluScalar3 t) ^ 2 := funext fun t ↦ by
    have hGt : G (path t).fst =
        WithLp.toLp 2 ![WithLp.toLp 2 (Pi.single 0 (leakyReluScalar3 t)), 0, 0] := by
      dsimp only [G]; rw [Function.comp_apply, show (path t).fst = t • e0_8 from rfl,
        leakyReluTanhEuclid_e0 t, vecToFreqIndepCLM_def]
      ext i l; fin_cases i <;> fin_cases l <;> simp
    rw [uplinkLatentObj_apply, hGt, show (path t).snd = 0 by simp [path]]
    exact uplinkLSObjective_unit_single (L := 5) _
  have hd s d (h : HasDerivWithinAt leakyReluScalar3 d s 0) : HasDerivWithinAt (fun t ↦
      (1 - leakyReluScalar3 t) ^ 2) (-2 * d) s 0 := (((hasDerivWithinAt_const (0 : ℝ) s 1).sub
    h).pow 2).congr_deriv (by simp [leakyReluScalar3, Real.leakyRelu_zero, Real.tanh_zero])
  exact not_diffAt_of_left_right_deriv (hd _ _ hasDerivWithinAt_leakyReluScalar3_Ici)
    (hd _ _ hasDerivWithinAt_leakyReluScalar3_Iic) (by norm_num)
    (heq ▸ (hC.hasFDerivAt (path 0)).differentiableAt.comp 0 (differentiableAt_id.smul_const _))

private def c1Core (t : ℝ) : ℝ := t * Real.sqrt |t|
private def c1Scalar (t : ℝ) : ℝ := c1Core (Real.tanh t)
private def c1ScalarDeriv (t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Real.sqrt |Real.tanh t| * (1 - Real.tanh t ^ 2)
private theorem hasDerivAt_c1Core (t : ℝ) : HasDerivAt c1Core (3 / 2 * Real.sqrt |t|) t := by
  have hpos {u : ℝ} (hu : 0 < u) : HasDerivAt (fun s : ℝ ↦ s * Real.sqrt s) ((3 / 2 : ℝ) *
      Real.sqrt u) u := ((hasDerivAt_id u).mul (Real.hasDerivAt_sqrt hu.ne')).congr_deriv
    (by have := (Real.sqrt_pos.mpr hu).ne'; dsimp; field_simp; rw [Real.sq_sqrt hu.le]; ring)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (((hpos (neg_pos.mpr ht)).comp t (hasDerivAt_neg t)).neg.congr_deriv
      (by rw [abs_of_neg ht]; ring)).congr_of_eventuallyEq
      (by filter_upwards [eventually_lt_nhds ht] with s hs; simp [c1Core, abs_of_neg hs])
  · rw [abs_zero, Real.sqrt_zero, mul_zero, hasDerivAt_iff_tendsto]
    refine (((Real.continuous_sqrt.comp continuous_abs).continuousAt (x := 0)).tendsto.congr'
      (Filter.Eventually.of_forall fun x' ↦ ?_)).trans (by simp)
    by_cases hx : x' = 0; · simp [hx, c1Core]
    simp [c1Core, abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel_left₀ (abs_ne_zero.mpr hx)]
  · exact ((hpos ht).congr_deriv (by rw [abs_of_pos ht])).congr_of_eventuallyEq
      (by filter_upwards [eventually_gt_nhds ht] with s hs; simp [c1Core, abs_of_pos hs])
private theorem hasDerivAt_c1Scalar (t : ℝ) : HasDerivAt c1Scalar (c1ScalarDeriv t) t :=
  ((hasDerivAt_c1Core (Real.tanh t)).comp t (Real.hasDerivAt_tanh t)).congr_deriv
    (by simp [c1ScalarDeriv, Real.one_sub_tanh_sq])

/-- A globally `C¹`, gain-bounded (`|α| ≤ 1`), globally Lipschitz generator
`G : EuclideanSpace ℝ (Fin 1) → FreqIndepParam 1` need not yield a Lipschitz gradient for
`uplinkLatentObj` when `Df` is not Lipschitz. -/
theorem not_hasLipschitzGrad_of_C1_bounded_lip_generator :
    ∃ G : EuclideanSpace ℝ (Fin 1) → FreqIndepParam 1,
      ContDiff ℝ 1 G ∧ (∀ z (l : Fin 1), |(G z) 0 l| ≤ 1) ∧
      LipschitzWith (5 / 2 : ℝ≥0) G ∧ (∀ z, ‖fderiv ℝ G z‖ ≤ 5 / 2) ∧
      ¬ ∃ C_ℓ : ℝ, TauCeti.HasLipschitzGrad C_ℓ
        (uplinkLatentObj (d := 1) (L := 1) (M := 1) (K := 1) Finset.univ 1 1 (fun _ ↦ 1)
          (fun _ ↦ 1) (fun _ ↦ WithLp.toLp 2 fun _ ↦ 1) G)
        (uplinkLatentGrad (d := 1) (L := 1) (M := 1) (K := 1) Finset.univ 1 1 (fun _ ↦ 1)
          (fun _ ↦ 1) (fun _ ↦ WithLp.toLp 2 fun _ ↦ 1) G) := by
  let e_α : FreqIndepParam 1 := WithLp.toLp 2 ![WithLp.toLp 2 fun _ ↦ 1, 0, 0]
  have heα_norm : ‖e_α‖ = 1 := norm_eq_of_sq zero_le_one <| by
    rw [norm_sq_freqIndepParam]; simp [e_α, EuclideanSpace.norm_sq_eq]
  let G : EuclideanSpace ℝ (Fin 1) → FreqIndepParam 1 := fun z ↦ c1Scalar (z 0) • e_α
  have hGc1 : ContDiff ℝ 1 c1Scalar := contDiff_one_iff_deriv.mpr ⟨fun t ↦
    (hasDerivAt_c1Scalar t).differentiableAt, (funext fun t ↦ (hasDerivAt_c1Scalar t).deriv) ▸
      show Continuous fun t ↦ (3 / 2 : ℝ) * Real.sqrt |Real.tanh t| * (1 - Real.tanh t ^ 2) by
        fun_prop⟩
  have hGfderiv z : HasFDerivAt G (c1ScalarDeriv (z 0) • (coordCLM 0).smulRight e_α) z :=
    (((hasDerivAt_c1Scalar ((coordCLM 0) z)).comp_hasFDerivAt z
      (coordCLM 0).hasFDerivAt).smul_const e_α).congr_fderiv (by
        ext v; simp [ContinuousLinearMap.smulRight_apply, mul_smul, coordCLM_apply])
  have hGdf z : ‖fderiv ℝ G z‖ ≤ 5 / 2 := by
    have hth := (abs_tanh_lt_one_aux (z 0)).le
    have hd : |c1ScalarDeriv (z 0)| ≤ 5 / 2 := by
      rw [c1ScalarDeriv, abs_of_nonneg (by rw [Real.one_sub_tanh_sq]; positivity)]
      nlinarith [abs_le.mp hth, Real.sqrt_le_one.mpr hth, Real.sqrt_nonneg |Real.tanh (z 0)|]
    rw [(hGfderiv z).fderiv, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hd (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [ContinuousLinearMap.smulRight_apply, heα_norm, norm_smul, Real.norm_eq_abs,
        coordCLM_apply] using PiLp.norm_apply_le v 0)
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  refine ⟨G, (hGc1.comp (coordCLM (n := 1) 0).contDiff).smul contDiff_const, fun z _ ↦ by
    simpa [G, e_α, c1Scalar, c1Core, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using
      mul_le_mul (abs_tanh_lt_one_aux (z 0)).le (Real.sqrt_le_one.mpr
        (abs_tanh_lt_one_aux (z 0)).le) (Real.sqrt_nonneg _) zero_le_one,
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ (dist_eq_norm _ _).trans_le <|
      norm_sub_le_of_norm_fderiv_le (fun z ↦ (hGfderiv z).differentiableAt) hGdf z₁ z₂,
    hGdf, ?_⟩
  rintro ⟨C_ℓ, hC⟩; have hC0 : 0 ≤ C_ℓ := hC.nonneg
  let s : ℝ := 1 / (2 * (C_ℓ + 2)); let t : ℝ := s ^ 2
  have hs_pos : 0 < s := (by positivity); have ht_pos : 0 < t := pow_pos hs_pos 2
  have hs4 : s ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have ht_le : t ≤ 1 / 16 := by nlinarith
  let grad := uplinkLatentGrad (d := 1) (L := 1) (M := 1) (K := 1) Finset.univ 1 1 (fun _ ↦ 1)
    (fun _ ↦ 1) unitY1 G; let eZ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let p₁ : LatentParam 1 1 := WithLp.toLp 2 (t • eZ, 0)
  let p₂ : LatentParam 1 1 := WithLp.toLp 2 ((0 : ℝ) • eZ, 0)
  have hp_norm : ‖p₁ - p₂‖ = t := norm_eq_of_sq ht_pos.le <| by
    rw [norm_sq_latentParam]; simp [p₁, p₂, EuclideanSpace.norm_sq_eq, eZ]
  have hgrad_at (u : ℝ) : (grad (WithLp.toLp 2 (u • eZ, 0))).fst 0 =
      c1ScalarDeriv u * (2 * (c1Scalar u - 1)) := by
    have hx : G (u • eZ) = WithLp.toLp 2 ![WithLp.toLp 2 fun _ ↦ c1Scalar u, 0, 0] :=
      WithLp.ofLp_injective 2 <| by ext i l; fin_cases i <;> simp [G, eZ, e_α]
    change ((fderiv ℝ G (u • eZ)).adjoint _) 0 = _
    rw [show ∀ v : EuclideanSpace ℝ (Fin 1), v 0 = ⟪v, eZ⟫ from fun v ↦ by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, eZ],
      ContinuousLinearMap.adjoint_inner_left, (hGfderiv (u • eZ)).fderiv,
      show (u • eZ) 0 = u by simp [eZ], smul_apply, ContinuousLinearMap.smulRight_apply,
      show coordCLM 0 eZ = 1 from rfl, one_smul, inner_smul_right, inner_freqIndepParam]
    simp only [paramAlpha_apply, paramTau_apply, paramTheta_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, e_α, inner_zero_right, add_zero, WithLp.toLp_fst,
      WithLp.toLp_snd, hx, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp
  have hp2_grad : (grad p₂).fst 0 = 0 := by rw [hgrad_at 0]; simp [c1ScalarDeriv]
  have hth_le {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := (le_abs_self _).trans <| by
    simpa [abs_of_nonneg hx] using abs_tanh_sub_le x 0
  have hth_pos : 0 < Real.tanh t := Real.tanh_zero ▸ Real.tanh_strictMono ht_pos
  have hth_up : Real.tanh t ≤ 1 / 16 := (hth_le ht_pos.le).trans ht_le
  have hth_lo : (4 / 9 : ℝ) * t ≤ Real.tanh t := by
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun x ↦ 1 - Real.tanh x ^ 2)
      ht_pos Real.continuous_tanh.continuousOn fun x _ ↦
        (Real.hasDerivAt_tanh x).congr_deriv (Real.one_sub_tanh_sq x).symm
    rw [Real.tanh_zero, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hsl
    have hc2 : (4 / 9 : ℝ) ≤ 1 - Real.tanh c ^ 2 := by
      nlinarith [Real.tanh_zero ▸ Real.tanh_strictMono.monotone hc.1.le,
        (hth_le hc.1.le).trans (hc.2.le.trans ht_le)]
    nlinarith
  have hgt_le : c1Scalar t ≤ 1 / 2 := by
    rw [c1Scalar, c1Core, abs_of_pos hth_pos]; nlinarith [Real.sqrt_le_one.mpr (by linarith)]
  have hderiv_ge : s / 2 ≤ c1ScalarDeriv t := by
    rw [c1ScalarDeriv, abs_of_pos hth_pos]
    nlinarith [Real.le_sqrt_of_sq_le (by dsimp only [t]; nlinarith : ((2 / 3 : ℝ) * s) ^ 2 ≤
      Real.tanh t), show (3 / 4 : ℝ) ≤ 1 - Real.tanh t ^ 2 by nlinarith]
  have h2 := (abs_coord_le_norm (grad p₁ - grad p₂).fst 0).trans (latent_fst_le _)
  rw [WithLp.sub_fst, PiLp.sub_apply, hgrad_at t, hp2_grad, sub_zero] at h2
  have hlt : C_ℓ * s < 1 / 2 := by rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
  nlinarith [(hC.lipschitz p₁ p₂).trans_eq (by rw [hp_norm]),
    neg_le_abs (c1ScalarDeriv t * (2 * (c1Scalar t - 1)))]

/-- Counterexample refuting the literal Hessian-squared Taylor inequalities on `ℓ(z) = z^2 / 2`
with `C_ℓ = 1` and `z = 2`. -/
theorem not_taylor_hessian_eq_literal :
    let ℓ : ℝ → ℝ := fun z ↦ z ^ 2 / 2
    let C_ℓ : ℝ := 1; let z : ℝ := 2; let z' : ℝ := z - (1 / C_ℓ) * deriv ℓ z
    TauCeti.HasLipschitzGrad C_ℓ ℓ (deriv ℓ) ∧
      ¬ (ℓ z' ≤ ℓ z - (1 / C_ℓ) * (deriv ℓ z) ^ 2 +
          (1 / (2 * C_ℓ)) * (deriv (deriv ℓ) z) ^ 2) ∧
      ℓ z' ≠ ℓ z - (1 / (2 * C_ℓ)) * (deriv (deriv ℓ) z) ^ 2 := by
  intro ℓ C_ℓ z z'; have hd : deriv ℓ = id := funext fun x ↦ by simp [ℓ]
  refine ⟨hd ▸ by simpa [ℓ, C_ℓ, Real.norm_eq_abs, sq_abs] using
    (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)), ?_, ?_⟩ <;> simp [ℓ, C_ℓ, z, z', hd] <;>
    norm_num

/-! ### 4. Smooth `tanh` `[8, 10, 12, 14, 15]` Neural Network `C^{1,1}` Machinery and Witness -/

/-- Strict global unit bound `|tanh t| < 1`. -/
theorem abs_tanh_lt_one (t : ℝ) : |Real.tanh t| < 1 := abs_tanh_lt_one_aux t
/-- Global unit bound `|tanh t| ≤ 1`. -/
theorem abs_tanh_le_one (t : ℝ) : |Real.tanh t| ≤ 1 := (abs_tanh_lt_one t).le
/-- Global derivative bound `|deriv tanh t| ≤ 1`. -/
theorem abs_deriv_tanh_le_one (t : ℝ) : |deriv Real.tanh t| ≤ 1 := abs_deriv_tanh_le_one_aux t
/-- Global Lipschitz bound `|deriv tanh t₁ - deriv tanh t₂| ≤ 2 * |t₁ - t₂|`. -/
theorem abs_deriv_tanh_sub_le (t₁ t₂ : ℝ) :
    |deriv Real.tanh t₁ - deriv Real.tanh t₂| ≤ 2 * |t₁ - t₂| := by
  rw [Real.deriv_tanh, Real.deriv_tanh, ← Real.one_sub_tanh_sq, ← Real.one_sub_tanh_sq,
    show 1 - Real.tanh t₁ ^ 2 - (1 - Real.tanh t₂ ^ 2) = (Real.tanh t₂ - Real.tanh t₁) *
      (Real.tanh t₂ + Real.tanh t₁) by ring, abs_mul, mul_comm 2, abs_sub_comm t₁ t₂]
  exact mul_le_mul (abs_tanh_sub_le t₂ t₁) ((abs_add_le _ _).trans
    (by linarith [abs_tanh_le_one t₂, abs_tanh_le_one t₁])) (abs_nonneg _) (abs_nonneg _)

private def HasBoundedLipschitzFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B L : ℝ) (f : E → F) : Prop :=
  0 ≤ B ∧ 0 ≤ L ∧ Differentiable ℝ f ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ B) ∧
    (∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖)
private theorem comp_hasBoundedLipschitzFDeriv {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {B₁ L₁ B₂ L₂ : ℝ} {f₁ : E → F} {f₂ : F → G}
    (hf₁ : HasBoundedLipschitzFDeriv B₁ L₁ f₁) (hf₂ : HasBoundedLipschitzFDeriv B₂ L₂ f₂) :
    HasBoundedLipschitzFDeriv (B₂ * B₁) (L₂ * B₁ ^ 2 + B₂ * L₁) (f₂ ∘ f₁) := by
  rcases hf₁ with ⟨hB₁, _, hd₁, hbd₁, hlip₁⟩; rcases hf₂ with ⟨hB₂, hL₂, hd₂, hbd₂, hlip₂⟩
  refine ⟨mul_nonneg hB₂ hB₁, by positivity, hd₂.comp hd₁, fun x ↦ (fderiv_comp x (hd₂ _)
    (hd₁ _)).symm ▸ (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hbd₂ _) (hbd₁ _) (by positivity) hB₂), fun x₁ x₂ ↦ ?_⟩
  rw [fderiv_comp x₁ (hd₂ _) (hd₁ _), fderiv_comp x₂ (hd₂ _) (hd₁ _)]
  let T₁ := fderiv ℝ f₁ x₁; let T₁' := fderiv ℝ f₁ x₂
  let T₂ := fderiv ℝ f₂ (f₁ x₁); let T₂' := fderiv ℝ f₂ (f₁ x₂)
  rw [show T₂.comp T₁ - T₂'.comp T₁' = (T₂ - T₂').comp T₁ + T₂'.comp (T₁ - T₁') by ext v; simp]
  refine (norm_add_le _ _).trans <| (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    <| mul_le_mul ((hlip₂ _ _).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_norm_fderiv_le
      hd₁ hbd₁ x₁ x₂) hL₂)) (hbd₁ x₁) (norm_nonneg _) (by positivity))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      mul_le_mul (hbd₂ _) (hlip₁ x₁ x₂) (norm_nonneg _) hB₂)).trans_eq (by ring)
private def diagEuclidCLM {n : ℕ} (w : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 fun i ↦ w i * v i
     map_add' := fun _ _ ↦ by ext i; simp [mul_add]
     map_smul' := fun _ _ ↦ by ext i; simp; ring } :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).toContinuousLinearMap
private theorem opNorm_diagEuclidCLM_le {n : ℕ} (w : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ i : Fin n, |w i| ≤ M) : ‖diagEuclidCLM w‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ le_of_sq (by positivity) <| by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [diagEuclidCLM, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs] using
        mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (hw i)).1 (abs_le.mp (hw i)).2)
          (sq_nonneg _)
private theorem compMap_tanh_hasBoundedLipschitzFDeriv (n : ℕ) :
    HasBoundedLipschitzFDeriv 1 2 (EuclideanSpace.compMap Real.tanh :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  have hfderiv (x : EuclideanSpace ℝ (Fin n)) : HasFDerivAt (EuclideanSpace.compMap Real.tanh)
      (diagEuclidCLM (fun i ↦ deriv Real.tanh (x i))) x :=
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun i ↦
        (Real.hasDerivAt_tanh _).comp_hasFDerivAt x (coordCLM i).hasFDerivAt)).congr_fderiv
      (by ext v i; simp [diagEuclidCLM, Real.deriv_tanh, coordCLM_apply])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ext i; rfl)
  refine ⟨zero_le_one, by norm_num, fun x ↦ (hfderiv x).differentiableAt, fun x ↦
    (hfderiv x).fderiv ▸ opNorm_diagEuclidCLM_le _ zero_le_one (fun i ↦ abs_deriv_tanh_le_one _),
    fun x₁ x₂ ↦ ?_⟩
  rw [(hfderiv x₁).fderiv, (hfderiv x₂).fderiv, show diagEuclidCLM
      (fun i ↦ deriv Real.tanh (x₁ i)) - diagEuclidCLM (fun i ↦ deriv Real.tanh (x₂ i)) =
    diagEuclidCLM (fun i ↦ deriv Real.tanh (x₁ i) - deriv Real.tanh (x₂ i)) by
      ext v i; simp [diagEuclidCLM]; ring]
  exact opNorm_diagEuclidCLM_le _ (by positivity) fun i ↦ (abs_deriv_tanh_sub_le _ _).trans
    (mul_le_mul_of_nonneg_left (abs_coord_le_norm (x₁ - x₂) i) zero_le_two)
private def layerEuclid {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (L.eval x.ofLp)
private theorem tanhLayer_hasBoundedLipschitzFDeriv {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) :
    ∃ B K, HasBoundedLipschitzFDeriv B K (EuclideanSpace.compMap Real.tanh ∘ layerEuclid L) := by
  let W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ({ toFun := fun v ↦ WithLp.toLp 2 (L.weight.mulVec v.ofLp)
       map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
       map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul] } :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).toContinuousLinearMap
  have hf (x) : HasFDerivAt (layerEuclid L) W x := (W.hasFDerivAt.add_const
    (WithLp.toLp 2 L.bias)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      ext i; simp [layerEuclid, W, NeuralNetwork.AffineLayer.eval_apply])
  exact ⟨_, _, comp_hasBoundedLipschitzFDeriv ⟨norm_nonneg W, le_rfl,
    fun x ↦ (hf x).differentiableAt, fun x ↦ by rw [(hf x).fderiv],
    fun x₁ x₂ ↦ by simp [(hf x₁).fderiv, (hf x₂).fderiv]⟩
    (compMap_tanh_hasBoundedLipschitzFDeriv _)⟩
private theorem abs_annChain_realizeLayerwise_tanh_lt_one {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) (x : Fin m → ℝ) (i : Fin n) :
    |c.realizeLayerwise (fun _ ↦ Real.tanh) x i| < 1 := by induction c with
  | single _ => simp [abs_tanh_lt_one]
  | cons _ _ ih => simpa only [NeuralNetwork.ANNChain.realizeLayerwise_cons] using ih _ i

/-- Every layerwise `Real.tanh` realization of any `NeuralNetwork.ANNChain` is globally `C^{1,1}`
on Euclidean space and maps strictly into `(-1, 1)^n`. -/
theorem c11_annChain_realizeLayerwise_tanh {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    ∃ (lam_g L_g' : ℝ), 0 ≤ lam_g ∧ 0 ≤ L_g' ∧
      Differentiable ℝ (annChainLayerwiseEuclid c (fun _ ↦ Real.tanh)) ∧
      (∀ z (i : Fin n), |annChainLayerwiseEuclid c (fun _ ↦ Real.tanh) z i| < 1) ∧
      (∀ z, ‖fderiv ℝ (annChainLayerwiseEuclid c (fun _ ↦ Real.tanh)) z‖ ≤ lam_g) ∧
      (∀ z₁ z₂, ‖fderiv ℝ (annChainLayerwiseEuclid c (fun _ ↦ Real.tanh)) z₁ -
        fderiv ℝ (annChainLayerwiseEuclid c (fun _ ↦ Real.tanh)) z₂‖ ≤ L_g' * ‖z₁ - z₂‖) := by
  have hbound : ∀ {p q : ℕ} (ch : NeuralNetwork.ANNChain p q), ∃ B L,
      HasBoundedLipschitzFDeriv B L (annChainLayerwiseEuclid ch (fun _ ↦ Real.tanh)) :=
    fun ch ↦ by induction ch with
    | single L => exact (show annChainLayerwiseEuclid (.single L) (fun _ ↦ Real.tanh) =
        EuclideanSpace.compMap Real.tanh ∘ layerEuclid L by ext x i; rfl) ▸
      tanhLayer_hasBoundedLipschitzFDeriv L
    | cons head tail ih =>
      obtain ⟨_, _, hh⟩ := tanhLayer_hasBoundedLipschitzFDeriv head; obtain ⟨_, _, ht⟩ := ih
      exact (show annChainLayerwiseEuclid (.cons head tail) (fun _ ↦ Real.tanh) =
        annChainLayerwiseEuclid tail (fun _ ↦ Real.tanh) ∘ (EuclideanSpace.compMap Real.tanh ∘
          layerEuclid head) by ext x i; rfl) ▸ ⟨_, _, comp_hasBoundedLipschitzFDeriv hh ht⟩
  obtain ⟨B, L, hB, hL, hdiff, hbd, hlip⟩ := hbound c; exact ⟨B, L, hB, hL, hdiff,
    fun z i ↦ abs_annChain_realizeLayerwise_tanh_lt_one c z.ofLp i, hbd, hlip⟩

/-- `FreqIndepParam L` generator realized by a layerwise `Real.tanh` `ANNChain d (3 * L)`. -/
def annTanhGenerator {d L : ℕ} (c : NeuralNetwork.ANNChain d (3 * L))
    (z : EuclideanSpace ℝ (Fin d)) : FreqIndepParam L :=
  vecToFreqIndepCLM L (annChainLayerwiseEuclid c (fun _ ↦ Real.tanh) z)
/-- Definitional unfolding of `annTanhGenerator`. -/
theorem annTanhGenerator_def {d L : ℕ} (c : NeuralNetwork.ANNChain d (3 * L)) :
    annTanhGenerator c = fun z ↦
      vecToFreqIndepCLM L (annChainLayerwiseEuclid c (fun _ ↦ Real.tanh) z) := by rfl
/-- Evaluation of `annTanhGenerator`. -/
@[simp, grind =] theorem annTanhGenerator_apply {d L : ℕ} (c : NeuralNetwork.ANNChain d (3 * L))
    (z : EuclideanSpace ℝ (Fin d)) : annTanhGenerator c z =
      vecToFreqIndepCLM L (annChainLayerwiseEuclid c (fun _ ↦ Real.tanh) z) := by rfl

/-- Every `annTanhGenerator` satisfies all generator hypotheses of
`hasLipschitzGrad_uplinkLatentObj` with `B_α = 1`. -/
theorem c11_annTanhGenerator {d L : ℕ} (c : NeuralNetwork.ANNChain d (3 * L)) :
    ∃ (lam_g L_g' : ℝ), 0 ≤ lam_g ∧ 0 ≤ L_g' ∧ Differentiable ℝ (annTanhGenerator c) ∧
      (∀ z (l : Fin L), |(annTanhGenerator c z) 0 l| ≤ 1) ∧
      (∀ z, ‖fderiv ℝ (annTanhGenerator c) z‖ ≤ lam_g) ∧
      (∀ z₁ z₂, ‖fderiv ℝ (annTanhGenerator c) z₁ - fderiv ℝ (annTanhGenerator c) z₂‖ ≤
        L_g' * ‖z₁ - z₂‖) := by
  obtain ⟨_, _, hB, hLc, hdiff, hbd, hfn, hflip⟩ := c11_annChain_realizeLayerwise_tanh c
  obtain ⟨h1B, h0L, hd, hf, hl⟩ := comp_hasBoundedLipschitzFDeriv ⟨hB, hLc, hdiff, hfn, hflip⟩
    (⟨zero_le_one, le_rfl, (vecToFreqIndepCLM L).differentiable, fun _ ↦
      (vecToFreqIndepCLM L).hasFDerivAt.fderiv.symm ▸ norm_vecToFreqIndepCLM_le L,
      fun _ _ ↦ by simp⟩ : HasBoundedLipschitzFDeriv 1 0 (vecToFreqIndepCLM L))
  exact ⟨_, _, h1B, h0L, hd, fun z l ↦ by simpa only [annTanhGenerator_apply,
    vecToFreqIndepCLM_zero] using (hbd z ⟨l.1, by omega⟩).le, hf, hl⟩

private def posAffineLayer (m n : ℕ) : NeuralNetwork.AffineLayer m n where
  weight := Matrix.of fun i j ↦ (1 : ℝ) / ((i.1 + j.1 + 4 : ℕ) : ℝ)
  bias := fun i ↦ (1 : ℝ) / ((i.1 + 8 : ℕ) : ℝ)
private theorem posAffineLayer_weight_pos {m n : ℕ} (i : Fin n) (j : Fin m) :
    0 < (posAffineLayer m n).weight i j := by
  simp only [posAffineLayer, Matrix.of_apply]; positivity
private theorem posAffineLayer_ne_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (posAffineLayer m n).weight ≠ 0 ∧ (posAffineLayer m n).bias ≠ 0 :=
  ⟨fun h ↦ by have h0 := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hm⟩; simp [posAffineLayer] at h0,
   fun h ↦ by have h0 := congrFun h ⟨0, hn⟩; simp [posAffineLayer] at h0⟩
private theorem strictMono_tanh_annChain {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (hc : ∀ l < c.length, ∀ i j, 0 < (c.layerAt l).weight i j)
    (hpos : c.HasPosDims) {x y : Fin m → ℝ} (hxy : ∀ j, x j < y j) :
    ∀ i : Fin n, c.realizeLayerwise (fun _ ↦ Real.tanh) x i <
      c.realizeLayerwise (fun _ ↦ Real.tanh) y i := by
  have hstep {p q : ℕ} [NeZero p] (L : NeuralNetwork.AffineLayer p q)
      (hL : ∀ i j, 0 < L.weight i j) {u v : Fin p → ℝ} (huv : ∀ j, u j < v j) (i : Fin q) :
      Real.tanh (L.eval u i) < Real.tanh (L.eval v i) := Real.tanh_strictMono <| by
    simp only [NeuralNetwork.AffineLayer.eval_apply, add_lt_add_iff_right]
    exact Finset.sum_lt_sum (fun j _ ↦ (mul_lt_mul_of_pos_left (huv j) (hL i j)).le)
      ⟨0, Finset.mem_univ _, mul_lt_mul_of_pos_left (huv 0) (hL i 0)⟩
  induction c with
  | single L =>
    let _ : NeZero _ := ⟨(NeuralNetwork.ANNChain.inDim_pos_of_hasPosDims hpos).ne'⟩
    exact hstep L (hc 0 (by simp)) hxy
  | cons head tail ih =>
    have hcons := (NeuralNetwork.ANNChain.hasPosDims_cons head tail).mp hpos
    let _ : NeZero _ := ⟨hcons.1.ne'⟩; exact ih (fun l hl a b ↦ hc (l + 1)
      (by simpa using Nat.succ_lt_succ hl) a b) hcons.2 (hstep head (hc 0 (by simp)) hxy)

/-- Joint non-vacuity witness: a concrete nontrivial four-layer `[8, 10, 12, 14, 15]` `Real.tanh`
neural network generator paired with `M = 4, K = 16, L = 5` physical channel data satisfies
all hypotheses of `hasLipschitzGrad_uplinkLatentObj` simultaneously and yields
`TauCeti.HasLipschitzGrad`. -/
theorem exists_nontrivial_smooth_ann_uplink_witness :
    ∃ (c : NeuralNetwork.ANNChain 8 15) (lam_g L_g' : ℝ),
      c.dims = [8, 10, 12, 14, 15] ∧
      (∀ l < c.length, (c.layerAt l).weight ≠ 0 ∧ (c.layerAt l).bias ≠ 0) ∧
      annTanhGenerator (L := 5) c 0 ≠
        annTanhGenerator (L := 5) c (WithLp.toLp 2 fun _ ↦ 1) ∧
      0 ≤ lam_g ∧ 0 ≤ L_g' ∧
      Differentiable ℝ (annTanhGenerator (L := 5) c) ∧
      (∀ z (l : Fin 5), |(annTanhGenerator (L := 5) c z) 0 l| ≤ 1) ∧
      (∀ z, ‖fderiv ℝ (annTanhGenerator (L := 5) c) z‖ ≤ lam_g) ∧
      (∀ z₁ z₂,
        ‖fderiv ℝ (annTanhGenerator (L := 5) c) z₁ -
          fderiv ℝ (annTanhGenerator (L := 5) c) z₂‖ ≤ L_g' * ‖z₁ - z₂‖) ∧
      TauCeti.HasLipschitzGrad
        (uplinkLatentGradLipConst 5 (M := 4) (K := 16) Finset.univ (1 / 2) 20 (fun _ ↦ 1 / 8)
          (fun _ ↦ 1) (fun _ ↦ WithLp.toLp 2 fun _ ↦ 1) 1 lam_g L_g')
        (uplinkLatentObj (d := 8) (L := 5) (M := 4) (K := 16) Finset.univ (1 / 2) 20
          (fun _ ↦ 1 / 8) (fun _ ↦ 1) (fun _ ↦ WithLp.toLp 2 fun _ ↦ 1)
          (annTanhGenerator (L := 5) c))
        (uplinkLatentGrad (d := 8) (L := 5) (M := 4) (K := 16) Finset.univ (1 / 2) 20
          (fun _ ↦ 1 / 8) (fun _ ↦ 1) (fun _ ↦ WithLp.toLp 2 fun _ ↦ 1)
          (annTanhGenerator (L := 5) c)) := by
  let c : NeuralNetwork.ANNChain 8 15 := .cons (posAffineLayer 8 10)
    (.cons (posAffineLayer 10 12) (.cons (posAffineLayer 12 14) (.single (posAffineLayer 14 15))))
  obtain ⟨lam_g, L_g', hlam, hLg', hdiff, hbd, hfn, hflip⟩ := c11_annTanhGenerator (L := 5) c
  have hlen : c.length = 4 := rfl
  have hc_wpos : ∀ l < c.length, ∀ i j, 0 < (c.layerAt l).weight i j := by
    rintro (_ | _ | _ | _ | l) hl i j <;> first | exact posAffineLayer_weight_pos i j | omega
  have hc_wb : ∀ l < c.length, (c.layerAt l).weight ≠ 0 ∧ (c.layerAt l).bias ≠ 0 := by
    rintro (_ | _ | _ | _ | l) hl <;> first
      | (dsimp only [c]; exact posAffineLayer_ne_zero (by decide) (by decide)) | omega
  exact ⟨c, lam_g, L_g', rfl, hc_wb, fun heq ↦
    (strictMono_tanh_annChain c hc_wpos (by simp [c]) (x := 0) (y := fun _ ↦ (1 : ℝ))
      (fun _ ↦ zero_lt_one) 0).ne <| by
      simpa only [annTanhGenerator_apply, vecToFreqIndepCLM_zero, annChainLayerwiseEuclid_apply,
        WithLp.ofLp_zero, Fin.val_zero, Fin.zero_eta] using
        congrArg (fun x : FreqIndepParam 5 ↦ x 0 0) heq,
    hlam, hLg', hdiff, hbd, hfn, hflip,
    hasLipschitzGrad_uplinkLatentObj Finset.univ (1 / 2) 20 (fun _ ↦ 1 / 8) (fun _ ↦ 1)
      (fun _ ↦ WithLp.toLp 2 fun _ ↦ 1) (annTanhGenerator (L := 5) c) hLg' hdiff hbd hfn hflip⟩

/-! ### 5. Repaired Taylor Inequality, Descent Lemma, and Convergence -/

section GenericGD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single gradient-descent update `p - η • g p`. -/
def gdStep (g : E → E) (η : ℝ) (p : E) : E := p - η • g p
/-- Definitional unfolding of `gdStep`. -/
theorem gdStep_def (g : E → E) (η : ℝ) : gdStep g η = fun p ↦ p - η • g p := by rfl
/-- Evaluation of `gdStep`. -/
@[simp, grind =] theorem gdStep_apply (g : E → E) (η : ℝ) (p : E) :
    gdStep g η p = p - η • g p := by rfl
/-- Gradient-descent iterate sequence starting at `p₀` with constant step size `η`. -/
def gdSeq (g : E → E) (η : ℝ) (p₀ : E) : ℕ → E := Nat.rec p₀ (fun _ p ↦ gdStep g η p)
/-- Definitional unfolding of `gdSeq`. -/
theorem gdSeq_def (g : E → E) (η : ℝ) (p₀ : E) :
    gdSeq g η p₀ = Nat.rec p₀ (fun _ p ↦ gdStep g η p) := by rfl
/-- Base case `gdSeq g η p₀ 0 = p₀`. -/
@[simp, grind =] theorem gdSeq_zero (g : E → E) (η : ℝ) (p₀ : E) : gdSeq g η p₀ 0 = p₀ := by rfl
/-- Recursive step `gdSeq g η p₀ (i + 1) = gdStep g η (gdSeq g η p₀ i)`. -/
@[simp, grind =] theorem gdSeq_succ (g : E → E) (η : ℝ) (p₀ : E) (i : ℕ) :
    gdSeq g η p₀ (i + 1) = gdStep g η (gdSeq g η p₀ i) := by rfl
/-- Repaired Taylor descent inequality: `f(p - η g(p)) ≤ f(p) - η (1 - C_ℓ η / 2) ‖g(p)‖²`. -/
theorem descent_step_le {C_ℓ : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad C_ℓ f g) (η : ℝ) (p : E) :
    f (gdStep g η p) ≤ f p - η * (1 - C_ℓ * η / 2) * ‖g p‖ ^ 2 := by
  have hq := h.apply_le_add_inner_add_div_norm_sq p (gdStep g η p)
  rw [show gdStep g η p - p = -(η • g p) by rw [gdStep_apply]; abel, inner_neg_right,
    inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hq; linarith
/-- Sharp Taylor descent bound at step size `η = 1 / C_ℓ`. -/
theorem descent_step_repaired_half {C_ℓ : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad C_ℓ f g) (hC : 0 < C_ℓ) (p : E) :
    f (gdStep g (1 / C_ℓ) p) ≤ f p - (1 / (2 * C_ℓ)) * ‖g p‖ ^ 2 := by
  simpa only [show (1 / C_ℓ) * (1 - C_ℓ * (1 / C_ℓ) / 2) = 1 / (2 * C_ℓ) by
    have := hC.ne'; field_simp; ring] using descent_step_le h (1 / C_ℓ) p
/-- Sufficient-decrease monotonicity along `gdSeq` for `0 ≤ η` and `C_ℓ * η ≤ 2`. -/
theorem antitone_gdSeq {C_ℓ : ℝ} {f : E → ℝ} {g : E → E} (h : TauCeti.HasLipschitzGrad C_ℓ f g)
    {η : ℝ} (hη0 : 0 ≤ η) (hη2 : C_ℓ * η ≤ 2) (p₀ : E) :
    Antitone (fun i ↦ f (gdSeq g η p₀ i)) := antitone_nat_of_succ_le fun i ↦ by
  rw [gdSeq_succ]; nlinarith [descent_step_le h η (gdSeq g η p₀ i), mul_nonneg hη0
    (by linarith : 0 ≤ 1 - C_ℓ * η / 2), sq_nonneg ‖g (gdSeq g η p₀ i)‖]
/-- Objective value convergence along `gdSeq` when `f ≥ 0`, `0 ≤ η`, and `C_ℓ * η ≤ 2`. -/
theorem tendsto_gdSeq_of_nonneg {C_ℓ : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad C_ℓ f g) (hf : ∀ p, 0 ≤ f p) {η : ℝ} (hη0 : 0 ≤ η)
    (hη2 : C_ℓ * η ≤ 2) (p₀ : E) :
    ∃ f_lim ≥ 0, Filter.Tendsto (fun i ↦ f (gdSeq g η p₀ i)) Filter.atTop (nhds f_lim) :=
  ⟨⨅ i, f (gdSeq g η p₀ i), le_ciInf fun i ↦ hf _,
    tendsto_atTop_ciInf (antitone_gdSeq h hη0 hη2 p₀) ⟨0, by rintro _ ⟨i, rfl⟩; exact hf _⟩⟩
/-- Summability of squared gradient norms `∑ ‖g(p_i)‖²` along `gdSeq` for `0 < η`,
`C_ℓ * η < 2`, and `f ≥ 0`. -/
theorem summable_norm_grad_sq_gdSeq {C_ℓ : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad C_ℓ f g) (hf : ∀ p, 0 ≤ f p) {η : ℝ} (hη0 : 0 < η)
    (hη2 : C_ℓ * η < 2) (p₀ : E) : Summable (fun i ↦ ‖g (gdSeq g η p₀ i)‖ ^ 2) := by
  let c : ℝ := η * (1 - C_ℓ * η / 2); have hc : 0 < c := mul_pos hη0 (by linarith)
  refine summable_of_sum_range_le (c := f p₀ / c) (fun _ ↦ sq_nonneg _) fun N ↦
    (le_div_iff₀' hc).mpr (le_trans ?_ (sub_le_self _ (hf (gdSeq g η p₀ N))))
  rw [Finset.mul_sum, show f p₀ = f (gdSeq g η p₀ 0) from rfl,
    ← Finset.sum_range_sub' (fun i ↦ f (gdSeq g η p₀ i)) N]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [gdSeq_succ]; dsimp only [c]; linarith [descent_step_le h η (gdSeq g η p₀ i)]
/-- Gradient-norm stationarity convergence `‖g(p_i)‖ → 0` along `gdSeq` for `0 < η`,
`C_ℓ * η < 2`, and `f ≥ 0`. -/
theorem tendsto_norm_grad_gdSeq_zero {C_ℓ : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad C_ℓ f g) (hf : ∀ p, 0 ≤ f p) {η : ℝ} (hη0 : 0 < η)
    (hη2 : C_ℓ * η < 2) (p₀ : E) :
    Filter.Tendsto (fun i ↦ ‖g (gdSeq g η p₀ i)‖) Filter.atTop (nhds 0) := by
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt
    |>.tendsto.comp (summable_norm_grad_sq_gdSeq h hf hη0 hη2 p₀).tendsto_atTop_zero
end GenericGD

section UplinkLatentGD
variable {d L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ)
  (y : K_up → EuclideanSpace ℂ (Fin M)) (G : EuclideanSpace ℝ (Fin d) → FreqIndepParam L)
  {B_α lam_g L_g' : ℝ} (hL_g' : 0 ≤ L_g') (hGdiff : Differentiable ℝ G)
  (hGbd : ∀ z (l : Fin L), |(G z) 0 l| ≤ B_α) (hGdf : ∀ z, ‖fderiv ℝ G z‖ ≤ lam_g)
  (hGlip : ∀ z₁ z₂, ‖fderiv ℝ G z₁ - fderiv ℝ G z₂‖ ≤ L_g' * ‖z₁ - z₂‖)
include hL_g' hGdiff hGbd hGdf hGlip
/-- Monotone decrease of `uplinkLatentObj` along gradient descent on `LatentParam d L`. -/
theorem antitone_uplinkLatent_gdSeq {η : ℝ} (hη0 : 0 ≤ η)
    (hη2 : uplinkLatentGradLipConst L K_up dBar B lam s y B_α lam_g L_g' * η ≤ 2)
    (p₀ : LatentParam d L) : Antitone (fun i ↦ uplinkLatentObj K_up dBar B lam s y G
      (gdSeq (uplinkLatentGrad K_up dBar B lam s y G) η p₀ i)) :=
  antitone_gdSeq (hasLipschitzGrad_uplinkLatentObj _ _ _ _ _ _ _ hL_g' hGdiff hGbd hGdf hGlip)
    hη0 hη2 p₀
/-- Convergence of `uplinkLatentObj` along gradient descent to a nonnegative limit `f_lim ≥ 0`. -/
theorem tendsto_uplinkLatent_gdSeq {η : ℝ} (hη0 : 0 ≤ η)
    (hη2 : uplinkLatentGradLipConst L K_up dBar B lam s y B_α lam_g L_g' * η ≤ 2)
    (p₀ : LatentParam d L) : ∃ f_lim ≥ 0, Filter.Tendsto (fun i ↦ uplinkLatentObj K_up dBar B
      lam s y G (gdSeq (uplinkLatentGrad K_up dBar B lam s y G) η p₀ i))
      Filter.atTop (nhds f_lim) :=
  tendsto_gdSeq_of_nonneg (hasLipschitzGrad_uplinkLatentObj _ _ _ _ _ _ _ hL_g' hGdiff hGbd hGdf
    hGlip) (uplinkLatentObj_nonneg _ _ _ _ _ _ _) hη0 hη2 p₀
/-- Summability of squared latent-gradient norms along gradient descent on `uplinkLatentObj`. -/
theorem summable_norm_uplinkLatentGrad_sq_gdSeq {η : ℝ} (hη0 : 0 < η)
    (hη2 : uplinkLatentGradLipConst L K_up dBar B lam s y B_α lam_g L_g' * η < 2)
    (p₀ : LatentParam d L) : Summable (fun i ↦ ‖uplinkLatentGrad K_up dBar B lam s y G
      (gdSeq (uplinkLatentGrad K_up dBar B lam s y G) η p₀ i)‖ ^ 2) :=
  summable_norm_grad_sq_gdSeq (hasLipschitzGrad_uplinkLatentObj _ _ _ _ _ _ _ hL_g' hGdiff hGbd
    hGdf hGlip) (uplinkLatentObj_nonneg _ _ _ _ _ _ _) hη0 hη2 p₀
/-- Stationarity convergence `‖∇ℓ(z^{(i)}, φ^{(i)})‖ → 0` for `uplinkLatentObj`. -/
theorem tendsto_norm_uplinkLatentGrad_gdSeq_zero {η : ℝ} (hη0 : 0 < η)
    (hη2 : uplinkLatentGradLipConst L K_up dBar B lam s y B_α lam_g L_g' * η < 2)
    (p₀ : LatentParam d L) : Filter.Tendsto (fun i ↦ ‖uplinkLatentGrad K_up dBar B lam s y G
      (gdSeq (uplinkLatentGrad K_up dBar B lam s y G) η p₀ i)‖) Filter.atTop (nhds 0) :=
  tendsto_norm_grad_gdSeq_zero (hasLipschitzGrad_uplinkLatentObj _ _ _ _ _ _ _ hL_g' hGdiff hGbd
    hGdf hGlip) (uplinkLatentObj_nonneg _ _ _ _ _ _ _) hη0 hη2 p₀
end UplinkLatentGD
end
end Papers.arxiv_2203_04935
