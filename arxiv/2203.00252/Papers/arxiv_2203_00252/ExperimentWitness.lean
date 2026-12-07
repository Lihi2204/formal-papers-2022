module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v4), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00252.ExperimentValidation

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Joint Non-Vacuity and Iterate Convergence Witnesses (Section 8)

Concrete `n = 3, m = 3` joint non-vacuity and iterate-convergence witnesses for Xin Jiang and
Lieven Vandenberghe, *"Bregman three-operator splitting methods"* (`arXiv:2203.00252`):
* `experiment_joint_nonvacuity`: simultaneously instantiates `IsOptimalPair`, `IsSaddlePoint`,
  Euclidean PD3O (`IsBregmanPD3OSeq` + `bregmanPD3OSeq_ergodic_saddle_le`), entropic Bregman primal
  Condat–Vũ (`IsBregmanPrimalCVSeq` + simplex ergodic convergence), and the equality-constrained
  `z = 0` splitting formulation (`IsOptimalPair`, `IsSaddlePoint`, `IsBregmanDualCVSeq`, and the
  line-search exit inequality).
* `experiment_joint_iterate_convergence_witness`: concrete `n = 3, m = 3` iterate convergence and
  `O(1/k)` ergodic merit witness instantiating `unifiedBregmanCVSeq_tendsto_optimal` and
  `unifiedBregmanCVSeq_meritFun_ergodic_saddle_le` under `CondatVuStrictStepCond`.
-/

public section
noncomputable section

open Filter Set Topology
open TauCeti (IsDualNormPair fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 charIndicator halfNormSq proximalOp)
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2203_00252

section JointNonVacuity

private abbrev ExpE3 := EuclideanSpace ℝ (Fin 3)
private abbrev ExpE2 := EuclideanSpace ℝ (Fin 2)
private abbrev ExpSplitE := WithLp 2 (ExpE3 × ExpE2)

private def expSplitF : ExpSplitE → EReal := fun u ↦ expF 3 u.fst + expG 2 1 u.snd
private def expSplitG : ExpE2 → EReal := charIndicator {(0 : ExpE2)}
private def expSplitH (Cop : ExpE3 →L[ℝ] ExpE3) (b : ExpE3) : ExpSplitE → ℝ :=
  fun u ↦ expH Cop b u.fst
private def expSplitA : ExpSplitE →L[ℝ] ExpE2 :=
  (diffOp 3).comp (WithLp.fstL 2 ℝ ExpE3 ExpE2) - WithLp.sndL 2 ℝ ExpE3 ExpE2

private lemma id_norm_three : ‖ContinuousLinearMap.id ℝ ExpE3‖ = 1 := by
  have : Nontrivial ExpE3 :=
    ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by simpa using congrArg (fun x ↦ x 0) h⟩⟩
  exact ContinuousLinearMap.norm_id

private lemma toEuclideanLin_one_three :
    (Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ ExpE3 := by
  ext1 x; ext i; simp [LinearMap.coe_toContinuousLinearMap']

private lemma split_norm_sq {E1 E2 : Type*} [NormedAddCommGroup E1] [InnerProductSpace ℝ E1]
    [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] (u : WithLp 2 (E1 × E2)) :
    ‖u‖ ^ 2 = ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  change ⟪u.fst, u.fst⟫_ℝ + ⟪u.snd, u.snd⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma split_sub_norm_sq {E1 E2 : Type*} [NormedAddCommGroup E1] [InnerProductSpace ℝ E1]
    [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] (u v : WithLp 2 (E1 × E2)) :
    ‖u - v‖ ^ 2 = ‖u.fst - v.fst‖ ^ 2 + ‖u.snd - v.snd‖ ^ 2 :=
  split_norm_sq (u - v)

private lemma convex_simplexHyperplane (n : ℕ) : Convex ℝ (Convex.simplexHyperplane (Fin n)) := by
  intro x hx y hy a b _ _ hab
  rw [Convex.mem_simplexHyperplane_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx, hy, mul_one, hab]

private lemma halfNormSq_conv_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    (effDom (halfNormSq : E → EReal) = univ) ∧
      ConvexOn ℝ (effDom (halfNormSq : E → EReal)) (fun u ↦ ((halfNormSq : E → EReal) u).toReal) ∧
      (∀ u ∈ interior (effDom (halfNormSq : E → EReal)),
        DifferentiableAt ℝ (fun w ↦ ((halfNormSq : E → EReal) w).toReal) u) ∧
      (∀ u : E, gradient (fun w ↦ ((halfNormSq : E → EReal) w).toReal) u = u) := by
  have hdom : effDom (halfNormSq : E → EReal) = univ := by
    ext u; simp [mem_effDom_iff, VariationalAnalysis.halfNormSq_ne_top]
  have htoReal : (fun w : E ↦ ((halfNormSq : E → EReal) w).toReal) =
      fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    ext w; simp [VariationalAnalysis.toReal_halfNormSq, one_div]
  have hgrad : ∀ u : E, HasGradientAt (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) u u := fun u ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]; convert hasFDerivAt_half_norm_sq u using 1
    ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  refine ⟨hdom, ?_, fun u _ ↦ by rw [htoReal]; exact (hgrad u).differentiableAt,
    fun u ↦ by rw [htoReal]; exact (hgrad u).gradient⟩
  rw [hdom, htoReal]
  exact (convexOn_univ_iff_bregmanDivergence_nonneg (fun z ↦ (hgrad z).differentiableAt)).2
    fun u v ↦ by rw [bregmanDivergence_half_norm_sq]; positivity

private lemma projLinfBall_apply {k : ℕ} (lam : ℝ) (z : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    Optimization.projLinfBall lam z i = max (-lam) (min lam (z i)) :=
  Optimization.projBox_apply _ _ z i

private lemma splitProxF_of_factors {τ : ℝ} (hτ : 0 < τ) (y a : ExpSplitE) :
    IsBregmanProx halfNormSq (fun u ↦ (τ : EReal) * expSplitF u)
      y a (WithLp.toLp 2 (PDE.simplexHyperplaneProj (y.fst - a.fst),
        (y.snd - a.snd) - Optimization.projLinfBall τ (y.snd - a.snd))) := by
  let x₁ := PDE.simplexHyperplaneProj (y.fst - a.fst)
  let y₁ := (y.snd - a.snd) - Optimization.projLinfBall τ (y.snd - a.snd)
  have hx1 : IsBregmanProx halfNormSq (fun u ↦ (τ : EReal) * expF 3 u) y.fst a.fst x₁ :=
    (isBregmanProx_halfNormSq_expF_iff (by norm_num) hτ y.fst a.fst x₁).2 rfl
  have hg2_in := inGamma0_expG 2 (lam := 1) zero_le_one
  let σ₀ : ℝ≥0 := ⟨τ, hτ.le⟩
  have hσ₀ : 0 < σ₀ := NNReal.coe_pos.1 hτ
  have hy1 : IsBregmanProx halfNormSq (fun v ↦ (τ : EReal) * expG 2 1 v) y.snd a.snd y₁ := by
    have hm := VariationalAnalysis.moreau_decomposition_proximalOp
      (VariationalAnalysis.isProperPotential_iff.2 ⟨hg2_in.ne_bot, hg2_in.exists_ne_top⟩)
      hg2_in.convex_epigraph hg2_in.lowerSemicontinuous hσ₀ (y.snd - a.snd)
    rw [proximalOp_fenchelConjugate_expG zero_le_one (inv_pos.2 hσ₀)] at hm
    have hsc : ((σ₀ : ℝ) • Optimization.projLinfBall 1 ((σ₀⁻¹ : ℝ≥0) • (y.snd - a.snd))) =
        Optimization.projLinfBall τ (y.snd - a.snd) := by
      ext i; simp only [PiLp.smul_apply, smul_eq_mul]
      change τ * Optimization.projLinfBall 1 ((σ₀⁻¹ : ℝ≥0) • (y.snd - a.snd)) i =
        Optimization.projLinfBall τ (y.snd - a.snd) i
      rw [projLinfBall_apply, projLinfBall_apply]
      change τ * max (-1) (min 1 (τ⁻¹ * (y.snd - a.snd) i)) =
        max (-τ) (min τ ((y.snd - a.snd) i))
      rw [mul_max_of_nonneg _ _ hτ.le, mul_min_of_nonneg _ _ hτ.le, mul_neg, mul_one,
        ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
    have hy1_eq : y₁ = proximalOp (expG 2 1) σ₀ (y.snd - a.snd) := by
      change y.snd - a.snd =
        _ + ((σ₀ : ℝ) • Optimization.projLinfBall 1 ((σ₀⁻¹ : ℝ≥0) • (y.snd - a.snd))) at hm
      rw [hsc] at hm; exact (eq_sub_of_add_eq hm.symm).symm
    have hsmul := isBregmanProx_halfNormSq_smul_iff hg2_in hσ₀ y.snd (τ⁻¹ • a.snd) y₁
    rw [show (σ₀ : ℝ) = τ from rfl, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul] at hsmul
    exact hsmul.2 hy1_eq
  have hx1H : PDE.simplexHyperplaneProj (y.fst - a.fst) ∈ Convex.simplexHyperplane (Fin 3) :=
    PDE.simplexHyperplaneProj_mem _
  have hfst : (WithLp.toLp 2 (PDE.simplexHyperplaneProj (y.fst - a.fst), y₁)).fst =
      PDE.simplexHyperplaneProj (y.fst - a.fst) := rfl
  have hsnd : (WithLp.toLp 2 (PDE.simplexHyperplaneProj (y.fst - a.fst), y₁)).snd = y₁ := rfl
  have hdomE : effDom (halfNormSq : ExpSplitE → EReal) = univ := (halfNormSq_conv_diff).1
  rw [isBregmanProx_iff, hdomE, interior_univ]
  refine ⟨⟨mem_effDom_iff.2 (by
    dsimp only [expSplitF]
    rw [hfst, hsnd, expF_apply, VariationalAnalysis.charIndicator_of_mem hx1H, zero_add,
      expG_apply, ← EReal.coe_mul]; exact EReal.coe_ne_top _), mem_univ _⟩, fun u ⟨hu_dom, _⟩ ↦ ?_⟩
  have huH : u.fst ∈ Convex.simplexHyperplane (Fin 3) := by
    by_contra hnot; have htop := mem_effDom_iff.1 hu_dom
    dsimp only [expSplitF] at htop
    rw [expF_apply, VariationalAnalysis.charIndicator_of_notMem hnot, expG_apply,
      EReal.top_add_coe, EReal.coe_mul_top_of_pos hτ] at htop; exact htop rfl
  have hp1 := (isBregmanProx_iff.1 hx1).2 u.fst ⟨mem_effDom_iff.2 (by
    rw [expF_apply, VariationalAnalysis.charIndicator_of_mem huH,
      mul_zero]; exact EReal.coe_ne_top _),
    by rw [(halfNormSq_conv_diff (E := ExpE3)).1]; trivial⟩
  have hp2 := (isBregmanProx_iff.1 hy1).2 u.snd ⟨mem_effDom_iff.2 (by
    rw [expG_apply, ← EReal.coe_mul]; exact EReal.coe_ne_top _),
    by rw [(halfNormSq_conv_diff (E := ExpE2)).1]; trivial⟩
  dsimp only [expSplitF]
  rw [hfst, hsnd]; dsimp only [x₁, y₁] at hp1 hp2
  simp only [expF_apply, VariationalAnalysis.charIndicator_of_mem hx1H,
    VariationalAnalysis.charIndicator_of_mem huH, zero_add, expG_apply, ← EReal.coe_mul,
    EReal.toReal_coe, mul_zero, EReal.toReal_zero, bregmanDist_halfNormSq,
    WithLp.prod_inner_apply] at hp1 hp2 ⊢
  rw [split_sub_norm_sq _ y, split_sub_norm_sq u y, hfst, hsnd]
  change (τ * (1 * EuclideanSpace.l1Norm y₁) +
      (⟪a.fst, PDE.simplexHyperplaneProj (y.fst - a.fst)⟫_ℝ + ⟪a.snd, y₁⟫_ℝ)) +
      1 / 2 * (‖PDE.simplexHyperplaneProj (y.fst - a.fst) - y.fst‖ ^ 2 + ‖y₁ - y.snd‖ ^ 2) ≤
    (τ * (1 * EuclideanSpace.l1Norm u.snd) + (⟪a.fst, u.fst⟫_ℝ + ⟪a.snd, u.snd⟫_ℝ)) +
      1 / 2 * (‖u.fst - y.fst‖ ^ 2 + ‖u.snd - y.snd‖ ^ 2)
  linarith [hp1, hp2]

private lemma splitA_opNorm_sq_le : ‖expSplitA‖ ^ 2 ≤ 5 := by
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 5) fun u ↦ ?_) 2).trans
    (by rw [Real.sq_sqrt (by norm_num)])
  have htri : ‖expSplitA u‖ ≤ 2 * ‖u.fst‖ + ‖u.snd‖ := by
    change ‖diffOp 3 u.fst - u.snd‖ ≤ _
    linarith [norm_sub_le (diffOp 3 u.fst) u.snd, (diffOp 3).le_opNorm u.fst,
      mul_le_mul_of_nonneg_right (norm_diffOp_le_two 3) (norm_nonneg u.fst)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2; have hu_sq := split_norm_sq u
  have hsq : ‖expSplitA u‖ ^ 2 ≤ 5 * ‖u‖ ^ 2 := by nlinarith [sq_nonneg (‖u.fst‖ - 2 * ‖u.snd‖)]
  change ‖expSplitA u‖ ≤ Real.sqrt 5 * ‖u‖
  rw [← Real.sqrt_sq (norm_nonneg (expSplitA u)), ← Real.sqrt_sq (norm_nonneg u),
    ← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hsq

private lemma splitH_hasGradientAt (Cop : ExpE3 →L[ℝ] ExpE3) (b : ExpE3) (u : ExpSplitE) :
    HasGradientAt (expSplitH Cop b)
      (WithLp.toLp 2 (gradient (expH Cop b) u.fst, (0 : ExpE2))) u := by
  have hf1 := (hasGradientAt_expH Cop b u.fst).hasFDerivAt.comp u
    (WithLp.fstL 2 ℝ ExpE3 ExpE2).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]; refine hf1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  rw [WithLp.prod_inner_apply]
  change ⟪(ContinuousLinearMap.adjoint Cop) (Cop u.fst - b), v.fst⟫_ℝ =
    ⟪gradient (expH Cop b) u.fst, v.fst⟫_ℝ + ⟪(0 : ExpE2), v.snd⟫_ℝ
  rw [gradient_expH, inner_zero_left, add_zero]

private lemma splitF_bot_and_conv :
    (∀ u : ExpSplitE, expSplitF u ≠ ⊥) ∧
    Convex ℝ {p : ExpSplitE × ℝ | expSplitF p.1 ≤ (p.2 : EReal)} := by
  refine ⟨fun u ↦ ?_, fun ⟨u, r⟩ hu ⟨v, s⟩ hv a b ha hb hab ↦ ?_⟩
  · dsimp only [expSplitF]
    cases h1 : expF 3 u.fst with
    | bot => exact absurd h1 (expF_ne_bot 3 u.fst)
    | top => simp [expG_apply]
    | coe r => simp [expG_apply, ← EReal.coe_add]
  · have hmem_H : ∀ (w : ExpSplitE) (t : ℝ),
        expSplitF w ≤ (t : EReal) → w.fst ∈ Convex.simplexHyperplane (Fin 3) :=
      fun w t hw ↦ by
        by_contra hnot
        have htop : expSplitF w = ⊤ := by
          simp [expSplitF, expF_apply, VariationalAnalysis.charIndicator_of_notMem hnot, expG_apply]
        exact (EReal.coe_ne_top t) (top_le_iff.1 (htop ▸ hw))
    have huH := hmem_H u r hu; have hvH := hmem_H v s hv
    have hmem : (a • u + b • v).fst ∈ Convex.simplexHyperplane (Fin 3) :=
      (convex_simplexHyperplane 3) huH hvH ha hb hab
    change expSplitF u ≤ (r : EReal) at hu
    change expSplitF v ≤ (s : EReal) at hv
    change expSplitF (a • u + b • v) ≤ (a * r + b * s : ℝ)
    simp only [expSplitF, expF_apply, VariationalAnalysis.charIndicator_of_mem hmem,
      VariationalAnalysis.charIndicator_of_mem huH, VariationalAnalysis.charIndicator_of_mem hvH,
      zero_add, expG_apply, one_mul, EReal.coe_le_coe_iff] at hu hv ⊢
    change ∑ i : Fin 2, |a * u.snd i + b * v.snd i| ≤ a * r + b * s
    rw [EuclideanSpace.l1Norm_def] at hu hv
    have htri := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      (abs_add_le (a * u.snd i) (b * v.snd i)).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htri
    linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]

private lemma splitG_fenchelConj :
    fenchelConjugate (innerₗ ExpE2) expSplitG = fun _ ↦ (0 : EReal) := by
  ext z; rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun y ↦ ?_)
    (le_trans (by simp [expSplitG, VariationalAnalysis.charIndicator_of_mem]) (le_iSup _ 0))
  by_cases hy : y = 0
  · subst hy; simp [expSplitG, VariationalAnalysis.charIndicator_of_mem]
  · simp [expSplitG, VariationalAnalysis.charIndicator_of_notMem (Set.mem_singleton_iff.not.2 hy)]

private lemma exp_joint_pd3o_wit (Cop : ExpE3 →L[ℝ] ExpE3) (b x0 xStar : ExpE3) (zStar : ExpE2)
    (hL2 : spectralSq Cop = 1)
    (hsad_orig : IsSaddlePoint (expF 3) (expG 2 1) univ (expH Cop b) (diffOp 3) xStar zStar) :
    ∃ xPD3O zPD3O, xPD3O 0 = x0 ∧ zPD3O 0 = 0 ∧
      BregmanPD3OStepCond norm (diffOp 3) 1 1 (1 / 4) ∧
      IsBregmanPD3OSeq halfNormSq (expF 3) halfNormSq (expG 2 1) (expH Cop b) (diffOp 3)
        1 (1 / 4) xPD3O zPD3O ∧
      ∀ k : ℕ, 1 ≤ k →
        0 ≤ lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
              ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xPD3O i) zStar -
            lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
              xStar ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zPD3O i) ∧
        lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
              ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xPD3O i) zStar -
            lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
              xStar ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zPD3O i) ≤
          (3 / (k : ℝ)) * (2 * bregmanDist halfNormSq xStar (xPD3O 0) +
            4 * bregmanDist halfNormSq zStar (zPD3O 0)) := by
  have hcond : BregmanPD3OStepCond norm (diffOp 3) 1 1 (1 / 4) := by
    have hs := bregmanPD3OStepCond_expSetup Cop (by rw [hL2]; exact zero_lt_one); rwa [hL2,
      one_div_one] at hs
  let step : ExpE3 × ExpE2 → ExpE3 × ExpE2 := fun p ↦
    let x₁ := PDE.simplexHyperplaneProj (p.1 -
      ((1 : ℝ) • ContinuousLinearMap.adjoint (diffOp 3) p.2 + (1 : ℝ) • gradient (expH Cop b) p.1))
    (x₁, Optimization.projLinfBall 1 (p.2 + (1 / 4 : ℝ) • diffOp 3 ((2 : ℝ) • x₁ - p.1 +
      (1 : ℝ) • (gradient (expH Cop b) p.1 - gradient (expH Cop b) x₁))))
  let seq : ℕ → ExpE3 × ExpE2 := Nat.rec (x0, 0) (fun _ p ↦ step p)
  let xPD3O := fun k ↦ (seq k).1; let zPD3O := fun k ↦ (seq k).2
  obtain ⟨hdom3, hconv3, hdiff3, _⟩ := halfNormSq_conv_diff (E := ExpE3)
  obtain ⟨hdom2, hconv2, hdiff2, _⟩ := halfNormSq_conv_diff (E := ExpE2)
  have hseq : IsBregmanPD3OSeq halfNormSq (expF 3) halfNormSq (expG 2 1) (expH Cop b)
      (diffOp 3) 1 (1 / 4) xPD3O zPD3O := by
    rw [isBregmanPD3OSeq_iff]
    refine ⟨by rw [hdom3, interior_univ]; trivial, by rw [hdom2, interior_univ]; trivial,
      fun k ↦ ?_⟩
    rw [isBregmanPD3OStep_iff]
    exact ⟨(isBregmanProx_halfNormSq_expF_iff (by norm_num) zero_lt_one _ _ _).2 rfl,
      (isBregmanProx_halfNormSq_fenchelConjugate_expG_iff zero_le_one (by norm_num)
        (zPD3O k) _ (zPD3O (k + 1))).2 rfl⟩
  have hf3 := inGamma0_expF (n := 3) (by norm_num)
  refine ⟨xPD3O, zPD3O, rfl, rfl, hcond, hseq, fun k hk ↦ ?_⟩
  simpa [div_one] using bregmanPD3OSeq_ergodic_saddle_le TauCeti.isDualNormPair_norm
    (dualPairOpNorm_bounded TauCeti.isDualNormPair_norm TauCeti.isDualNormPair_norm (diffOp 3))
    hconv3 hdiff3 hconv2 hdiff2 (fun u _ u' _ ↦ by rw [bregmanDist_halfNormSq])
    (fun v _ v' _ ↦ by rw [bregmanDist_halfNormSq]) hf3.ne_bot hf3.convex_epigraph
    ⟨0, by simp [expG_apply]⟩ (convexOn_expH Cop b) (differentiable_expH Cop b) zero_lt_one
    (fun u v ↦ by have hub := expH_l2_quad_upper Cop b v u; rw [hL2] at hub; exact hub)
    hcond hseq hk hsad_orig (by rw [hdom3]; trivial) (by rw [hdom2]; trivial)

private lemma exp_joint_bcv_wit (C : Matrix (Fin 3) (Fin 3) ℝ) (b x0 xStar : ExpE3)
    (zStar : ExpE2) (hzStar : zStar = 0) (hL1 : entryMaxGram C = 1)
    (hx0_simp : x0 ∈ Convex.probSimplex (Fin 3)) (hx0_pos : ∀ i : Fin 3, 0 < x0 i)
    (hxS_simp : xStar ∈ Convex.probSimplex (Fin 3))
    (hsad_orig : IsSaddlePoint (expF 3) (expG 2 1) univ
      (expH (Matrix.toEuclideanLin C).toContinuousLinearMap b) (diffOp 3) xStar zStar) :
    let Cop := (Matrix.toEuclideanLin C).toContinuousLinearMap
    ∃ xBCV zBCV, xBCV 0 = x0 ∧ zBCV 0 = 0 ∧
      CondatVuStepCond EuclideanSpace.l1Norm norm (diffOp 3) 1 (1 / 2) (1 / 2) ∧
      IsBregmanPrimalCVSeq (negEntropyKernel 3) halfNormSq (expF 3) (expG 2 1) univ
        (expH Cop b) (diffOp 3) (1 / 2) (1 / 2) xBCV zBCV ∧
      (∀ k : ℕ, xBCV k ∈ Convex.probSimplex (Fin 3)) ∧
      ∀ k : ℕ, 1 ≤ k →
        0 ≤ lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
              ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xBCV i) zStar -
            lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
              xStar ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zBCV i) ∧
        lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
              ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xBCV i) zStar -
            lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
              xStar ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zBCV i) ≤
          (2 / (k : ℝ)) * (2 * bregmanDist (negEntropyKernel 3) xStar (xBCV 0) +
            ‖zStar - zBCV 0‖ ^ 2) := by
  subst hzStar; intro Cop
  have hcond : CondatVuStepCond EuclideanSpace.l1Norm norm (diffOp 3) 1 (1 / 2) (1 / 2) := by
    have hs := (condatVuStepCond_expSetup (by norm_num) C (by rw [hL1]; exact zero_lt_one)).1
    rwa [hL1, show (1 : ℝ) / (2 * 1) = 1 / 2 by norm_num,
      show (1 : ℝ) / 2 = 1 / 2 by norm_num] at hs
  let step : ExpE3 × ExpE2 → ExpE3 × ExpE2 := fun p ↦
    let x₁ := entropicSimplexProx p.1 ((1 / 2 : ℝ) •
      (ContinuousLinearMap.adjoint (diffOp 3) p.2 + gradient (expH Cop b) p.1))
    (x₁, Optimization.projLinfBall 1 (p.2 + (1 / 2 : ℝ) • diffOp 3 (2 • x₁ - p.1)))
  let seq : ℕ → ExpE3 × ExpE2 := Nat.rec (x0, 0) (fun _ p ↦ step p)
  let xBCV := fun k ↦ (seq k).1; let zBCV := fun k ↦ (seq k).2
  have hpos_all : ∀ k : ℕ, ∀ i : Fin 3, 0 < xBCV k i := fun k ↦ by
    induction k with
    | zero => exact hx0_pos
    | succ m ih => exact (entropicSimplexProx_mem_unitSimplex (by norm_num) ih _).2
  obtain ⟨hdom2, _, _, _⟩ := halfNormSq_conv_diff (E := ExpE2)
  have hseq : IsBregmanPrimalCVSeq (negEntropyKernel 3) halfNormSq (expF 3) (expG 2 1) univ
      (expH Cop b) (diffOp 3) (1 / 2) (1 / 2) xBCV zBCV := by
    rw [isBregmanPrimalCVSeq_iff]
    refine ⟨⟨by rw [interior_effDom_negEntropyKernel]; exact hx0_pos, mem_univ _⟩,
      by rw [hdom2, interior_univ]; trivial, fun k ↦ ?_⟩
    rw [isBregmanPrimalCVStep_iff]
    exact ⟨(isBregmanProx_negEntropyKernel_expF_iff (by norm_num) (by norm_num) (hpos_all k) _
        _).2 rfl,
      (isBregmanProx_halfNormSq_fenchelConjugate_expG_iff zero_le_one (by norm_num)
        (zBCV k) _ (zBCV (k + 1))).2 rfl⟩
  have hsimp_all := (bregmanPrimalCVSeq_exp_mem_unitSimplex (by norm_num) hseq).2 hx0_simp
  refine ⟨xBCV, zBCV, rfl, rfl, hcond, hseq, hsimp_all, fun k hk ↦ ?_⟩
  have hz_mem : (0 : ExpE2) ∈ effDom (fenchelConjugate (innerₗ ExpE2) (expG 2 1)) := by
    rw [mem_effDom_iff, fenchelConjugate_expG,
      VariationalAnalysis.charIndicator_of_mem (fun _ ↦ by simp)]; exact EReal.coe_ne_top 0
  have herg := bregmanPrimalCVSeq_exp_ergodic_le C b zero_le_one (hL1 ▸ hcond) hseq hx0_simp hk
    hxS_simp hz_mem
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsum_w : ∑ _i ∈ Finset.Icc 1 k, (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_inv_cancel₀ hk_pos.ne']
  have hx_avg : ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xBCV i) ∈ effDom (expF 3) ∩ univ := by
    refine ⟨?_, mem_univ _⟩; rw [effDom_expF, Finset.smul_sum]
    exact (convex_simplexHyperplane 3).sum_mem (fun _ _ ↦ inv_nonneg.2 hk_pos.le) hsum_w
      fun i _ ↦ Convex.mem_simplexHyperplane_iff.2 (Convex.mem_probSimplex_iff.1 (hsimp_all i)).2
  have hz_avg : ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zBCV i) ∈
      effDom (fenchelConjugate (innerₗ ExpE2) (expG 2 1)) := by
    have hgs_conv : Convex ℝ (effDom (fenchelConjugate (innerₗ ExpE2) (expG 2 1))) := by
      simpa [effDom_def] using TauCeti.convex_setOf_ne_top
        (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ExpE2) (expG 2 1))
    rw [Finset.smul_sum]
    exact hgs_conv.sum_mem (fun _ _ ↦ inv_nonneg.2 hk_pos.le) hsum_w fun i hi ↦
      ((isUnifiedBregmanCVSeq_mem_interior ((isUnifiedBregmanCVSeq_primal_iff ..).2 hseq)).2
        (by norm_num) (by norm_num) i (Finset.mem_Icc.1 hi).1).2.1
  obtain ⟨hxS_dom, hzS_dom, hmax_z, hmin_x⟩ := isSaddlePoint_iff.1 hsad_orig
  have hs1 := hmax_z ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zBCV i)
  have hs2 := hmin_x ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xBCV i)
  rw [erealLagrangian_of_mem_mem hxS_dom hz_avg, erealLagrangian_of_mem_mem hxS_dom hzS_dom,
    EReal.coe_le_coe_iff] at hs1
  rw [erealLagrangian_of_mem_mem hxS_dom hzS_dom, erealLagrangian_of_mem_mem hx_avg hzS_dom,
    EReal.coe_le_coe_iff] at hs2
  refine ⟨by linarith, ?_⟩; dsimp only [Cop]
  simpa [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, show 1 / (2 * (1 / 2 : ℝ)) = 1 by norm_num] using herg

private lemma splitDualCVSeq_of_pos (Cop : ExpE3 →L[ℝ] ExpE3) (b x0 : ExpE3) {τ : ℝ} (hτ : 0 < τ) :
    ∃ uSeq zSeq', uSeq 0 = WithLp.toLp 2 (x0, (0 : ExpE2)) ∧ zSeq' 0 = 0 ∧
      (∀ k : ℕ, zSeq' (k + 1) = zSeq' k + (1 / 2 : ℝ) • expSplitA (uSeq k)) ∧
      IsBregmanDualCVSeq halfNormSq halfNormSq expSplitF expSplitG univ (expSplitH Cop b)
        expSplitA τ (1 / 2) uSeq zSeq' := by
  let stepSplit : ExpSplitE × ExpE2 → ExpSplitE × ExpE2 := fun p ↦
    let z₁ := p.2 + (1 / 2 : ℝ) • expSplitA p.1
    let a := τ • (ContinuousLinearMap.adjoint expSplitA (2 • z₁ - p.2) +
      gradient (expSplitH Cop b) p.1)
    (WithLp.toLp 2 (PDE.simplexHyperplaneProj (p.1.fst - a.fst),
      (p.1.snd - a.snd) - Optimization.projLinfBall τ (p.1.snd - a.snd)), z₁)
  let seqSplit : ℕ → ExpSplitE × ExpE2 := Nat.rec (WithLp.toLp 2 (x0, 0), 0) (fun _ p ↦ stepSplit p)
  let uSeq := fun k ↦ (seqSplit k).1; let zSeq' := fun k ↦ (seqSplit k).2
  obtain ⟨hdomE, _, _, _⟩ := halfNormSq_conv_diff (E := ExpSplitE)
  obtain ⟨hdom2, hconv2, hdiff2, hgrad2⟩ := halfNormSq_conv_diff (E := ExpE2)
  refine ⟨uSeq, zSeq', rfl, rfl, fun _ ↦ rfl, ?_⟩
  rw [isBregmanDualCVSeq_iff]
  refine ⟨⟨by rw [hdomE, interior_univ]; trivial, mem_univ _⟩,
    by rw [hdom2, interior_univ]; trivial, fun k ↦ ?_⟩
  rw [isBregmanDualCVStep_iff]; refine ⟨?_, splitProxF_of_factors hτ (uSeq k) _⟩
  have hzero : (fun v : ExpE2 ↦
      ((1 / 2 : ℝ) : EReal) * fenchelConjugate (innerₗ ExpE2) expSplitG v) =
      fun _ ↦ 0 := by ext v; rw [splitG_fenchelConj]; simp
  rw [hzero, isBregmanProx_iff_mem_subdifferential hconv2 hdiff2 (fun _ ↦ EReal.zero_ne_bot)
    (by simpa [splitG_fenchelConj] using
      TauCeti.convex_epigraph_fenchelConjugate (innerₗ ExpE2) expSplitG)
    (by rw [hdom2, interior_univ]; trivial), hdom2, interior_univ, TauCeti.mem_subdifferential_iff]
  refine ⟨trivial, EReal.zero_ne_bot, EReal.zero_ne_top, fun _ ↦ ?_⟩
  rw [hgrad2, hgrad2, innerₗ_apply_apply,
    show zSeq' (k + 1) = zSeq' k + (1 / 2 : ℝ) • expSplitA (uSeq k) from rfl]; simp

private lemma splitH_isRelativelySmooth (Cop : ExpE3 →L[ℝ] ExpE3) (b : ExpE3)
    (hCop_id : Cop = ContinuousLinearMap.id ℝ ExpE3) :
    IsRelativelySmooth halfNormSq univ (expSplitH Cop b) 1 :=
  isRelativelySmooth_iff.2 ⟨subset_univ _, fun u _ v _ ↦ by
    rw [(splitH_hasGradientAt Cop b v).gradient, WithLp.prod_inner_apply]
    change expH Cop b u.fst - expH Cop b v.fst -
      (⟪gradient (expH Cop b) v.fst, u.fst - v.fst⟫_ℝ + ⟪(0 : ExpE2), u.snd - v.snd⟫_ℝ) ≤ _
    rw [inner_zero_left, add_zero, bregmanDist_halfNormSq, expH_bregman_eq, hCop_id,
      ContinuousLinearMap.id_apply, split_sub_norm_sq u v]
    linarith [sq_nonneg ‖u.snd - v.snd‖]⟩

private lemma splitOpt_and_sad (Cop : ExpE3 →L[ℝ] ExpE3) (b xStar : ExpE3)
    (hxS_simp : xStar ∈ Convex.probSimplex (Fin 3))
    (hdiff_b : diffOp 3 xStar = 0) (hgrad_b : gradient (expH Cop b) xStar = 0) :
    let uStar : ExpSplitE := WithLp.toLp 2 (xStar, (0 : ExpE2))
    IsOptimalPair expSplitF expSplitG univ (expSplitH Cop b) expSplitA uStar 0 ∧
      IsSaddlePoint expSplitF expSplitG univ (expSplitH Cop b) expSplitA uStar 0 := by
  intro uStar
  have hsplitH_conv : ConvexOn ℝ univ (expSplitH Cop b) := ⟨convex_univ, fun u _ v _ t s ht hs hts ↦
    (convexOn_expH Cop b).2 (mem_univ _) (mem_univ _) ht hs hts⟩
  obtain ⟨hsplitF_bot, hsplitF_conv⟩ := splitF_bot_and_conv
  have hopt_s : IsOptimalPair expSplitF expSplitG univ (expSplitH Cop b) expSplitA uStar 0 := by
    rw [isOptimalPair_iff]; refine ⟨mem_univ _, ?_, ?_⟩
    · rw [map_zero, (splitH_hasGradientAt Cop b uStar).gradient, show uStar.fst = xStar from rfl,
        hgrad_b, show (WithLp.toLp 2 ((0 : ExpE3), (0 : ExpE2)) : ExpSplitE) = 0 from rfl,
        add_zero, neg_zero, TauCeti.mem_subdifferential_iff]
      have hsf_u : expSplitF uStar = 0 := by
        simp [expSplitF, uStar, expF_apply, VariationalAnalysis.charIndicator_of_mem
          (Convex.mem_simplexHyperplane_iff.2 (Convex.mem_probSimplex_iff.1 hxS_simp).2),
          expG_apply]
      refine ⟨hsplitF_bot uStar, hsf_u ▸ EReal.zero_ne_top, fun u ↦ ?_⟩
      by_cases hu : u.fst ∈ Convex.simplexHyperplane (Fin 3)
      · rw [hsf_u]
        simp only [expSplitF, expF_apply, VariationalAnalysis.charIndicator_of_mem hu, zero_add,
          expG_apply, one_mul, innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, add_zero]
        exact EReal.coe_nonneg.2 (EuclideanSpace.l1Norm_nonneg u.snd)
      · simp [expSplitF, expF_apply, VariationalAnalysis.charIndicator_of_notMem hu, expG_apply]
    · rw [splitG_fenchelConj, TauCeti.mem_subdifferential_iff]
      have hAu : expSplitA uStar = 0 := by change diffOp 3 xStar - 0 = 0; rw [hdiff_b, sub_zero]
      exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun _ ↦ by simp [hAu]⟩
  exact ⟨hopt_s, (isOptimalPair_iff_isSaddlePoint hsplitF_bot hsplitF_conv
    ⟨0, by simp [expSplitG, VariationalAnalysis.charIndicator_of_mem]⟩ isOpen_univ hsplitH_conv
    (fun u _ ↦ (splitH_hasGradientAt Cop b u).differentiableAt) expSplitA uStar 0).1 hopt_s⟩

private lemma exp_joint_split_wit (Cop : ExpE3 →L[ℝ] ExpE3) (b x0 xStar : ExpE3)
    (zStar : ExpE2) (hzStar : zStar = 0) (hCop_id : Cop = ContinuousLinearMap.id ℝ ExpE3)
    (hx0_ne : x0 ≠ xStar) (hxS_simp : xStar ∈ Convex.probSimplex (Fin 3))
    (hdiff_b : diffOp 3 xStar = 0) (hgrad_b : gradient (expH Cop b) xStar = 0) :
    let uStar : ExpSplitE := WithLp.toLp 2 (xStar, (0 : ExpE2))
    IsOptimalPair expSplitF expSplitG univ (expSplitH Cop b) expSplitA uStar zStar ∧
    IsSaddlePoint expSplitF expSplitG univ (expSplitH Cop b) expSplitA uStar zStar ∧
    ∃ uSeq zSeq', uSeq 0 = WithLp.toLp 2 (x0, (0 : ExpE2)) ∧ zSeq' 0 = 0 ∧ uSeq 0 ≠ uStar ∧
      CondatVuStepCond norm norm expSplitA 1 (1 / 6) (1 / 2) ∧
      IsBregmanDualCVSeq halfNormSq halfNormSq expSplitF expSplitG univ (expSplitH Cop b)
        expSplitA (1 / 6) (1 / 2) uSeq zSeq' ∧
      ∀ k : ℕ, let zBar := (2 : ℝ) • zSeq' (k + 1) - zSeq' k
        ⟪zSeq' (k + 2) - zBar, expSplitA (uSeq (k + 1) - uSeq k)⟫_ℝ +
          expSplitH Cop b (uSeq (k + 1)) - expSplitH Cop b (uSeq k) -
          ⟪gradient (expSplitH Cop b) (uSeq k), uSeq (k + 1) - uSeq k⟫_ℝ ≤
          (1 / (1 / 6 : ℝ)) * bregmanDist halfNormSq (uSeq (k + 1)) (uSeq k) +
            (1 / (2 * (1 / 2 : ℝ))) * ‖zBar - zSeq' (k + 2)‖ ^ 2 := by
  subst hzStar; intro uStar
  obtain ⟨hopt_s, hsad_s⟩ := splitOpt_and_sad Cop b xStar hxS_simp hdiff_b hgrad_b
  have hs_cond : CondatVuStepCond norm norm expSplitA 1 (1 / 6) (1 / 2) := by
    rw [condatVuStepCond_iff, dualPairOpNorm_eq_norm]
    exact ⟨by norm_num, by norm_num, by nlinarith [splitA_opNorm_sq_le]⟩
  obtain ⟨uSeq, zSeq', hu0, hz0, hzstep, hsplit_seq⟩ :=
    splitDualCVSeq_of_pos Cop b x0 (by norm_num : (0 : ℝ) < 1 / 6)
  have hu0_ne : uSeq 0 ≠ uStar := fun h ↦
    hx0_ne (congrArg Prod.fst (congrArg WithLp.ofLp (hu0 ▸ h)))
  have hls_cond : ∀ k : ℕ, let zBar := (2 : ℝ) • zSeq' (k + 1) - zSeq' k
      ⟪zSeq' (k + 2) - zBar, expSplitA (uSeq (k + 1) - uSeq k)⟫_ℝ +
        expSplitH Cop b (uSeq (k + 1)) - expSplitH Cop b (uSeq k) -
        ⟪gradient (expSplitH Cop b) (uSeq k), uSeq (k + 1) - uSeq k⟫_ℝ ≤
        (1 / (1 / 6 : ℝ)) * bregmanDist halfNormSq (uSeq (k + 1)) (uSeq k) +
          (1 / (2 * (1 / 2 : ℝ))) * ‖zBar - zSeq' (k + 2)‖ ^ 2 := fun k ↦ by
    dsimp only
    rw [show zSeq' (k + 2) - ((2 : ℝ) • zSeq' (k + 1) - zSeq' k) =
      (1 / 2 : ℝ) • expSplitA (uSeq (k + 1) - uSeq k) by
      rw [hzstep (k + 1), hzstep k, map_sub, smul_sub]; module,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hAn : ‖expSplitA (uSeq (k + 1) - uSeq k)‖ ^ 2 ≤ 5 * ‖uSeq (k + 1) - uSeq k‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (expSplitA.le_opNorm _) 2).trans
        (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right splitA_opNorm_sq_le (sq_nonneg _))
    have hdomE : effDom (halfNormSq : ExpSplitE → EReal) = univ :=
      (halfNormSq_conv_diff (E := ExpSplitE)).1
    have hh_breg := (isRelativelySmooth_iff.1 (splitH_isRelativelySmooth Cop b hCop_id)).2
      (uSeq (k + 1)) (by rw [hdomE]; trivial) (uSeq k) (by rw [hdomE, interior_univ]; trivial)
    rw [bregmanDist_halfNormSq] at hh_breg ⊢
    linarith [sq_nonneg ‖((2 : ℝ) • zSeq' (k + 1) - zSeq' k) - zSeq' (k + 2)‖]
  exact ⟨hopt_s, hsad_s, uSeq, zSeq', hu0, hz0, hu0_ne, hs_cond, hsplit_seq, hls_cond⟩

/-- Joint non-vacuity witness at `n = 3, m = 3` (`C = I`, `b = (1/3, 1/3, 1/3)`, `λ = 1`,
`x₀ = (1/2, 1/4, 1/4) ≠ x⋆ = b`): simultaneously instantiates `IsOptimalPair`, `IsSaddlePoint`,
Euclidean PD3O (`IsBregmanPD3OSeq` + `bregmanPD3OSeq_ergodic_saddle_le`), entropic Bregman primal
Condat–Vũ (`IsBregmanPrimalCVSeq` + simplex ergodic convergence), and the equality-constrained
`z = 0` splitting formulation (`IsOptimalPair`, `IsSaddlePoint`, `IsBregmanDualCVSeq`, and the
line-search exit inequality). -/
theorem experiment_joint_nonvacuity :
    let E3 := EuclideanSpace ℝ (Fin 3); let E2 := EuclideanSpace ℝ (Fin 2)
    let C : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Cop : E3 →L[ℝ] E3 := (Matrix.toEuclideanLin C).toContinuousLinearMap
    let b : E3 := WithLp.toLp 2 fun _ : Fin 3 ↦ (1 / 3 : ℝ)
    let x0 : E3 := WithLp.toLp 2 ![1 / 2, 1 / 4, 1 / 4]
    let xStar : E3 := b; let zStar : E2 := 0
    let splitE := WithLp 2 (E3 × E2)
    let splitF : splitE → EReal := fun u ↦ expF 3 u.fst + expG 2 1 u.snd
    let splitG : E2 → EReal := charIndicator {(0 : E2)}
    let splitH : splitE → ℝ := fun u ↦ expH Cop b u.fst
    let splitA : splitE →L[ℝ] E2 :=
      (diffOp 3).comp (WithLp.fstL 2 ℝ E3 E2) - WithLp.sndL 2 ℝ E3 E2
    entryMaxGram C = 1 ∧ spectralSq Cop = 1 ∧ x0 ≠ xStar ∧ x0 ∈ Convex.probSimplex (Fin 3) ∧
      IsOptimalPair (expF 3) (expG 2 1) univ (expH Cop b) (diffOp 3) xStar zStar ∧
      IsSaddlePoint (expF 3) (expG 2 1) univ (expH Cop b) (diffOp 3) xStar zStar ∧
      (∃ xPD3O zPD3O, xPD3O 0 = x0 ∧ zPD3O 0 = 0 ∧
        BregmanPD3OStepCond norm (diffOp 3) 1 1 (1 / 4) ∧
        IsBregmanPD3OSeq halfNormSq (expF 3) halfNormSq (expG 2 1) (expH Cop b) (diffOp 3)
          1 (1 / 4) xPD3O zPD3O ∧
        ∀ k : ℕ, 1 ≤ k →
          0 ≤ lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
                ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xPD3O i) zStar -
              lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
                xStar ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zPD3O i) ∧
          lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
                ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xPD3O i) zStar -
              lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
                xStar ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zPD3O i) ≤
            (3 / (k : ℝ)) * (2 * bregmanDist halfNormSq xStar (xPD3O 0) +
              4 * bregmanDist halfNormSq zStar (zPD3O 0))) ∧
      (∃ xBCV zBCV, xBCV 0 = x0 ∧ zBCV 0 = 0 ∧
        CondatVuStepCond EuclideanSpace.l1Norm norm (diffOp 3) 1 (1 / 2) (1 / 2) ∧
        IsBregmanPrimalCVSeq (negEntropyKernel 3) halfNormSq (expF 3) (expG 2 1) univ
          (expH Cop b) (diffOp 3) (1 / 2) (1 / 2) xBCV zBCV ∧
        (∀ k : ℕ, xBCV k ∈ Convex.probSimplex (Fin 3)) ∧
        ∀ k : ℕ, 1 ≤ k →
          0 ≤ lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
                ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xBCV i) zStar -
              lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
                xStar ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zBCV i) ∧
          lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
                ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xBCV i) zStar -
              lagrangian (expF 3) (expG 2 1) (expH Cop b) (diffOp 3)
                xStar ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zBCV i) ≤
            (2 / (k : ℝ)) * (2 * bregmanDist (negEntropyKernel 3) xStar (xBCV 0) +
              ‖zStar - zBCV 0‖ ^ 2)) ∧
      (let uStar : splitE := WithLp.toLp 2 (xStar, (0 : E2))
       IsOptimalPair splitF splitG univ splitH splitA uStar zStar ∧
       IsSaddlePoint splitF splitG univ splitH splitA uStar zStar ∧
       ∃ uSeq zSeq', uSeq 0 = WithLp.toLp 2 (x0, (0 : E2)) ∧ zSeq' 0 = 0 ∧ uSeq 0 ≠ uStar ∧
         CondatVuStepCond norm norm splitA 1 (1 / 6) (1 / 2) ∧
         IsBregmanDualCVSeq halfNormSq halfNormSq splitF splitG univ splitH splitA
           (1 / 6) (1 / 2) uSeq zSeq' ∧
         ∀ k : ℕ, let zBar := (2 : ℝ) • zSeq' (k + 1) - zSeq' k
           ⟪zSeq' (k + 2) - zBar, splitA (uSeq (k + 1) - uSeq k)⟫_ℝ +
             splitH (uSeq (k + 1)) - splitH (uSeq k) -
             ⟪gradient splitH (uSeq k), uSeq (k + 1) - uSeq k⟫_ℝ ≤
             (1 / (1 / 6 : ℝ)) * bregmanDist halfNormSq (uSeq (k + 1)) (uSeq k) +
               (1 / (2 * (1 / 2 : ℝ))) * ‖zBar - zSeq' (k + 2)‖ ^ 2) := by
  intro E3 E2 C Cop b x0 xStar zStar splitE splitF splitG splitH splitA
  have hCop_id : Cop = ContinuousLinearMap.id ℝ E3 := toEuclideanLin_one_three
  have hL1 : entryMaxGram C = 1 := by
    rw [entryMaxGram_def, show C.transpose * C = (1 : Matrix (Fin 3) (Fin 3) ℝ) by simp [C]]
    have hmem : (1 : ℝ) ∈ insert 0 ((fun p : Fin 3 × Fin 3 ↦
        |(1 : Matrix (Fin 3) (Fin 3) ℝ) p.1 p.2|) '' univ) :=
      mem_insert_of_mem _ ⟨(0, 0), mem_univ _, by simp⟩
    refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_)
      (le_csSup ((Set.finite_univ.image _).insert 0).bddAbove hmem)
    rintro r (rfl | ⟨⟨i, j⟩, _, rfl⟩) <;> [norm_num; (by_cases hij : i = j <;>
      simp [Matrix.one_apply, hij])]
  have hL2 : spectralSq Cop = 1 := by rw [spectralSq_apply, hCop_id, id_norm_three, one_pow]
  have hx0_ne : x0 ≠ xStar := fun h ↦ by
    have h0 := congrArg (fun u : E3 ↦ u 0) h; norm_num [x0, xStar, b] at h0
  have hx0_simp : x0 ∈ Convex.probSimplex (Fin 3) := Convex.mem_probSimplex_iff.2
    ⟨fun i ↦ by fin_cases i <;> norm_num [x0], by simp [x0, Fin.sum_univ_three]; norm_num⟩
  have hx0_pos : ∀ i : Fin 3, 0 < x0 i := fun i ↦ by fin_cases i <;> norm_num [x0]
  have hxS_simp : xStar ∈ Convex.probSimplex (Fin 3) := Convex.mem_probSimplex_iff.2
    ⟨fun _ ↦ by norm_num [xStar, b], by simp [xStar, b]⟩
  have hdiff_b : diffOp 3 xStar = 0 := by ext i; rw [diffOp_apply]; simp [xStar, b]
  have hgrad_b : gradient (expH Cop b) xStar = 0 := by
    rw [gradient_expH, hCop_id, ContinuousLinearMap.id_apply, show xStar = b from rfl, sub_self,
      map_zero]
  have hopt_orig : IsOptimalPair (expF 3) (expG 2 1) univ (expH Cop b) (diffOp 3) xStar zStar := by
    refine isOptimalPair_iff.2 ⟨mem_univ _, ?_, ?_⟩
    · rw [map_zero, hgrad_b, add_zero, neg_zero, expF_def,
        VariationalAnalysis.mem_subdifferential_charIndicator_iff]
      exact ⟨Convex.mem_simplexHyperplane_iff.2 (Convex.mem_probSimplex_iff.1 hxS_simp).2,
        fun _ _ ↦ by simp⟩
    · rw [hdiff_b, fenchelConjugate_expG 2 1,
        VariationalAnalysis.mem_subdifferential_charIndicator_iff]
      exact ⟨fun _ ↦ by simp [zStar], fun _ _ ↦ by simp⟩
  have hf3_in := inGamma0_expF (n := 3) (by norm_num)
  have hsad_orig : IsSaddlePoint (expF 3) (expG 2 1) univ (expH Cop b) (diffOp 3) xStar zStar :=
    (isOptimalPair_iff_isSaddlePoint hf3_in.ne_bot hf3_in.convex_epigraph ⟨0, by simp [expG_apply]⟩
      isOpen_univ (convexOn_expH Cop b) (fun u _ ↦ differentiableAt_expH Cop b u) (diffOp 3)
      xStar zStar).1 hopt_orig
  exact ⟨hL1, hL2, hx0_ne, hx0_simp, hopt_orig, hsad_orig,
    exp_joint_pd3o_wit Cop b x0 xStar zStar hL2 hsad_orig,
    exp_joint_bcv_wit C b x0 xStar zStar rfl hL1 hx0_simp hx0_pos hxS_simp hsad_orig,
    exp_joint_split_wit Cop b x0 xStar zStar rfl hCop_id hx0_ne hxS_simp hdiff_b hgrad_b⟩

private lemma splitF_inGamma0 : InGamma0 expSplitF := by
  obtain ⟨hbot, hconv⟩ := splitF_bot_and_conv
  have hclosedH : IsClosed {u : ExpSplitE | u.fst ∈ Convex.simplexHyperplane (Fin 3)} := by
    rw [show {u : ExpSplitE | u.fst ∈ Convex.simplexHyperplane (Fin 3)} =
      (fun u : ExpSplitE ↦ ∑ i : Fin 3, (EuclideanSpace.proj i) u.fst) ⁻¹' {1} by
      ext u; simp [Convex.mem_simplexHyperplane_iff]]
    exact isClosed_singleton.preimage (by fun_prop)
  have hlsc : LowerSemicontinuous expSplitF := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y; cases y with
    | bot => rw [show expSplitF ⁻¹' Iic ⊥ = ∅ by ext u; simp [hbot u]]; exact isClosed_empty
    | top => rw [show expSplitF ⁻¹' Iic ⊤ = univ by ext u; simp]; exact isClosed_univ
    | coe r =>
      have heq : expSplitF ⁻¹' Iic (r : EReal) =
        {u : ExpSplitE | u.fst ∈ Convex.simplexHyperplane (Fin 3)}
          ∩ {u : ExpSplitE | EuclideanSpace.l1Norm u.snd ≤ r} := by
        ext u; rw [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq]
        by_cases hu : u.fst ∈ Convex.simplexHyperplane (Fin 3)
        · simp [expSplitF, expF_apply, expG_apply, hu]
        · simp [expSplitF, expF_apply, expG_apply, hu]
      rw [heq]; exact hclosedH.inter (isClosed_le
        (EuclideanSpace.continuous_l1Norm.comp (WithLp.sndL 2 ℝ _ _).continuous) continuous_const)
  refine ⟨⟨hbot, WithLp.toLp 2 (Convex.simplexBarycenter (Fin 3), 0), ?_⟩, hlsc, hconv⟩
  simp [expSplitF, expF_apply, expG_apply]

/-- Concrete `n = 3, m = 3` iterate convergence and `O(1/k)` ergodic merit witness instantiating
`unifiedBregmanCVSeq_tendsto_optimal` and `unifiedBregmanCVSeq_meritFun_ergodic_saddle_le` under
`CondatVuStrictStepCond` (`τ = 1 / 12`, `σ = 1 / 2`). -/
theorem experiment_joint_iterate_convergence_witness :
    let E3 := EuclideanSpace ℝ (Fin 3); let E2 := EuclideanSpace ℝ (Fin 2)
    let C : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Cop : E3 →L[ℝ] E3 := (Matrix.toEuclideanLin C).toContinuousLinearMap
    let b : E3 := WithLp.toLp 2 fun _ : Fin 3 ↦ (1 / 3 : ℝ)
    let x0 : E3 := WithLp.toLp 2 ![1 / 2, 1 / 4, 1 / 4]
    let xStar : E3 := b; let zStar : E2 := 0
    let splitE := WithLp 2 (E3 × E2)
    let splitF : splitE → EReal := fun u ↦ expF 3 u.fst + expG 2 1 u.snd
    let splitG : E2 → EReal := charIndicator {(0 : E2)}
    let splitH : splitE → ℝ := fun u ↦ expH Cop b u.fst
    let splitA : splitE →L[ℝ] E2 :=
      (diffOp 3).comp (WithLp.fstL 2 ℝ E3 E2) - WithLp.sndL 2 ℝ E3 E2
    let uStar : splitE := WithLp.toLp 2 (xStar, (0 : E2))
    let X : Set splitE := Metric.closedBall uStar 1
    let Z : Set E2 := Metric.closedBall zStar 1
    ∃ uSeq zSeq', uSeq 0 = WithLp.toLp 2 (x0, (0 : E2)) ∧ zSeq' 0 = 0 ∧ uSeq 0 ≠ uStar ∧
      CondatVuStrictStepCond norm norm splitA 1 (1 / 12) (1 / 2) ∧
      IsUnifiedBregmanCVSeq .dual halfNormSq halfNormSq splitF splitG univ splitH splitA
        (1 / 12) (1 / 2) uSeq zSeq' ∧
      (∃ uHat zHat, uHat ∈ interior (effDom halfNormSq) ∧ zHat ∈ interior (effDom halfNormSq) ∧
        IsOptimalPair splitF splitG univ splitH splitA uHat zHat ∧
        Tendsto uSeq atTop (𝓝 uHat) ∧ Tendsto zSeq' atTop (𝓝 zHat)) ∧
      ∀ k : ℕ, 1 ≤ k →
        0 ≤ meritFun splitF splitG univ splitH splitA X Z
              (ergodicAvg uSeq k) (ergodicAvg zSeq' k) ∧
          meritFun splitF splitG univ splitH splitA X Z
              (ergodicAvg uSeq k) (ergodicAvg zSeq' k) ≤
            (((2 / (k : ℝ)) * ((1 / 12 : ℝ)⁻¹ *
                sSup ((fun u ↦ bregmanDist halfNormSq u (uSeq 0)) '' X) +
              (1 / 2 : ℝ)⁻¹ *
                sSup ((fun z ↦ bregmanDist halfNormSq z (zSeq' 0)) '' Z)) : ℝ) : EReal) := by
  intro E3 E2 C Cop b x0 xStar zStar splitE splitF splitG splitH splitA uStar X Z
  let hx0_ne : x0 ≠ xStar := fun h ↦ by
    have h0 := congrArg (fun u : E3 ↦ u 0) h; norm_num [x0, xStar, b] at h0
  let hxS_simp : xStar ∈ Convex.probSimplex (Fin 3) := Convex.mem_probSimplex_iff.2
    ⟨fun _ ↦ by norm_num [xStar, b], by simp [xStar, b]⟩
  let hdiff_b : diffOp 3 xStar = 0 := by ext i; rw [diffOp_apply]; simp [xStar, b]
  let hgrad_b : gradient (expH Cop b) xStar = 0 := by
    dsimp only [Cop, C]
    rw [gradient_expH, toEuclideanLin_one_three, ContinuousLinearMap.id_apply,
      show xStar = b from rfl, sub_self, map_zero]
  obtain ⟨hopt_s, hsad_s⟩ := splitOpt_and_sad Cop b xStar hxS_simp hdiff_b hgrad_b
  have hstrict : CondatVuStrictStepCond norm norm splitA 1 (1 / 12) (1 / 2) := by
    rw [condatVuStrictStepCond_iff, dualPairOpNorm_eq_norm, show splitA = expSplitA from rfl]
    exact ⟨by norm_num, by norm_num, by nlinarith [splitA_opNorm_sq_le]⟩
  obtain ⟨uSeq, zSeq', hu0, hz0, _, hdual_seq⟩ :=
    splitDualCVSeq_of_pos Cop b x0 (by norm_num : (0 : ℝ) < 1 / 12)
  have hsplit_seq := (isUnifiedBregmanCVSeq_dual_iff ..).2 hdual_seq
  obtain ⟨_, hconvE, hdiffE, _⟩ := halfNormSq_conv_diff (E := splitE)
  obtain ⟨_, hconv2, hdiff2, _⟩ := halfNormSq_conv_diff (E := E2)
  have hL := splitH_isRelativelySmooth Cop b toEuclideanLin_one_three
  have hg_in : InGamma0 splitG := VariationalAnalysis.inGamma0_charIndicator_iff.2
    ⟨⟨0, mem_singleton 0⟩, isClosed_singleton, convex_singleton 0⟩
  have hconvH : ConvexOn ℝ univ splitH := ⟨convex_univ, fun u _ v _ t s ht hs hts ↦
    (convexOn_expH Cop b).2 (mem_univ _) (mem_univ _) ht hs hts⟩
  have hdom_mem {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : V) :
      x ∈ effDom (halfNormSq : V → EReal) := by
    simp [mem_effDom_iff, VariationalAnalysis.halfNormSq_ne_top]
  have hdom_eq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
      effDom (halfNormSq : V → EReal) = univ :=
    eq_univ_iff_forall.2 fun x ↦ hdom_mem x
  have hsub {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : V) (γ : ℝ) :
      IsClosed {x' ∈ interior (effDom (halfNormSq : V → EReal)) |
        bregmanDist halfNormSq x x' ≤ γ} := by
    have heq : {x' ∈ interior (effDom (halfNormSq : V → EReal)) |
        bregmanDist halfNormSq x x' ≤ γ} = {x' : V | (1 / 2 : ℝ) * ‖x - x'‖ ^ 2 ≤ γ} := by
      ext x'; simp [hdom_eq, bregmanDist_halfNormSq]
    rw [heq]
    exact isClosed_le (by fun_prop : Continuous fun x' : V ↦ (1 / 2 : ℝ) * ‖x - x'‖ ^ 2)
      continuous_const
  have htend {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : V) (u : ℕ → V)
      (hu : Tendsto u atTop (𝓝 x)) :
      Tendsto (fun k ↦ bregmanDist halfNormSq x (u k)) atTop (𝓝 0) := by
    simpa [bregmanDist_halfNormSq] using
      (((tendsto_const_nhds (x := x)).sub hu).norm.pow 2).const_mul (1 / 2 : ℝ)
  refine ⟨uSeq, zSeq', hu0, hz0,
    fun h ↦ hx0_ne (congrArg Prod.fst (congrArg WithLp.ofLp (hu0 ▸ h))), hstrict, hsplit_seq,
    unifiedBregmanCVSeq_tendsto_optimal TauCeti.isDualNormPair_norm TauCeti.isDualNormPair_norm
      (fun _ ↦ VariationalAnalysis.halfNormSq_ne_bot _)
      (fun _ ↦ VariationalAnalysis.halfNormSq_ne_bot _)
      hconvE hdiffE hconv2 hdiff2 isBregmanStrongConvex_halfNormSq isBregmanStrongConvex_halfNormSq
      (fun x _ γ ↦ hsub x γ) (fun z _ γ ↦ hsub z γ) (fun x _ u _ hu ↦ htend x u hu)
      (fun z _ v _ hv ↦ htend z v hv) splitF_inGamma0 hg_in isOpen_univ hconvH
      (fun u _ ↦ (splitH_hasGradientAt Cop b u).differentiableAt) hL zero_le_one hstrict hopt_s
      (hdom_mem uStar) (hdom_mem zStar) hsplit_seq,
    fun k hk ↦ unifiedBregmanCVSeq_meritFun_ergodic_saddle_le TauCeti.isDualNormPair_norm
      TauCeti.isDualNormPair_norm (dualPairOpNorm_bounded TauCeti.isDualNormPair_norm
        TauCeti.isDualNormPair_norm splitA) hconvE hdiffE hconv2 hdiff2
      isBregmanStrongConvex_halfNormSq isBregmanStrongConvex_halfNormSq hL hstrict.condatVuStepCond
      splitF_inGamma0.ne_bot splitF_inGamma0.convex_epigraph hg_in.exists_ne_top hconvH
      (fun u _ ↦ (splitH_hasGradientAt Cop b u).differentiableAt) hsplit_seq zero_le_one hk
      (by convert (by fun_prop : Continuous fun u : splitE ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2).continuousOn
        using 1; ext u; simp [VariationalAnalysis.toReal_halfNormSq, one_div])
      (by convert (by fun_prop : Continuous fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2).continuousOn
        using 1; ext z; simp [VariationalAnalysis.toReal_halfNormSq, one_div])
      (isCompact_closedBall uStar 1) (isCompact_closedBall zStar 1)
      (fun x _ ↦ hdom_mem x) (fun z _ ↦ hdom_mem z)
      hsad_s (Metric.mem_closedBall_self zero_le_one) (Metric.mem_closedBall_self zero_le_one)⟩

end JointNonVacuity

end Papers.arxiv_2203_00252

end

end
