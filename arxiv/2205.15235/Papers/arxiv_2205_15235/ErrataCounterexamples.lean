module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Zhou Lu, Elad Hazan,
   "Non-convex online learning via algorithmic equivalence", arXiv:2205.15235 (v2),
   https://arxiv.org/abs/2205.15235. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15235.Assumptions

/-!
# Concrete Counterexamples for Statement Discrepancies (`arXiv:2205.15235v2`)

Concrete one-dimensional counterexamples on `EuclideanSpace ℝ (Fin 1)` satisfying the paper's
standing hypotheses (`ReparamJacobian`, `ReparamLipschitz`, `BoundedLossAndDiameter`) that witness
each formalization repair in `README.md#formalization-notes` and establish intended-domain
inhabitation.

## Main declarations

- `Papers.arxiv_2205_15235.untransposedReparamOgdSeq`: projected iterate sequence updating along
  `gradient (f t) (q u_t)`.
- `Papers.arxiv_2205_15235.erratum_alg2_missing_jacobian_counterexample`: missing transposed
  Jacobian witness (`q(u) = -u`, `f(x) = x 0`, uphill step and linear regret `≥ T / 2`).
- `Papers.arxiv_2205_15235.erratum_lem2_G_sq_vs_GF_sq_counterexample`: unperturbed OMD witness
  refuting `G ^ 2` (`109 / 10 < 20`) while matching `G_F ^ 2` (`20`).
- `Papers.arxiv_2205_15235.erratum_lem2_outside_domain_counterexample`: outside-domain perturbed
  OMD witness (`x_1 = 3 • e₀ ∉ K`, regret `81 > 30`).
- `Papers.arxiv_2205_15235.erratum_thm_app_strong_convexity_modulus_counterexample`: diagonal
  diffeomorphism `q(u) = 2 • u` witness where every `C²` solution fails `StrongConvexOn K 1 R`.

## Source correspondence

- `algorithm.tex` (, line 32): `untransposedReparamOgdSeq`,
  `erratum_alg2_missing_jacobian_counterexample`.
- `analysis.tex` (, lines 74–78), `appendix.tex` (, lines 29, 31):
  `erratum_lem2_G_sq_vs_GF_sq_counterexample`, `erratum_lem2_outside_domain_counterexample`.
- `application.tex` (, , lines 17–40):
  `erratum_thm_app_strong_convexity_modulus_counterexample`.

## Formalization Notes

- Machine-checked `EuclideanSpace ℝ (Fin 1)` witnesses for all four statement discrepancies in
  `arXiv:2205.15235v2` (`algorithm.tex:32`, `analysis.tex:74–78`, `appendix.tex:29,31`,
  `application.tex:17–40`).
-/

public section

namespace Papers.arxiv_2205_15235

open Filter Set
open scoped BigOperators InnerProductSpace Topology

/-- Iterated Euclidean sequence on `K'` updating along the untransposed primal gradient
`gradient (f t) (q u_t)` rather than the chain-rule gradient `gradient (fun u ↦ f t (q u)) u_t`. -/
@[expose] noncomputable def untransposedReparamOgdSeq {d : ℕ} (K' : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (u₁ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => u₁
  | t + 1 => Optimization.convexProj K' (untransposedReparamOgdSeq K' q f η u₁ t -
      η • gradient (f t) (q (untransposedReparamOgdSeq K' q f η u₁ t)))

@[simp] theorem untransposedReparamOgdSeq_zero {d : ℕ} (K' : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (u₁ : EuclideanSpace ℝ (Fin d)) :
    untransposedReparamOgdSeq K' q f η u₁ 0 = u₁ := rfl

@[simp] theorem untransposedReparamOgdSeq_succ {d : ℕ} (K' : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (u₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    untransposedReparamOgdSeq K' q f η u₁ (t + 1) = Optimization.convexProj K'
      (untransposedReparamOgdSeq K' q f η u₁ t -
        η • gradient (f t) (q (untransposedReparamOgdSeq K' q f η u₁ t))) := rfl

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev box1 (r : ℝ) : Set E1 := {x | x 0 ∈ Icc (-r) r}
private noncomputable def e₀ : E1 := EuclideanSpace.single 0 1
private noncomputable abbrev proj0 : StrongDual ℝ E1 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)

private lemma e₀_apply_zero : e₀ 0 = 1 := by simp [e₀]
private lemma eq_smul_e₀ (x : E1) : x = (x 0) • e₀ := by
  ext i; rcases Subsingleton.elim i 0 with rfl; simp [e₀]
private lemma inner_e₀_left (x : E1) : ⟪e₀, x⟫_ℝ = x 0 := by
  simp [e₀, EuclideanSpace.inner_single_left]
private lemma norm_e₀ : ‖e₀‖ = 1 := by
  have hsq : ‖e₀‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_e₀_left, e₀_apply_zero]
  nlinarith [norm_nonneg e₀]
private lemma norm_eq_abs_apply_zero (x : E1) : ‖x‖ = |x 0| := by
  conv_lhs => rw [eq_smul_e₀ x]; rw [norm_smul, norm_e₀, mul_one, Real.norm_eq_abs]
private lemma inner_apply_zero (x y : E1) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  conv_lhs => rw [eq_smul_e₀ x]
  rw [inner_smul_left, inner_e₀_left, starRingEnd_apply, star_trivial]

private lemma box1_eq_closedBall (r : ℝ) : box1 r = Metric.closedBall 0 r := by
  ext x; simp only [box1, mem_ofPred_eq, mem_Icc, Metric.mem_closedBall, dist_zero_right,
    norm_eq_abs_apply_zero, abs_le]
private lemma isCompact_box1 (r : ℝ) : IsCompact (box1 r) :=
  box1_eq_closedBall r ▸ isCompact_closedBall 0 r
private lemma isClosed_box1 (r : ℝ) : IsClosed (box1 r) :=
  box1_eq_closedBall r ▸ Metric.isClosed_closedBall
private lemma convex_box1 (r : ℝ) : Convex ℝ (box1 r) :=
  box1_eq_closedBall r ▸ convex_closedBall 0 r
private lemma nonempty_box1 {r : ℝ} (hr : 0 ≤ r) : (box1 r).Nonempty := ⟨0, by simp [box1, hr]⟩
private lemma norm_le_of_mem_box1 {r : ℝ} {x : E1} (hx : x ∈ box1 r) : ‖x‖ ≤ r := by
  rwa [box1_eq_closedBall, Metric.mem_closedBall, dist_zero_right] at hx

private lemma sInf_image_eq_of_le {K : Set E1} {φ : E1 → ℝ} {xStar : E1}
    (hxStar : xStar ∈ K) (hle : ∀ x ∈ K, φ xStar ≤ φ x) : sInf (φ '' K) = φ xStar :=
  le_antisymm (csInf_le ⟨φ xStar, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩ ⟨xStar, hxStar, rfl⟩)
    (le_csInf ⟨φ xStar, xStar, hxStar, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx))

private lemma fderiv_const_smul_id (c : ℝ) (x : E1) :
    fderiv ℝ (fun u : E1 ↦ c • u) x = c • ContinuousLinearMap.id ℝ E1 :=
  ((hasFDerivAt_id x).const_smul c).fderiv

private lemma contDiff_const_mul_norm_sq {n : WithTop ℕ∞} (c : ℝ) :
    ContDiff ℝ n (fun x : E1 ↦ c * ‖x‖ ^ 2) := by
  have heq : (fun x : E1 ↦ c * ‖x‖ ^ 2) = fun x ↦ c * (proj0 x) ^ 2 := by
    ext x; rw [norm_eq_abs_apply_zero, sq_abs]; rfl
  exact heq ▸ contDiff_const.mul (proj0.contDiff.pow 2)

private lemma hasGradientAt_const_half_norm_sq (c : ℝ) (x : E1) :
    HasGradientAt (fun z : E1 ↦ (c / 2) * ‖z‖ ^ 2) (c • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]; convert (hasFDerivAt_half_norm_sq x).const_mul c using 1
  · ext z; ring
  · ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private lemma hessianOperator_const_half_norm_sq (c : ℝ) (x : E1) :
    TauCeti.hessianOperator (fun z : E1 ↦ (c / 2) * ‖z‖ ^ 2) x =
      c • ContinuousLinearMap.id ℝ E1 := by
  have hgrad : gradient (fun z : E1 ↦ (c / 2) * ‖z‖ ^ 2) = fun z ↦ c • z :=
    funext fun z ↦ (hasGradientAt_const_half_norm_sq c z).gradient
  rw [← TauCeti.fderiv_gradient, hgrad, fderiv_const_smul_id]

private lemma fderiv_d3_half_norm_sq_eq_zero (x : E1) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z : E1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2))) x = 0 := by
  let L : E1 →L[ℝ] StrongDual ℝ E1 :=
    (InnerProductSpace.toDual ℝ E1).toLinearIsometry.toContinuousLinearMap
  have hf1 : fderiv ℝ (fun z : E1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = L := by
    ext y v; rw [(hasFDerivAt_half_norm_sq y).fderiv]; rfl
  have hf2 : fderiv ℝ L = fun _ ↦ L := by ext y v w; rw [L.hasFDerivAt.fderiv]
  rw [hf1, hf2, fderiv_const_apply]

private lemma bregman_half_norm_sq_lipschitz_unit {x y₁ y₂ : E1}
    (hx : x ∈ box1 1) (hy₁ : y₁ ∈ box1 1) (hy₂ : y₂ ∈ box1 1) :
    |bregmanDivergence (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y₁ -
        bregmanDivergence (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y₂| ≤ 2 * ‖y₁ - y₂‖ := by
  rw [bregmanDivergence_half_norm_sq, bregmanDivergence_half_norm_sq]
  simp only [norm_eq_abs_apply_zero, sq_abs, PiLp.sub_apply]
  have hfac : (1 / 2 : ℝ) * (x 0 - y₁ 0) ^ 2 - (1 / 2 : ℝ) * (x 0 - y₂ 0) ^ 2 =
      ((1 / 2 : ℝ) * (y₁ 0 + y₂ 0) - x 0) * (y₁ 0 - y₂ 0) := by ring
  rw [hfac, abs_mul]; exact mul_le_mul_of_nonneg_right
    (abs_le.mpr ⟨by linarith [hx.2, hy₁.1, hy₂.1], by linarith [hx.1, hy₁.2, hy₂.2]⟩)
    (abs_nonneg _)

private lemma bregman_half_norm_sq_diam_unit {x y : E1} (hx : x ∈ box1 1) (hy : y ∈ box1 1) :
    bregmanDivergence (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y ≤ 2 := by
  rw [bregmanDivergence_half_norm_sq]
  have hxy : ‖x - y‖ ≤ 2 :=
    (norm_sub_le x y).trans (by linarith [norm_le_of_mem_box1 hx, norm_le_of_mem_box1 hy])
  nlinarith [norm_nonneg (x - y)]

private lemma hasGradientAt_linear_coord (c : ℝ) (x : E1) :
    HasGradientAt (fun z : E1 ↦ c * z 0) (c • e₀) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun z : E1 ↦ c * z 0) = InnerProductSpace.toDual ℝ E1 (c • e₀) := by
    ext z; simp [InnerProductSpace.toDual_apply_apply, inner_e₀_left]
  exact hfun ▸ (InnerProductSpace.toDual ℝ E1 (c • e₀)).hasFDerivAt

private lemma gradient_linear_coord (c : ℝ) (x : E1) :
    gradient (fun z : E1 ↦ c * z 0) x = c • e₀ := (hasGradientAt_linear_coord c x).gradient

private lemma boundedLossAndDiameter_linear {c : ℝ} (hc : 0 ≤ c) (T : ℕ) :
    BoundedLossAndDiameter (box1 1) (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (fun _ x ↦ c * x 0) T c 2 where
  G_F_nonneg := hc
  D_nonneg := by norm_num
  losses_convex _ _ := (c • proj0).toLinearMap.convexOn (convex_box1 1)
  losses_diff _ _ x _ := (hasGradientAt_linear_coord c x).differentiableAt
  losses_grad_le _ _ x _ := by
    rw [gradient_linear_coord c x, norm_smul, norm_e₀, mul_one, Real.norm_of_nonneg hc]
  bregman_diam_le _ hx _ hy := bregman_half_norm_sq_diam_unit hx hy

private lemma omdStep_half_norm_sq_eq_convexProj {K : Set E1}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    (f : E1 → ℝ) {η : ℝ} (hη : 0 < η) (x : E1) :
    omdStep K (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) f η x =
      Optimization.convexProj K (x - η • gradient f x) := by
  rw [omdStep_def, ← ogdStep_eq_bregmanProx hKne hKcl hKconv f hη x, ogdStep_def]

private noncomputable def mkScalarReparam1 (r c cInv a : ℝ) (q qInv : E1 → E1)
    (hr : 0 ≤ r) (hrc : |c| = r) (hcc : c * cInv = 1) (hac : 2 * a * c ^ 2 = 1)
    (hq : q = fun u ↦ c • u) (hqInv : qInv = fun x ↦ cInv • x) : ReparamJacobian 1 :=
  { K := box1 r, K' := box1 1, U := univ, U' := univ, R := fun x ↦ a * ‖x‖ ^ 2, q := q, qInv := qInv
    K_nonempty := nonempty_box1 hr, K_compact := isCompact_box1 r, K_convex := convex_box1 r
    K'_nonempty := nonempty_box1 (by norm_num), K'_compact := isCompact_box1 1
    K'_convex := convex_box1 1, U_open := isOpen_univ, U'_open := isOpen_univ
    K_subset_U := subset_univ _, K'_subset_U' := subset_univ _
    mapsTo_q := fun u hu ↦ by
      rw [hq]; rw [box1_eq_closedBall, Metric.mem_closedBall, dist_zero_right] at hu ⊢
      rw [norm_smul, Real.norm_eq_abs, hrc]; exact mul_le_of_le_one_right hr hu
    mapsTo_qInv := fun x hx ↦ by
      rw [hqInv]; rw [box1_eq_closedBall, Metric.mem_closedBall, dist_zero_right] at hx ⊢
      have hci : |cInv| * r = 1 := by rw [← hrc, ← abs_mul, mul_comm, hcc, abs_one]
      rw [norm_smul, Real.norm_eq_abs]; nlinarith [abs_nonneg cInv]
    leftInvOn := fun u _ ↦ by rw [hq, hqInv]; dsimp; rw [smul_smul, mul_comm, hcc, one_smul]
    rightInvOn := fun x _ ↦ by rw [hq, hqInv]; dsimp; rw [smul_smul, hcc, one_smul]
    q_contDiffOn := hq ▸ ((c • ContinuousLinearMap.id ℝ E1).contDiff).contDiffOn
    qInv_contDiffOn := hqInv ▸ ((cInv • ContinuousLinearMap.id ℝ E1).contDiff).contDiffOn
    R_contDiffOn := (contDiff_const_mul_norm_sq a).contDiffOn
    fderiv_qInv_comp_q := fun u _ ↦ by
      rw [hq, hqInv, fderiv_const_smul_id, fderiv_const_smul_id]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_smul]; rw [mul_comm, hcc, one_smul]
    fderiv_q_comp_qInv := fun x _ ↦ by
      rw [hq, hqInv, fderiv_const_smul_id, fderiv_const_smul_id]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_smul]; rw [hcc, one_smul]
    hessian_eq_jacInv := fun u _ ↦ by
      rw [hq, fderiv_const_smul_id]
      have hR : (fun x : E1 ↦ a * ‖x‖ ^ 2) = fun x ↦ ((2 * a) / 2) * ‖x‖ ^ 2 := by ext x; ring
      rw [hR, hessianOperator_const_half_norm_sq (2 * a), map_smul, ContinuousLinearMap.adjoint_id]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_smul]
      have hmul : 2 * a * (c * c) = 1 := by linear_combination hac
      rw [hmul, one_smul] }

private lemma reparamLipschitz_unitSign (c G : ℝ) (q qInv : E1 → E1)
    (hc : |c| = 1) (hcc : c * c = 1) (hq : q = fun u ↦ c • u) (hqInv : qInv = fun x ↦ c • x)
    (hG : 2 ≤ G) : ReparamLipschitz (mkScalarReparam1 1 c c (1 / 2) q qInv (by norm_num) hc hcc
      (by linear_combination hcc) hq hqInv) G where
  one_lt_G := by linarith
  q_lipschitz u _ v _ := by
    change ‖q u - q v‖ ≤ G * ‖u - v‖
    rw [hq, ← smul_sub, norm_smul, Real.norm_eq_abs, hc, one_mul]; nlinarith [norm_nonneg (u - v)]
  R_strongConvex := Optimization.strongConvexOn_half_norm_sq (convex_box1 1)
  R_fderiv_le x hx := by
    change ‖fderiv ℝ (fun z : E1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x‖ ≤ G
    rw [(hasFDerivAt_half_norm_sq x).fderiv, innerSL_apply_norm]; linarith [norm_le_of_mem_box1 hx]
  R_d3_le x _ := by
    change ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z : E1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2))) x‖ ≤ G
    rw [fderiv_d3_half_norm_sq_eq_zero x, norm_zero]; linarith
  qInv_fderiv_le x _ := by
    change ‖fderiv ℝ qInv x‖ ≤ G; rw [hqInv, fderiv_const_smul_id, norm_smul, Real.norm_eq_abs, hc]
    rw [one_mul]; exact ContinuousLinearMap.norm_id_le.trans (by linarith)
  qInv_d2_le x _ := by
    change ‖fderiv ℝ (fderiv ℝ qInv) x‖ ≤ G
    have hf1 : fderiv ℝ qInv = fun _ ↦ c • ContinuousLinearMap.id ℝ E1 := by
      ext y v; rw [hqInv, fderiv_const_smul_id]
    rw [hf1, fderiv_const_apply, norm_zero]; linarith
  bregman_lipschitz_right _ hx y₁ hy₁ y₂ hy₂ :=
    (bregman_half_norm_sq_lipschitz_unit hx hy₁ hy₂).trans (by nlinarith [norm_nonneg (y₁ - y₂)])

private noncomputable def negReparam1 : ReparamJacobian 1 :=
  mkScalarReparam1 1 (-1) (-1) (1 / 2) (fun u ↦ -u) (fun x ↦ -x)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ext u; simp) (by ext x; simp)

private noncomputable def idReparam1 : ReparamJacobian 1 :=
  mkScalarReparam1 1 1 1 (1 / 2) id id
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ext u; simp) (by ext x; simp)

private lemma convexProj_box1_apply_nonpos {v : E1} (hv : v 0 ≤ 0) :
    (Optimization.convexProj (box1 1) v) 0 = max (-1) (v 0) := by
  set p : E1 := (max (-1) (v 0)) • e₀
  have hp_mem : p ∈ box1 1 := by
    simp only [box1, p, mem_ofPred_eq, mem_Icc, PiLp.smul_apply, e₀_apply_zero, smul_eq_mul,
      mul_one]
    exact ⟨le_max_left _ _, max_le (by norm_num) (hv.trans (by norm_num))⟩
  have hp_eq : p = Optimization.convexProj (box1 1) v := by
    rw [Optimization.eq_convexProj_iff_inner_le_zero (nonempty_box1 (by norm_num))
      (isClosed_box1 1) (convex_box1 1)]
    refine ⟨hp_mem, fun y hy ↦ ?_⟩; rw [inner_apply_zero]
    simp only [p, PiLp.sub_apply, PiLp.smul_apply, e₀_apply_zero, smul_eq_mul, mul_one]
    rcases le_total (-1) (v 0) with hge | hle
    · rw [max_eq_right hge, sub_self, zero_mul]
    · rw [max_eq_left hle]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hy.1])
  rw [← hp_eq]; simp [p, e₀_apply_zero]

/-- **Counterexample for missing transposed Jacobian**:
on `EuclideanSpace ℝ (Fin 1)` with `K' = K = [-1, 1]`, `q(u) = -u`, `qInv(x) = -x`,
`R(x) = (1 / 2) * ‖x‖ ^ 2`, `G = 2`, and linear loss `f(x) = x 0` (`G_F = 1`, `D = 2`), starting
from `u₁ = 0`: at `η = 1 / 2`, chain-rule `reparamOgdSeq` matches `omdStep` (`q(u₂) = -1 / 2`),
whereas `untransposedReparamOgdSeq` moves strictly uphill to `+1 / 2`, and for every `0 ≤ η` and
`4 ≤ T` incurs linear regret `(T : ℝ) / 2 ≤ ocoRegret`. -/
theorem erratum_alg2_missing_jacobian_counterexample :
    ∃ (S : ReparamJacobian 1) (f : EuclideanSpace ℝ (Fin 1) → ℝ),
      S.K = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (-1 : ℝ) 1} ∧
      S.K' = {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Icc (-1 : ℝ) 1} ∧
      S.q = (fun u ↦ -u) ∧ S.qInv = (fun x ↦ -x) ∧
      S.R = (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∧ f = (fun x ↦ x 0) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ S.K' ∧ ReparamLipschitz S 2 ∧
      (∀ T : ℕ, BoundedLossAndDiameter S.K S.R (fun _ ↦ f) T 1 2) ∧
      S.q (reparamOgdSeq S.K' S.q (fun _ ↦ f) (1 / 2) 0 1) = omdStep S.K S.R f (1 / 2) (S.q 0) ∧
      S.q (untransposedReparamOgdSeq S.K' S.q (fun _ ↦ f) (1 / 2) 0 1) ≠
        S.q (reparamOgdSeq S.K' S.q (fun _ ↦ f) (1 / 2) 0 1) ∧
      f (S.q 0) < f (S.q (untransposedReparamOgdSeq S.K' S.q (fun _ ↦ f) (1 / 2) 0 1)) ∧
      (∀ η : ℝ, 0 ≤ η → ∀ T : ℕ, 4 ≤ T → (T : ℝ) / 2 ≤ ocoRegret S.K (fun _ ↦ f) T
        (fun t ↦ S.q (untransposedReparamOgdSeq S.K' S.q (fun _ ↦ f) η 0 t))) := by
  let f : E1 → ℝ := fun x ↦ x 0
  have hf_eq : f = fun z : E1 ↦ (1 : ℝ) * z 0 := by ext z; simp [f]
  have hgrad_f : ∀ x, gradient f x = e₀ := fun x ↦ by
    rw [hf_eq, gradient_linear_coord 1 x, one_smul]
  have hgrad_fq : ∀ u, gradient (fun z : E1 ↦ f (-z)) u = -e₀ := fun u ↦ by
    have hfq : (fun z : E1 ↦ f (-z)) = fun z ↦ (-1 : ℝ) * z 0 := by ext z; simp [f]
    rw [hfq, gradient_linear_coord (-1) u, neg_one_smul]
  have hKconv : Convex ℝ negReparam1.K := negReparam1.K_convex
  have hhalf_pos : (1 / 2 : ℝ) • e₀ ∈ negReparam1.K := by
    simp [negReparam1, mkScalarReparam1, box1, e₀_apply_zero]; norm_num
  have hhalf_neg : -((1 / 2 : ℝ) • e₀) ∈ negReparam1.K := by
    simp [negReparam1, mkScalarReparam1, box1, e₀_apply_zero]; norm_num
  have htrue_step :
      reparamOgdSeq negReparam1.K' negReparam1.q (fun _ ↦ f) (1 / 2) 0 1 = (1 / 2 : ℝ) • e₀ := by
    simp only [reparamOgdSeq_succ, reparamOgdSeq_zero, ogdStep_def]
    change Optimization.convexProj negReparam1.K
      (0 - (1 / 2 : ℝ) • gradient (fun u ↦ f (-u)) 0) = (1 / 2 : ℝ) • e₀
    rw [hgrad_fq 0, smul_neg, sub_neg_eq_add, zero_add]
    exact Optimization.convexProj_eq_self_of_mem hKconv hhalf_pos
  have hproj_neg :
      Optimization.convexProj negReparam1.K (0 - (1 / 2 : ℝ) • gradient f 0) =
        -((1 / 2 : ℝ) • e₀) := by
    rw [hgrad_f 0, zero_sub]; exact Optimization.convexProj_eq_self_of_mem hKconv hhalf_neg
  have homd_step :
      omdStep negReparam1.K negReparam1.R f (1 / 2) (negReparam1.q 0) = -((1 / 2 : ℝ) • e₀) := by
    change omdStep negReparam1.K (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) f (1 / 2) (-0) =
      -((1 / 2 : ℝ) • e₀)
    rw [neg_zero, omdStep_half_norm_sq_eq_convexProj negReparam1.K_nonempty (isClosed_box1 1)
      hKconv f (by norm_num) 0, hproj_neg]
  have hraw_step : untransposedReparamOgdSeq negReparam1.K' negReparam1.q (fun _ ↦ f) (1 / 2) 0 1 =
      -((1 / 2 : ℝ) • e₀) := by
    simp only [untransposedReparamOgdSeq_succ, untransposedReparamOgdSeq_zero]
    change Optimization.convexProj negReparam1.K (0 - (1 / 2 : ℝ) • gradient f (-0)) =
      -((1 / 2 : ℝ) • e₀)
    rwa [neg_zero]
  refine ⟨negReparam1, f, rfl, rfl, rfl, rfl, rfl, rfl,
    by simp [negReparam1, mkScalarReparam1, box1],
    reparamLipschitz_unitSign (-1) 2 (fun u ↦ -u) (fun x ↦ -x)
      (by norm_num) (by norm_num) (by ext u; simp) (by ext x; simp) le_rfl,
    fun T ↦ hf_eq ▸ boundedLossAndDiameter_linear zero_le_one T,
    by rw [htrue_step, homd_step]; rfl, ?_,
    by rw [hraw_step]; simp [negReparam1, mkScalarReparam1, f, e₀_apply_zero], ?_⟩
  · rw [hraw_step, htrue_step]; intro heq
    have h0 := congr_arg (fun z : E1 ↦ z 0) heq
    simp [negReparam1, mkScalarReparam1, e₀_apply_zero] at h0; norm_num at h0
  · intro η hη T hT
    have hnonpos : ∀ t : ℕ,
        (untransposedReparamOgdSeq negReparam1.K' negReparam1.q (fun _ ↦ f) η 0 t) 0 ≤ 0 := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
          rw [untransposedReparamOgdSeq_succ]
          set u_t := untransposedReparamOgdSeq negReparam1.K' negReparam1.q (fun _ ↦ f) η 0 t
          have hv0 : (u_t - η • gradient f (negReparam1.q u_t)) 0 ≤ 0 := by
            rw [hgrad_f]
            simp only [PiLp.sub_apply, PiLp.smul_apply, e₀_apply_zero, smul_eq_mul, mul_one]
            linarith
          change (Optimization.convexProj (box1 1) (u_t - η • gradient f (negReparam1.q u_t))) 0 ≤ 0
          rw [convexProj_box1_apply_nonpos hv0]; exact max_le (by norm_num) hv0
    have hsum_nonneg : 0 ≤ ∑ t : Fin T,
        f (negReparam1.q
          (untransposedReparamOgdSeq negReparam1.K' negReparam1.q (fun _ ↦ f) η 0 t)) :=
      Finset.sum_nonneg fun t _ ↦ by
        have ht := hnonpos t
        change 0 ≤ -(untransposedReparamOgdSeq negReparam1.K' negReparam1.q (fun _ ↦ f) η 0 t) 0
        linarith
    have hmin_mem : -e₀ ∈ negReparam1.K := by
      simp [negReparam1, mkScalarReparam1, box1, e₀_apply_zero]
    have hsInf : sInf ((fun x ↦ ∑ _ : Fin T, f x) '' negReparam1.K) = -(T : ℝ) := by
      rw [sInf_image_eq_of_le hmin_mem]; · simp [f, e₀_apply_zero]
      · intro x hx; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          f, PiLp.neg_apply, e₀_apply_zero, mul_neg, mul_one]
        nlinarith [hx.1, (Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
    rw [ocoRegret_def, hsInf]; linarith [show (4 : ℝ) ≤ T by exact_mod_cast hT]

/-- **Counterexample for `G ^ 2` vs `G_F ^ 2` in perturbed OMD**:
on `EuclideanSpace ℝ (Fin 1)` with `K' = K = [-1, 1]`, `q = qInv = id`,
`R(x) = (1 / 2) * ‖x‖ ^ 2`, `G = 3`, `T = 1`, `C = 0`, `f_0(x) = 10 * x 0` (`G_F = 10`, `D = 2`),
and `η = 1 / 5`, exact unperturbed OMD starting from `x_0 = e₀ ∈ K` stays inside `K` and suffers
exact regret `20`, strictly exceeding `109 / 10` (`G ^ 2`) while matching `20` (`G_F ^ 2`). -/
theorem erratum_lem2_G_sq_vs_GF_sq_counterexample :
    ∃ (S : ReparamJacobian 1) (f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (xSeq : ℕ → EuclideanSpace ℝ (Fin 1)),
      S.K = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (-1 : ℝ) 1} ∧
      S.K' = {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Icc (-1 : ℝ) 1} ∧
      S.q = id ∧ S.qInv = id ∧ S.R = (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
      f = (fun _ x ↦ 10 * x 0) ∧ ReparamLipschitz S 3 ∧ BoundedLossAndDiameter S.K S.R f 1 10 2 ∧
      (∀ t ≤ 1, xSeq t ∈ S.K) ∧
      (∀ t < 1, ‖xSeq (t + 1) - omdStep S.K S.R (f t) (1 / 5) (xSeq t)‖ ≤ 0) ∧
      ocoRegret S.K f 1 xSeq = 20 ∧
      (0 : ℝ) * (1 : ℝ) * 3 / (1 / 5) + 2 / (1 / 5) + (1 / 5) * (3 : ℝ) ^ 2 * (1 : ℝ) / 2 <
        ocoRegret S.K f 1 xSeq ∧
      ocoRegret S.K f 1 xSeq ≤
        (0 : ℝ) * (1 : ℝ) * 3 / (1 / 5) + 2 / (1 / 5) + (1 / 5) * (10 : ℝ) ^ 2 * (1 : ℝ) / 2 := by
  let f : ℕ → E1 → ℝ := fun _ x ↦ 10 * x 0
  let xSeq : ℕ → E1 := omdSeq idReparam1.K idReparam1.R f (1 / 5) e₀
  have he₀_mem : e₀ ∈ idReparam1.K := by simp [idReparam1, mkScalarReparam1, box1, e₀_apply_zero]
  have hne₀_mem : -e₀ ∈ idReparam1.K := by simp [idReparam1, mkScalarReparam1, box1, e₀_apply_zero]
  have hreg : ocoRegret idReparam1.K f 1 xSeq = 20 := by
    have hsInf : sInf ((fun x ↦ ∑ t : Fin 1, f t x) '' idReparam1.K) = -10 := by
      rw [sInf_image_eq_of_le hne₀_mem]
      · simp [f, e₀_apply_zero]
      · intro x hx; simp only [Fin.sum_univ_one, f, PiLp.neg_apply, e₀_apply_zero, mul_neg, mul_one]
        linarith [hx.1]
    rw [ocoRegret_def, hsInf]; simp [xSeq, f, e₀_apply_zero]; norm_num
  refine ⟨idReparam1, f, xSeq, rfl, rfl, rfl, rfl, rfl, rfl,
    reparamLipschitz_unitSign 1 3 id id
      (by norm_num) (by norm_num) (by ext u; simp) (by ext x; simp) (by norm_num),
    boundedLossAndDiameter_linear (by norm_num) 1,
    fun t _ ↦ omdSeq_mem idReparam1.K_compact idReparam1.K_nonempty
      idReparam1.R_continuousOn he₀_mem t,
    fun t _ ↦ by simp [xSeq], hreg, by rw [hreg]; norm_num, by rw [hreg]; norm_num⟩

private lemma hasGradientAt_pow_four_coord (x : E1) :
    HasGradientAt (fun z : E1 ↦ (z 0) ^ 4) ((4 * (x 0) ^ 3) • e₀) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h2 := proj0.hasFDerivAt (x := x).mul (proj0.hasFDerivAt (x := x))
  convert h2.mul h2 using 1
  · ext z; change (z 0) ^ 4 = (z 0 * z 0) * (z 0 * z 0); ring
  · ext v; simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, inner_e₀_left,
      starRingEnd_apply, star_trivial, add_apply, smul_apply, smul_eq_mul]
    change 4 * (x 0) ^ 3 * v 0 =
      (x 0 * x 0) * (x 0 * v 0 + x 0 * v 0) + (x 0 * x 0) * (x 0 * v 0 + x 0 * v 0); ring

private lemma convexOn_pow_four_coord {K : Set E1} (hK : Convex ℝ K) :
    ConvexOn ℝ K (fun z : E1 ↦ (z 0) ^ 4) := by
  let f' : E1 → StrongDual ℝ E1 := fun y ↦ (4 * (y 0) ^ 3) • proj0
  have hf' : ∀ z ∈ K, HasFDerivWithinAt (fun w : E1 ↦ (w 0) ^ 4) (f' z) K z := fun z _ ↦ by
    have heq : InnerProductSpace.toDual ℝ E1 ((4 * (z 0) ^ 3) • e₀) = f' z := by
      ext v; simp [f', proj0, InnerProductSpace.toDual_apply_apply, inner_e₀_left]
    exact (heq ▸ (hasGradientAt_pow_four_coord z).hasFDerivAt).hasFDerivWithinAt
  rw [convexOn_iff_tangent_le_of_hasFDerivWithinAt hK hf']; intro x _ y _
  change (y 0) ^ 4 + (4 * (y 0) ^ 3) * (x 0 - y 0) ≤ (x 0) ^ 4
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 0 + y 0), sq_nonneg (y 0)]

/-- **Counterexample for outside-domain perturbed OMD iterates**:
on `EuclideanSpace ℝ (Fin 1)` with `K' = K = [-1, 1]`, `q = qInv = id`,
`R(x) = (1 / 2) * ‖x‖ ^ 2`, `G = 3`, `T = 2`, `η = 1`, `C = 2`, `D = 2`, and `G_F = 4`
(`f_0 = 0`, `f_1(x) = (x 0) ^ 4`), a valid `C`-perturbed OMD sequence with `x_0 = e₀ ∈ K` and
`x_1 = 3 • e₀ ∉ K` incurs regret `81`, exceeding both `23` (`G ^ 2`) and `30` (`G_F ^ 2`). -/
theorem erratum_lem2_outside_domain_counterexample :
    ∃ (S : ReparamJacobian 1) (f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (xSeq : ℕ → EuclideanSpace ℝ (Fin 1)),
      S.K = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (-1 : ℝ) 1} ∧
      S.K' = {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Icc (-1 : ℝ) 1} ∧
      S.q = id ∧ S.qInv = id ∧ S.R = (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
      ReparamLipschitz S 3 ∧ BoundedLossAndDiameter S.K S.R f 2 4 2 ∧
      xSeq 0 ∈ S.K ∧ xSeq 1 ∉ S.K ∧
      (∀ t < 2, ‖xSeq (t + 1) - omdStep S.K S.R (f t) 1 (xSeq t)‖ ≤ 2) ∧
      ocoRegret S.K f 2 xSeq = 81 ∧
      (2 : ℝ) * (2 : ℝ) * 3 / 1 + 2 / 1 + 1 * (3 : ℝ) ^ 2 * (2 : ℝ) / 2 <
        ocoRegret S.K f 2 xSeq ∧
      (2 : ℝ) * (2 : ℝ) * 3 / 1 + 2 / 1 + 1 * (4 : ℝ) ^ 2 * (2 : ℝ) / 2 <
        ocoRegret S.K f 2 xSeq := by
  let f : ℕ → E1 → ℝ := fun t x ↦ if t = 0 then 0 else (x 0) ^ 4
  let xSeq : ℕ → E1
    | 0 => e₀
    | 1 => (3 : ℝ) • e₀
    | t + 2 => omdStep idReparam1.K idReparam1.R (f (t + 1)) 1 ((3 : ℝ) • e₀)
  have hKconv : Convex ℝ idReparam1.K := idReparam1.K_convex
  have he₀_mem : e₀ ∈ idReparam1.K := by simp [idReparam1, mkScalarReparam1, box1, e₀_apply_zero]
  have h0_mem : (0 : E1) ∈ idReparam1.K := by simp [idReparam1, mkScalarReparam1, box1]
  have homd0 : omdStep idReparam1.K idReparam1.R (f 0) 1 e₀ = e₀ := by
    have hf0 : f 0 = fun z : E1 ↦ (0 : ℝ) * z 0 := by ext z; simp [f]
    change omdStep idReparam1.K (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (f 0) 1 e₀ = e₀
    rw [omdStep_half_norm_sq_eq_convexProj idReparam1.K_nonempty (isClosed_box1 1)
      hKconv (f 0) zero_lt_one e₀, hf0, gradient_linear_coord 0 e₀, zero_smul, smul_zero, sub_zero]
    exact Optimization.convexProj_eq_self_of_mem hKconv he₀_mem
  have hreg : ocoRegret idReparam1.K f 2 xSeq = 81 := by
    have hsInf : sInf ((fun x ↦ ∑ t : Fin 2, f t x) '' idReparam1.K) = 0 := by
      rw [sInf_image_eq_of_le h0_mem]; · simp [f]
      · intro x _; rw [Fin.sum_univ_two, Fin.sum_univ_two]
        change 0 + (0 : ℝ) ^ 4 ≤ 0 + (x 0) ^ 4; nlinarith [sq_nonneg ((x 0) ^ 2)]
    rw [ocoRegret_def, hsInf, sub_zero, Fin.sum_univ_two]; simp [f, xSeq, e₀_apply_zero]; norm_num
  refine ⟨idReparam1, f, xSeq, rfl, rfl, rfl, rfl, rfl, reparamLipschitz_unitSign 1 3 id id
      (by norm_num) (by norm_num) (by ext u; simp) (by ext x; simp) (by norm_num),
    ?_, he₀_mem, by simp [idReparam1, mkScalarReparam1, box1, xSeq, e₀_apply_zero],
    ?_, hreg, by rw [hreg]; norm_num, by rw [hreg]; norm_num⟩
  · refine ⟨by norm_num, by norm_num, ?_, ?_, ?_,
      fun _ hx _ hy ↦ bregman_half_norm_sq_diam_unit hx hy⟩
    · intro t ht; rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht0 | rfl
      · rcases Nat.lt_one_iff.mp ht0 with rfl; exact convexOn_const 0 hKconv
      · exact convexOn_pow_four_coord hKconv
    · intro t _ x _; by_cases ht0 : t = 0
      · subst ht0; exact differentiableAt_const 0
      · simp only [f, ht0, ↓reduceIte]; exact (hasGradientAt_pow_four_coord x).differentiableAt
    · intro t _ x hx; by_cases ht0 : t = 0
      · subst ht0; have hf0 : f 0 = fun z : E1 ↦ (0 : ℝ) * z 0 := by ext z; simp [f]
        rw [hf0, gradient_linear_coord 0 x, zero_smul, norm_zero]; norm_num
      · simp only [f, ht0, ↓reduceIte]
        rw [(hasGradientAt_pow_four_coord x).gradient, norm_smul, norm_e₀, mul_one,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_pow]
        have habs : |x 0| ≤ 1 := norm_eq_abs_apply_zero x ▸ norm_le_of_mem_box1 hx
        linarith [pow_le_one₀ (abs_nonneg _) habs (n := 3)]
  · intro t ht; rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht0 | rfl
    · rcases Nat.lt_one_iff.mp ht0 with rfl; simp only [xSeq, homd0]
      have hsub : (3 : ℝ) • e₀ - e₀ = (2 : ℝ) • e₀ := by
        ext i; rcases Subsingleton.elim i 0 with rfl; simp; ring
      rw [hsub, norm_smul, norm_e₀]; norm_num
    · simp [xSeq]

private lemma eq_of_hasDerivAt_zero_Icc {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hd : ∀ s ∈ Icc a b, HasDerivAt φ 0 s) : φ b = φ a := by
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs ↦ (hd s hs).hasDerivWithinAt) (fun _ _ ↦ le_rfl) b ⟨hab, le_rfl⟩
  rwa [norm_zero, zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hmvt

/-- Counterexample for `1`-strong convexity modulus of unscaled ODE regularizer:
for `K' = [-1, 1]`, `q(u) = 2 • u`, `qInv(x) = (1 / 2) • x`, and `K = q '' K' = [-2, 2]` on
`EuclideanSpace ℝ (Fin 1)`, `q` is a `C³` global diffeomorphism with diagonal Jacobian `2 • id`,
an explicit `(1 / 4)`-strongly convex `S₀ : ReparamJacobian 1` exists, and every `C²` regularizer
`R` on open `U ⊇ K` satisfying `(hessianOperator R (q u)) ∘L (fderiv ℝ q u ∘L (fderiv ℝ q u)†) = id`
on `K'` has `(1 / 2) * R (2 • e₀) + (1 / 2) * R ((-2) • e₀) - R 0 = 1 / 2` and fails
`StrongConvexOn K 1 R` (hence no `S : ReparamJacobian 1` with `S.K' = K', S.q = q` admits
`ReparamLipschitz S G`). -/
theorem erratum_thm_app_strong_convexity_modulus_counterexample :
    let K' : Set (EuclideanSpace ℝ (Fin 1)) := {u | u 0 ∈ Icc (-1 : ℝ) 1}
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-2 : ℝ) 2}
    let q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun u ↦ (2 : ℝ) • u
    let qInv : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (1 / 2 : ℝ) • x
    K'.Nonempty ∧ IsCompact K' ∧ Convex ℝ K' ∧ q '' K' = K ∧ K.Nonempty ∧ IsCompact K ∧
    Convex ℝ K ∧ ContDiff ℝ 3 q ∧ ContDiff ℝ 3 qInv ∧ Function.LeftInverse qInv q ∧
    Function.RightInverse qInv q ∧
    (∀ u : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ q u = (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) ∧
    (∃ S₀ : ReparamJacobian 1, S₀.K = K ∧ S₀.K' = K' ∧ S₀.q = q ∧ S₀.qInv = qInv ∧
      S₀.R = (fun x ↦ (1 / 8 : ℝ) * ‖x‖ ^ 2) ∧ StrongConvexOn S₀.K (1 / 4) S₀.R) ∧
    (∀ (R : EuclideanSpace ℝ (Fin 1) → ℝ) (U : Set (EuclideanSpace ℝ (Fin 1))),
      IsOpen U → K ⊆ U → ContDiffOn ℝ 2 R U →
      (∀ u ∈ K', (TauCeti.hessianOperator R (q u)).comp
        ((fderiv ℝ q u).comp (fderiv ℝ q u).adjoint) = ContinuousLinearMap.id ℝ _) →
      (1 / 2 : ℝ) * R ((2 : ℝ) • EuclideanSpace.single 0 1) +
        (1 / 2 : ℝ) * R ((-2 : ℝ) • EuclideanSpace.single 0 1) - R 0 = 1 / 2 ∧
        ¬ StrongConvexOn K 1 R) ∧
    (∀ S : ReparamJacobian 1, S.K' = K' → S.q = q →
      ¬ StrongConvexOn S.K 1 S.R ∧ ∀ G : ℝ, ¬ ReparamLipschitz S G) := by
  intro K' K q qInv
  let S₀ : ReparamJacobian 1 := mkScalarReparam1 2 2 (1 / 2) (1 / 8) q qInv
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
  have hfq : ∀ u : E1, fderiv ℝ q u = (2 : ℝ) • ContinuousLinearMap.id ℝ E1 :=
    fderiv_const_smul_id 2
  have himg : q '' K' = K := by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩; simp only [K', K, q, mem_ofPred_eq, mem_Icc, PiLp.smul_apply,
        smul_eq_mul] at hu ⊢; exact ⟨by linarith, by linarith⟩
    · intro hx; refine ⟨qInv x, ?_, by simp [q, qInv, smul_smul]⟩
      simp only [K', K, qInv, mem_ofPred_eq, mem_Icc, PiLp.smul_apply, smul_eq_mul] at hx ⊢
      exact ⟨by linarith, by linarith⟩
  have hmain : ∀ (R : E1 → ℝ) (U : Set E1), IsOpen U → K ⊆ U → ContDiffOn ℝ 2 R U →
      (∀ u ∈ K', (TauCeti.hessianOperator R (q u)).comp
        ((fderiv ℝ q u).comp (fderiv ℝ q u).adjoint) = ContinuousLinearMap.id ℝ _) →
      (1 / 2 : ℝ) * R ((2 : ℝ) • e₀) + (1 / 2 : ℝ) * R ((-2 : ℝ) • e₀) - R 0 = 1 / 2 ∧
        ¬ StrongConvexOn K 1 R := by
    intro R U hUopen hKU hRC2 hhess
    let g : ℝ → ℝ := fun t ↦ R (t • e₀); let g' : ℝ → ℝ := fun t ↦ (gradient R (t • e₀)) 0
    have htK : ∀ t ∈ Icc (-2 : ℝ) 2, t • e₀ ∈ K := fun t ht ↦ by simpa [K, e₀_apply_zero] using ht
    have hRC2_at : ∀ t ∈ Icc (-2 : ℝ) 2, ContDiffAt ℝ 2 R (t • e₀) := fun t ht ↦
      hRC2.contDiffAt (hUopen.mem_nhds (hKU (htK t ht)))
    have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := fun t ↦ by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const e₀
    have hg_deriv : ∀ t ∈ Icc (-2 : ℝ) 2, HasDerivAt g (g' t) t := fun t ht ↦ by
      have hRdiff : DifferentiableAt ℝ R (t • e₀) := (hRC2_at t ht).differentiableAt (by norm_num)
      have hc : HasDerivAt g (fderiv ℝ R (t • e₀) e₀) t :=
        hRdiff.hasFDerivAt.comp_hasDerivAt t (hγ t)
      have hval : fderiv ℝ R (t • e₀) e₀ = g' t := by
        rw [hRdiff.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
          inner_apply_zero, e₀_apply_zero, mul_one]
      exact hval ▸ hc
    have hg'_deriv : ∀ t ∈ Icc (-2 : ℝ) 2, HasDerivAt g' (1 / 4) t := fun t ht ↦ by
      have huK' : (t / 2) • e₀ ∈ K' := by
        simp only [K', mem_ofPred_eq, mem_Icc, PiLp.smul_apply, e₀_apply_zero, smul_eq_mul,
          mul_one]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hqu : q ((t / 2) • e₀) = t • e₀ := by simp only [q, smul_smul]; congr 1; ring
      have hh := hhess _ huK'
      rw [hfq, map_smul, ContinuousLinearMap.adjoint_id, hqu] at hh
      have hh_e₀ := DFunLike.congr_fun hh e₀
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_smul, map_smul] at hh_e₀
      have hh0 : (TauCeti.hessianOperator R (t • e₀) e₀) 0 = 1 / 4 := by
        have h4 := congr_arg (fun z : E1 ↦ z 0) hh_e₀
        simp only [PiLp.smul_apply, e₀_apply_zero, smul_eq_mul] at h4; linarith
      let toGrad := (InnerProductSpace.toDual ℝ E1).symm.toLinearIsometry.toContinuousLinearMap
      have hgrad_diff : DifferentiableAt ℝ (gradient R) (t • e₀) := toGrad.differentiableAt.comp _
        (((hRC2_at t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      have hc := proj0.hasFDerivAt.comp_hasDerivAt t
        (hgrad_diff.hasFDerivAt.comp_hasDerivAt t (hγ t))
      rw [TauCeti.fderiv_gradient] at hc
      change HasDerivAt g' ((TauCeti.hessianOperator R (t • e₀) e₀) 0) t at hc; exact hh0 ▸ hc
    have hψ'_eq : ∀ t ∈ Icc (0 : ℝ) 2, g' t - g' (-t) - (1 / 2 : ℝ) * t = 0 := fun t ht ↦ by
      have hd : ∀ s ∈ Icc (0 : ℝ) t,
          HasDerivAt (fun r ↦ g' r - g' (-r) - (1 / 2 : ℝ) * r) 0 s := fun s hs ↦ by
        have hs2 : s ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hs.1], hs.2.trans ht.2⟩
        have hns2 : -s ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hs.2, ht.2], by linarith [hs.1]⟩
        have hneg := (hg'_deriv (-s) hns2).comp s (hasDerivAt_id s).neg
        convert ((hg'_deriv s hs2).sub hneg).sub ((hasDerivAt_id s).const_mul (1 / 2 : ℝ)) using 1
        · ext r; simp
        · norm_num
      linarith [eq_of_hasDerivAt_zero_Icc ht.1 hd]
    have hψ_eq : g 2 + g (-2) - (1 / 4 : ℝ) * (2 * 2) = g 0 + g (-0) - (1 / 4 : ℝ) * (0 * 0) :=
      eq_of_hasDerivAt_zero_Icc (φ := fun r ↦ g r + g (-r) - (1 / 4 : ℝ) * (r * r))
        (by norm_num : (0 : ℝ) ≤ 2) fun s hs ↦ by
        have hs2 : s ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hs.1], hs.2⟩
        have hns2 : -s ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hneg := (hg_deriv (-s) hns2).comp s (hasDerivAt_id s).neg
        have hsq := (hasDerivAt_id s).mul (hasDerivAt_id s)
        convert ((hg_deriv s hs2).add hneg).sub (hsq.const_mul (1 / 4 : ℝ)) using 1
        · ext r; simp
        · simp only [id_eq]; linarith [hψ'_eq s hs]
    have hmid : (1 / 2 : ℝ) * R ((2 : ℝ) • e₀) + (1 / 2 : ℝ) * R ((-2 : ℝ) • e₀) - R 0 = 1 / 2 := by
      have hg0 : g 0 = R 0 ∧ g (-0) = R 0 := ⟨by simp [g], by simp [g]⟩
      change (1 / 2 : ℝ) * g 2 + (1 / 2 : ℝ) * g (-2) - R 0 = 1 / 2; linarith [hg0.1, hg0.2]
    refine ⟨hmid, fun hsc ↦ ?_⟩
    have hineq := hsc.2 (htK 2 ⟨by norm_num, by norm_num⟩) (htK (-2) ⟨by norm_num, by norm_num⟩)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hcomb : (1 / 2 : ℝ) • ((2 : ℝ) • e₀) + (1 / 2 : ℝ) • ((-2 : ℝ) • e₀) = 0 := by
      ext i; rcases Subsingleton.elim i 0 with rfl; simp
    have hdiff : (2 : ℝ) • e₀ - (-2 : ℝ) • e₀ = (4 : ℝ) • e₀ := by
      ext i; rcases Subsingleton.elim i 0 with rfl; simp; ring
    rw [hcomb, hdiff, norm_smul, norm_e₀] at hineq
    simp only [smul_eq_mul] at hineq; norm_num at hineq; rw [neg_smul] at hmid; linarith
  refine ⟨nonempty_box1 (by norm_num), isCompact_box1 1, convex_box1 1, himg,
    nonempty_box1 (by norm_num), isCompact_box1 2, convex_box1 2,
    ((2 : ℝ) • ContinuousLinearMap.id ℝ E1).contDiff,
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E1).contDiff,
    fun u ↦ by simp [q, qInv, smul_smul], fun x ↦ by simp [q, qInv, smul_smul],
    hfq, ⟨S₀, rfl, rfl, rfl, rfl, by ext x; rfl, ?_⟩, hmain, ?_⟩
  · rw [strongConvexOn_iff_convex]
    have hzero : (fun z : E1 ↦ (1 / 8 : ℝ) * ‖z‖ ^ 2 - (1 / 4 : ℝ) / 2 * ‖z‖ ^ 2) =
        fun _ ↦ 0 := by ext z; ring
    exact hzero ▸ convexOn_const 0 (convex_box1 2)
  · intro S hSK' hSq
    have hKsub : K ⊆ S.K := by rw [← himg, ← hSK', ← hSq]; exact S.mapsTo_q.image_subset
    have hhess' : ∀ u ∈ K', (TauCeti.hessianOperator S.R (q u)).comp
        ((fderiv ℝ q u).comp (fderiv ℝ q u).adjoint) = ContinuousLinearMap.id ℝ _ := by
      intro u hu; rw [← hSq]; exact S.hessian_eq_jacInv u (hSK' ▸ hu)
    have hnotK := (hmain S.R S.U S.U_open (hKsub.trans S.K_subset_U)
      (S.R_contDiffOn.of_le (by norm_num)) hhess').2
    have hnotSK : ¬ StrongConvexOn S.K 1 S.R := fun hsc ↦ hnotK ⟨convex_box1 2,
      fun _ hx _ hy _ _ ha hb hab ↦ hsc.2 (hKsub hx) (hKsub hy) ha hb hab⟩
    exact ⟨hnotSK, fun _ hL ↦ hnotSK hL.R_strongConvex⟩

end Papers.arxiv_2205_15235
