module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, Xiaoxi Jia, Christian
   Kanzow, Patrick Mehlitz, "Constrained composite optimization and augmented Lagrangian
   methods", arXiv:2203.05276 (v1), https://arxiv.org/abs/2203.05276, DOI:
   https://doi.org/10.1007/s10107-022-01922-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05276.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stationarity Conditions, AM-Regularity, and Slack Reformulation Equivalences

First-order stationarity theory for the constrained composite optimization problem `(P)` and its
slack reformulation `(P_S)` from Section 2.2 and Section 3.0 of De Marchi–Jia–Kanzow–Mehlitz
(`arXiv:2203.05276v1`), proved entirely under standard Lean axioms.

## Main declarations

- `isAMStationary_of_isLocalMinimizer` (Proposition 2.5): every local minimizer of `(P)` is
  AM-stationary, via the quadratic penalized surrogate problem `(P(k))`.
- `isMStationary_of_isAMRegular_of_isAMStationary`,
  `isMStationary_of_isAMRegular_of_isLocalMinimizer` (Corollary 2.7): every AM-regular
  AM-stationary point (in particular, every AM-regular local minimizer) of `(P)` is M-stationary.
- `isAMRegular_of_locallyLipschitz`: reduction of AM-regularity to the constraint-only outer
  semicontinuity condition when `g` is locally Lipschitz around `x*`.
- `isAMRegular_of_forall_contDiff_isAMStationary_imp_isMStationary`: AM-regularity is the weakest
  strict qualification condition ensuring AM-stationarity implies M-stationarity for all smooth
  terms `f`.
- `isFeasible_slack_iff`, `isGlobalMin_iff_slack`, `isLocalMinimizer_iff_slack`,
  `fderiv_slackConstraint_adjoint`, `innerLimitingSubdiff_slackComposite`,
  `isMStationary_iff_slack`, and `isAMStationary_iff_slack` (Lemma 3.1): exact correspondence of
  feasibility, global/local minimizers, M-stationarity, and AM-stationarity between `(P)` and
  `(P_S)`.

## Source correspondence

Anchored to `arXiv:2203.05276v1`:

- `prop:minimizers_AM_stationary` (`TeX/Text/StationarityConcepts.tex:101-215`):
  `isAMStationary_of_isLocalMinimizer`.
- `eq:AM_regularity_Lipschitzian_setting` (`TeX/Text/StationarityConcepts.tex:241-251`):
  `isAMRegular_of_locallyLipschitz`.
- `cor:AMregular_points` (`TeX/Text/StationarityConcepts.tex:265-270`):
  `isMStationary_of_isAMRegular_of_isAMStationary`,
  `isMStationary_of_isAMRegular_of_isLocalMinimizer`.
- Weakest strict qualification condition (`TeX/Text/StationarityConcepts.tex:273-281`):
  `isAMRegular_of_forall_contDiff_isAMStationary_imp_isMStationary`.
- Slack reformulation equivalences & Lemma 3.1 (`TeX/Text/ALM/ALM.tex:17-57`):
  `isFeasible_slack_iff`, `isGlobalMin_iff_slack`, `isLocalMinimizer_iff_slack`,
  `fderiv_slackConstraint_adjoint`, `innerLimitingSubdiff_slackComposite`,
  `isMStationary_iff_slack`, `isAMStationary_iff_slack`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2203_05276

section LocalMinimizerAMStationary

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma lowerSemicontinuous_coe_add {Z : Type*} [TopologicalSpace Z]
    {a : Z → ℝ} {b : Z → EReal} (ha : Continuous a) (hb : LowerSemicontinuous b) :
    LowerSemicontinuous (fun z ↦ (a z : EReal) + b z) :=
  ((EReal.continuous_coe_iff.mpr continuous_id).comp ha).lowerSemicontinuous.add' hb fun z ↦
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top (a z))) (Or.inl (EReal.coe_ne_bot (a z)))

private lemma le_of_lowerSemicontinuous_of_tendsto {Z : Type*} [TopologicalSpace Z]
    {φ : Z → EReal} {u : ℕ → Z} {x : Z} {M : EReal}
    (hφ : LowerSemicontinuous φ) (hu : Tendsto u atTop (𝓝 x)) (hle : ∀ n, φ (u n) ≤ M) :
    φ x ≤ M := by
  by_contra hlt
  push Not at hlt
  rcases (hu.eventually (hφ x M hlt)).exists with ⟨n, hn⟩
  exact not_lt_of_ge (hle n) hn

private lemma not_top_le_coe_real (r : ℝ) : ¬ ((⊤ : EReal) ≤ (r : EReal)) :=
  not_le_of_gt (EReal.coe_lt_top r)

private lemma hasGradientAt_penalizedSurrogate [CompleteSpace X] [CompleteSpace Y]
    {f : X → ℝ} {c : X → Y} (xStar : X) (m : ℝ) {p : WithLp 2 (X × Y)}
    (hf : DifferentiableAt ℝ f p.fst) (hc : DifferentiableAt ℝ c p.fst) :
    HasGradientAt
      (fun q : WithLp 2 (X × Y) ↦
        f q.fst + (m / 2) * ‖c q.fst - q.snd‖ ^ 2 + (1 / 2 : ℝ) * ‖q.fst - xStar‖ ^ 2)
      (WithLp.toLp 2
        (gradient f p.fst + m • (fderiv ℝ c p.fst).adjoint (c p.fst - p.snd) + (p.fst - xStar),
          -(m • (c p.fst - p.snd)))) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set r : Y := c p.fst - p.snd
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).toContinuousLinearMap
  let pFst : WithLp 2 (X × Y) →L[ℝ] X := (ContinuousLinearMap.fst ℝ X Y).comp e
  let pSnd : WithLp 2 (X × Y) →L[ℝ] Y := (ContinuousLinearMap.snd ℝ X Y).comp e
  have hsq_r : HasFDerivAt (fun v : Y ↦ ‖v‖ ^ 2) ((2 : ℝ) • innerSL ℝ r) r := by
    simpa only [sub_zero] using (TauCeti.hasFDerivAt_norm_sq_sub (0 : Y) r).congr_fderiv
      (by ext v; simp [two_smul])
  have hsq_x : HasFDerivAt (fun x : X ↦ ‖x - xStar‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (p.fst - xStar)) p.fst :=
    (TauCeti.hasFDerivAt_norm_sq_sub xStar p.fst).congr_fderiv (by ext v; simp [two_smul])
  have hpen := (hsq_r.comp p ((hc.hasFDerivAt.comp p pFst.hasFDerivAt).sub
    pSnd.hasFDerivAt)).const_mul (m / 2)
  have hprox := (hsq_x.comp p pFst.hasFDerivAt).const_mul (1 / 2 : ℝ)
  refine (((hf.hasFDerivAt.comp p pFst.hasFDerivAt).add hpen).add hprox).congr_fderiv ?_
  ext q
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.coe_comp, FunLike.coe_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    Function.comp_apply, innerSL_apply_apply, WithLp.prod_inner_apply, smul_eq_mul, pFst, pSnd]
  have hp1 : ContinuousLinearMap.fst ℝ X Y (e q) = q.fst := rfl
  have hp2 : ContinuousLinearMap.snd ℝ X Y (e q) = q.snd := rfl
  rw [hp1, hp2]
  have hgradf : fderiv ℝ f p.fst q.fst = ⟪gradient f p.fst, q.fst⟫ := by
    rw [hf.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  have hadj : ⟪(fderiv ℝ c p.fst).adjoint r, q.fst⟫ = ⟪r, fderiv ℝ c p.fst q.fst⟫ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  change fderiv ℝ f p.fst q.fst +
      (m / 2) * (2 * ⟪r, fderiv ℝ c p.fst q.fst - q.snd⟫) +
      (1 / 2 : ℝ) * (2 * ⟪p.fst - xStar, q.fst⟫) =
    ⟪gradient f p.fst + m • (fderiv ℝ c p.fst).adjoint r + (p.fst - xStar), q.fst⟫ +
      ⟪-(m • r), q.snd⟫
  rw [hgradf, inner_add_left, inner_add_left, inner_smul_left, inner_neg_left, inner_smul_left,
    hadj, inner_sub_right]
  simp only [conj_trivial]
  ring

/-- **Proposition 2.5 (`prop:minimizers_AM_stationary`)**: Every local minimizer of `(P)` is an
asymptotically M-stationary point of `(P)`. -/
theorem isAMStationary_of_isLocalMinimizer [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {xStar : X}
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c)
    (hg_prop : IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hD_cl : IsClosed D) (hmin : IsLocalMinimizer f g c D xStar) :
    IsAMStationary f g c D xStar := by
  rcases isLocalMinimizer_iff.mp hmin with ⟨hfeas, hloc⟩
  have hfeas_def := isFeasible_def f g c D xStar ▸ hfeas
  have hxStar_eff := mem_effDomain_iff.mp hfeas_def.1
  have hq_lsc : LowerSemicontinuous (compositeObj f g) :=
    compositeObj_def f g ▸ lowerSemicontinuous_coe_add hf.continuous hg_lsc
  rcases Metric.nhds_basis_ball.eventually_iff.mp (eventually_nhdsWithin_iff.mp hloc) with
    ⟨r, hr, hball⟩
  set ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hr
  have hmin_ball : ∀ z ∈ Metric.closedBall xStar ε,
      IsFeasible f g c D z → compositeObj f g xStar ≤ compositeObj f g z :=
    fun z hz hzf ↦ hball (Metric.closedBall_subset_ball (half_lt_self hr) hz) hzf
  let K_set : Set (WithLp 2 (X × Y)) :=
    {p | p.fst ∈ Metric.closedBall xStar ε ∧ p.snd ∈ D ∩ Metric.closedBall (c xStar) 1}
  let pStar : WithLp 2 (X × Y) := WithLp.toLp 2 (xStar, c xStar)
  have hpStar_mem : pStar ∈ K_set :=
    ⟨Metric.mem_closedBall_self hε.le, (isFeasible_iff.mp hfeas).2,
      Metric.mem_closedBall_self zero_le_one⟩
  have hK_compact : IsCompact K_set := by
    have hK_eq : K_set = (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm ''
        (Metric.closedBall xStar ε ×ˢ (D ∩ Metric.closedBall (c xStar) 1)) := by
      ext p; exact ⟨fun hp ↦ ⟨(p.fst, p.snd), hp, rfl⟩, fun ⟨⟨_, _⟩, hxs, hp_eq⟩ ↦ hp_eq ▸ hxs⟩
    rw [hK_eq]
    exact ((isCompact_closedBall xStar ε).prod
      ((isCompact_closedBall (c xStar) 1).inter_left hD_cl)).image
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.continuous
  let ψ : ℕ → WithLp 2 (X × Y) → ℝ := fun k p ↦
    f p.fst + ((k : ℝ) / 2) * ‖c p.fst - p.snd‖ ^ 2 + (1 / 2 : ℝ) * ‖p.fst - xStar‖ ^ 2
  let φ : ℕ → WithLp 2 (X × Y) → EReal := fun k p ↦ (ψ k p : EReal) + g p.fst
  have hcont_fst : Continuous (@WithLp.fst 2 X Y) := WithLp.continuous_fst 2 X Y
  have hcont_snd : Continuous (@WithLp.snd 2 X Y) := WithLp.continuous_snd 2 X Y
  have hφ_lsc : ∀ k, LowerSemicontinuous (φ k) := fun k ↦ by
    have hψ_cont : Continuous (ψ k) :=
      ((hf.continuous.comp hcont_fst).add
        (continuous_const.mul (((hc.continuous.comp hcont_fst).sub hcont_snd).norm.pow 2))).add
        (continuous_const.mul ((hcont_fst.sub continuous_const).norm.pow 2))
    exact lowerSemicontinuous_coe_add hψ_cont
      (fun z y hy ↦ hcont_fst.continuousAt.eventually (hg_lsc z.fst y hy))
  choose p hp_mem hp_min using fun k : ℕ ↦
    ((hφ_lsc k).lowerSemicontinuousOn K_set).exists_isMinOn ⟨pStar, hpStar_mem⟩ hK_compact
  rcases hK_compact.tendsto_subseq hp_mem with ⟨pTilde, hpTilde_mem, idx, hidx_mono, hp_lim⟩
  let x : ℕ → X := fun j ↦ (p (idx j)).fst
  let s : ℕ → Y := fun j ↦ (p (idx j)).snd
  have hx_lim : Tendsto x atTop (𝓝 pTilde.fst) := (hcont_fst.tendsto pTilde).comp hp_lim
  have hs_lim : Tendsto s atTop (𝓝 pTilde.snd) := (hcont_snd.tendsto pTilde).comp hp_lim
  have hφ_pStar : ∀ k, φ k pStar = compositeObj f g xStar := fun k ↦ by
    change ((f xStar + ((k : ℝ) / 2) * ‖c xStar - c xStar‖ ^ 2 +
      (1 / 2 : ℝ) * ‖xStar - xStar‖ ^ 2 : ℝ) : EReal) + g xStar = compositeObj f g xStar
    rw [compositeObj_apply, sub_self, sub_self, norm_zero, norm_zero]
    congr 1; congr 1; ring
  have hφ_eq : ∀ k (q : WithLp 2 (X × Y)), φ k q = compositeObj f g q.fst +
      ((((k : ℝ) / 2) * ‖c q.fst - q.snd‖ ^ 2 + (1 / 2 : ℝ) * ‖q.fst - xStar‖ ^ 2 : ℝ) : EReal) :=
    fun k q ↦ by
      simp only [φ, ψ, compositeObj_apply]
      have hre : ((f q.fst + ((k : ℝ) / 2) * ‖c q.fst - q.snd‖ ^ 2 +
          (1 / 2 : ℝ) * ‖q.fst - xStar‖ ^ 2 : ℝ) : EReal) = (f q.fst : EReal) +
          ((((k : ℝ) / 2) * ‖c q.fst - q.snd‖ ^ 2 +
            (1 / 2 : ℝ) * ‖q.fst - xStar‖ ^ 2 : ℝ) : EReal) := by
        rw [← EReal.coe_add]; congr 1; ring
      rw [hre]; abel
  rcases (hq_lsc.lowerSemicontinuousOn (Metric.closedBall xStar ε)).exists_isMinOn
      ⟨xStar, Metric.mem_closedBall_self hε.le⟩ (isCompact_closedBall xStar ε) with
    ⟨z₀, _, hz₀_min⟩
  have hq_ne_bot : ∀ z, compositeObj f g z ≠ ⊥ := fun z hbot ↦ by
    cases hgz_eq : g z with
    | bot => exact (isProperPotential_iff.mp hg_prop).1 z hgz_eq
    | top =>
      rw [compositeObj_apply, hgz_eq, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hbot
      exact top_ne_bot hbot
    | coe _ =>
      rw [compositeObj_apply, hgz_eq, ← EReal.coe_add] at hbot
      exact EReal.coe_ne_bot _ hbot
  set Qstar : ℝ := (compositeObj f g xStar).toReal
  have hq_xStar_fin : compositeObj f g xStar = (Qstar : EReal) :=
    (EReal.coe_toReal hxStar_eff.2 hxStar_eff.1).symm
  have hz₀_ne_top : compositeObj f g z₀ ≠ ⊤ := fun htop ↦ by
    have hle := isMinOn_iff.mp hz₀_min xStar (Metric.mem_closedBall_self hε.le)
    rw [htop, hq_xStar_fin] at hle
    exact not_top_le_coe_real Qstar hle
  set M : ℝ := (compositeObj f g z₀).toReal
  have hz₀_fin : compositeObj f g z₀ = (M : EReal) :=
    (EReal.coe_toReal hz₀_ne_top (hq_ne_bot z₀)).symm
  have hest : ∀ j, compositeObj f g (x j) +
      ((((idx j : ℝ) / 2) * ‖c (x j) - s j‖ ^ 2 + (1 / 2 : ℝ) * ‖x j - xStar‖ ^ 2 : ℝ) : EReal) ≤
      (Qstar : EReal) := fun j ↦ by
    have h1 := isMinOn_iff.mp (hp_min (idx j)) pStar hpStar_mem
    rwa [hφ_eq, hφ_pStar, hq_xStar_fin] at h1
  have hq_x_ne_top : ∀ j, compositeObj f g (x j) ≠ ⊤ := fun j htop ↦ by
    have h1 := hest j
    rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at h1
    exact not_top_le_coe_real Qstar h1
  have hq_x_eff : ∀ j, x j ∈ effDomain (compositeObj f g) :=
    fun j ↦ mem_effDomain_iff.mpr ⟨hq_ne_bot (x j), hq_x_ne_top j⟩
  have hq_x_real : ∀ j, (compositeObj f g (x j)).toReal + ((idx j : ℝ) / 2) * ‖c (x j) - s j‖ ^ 2 +
      (1 / 2 : ℝ) * ‖x j - xStar‖ ^ 2 ≤ Qstar := fun j ↦ by
    have h1 := hest j
    rw [← EReal.coe_toReal (hq_x_ne_top j) (hq_ne_bot (x j)), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h1
    linarith
  have hM_le : ∀ j, M ≤ (compositeObj f g (x j)).toReal := fun j ↦ by
    have h1 := isMinOn_iff.mp hz₀_min (x j) (hp_mem (idx j)).1
    rwa [hz₀_fin, ← EReal.coe_toReal (hq_x_ne_top j) (hq_ne_bot (x j)), EReal.coe_le_coe_iff] at h1
  have hcs_zero : Tendsto (fun j ↦ ‖c (x j) - s j‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp hidx_mono.tendsto_atTop) :
        Tendsto (fun j ↦ 2 * (Qstar - M) / (idx j : ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hkj_pos : (0 : ℝ) < (idx j : ℝ) := by exact_mod_cast hj.trans (hidx_mono.id_le j)
    rw [le_div_iff₀ hkj_pos]
    nlinarith [hq_x_real j, hM_le j, sq_nonneg ‖x j - xStar‖]
  have hc_eq_s : c pTilde.fst = pTilde.snd := by
    have hcs_lim :
        Tendsto (fun j ↦ ‖c (x j) - s j‖ ^ 2) atTop (𝓝 (‖c pTilde.fst - pTilde.snd‖ ^ 2)) :=
      (((hc.continuous.tendsto pTilde.fst).comp hx_lim).sub hs_lim).norm.pow 2
    exact sub_eq_zero.mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique hcs_lim hcs_zero)))
  have hreg_le : (((1 / 2 : ℝ) * ‖pTilde.fst - xStar‖ ^ 2 : ℝ) : EReal) +
      compositeObj f g pTilde.fst ≤ (Qstar : EReal) := by
    have hreg_lsc : LowerSemicontinuous (fun z : X ↦
        (((1 / 2 : ℝ) * ‖z - xStar‖ ^ 2 : ℝ) : EReal) + compositeObj f g z) :=
      lowerSemicontinuous_coe_add
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)) hq_lsc
    refine le_of_lowerSemicontinuous_of_tendsto
      (φ := fun z : X ↦ (((1 / 2 : ℝ) * ‖z - xStar‖ ^ 2 : ℝ) : EReal) + compositeObj f g z)
      hreg_lsc hx_lim fun j ↦ ?_
    rw [← EReal.coe_toReal (hq_x_ne_top j) (hq_ne_bot (x j)), ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h2 : (0 : ℝ) ≤ ((idx j : ℝ) / 2) * ‖c (x j) - s j‖ ^ 2 := by positivity
    linarith [hq_x_real j]
  have hpTilde_ne_top : compositeObj f g pTilde.fst ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hreg_le
    exact not_top_le_coe_real Qstar hreg_le
  have hpTilde_feas : IsFeasible f g c D pTilde.fst :=
    (isFeasible_def f g c D pTilde.fst).symm ▸
      ⟨mem_effDomain_iff.mpr ⟨hq_ne_bot pTilde.fst, hpTilde_ne_top⟩, hc_eq_s.symm ▸ hpTilde_mem.2.1⟩
  have hq_le_pTilde : (Qstar : EReal) ≤ compositeObj f g pTilde.fst :=
    hq_xStar_fin ▸ hmin_ball pTilde.fst hpTilde_mem.1 hpTilde_feas
  have hxTilde_eq : pTilde.fst = xStar := by
    have hreg_le' := hreg_le
    rw [← EReal.coe_toReal hpTilde_ne_top (hq_ne_bot pTilde.fst), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hreg_le'
    have hq_le' := hq_le_pTilde
    rw [← EReal.coe_toReal hpTilde_ne_top (hq_ne_bot pTilde.fst), EReal.coe_le_coe_iff] at hq_le'
    have hnorm0 : ‖pTilde.fst - xStar‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖pTilde.fst - xStar‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  have hx_lim' : Tendsto x atTop (𝓝 xStar) := hxTilde_eq ▸ hx_lim
  have hs_lim' : Tendsto s atTop (𝓝 (c xStar)) := (hxTilde_eq ▸ hc_eq_s.symm) ▸ hs_lim
  have hx_att : AttentiveTendsto (compositeObj f g) x xStar := by
    rw [attentiveTendsto_iff_toReal]
    refine ⟨hfeas_def.1, hx_lim', Eventually.of_forall hq_x_eff, Metric.tendsto_nhds.mpr ?_⟩
    intro δ hδ
    have hlt : ((Qstar - δ : ℝ) : EReal) < compositeObj f g xStar := by
      rw [hq_xStar_fin, EReal.coe_lt_coe_iff]; linarith
    filter_upwards [hx_lim'.eventually (hq_lsc xStar _ hlt)] with j hj
    have hj' : ((Qstar - δ : ℝ) : EReal) < compositeObj f g (x j) := hj
    rw [← EReal.coe_toReal (hq_x_ne_top j) (hq_ne_bot (x j)), EReal.coe_lt_coe_iff] at hj'
    have h2 : (0 : ℝ) ≤ ((idx j : ℝ) / 2) * ‖c (x j) - s j‖ ^ 2 := by positivity
    have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖x j - xStar‖ ^ 2 := by positivity
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [hq_x_real j]⟩
  rcases eventually_atTop.mp ((hx_lim'.eventually (Metric.ball_mem_nhds xStar hε)).and
      (hs_lim'.eventually (Metric.ball_mem_nhds (c xStar) zero_lt_one))) with ⟨J₀, hJ₀⟩
  let x' : ℕ → X := fun j ↦ x (j + J₀)
  let s' : ℕ → Y := fun j ↦ s (j + J₀)
  let k' : ℕ → ℕ := fun j ↦ idx (j + J₀)
  let p' : ℕ → WithLp 2 (X × Y) := fun j ↦ p (k' j)
  let U : Set (WithLp 2 (X × Y)) :=
    {q | q.fst ∈ Metric.ball xStar ε ∧ q.snd ∈ Metric.ball (c xStar) 1}
  have hU_open : IsOpen U :=
    (Metric.isOpen_ball.preimage hcont_fst).inter (Metric.isOpen_ball.preimage hcont_snd)
  have hx'_lim : Tendsto x' atTop (𝓝 xStar) := hx_lim'.comp (tendsto_add_atTop_nat J₀)
  have hs'_lim : Tendsto s' atTop (𝓝 (c xStar)) := hs_lim'.comp (tendsto_add_atTop_nat J₀)
  rw [isAMStationary_iff]
  refine ⟨hfeas, x', fun j ↦ xStar - x' j, fun j ↦ (k' j : ℝ) • (c (x' j) - s' j),
    fun j ↦ s' j - c (x' j), ?_, ?_, ?_, ?_⟩
  · rw [attentiveTendsto_iff] at hx_att ⊢
    exact ⟨hx_att.1, hx'_lim, hx_att.2.2.comp (tendsto_add_atTop_nat J₀)⟩
  · simpa only [sub_self] using (tendsto_const_nhds (x := xStar)).sub hx'_lim
  · simpa only [Function.comp_def, sub_self] using
      hs'_lim.sub ((hc.continuous.tendsto xStar).comp hx'_lim)
  · intro j
    have hp'_U : p' j ∈ U := hJ₀ (j + J₀) (Nat.le_add_left J₀ j)
    have hp'_K : p' j ∈ K_set := hp_mem (k' j)
    let F : WithLp 2 (X × Y) → EReal :=
      fun q ↦ (ψ (k' j) q : EReal) + augLagSlackNonsmooth g D q
    have hF_min : IsMinOn F U (p' j) := isMinOn_iff.mpr fun q hqU ↦ by
      by_cases hqD : q.snd ∈ D
      · have hqK : q ∈ K_set :=
          ⟨Metric.ball_subset_closedBall hqU.1, hqD, Metric.ball_subset_closedBall hqU.2⟩
        simp only [F, augLagSlackNonsmooth_apply, charIndicator_def, hp'_K.2.1, hqD, ↓reduceIte,
          add_zero]
        exact isMinOn_iff.mp (hp_min (k' j)) q hqK
      · have hg_q_bot : g q.fst ≠ ⊥ := (isProperPotential_iff.mp hg_prop).1 q.fst
        simp only [F, augLagSlackNonsmooth_apply, charIndicator_def, hqD, ↓reduceIte,
          EReal.add_top_of_ne_bot hg_q_bot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), le_top]
    have hF_eq_φ : F (p' j) = φ (k' j) (p' j) := by
      simp [F, φ, augLagSlackNonsmooth_apply, hp'_K.2.1]
    have hg_eff_j : g (x' j) ≠ ⊥ ∧ g (x' j) ≠ ⊤ :=
      mem_effDomain_iff.mp (mem_effDomain_compositeObj_iff.mp (hq_x_eff (j + J₀)))
    have hg_fin : g (x' j) = ((g (x' j)).toReal : EReal) :=
      (EReal.coe_toReal hg_eff_j.2 hg_eff_j.1).symm
    have hF_ne_bot : F (p' j) ≠ ⊥ := by
      rw [hF_eq_φ]; change (ψ (k' j) (p' j) : EReal) + g (x' j) ≠ ⊥
      rw [hg_fin, ← EReal.coe_add]; exact EReal.coe_ne_bot _
    have hF_ne_top : F (p' j) ≠ ⊤ := by
      rw [hF_eq_φ]; change (ψ (k' j) (p' j) : EReal) + g (x' j) ≠ ⊤
      rw [hg_fin, ← EReal.coe_add]; exact EReal.coe_ne_top _
    have h0_fr : (0 : WithLp 2 (X × Y)) ∈ innerFrechetSubdiff F (p' j) :=
      (mem_innerFrechetSubdiff_iff.trans (by rw [map_zero])).mpr
        (zero_mem_frechetSubdiff_of_isLocalMin hF_ne_bot hF_ne_top
          (hF_min.isLocalMin (hU_open.mem_nhds hp'_U)))
    have hgrad := hasGradientAt_penalizedSurrogate xStar (k' j : ℝ)
      (hf.differentiable (by decide) (p' j).fst) (hc.differentiable (by decide) (p' j).fst)
    have hneg_fr := (mem_innerFrechetSubdiff_add_coe_iff_of_hasGradientAt hgrad).mp h0_fr
    rw [zero_sub, mem_innerFrechetSubdiff_separable_charIndicator_iff] at hneg_fr
    have hgx_lim := innerFrechetSubdiff_subset_innerLimitingSubdiff g (x' j) hneg_fr.1
    have hns_lim : (k' j : ℝ) • (c (x' j) - s' j) ∈ innerLimitingNormalCone D (s' j) := by
      have h2 : -(-((k' j : ℝ) • (c (x' j) - s' j))) ∈ innerFrechetNormalCone D (s' j) := hneg_fr.2
      rw [neg_neg] at h2
      exact innerFrechetNormalCone_subset_innerLimitingNormalCone D (s' j) h2
    constructor
    · rw [compositeObj_def, mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hf.contDiffAt]
      have hrearr :
          -((fderiv ℝ c (x' j)).adjoint ((k' j : ℝ) • (c (x' j) - s' j))) + (xStar - x' j) -
            gradient f (x' j) =
          -(gradient f (x' j) + (k' j : ℝ) • (fderiv ℝ c (x' j)).adjoint (c (x' j) - s' j) +
            (x' j - xStar)) := by
        rw [map_smul]; abel
      rwa [hrearr]
    · simpa only [add_sub_cancel] using hns_lim

end LocalMinimizerAMStationary

section AMRegularityResults

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma continuous_gradient_of_contDiff {f : X → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) := by
  have heq : gradient f = fun x ↦ (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ f x) := by
    ext x; rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ X).symm.continuous.comp (hf.continuous_fderiv (by decide))

/-- **Corollary 2.7 (Part 1, `cor:AMregular_points`)**: Every AM-regular AM-stationary point of
`(P)` is M-stationary. -/
theorem isMStationary_of_isAMRegular_of_isAMStationary
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {xStar : X}
    (hf : ContDiff ℝ 1 f)
    (hreg : IsAMRegular f g c D xStar) (ham : IsAMStationary f g c D xStar) :
    IsMStationary f g c D xStar := by
  rcases isAMStationary_iff.mp ham with ⟨hfeas, xk, ηk, yk, ζk, hxk, hηk, hζk, hmem⟩
  have hxk_g : AttentiveTendsto g xk xStar :=
    (attentiveTendsto_compositeObj_iff hf.continuous.continuousAt).mp hxk
  let zk : ℕ → Y := fun k ↦ -ζk k
  let vk : ℕ → X := fun k ↦ ηk k - gradient f (xk k)
  have hzk : Tendsto zk atTop (𝓝 0) := by simpa only [neg_zero] using hζk.neg
  have hvk_lim : Tendsto vk atTop (𝓝 (-gradient f xStar)) := by
    have hgrad_lim := ((continuous_gradient_of_contDiff hf).tendsto xStar).comp
      (attentiveTendsto_iff.mp hxk_g).2.1
    simpa only [Function.comp_def, zero_sub] using hηk.sub hgrad_lim
  have hvk_mem : ∀ k, vk k ∈ amRegularityMap g c D (xk k) (zk k) := fun k ↦ by
    rw [mem_amRegularityMap_iff]
    have hk := (hmem k).1
    rw [compositeObj_def, mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hf.contDiffAt] at hk
    refine ⟨-((fderiv ℝ c (xk k)).adjoint (yk k)) + ηk k - gradient f (xk k), hk, yk k,
      by simpa only [zk, sub_neg_eq_add] using (hmem k).2, ?_⟩
    change ηk k - gradient f (xk k) =
      (-((fderiv ℝ c (xk k)).adjoint (yk k)) + ηk k - gradient f (xk k)) +
        (fderiv ℝ c (xk k)).adjoint (yk k)
    abel
  have hv_mem := (isAMRegular_iff.mp hreg).2 xk zk vk (-gradient f xStar) hxk_g hzk hvk_mem hvk_lim
  rw [mem_amRegularityMap_iff, sub_zero] at hv_mem
  rcases hv_mem with ⟨wStar, hwStar, yStar, hyStar, hv_eq⟩
  rw [isMStationary_iff]
  refine ⟨hfeas, yStar, ?_, hyStar⟩
  rw [compositeObj_def, mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hf.contDiffAt]
  have hrearr : -((fderiv ℝ c xStar).adjoint yStar) - gradient f xStar = wStar := by
    have h1 : -((fderiv ℝ c xStar).adjoint yStar) + (-gradient f xStar) =
        -((fderiv ℝ c xStar).adjoint yStar) + (wStar + (fderiv ℝ c xStar).adjoint yStar) :=
      congrArg (fun u ↦ -((fderiv ℝ c xStar).adjoint yStar) + u) hv_eq
    calc -((fderiv ℝ c xStar).adjoint yStar) - gradient f xStar
        = -((fderiv ℝ c xStar).adjoint yStar) + (-gradient f xStar) := sub_eq_add_neg _ _
      _ = -((fderiv ℝ c xStar).adjoint yStar) + (wStar + (fderiv ℝ c xStar).adjoint yStar) := h1
      _ = wStar := by abel
  rwa [hrearr]

/-- **Corollary 2.7 (Part 2, `cor:AMregular_points`)**: Every AM-regular local minimizer of `(P)` is
M-stationary. -/
theorem isMStationary_of_isAMRegular_of_isLocalMinimizer
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {xStar : X}
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c)
    (hg_prop : IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hD_cl : IsClosed D)
    (hreg : IsAMRegular f g c D xStar) (hmin : IsLocalMinimizer f g c D xStar) :
    IsMStationary f g c D xStar :=
  isMStationary_of_isAMRegular_of_isAMStationary hf hreg
    (isAMStationary_of_isLocalMinimizer hf hc hg_prop hg_lsc hD_cl hmin)

private lemma norm_le_of_mem_innerLimitingSubdiff_of_isLocallyLipschitzWithAt
    {g : X → EReal} {g₀ : X → ℝ} {xStar : X} {K : ℝ}
    (hlip : IsLocallyLipschitzWithAt K g₀ xStar) (heq : ∀ᶠ z in 𝓝 xStar, g z = (g₀ z : EReal)) :
    ∃ δ > (0 : ℝ), ∀ z ∈ Metric.ball xStar δ, ∀ w ∈ innerLimitingSubdiff g z, ‖w‖ ≤ K := by
  rcases isLocallyLipschitzWithAt_iff.mp hlip with ⟨hK0, U, hU, hlipU⟩
  rcases Metric.nhds_basis_ball.mem_iff.mp hU with ⟨δ₁, hδ₁, hball₁⟩
  rcases Metric.nhds_basis_ball.eventually_iff.mp heq with ⟨δ₂, hδ₂, heq₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz w hw ↦ ?_⟩
  have hball_nhds : Metric.ball xStar (min δ₁ δ₂) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
  have hcongr : g =ᶠ[𝓝 z] (fun y ↦ (g₀ y : EReal)) := by
    filter_upwards [hball_nhds] with y hy
    exact heq₂ (Metric.ball_subset_ball (min_le_right _ _) hy)
  rw [innerLimitingSubdiff_congr_nhds hcongr, mem_innerLimitingSubdiff_iff_exists_seq] at hw
  rcases hw with ⟨_, _, u, d, hd_fr, hu_lim, _, hd_lim⟩
  refine le_of_tendsto hd_lim.norm ?_
  filter_upwards [hu_lim.eventually hball_nhds] with n hn
  have hlip_un : IsLocallyLipschitzWithAt K g₀ (u n) :=
    isLocallyLipschitzWithAt_iff.mpr
      ⟨hK0, U, Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hn)
        ((Metric.ball_subset_ball (min_le_left _ _)).trans hball₁), hlipU⟩
  have hdual_norm := hlip_un.norm_le_of_mem_clarkeSubdiff
    (frechetSubdiff_coe_subset_clarkeSubdiff g₀ (u n) (hd_fr n))
  have hnorm_eq : ‖innerSL ℝ (d n)‖ = ‖d n‖ := by
    have heq_dual : innerSL ℝ (d n) = InnerProductSpace.toDual ℝ X (d n) := by ext v; rfl
    rw [heq_dual, LinearIsometryEquiv.norm_map]
  rwa [hnorm_eq] at hdual_norm

/-- **Section 2.2 (`eq:AM_regularity_Lipschitzian_setting`)**: When `g` agrees near a feasible point
`x*` with a locally Lipschitz real function `g₀`, AM-regularity of `(P)` at `x*` follows from the
constraint-only outer semicontinuity condition
`limsup_{x → x*, z → 0} ∇c(x)ᵀ N_D^{lim}(c(x) - z) ⊆ ∇c(x*)ᵀ N_D^{lim}(c(x*))`. -/
theorem isAMRegular_of_locallyLipschitz [FiniteDimensional ℝ X]
    {f : X → ℝ} {g : X → EReal} {g₀ : X → ℝ} {c : X → Y} {D : Set Y} {xStar : X}
    (hfeas : IsFeasible f g c D xStar)
    (hlip : IsLocallyLipschitzAt g₀ xStar)
    (heq : ∀ᶠ z in 𝓝 xStar, g z = (g₀ z : EReal))
    (hlim : ∀ (xk : ℕ → X) (zk : ℕ → Y) (yk : ℕ → Y) (u : X),
      Tendsto xk atTop (𝓝 xStar) →
      Tendsto zk atTop (𝓝 0) →
      (∀ k, yk k ∈ innerLimitingNormalCone D (c (xk k) - zk k)) →
      Tendsto (fun k ↦ (fderiv ℝ c (xk k)).adjoint (yk k)) atTop (𝓝 u) →
      ∃ yStar ∈ innerLimitingNormalCone D (c xStar), u = (fderiv ℝ c xStar).adjoint yStar) :
    IsAMRegular f g c D xStar := by
  rw [isAMRegular_iff]
  refine ⟨hfeas, fun xk zk vk v hxk hzk hvk hv ↦ ?_⟩
  rcases isLocallyLipschitzAt_iff.mp hlip with ⟨K, hK⟩
  rcases norm_le_of_mem_innerLimitingSubdiff_of_isLocallyLipschitzWithAt hK heq with ⟨δ, hδ, hbd⟩
  rcases attentiveTendsto_iff_toReal.mp hxk with ⟨hxStar_dom, hxk_lim, _, hxk_real⟩
  rcases mem_effDomain_iff.mp hxStar_dom with ⟨hxStar_bot, hxStar_top⟩
  choose wk hwk yk hyk hvk_eq using fun k ↦ mem_amRegularityMap_iff.mp (hvk k)
  have hwk_ev : ∀ᶠ k in atTop, wk k ∈ Metric.closedBall (0 : X) K := by
    filter_upwards [hxk_lim.eventually (Metric.ball_mem_nhds xStar hδ)] with k hk
    simpa [Metric.mem_closedBall, dist_zero_right] using hbd (xk k) hk (wk k) (hwk k)
  rcases eventually_atTop.mp hwk_ev with ⟨N, hN⟩
  rcases (isCompact_closedBall (0 : X) K).tendsto_subseq
      (fun j ↦ hN (j + N) (Nat.le_add_left N j)) with ⟨wStar, _, φ, hφ_mono, hw_lim⟩
  let ψ : ℕ → ℕ := fun j ↦ φ j + N
  have hψ_top : Tendsto ψ atTop atTop := (tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
  have hxk_sub : Tendsto (xk ∘ ψ) atTop (𝓝 xStar) := hxk_lim.comp hψ_top
  have hwStar_mem : wStar ∈ innerLimitingSubdiff g xStar :=
    mem_innerLimitingSubdiff_iff.mpr <|
      mem_limitingSubdiff_of_tendsto hxStar_bot hxStar_top (fun j ↦ hwk (ψ j))
        hxk_sub (hxk_real.comp hψ_top) (((innerSL ℝ).continuous.tendsto wStar).comp hw_lim)
  have hadj_lim : Tendsto (fun j ↦ (fderiv ℝ c (xk (ψ j))).adjoint (yk (ψ j)))
      atTop (𝓝 (v - wStar)) :=
    ((hv.comp hψ_top).sub hw_lim).congr fun j ↦ by
      change vk (ψ j) - wk (ψ j) = (fderiv ℝ c (xk (ψ j))).adjoint (yk (ψ j))
      rw [hvk_eq (ψ j)]; abel
  rcases hlim (xk ∘ ψ) (zk ∘ ψ) (yk ∘ ψ) (v - wStar) hxk_sub (hzk.comp hψ_top)
      (fun j ↦ hyk (ψ j)) hadj_lim with ⟨yStar, hyStar, hy_eq⟩
  rw [mem_amRegularityMap_iff, sub_zero]
  exact ⟨wStar, hwStar_mem, yStar, hyStar, by rw [← hy_eq]; abel⟩

/-- **Section 2.2 (Weakest strict qualification condition, `StationarityConcepts.tex:273-281`)**:
If at a feasible point `x*`, AM-stationarity implies M-stationarity for every `C¹` smooth term `f₀`
with locally Lipschitz gradient, then `x*` is AM-regular. -/
theorem isAMRegular_of_forall_contDiff_isAMStationary_imp_isMStationary
    {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {xStar : X}
    (hfeas : IsFeasible f g c D xStar)
    (himp : ∀ f₀ : X → ℝ, ContDiff ℝ 1 f₀ → LocallyLipschitz (gradient f₀) →
      IsAMStationary f₀ g c D xStar → IsMStationary f₀ g c D xStar) :
    IsAMRegular f g c D xStar := by
  rw [isAMRegular_iff]
  refine ⟨hfeas, fun xk zk vk v hxk hzk hvk hv ↦ ?_⟩
  let f₀ : X → ℝ := fun x ↦ -⟪v, x⟫
  have hf₀_eq : f₀ = fun x ↦ (innerSL ℝ (-v)) x := by ext x; simp [f₀, innerSL_apply_apply]
  have hf₀_c1 : ContDiff ℝ 1 f₀ := hf₀_eq ▸ (innerSL ℝ (-v)).contDiff
  have hgrad_f₀ : ∀ x, gradient f₀ x = -v := fun x ↦ by
    have hfd : HasFDerivAt f₀ (InnerProductSpace.toDual ℝ X (-v)) x := by
      have hdual : InnerProductSpace.toDual ℝ X (-v) = innerSL ℝ (-v) := by ext z; rfl
      rw [hf₀_eq, hdual]; exact (innerSL ℝ (-v)).hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hlip_grad : LocallyLipschitz (gradient f₀) :=
    (funext hgrad_f₀) ▸ (LipschitzWith.const (-v)).locallyLipschitz
  choose wk hwk yk hyk hvk_eq using fun k ↦ mem_amRegularityMap_iff.mp (hvk k)
  have ham_f₀ : IsAMStationary f₀ g c D xStar := by
    rw [isAMStationary_iff]
    refine ⟨isFeasible_iff.mpr (isFeasible_iff.mp hfeas), xk, fun k ↦ vk k - v, yk,
      fun k ↦ -zk k, (attentiveTendsto_compositeObj_iff hf₀_c1.continuous.continuousAt).mpr hxk,
      by simpa only [sub_self] using hv.sub (tendsto_const_nhds (x := v)),
      by simpa only [neg_zero] using hzk.neg, fun k ↦ ⟨?_, ?_⟩⟩
    · rw [compositeObj_def, mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hf₀_c1.contDiffAt,
        hgrad_f₀ (xk k)]
      have hrearr : -((fderiv ℝ c (xk k)).adjoint (yk k)) + (vk k - v) - (-v) = wk k := by
        rw [hvk_eq k]; abel
      exact hrearr ▸ hwk k
    · exact (sub_eq_add_neg (c (xk k)) (zk k)) ▸ hyk k
  rcases isMStationary_iff.mp (himp f₀ hf₀_c1 hlip_grad ham_f₀) with ⟨_, yStar, hsub_f₀, hyStar⟩
  rw [compositeObj_def, mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hf₀_c1.contDiffAt,
    hgrad_f₀ xStar] at hsub_f₀
  rw [mem_amRegularityMap_iff, sub_zero]
  exact ⟨-((fderiv ℝ c xStar).adjoint yStar) - (-v), hsub_f₀, yStar, hyStar, by abel⟩

end AMRegularityResults

section SlackEquivalences

section AlgebraicSlack

variable {X Y : Type*} [AddGroup Y]

/-- **Section 3.0 (`ALM.tex:17-20`)**: Feasibility equivalence between `(P)` and its slack
reformulation `(P_S)`. -/
theorem isFeasible_slack_iff {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {p : WithLp 2 (X × Y)} :
    IsFeasible (slackObjF f) (slackObjG g) (slackConstraint c) (slackConstraintSet D) p ↔
      IsFeasible f g c D p.fst ∧ p.snd = c p.fst := by
  simp only [isFeasible_iff, mem_effDomain_iff, slackObjG_apply, mem_slackConstraintSet_iff,
    slackConstraint_apply]
  change (g p.fst ≠ ⊥ ∧ g p.fst ≠ ⊤) ∧ c p.fst - p.snd = 0 ∧ p.snd ∈ D ↔
    ((g p.fst ≠ ⊥ ∧ g p.fst ≠ ⊤) ∧ c p.fst ∈ D) ∧ p.snd = c p.fst
  exact ⟨fun ⟨hg, hsub, hsD⟩ ↦
      let hEq := (sub_eq_zero.mp hsub).symm; ⟨⟨hg, hEq ▸ hsD⟩, hEq⟩,
    fun ⟨⟨hg, hcD⟩, hEq⟩ ↦ ⟨hg, sub_eq_zero.mpr hEq.symm, hEq.symm ▸ hcD⟩⟩

private lemma compositeObj_slack_apply {Z W : Type*} (f : Z → ℝ) (g : Z → EReal)
    (p : WithLp 2 (Z × W)) :
    compositeObj (slackObjF f) (slackObjG g) p = compositeObj f g p.fst := by
  rw [compositeObj_apply, compositeObj_apply, slackObjF_apply, slackObjG_apply]

private lemma mem_effDomain_slackComposite_iff {Z W : Type*} {f : Z → ℝ} {g : Z → EReal}
    {p : WithLp 2 (Z × W)} :
    p ∈ effDomain (compositeObj (slackObjF f) (slackObjG g)) ↔
      p.fst ∈ effDomain (compositeObj f g) := by
  simp only [mem_effDomain_iff, compositeObj_slack_apply]

/-- **Section 3.0 (`ALM.tex:17-18`)**: Global minimizer equivalence between `(P)` and `(P_S)`. -/
theorem isGlobalMin_iff_slack {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {xStar : X} :
    (IsFeasible f g c D xStar ∧
        IsMinOn (compositeObj f g) {z | IsFeasible f g c D z} xStar) ↔
      (IsFeasible (slackObjF f) (slackObjG g) (slackConstraint c) (slackConstraintSet D)
          (WithLp.toLp 2 (xStar, c xStar)) ∧
        IsMinOn (compositeObj (slackObjF f) (slackObjG g))
          {p | IsFeasible (slackObjF f) (slackObjG g) (slackConstraint c) (slackConstraintSet D) p}
          (WithLp.toLp 2 (xStar, c xStar))) := by
  simp only [isMinOn_iff]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ⟨isFeasible_slack_iff.mpr ⟨hfeas, rfl⟩, fun p hp ↦ ?_⟩,
    fun ⟨hfeasS, hminS⟩ ↦ ⟨(isFeasible_slack_iff.mp hfeasS).1, fun z hz ↦ ?_⟩⟩
  · rw [compositeObj_slack_apply, compositeObj_slack_apply]
    exact hmin p.fst (isFeasible_slack_iff.mp hp).1
  · have hle := hminS (WithLp.toLp 2 (z, c z)) (isFeasible_slack_iff.mpr ⟨hz, rfl⟩)
    rwa [compositeObj_slack_apply, compositeObj_slack_apply] at hle

end AlgebraicSlack

section TopologicalSlack

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **Section 3.0 (`ALM.tex:17-18`)**: Local minimizer equivalence between `(P)` and `(P_S)`
whenever `c` is continuous at `x*`. -/
theorem isLocalMinimizer_iff_slack {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {xStar : X}
    (hc : ContinuousAt c xStar) :
    IsLocalMinimizer f g c D xStar ↔
      IsLocalMinimizer (slackObjF f) (slackObjG g) (slackConstraint c) (slackConstraintSet D)
        (WithLp.toLp 2 (xStar, c xStar)) := by
  simp only [isLocalMinimizer_iff]
  constructor
  · rintro ⟨hfeas, hloc⟩
    refine ⟨isFeasible_slack_iff.mpr ⟨hfeas, rfl⟩, eventually_nhdsWithin_iff.mpr ?_⟩
    have hfst_cont : ContinuousAt (@WithLp.fst 2 X Y) (WithLp.toLp 2 (xStar, c xStar)) :=
      (WithLp.continuous_fst 2 X Y).continuousAt
    filter_upwards [hfst_cont.eventually (eventually_nhdsWithin_iff.mp hloc)] with p hp hpS
    rw [compositeObj_slack_apply, compositeObj_slack_apply]
    exact hp (isFeasible_slack_iff.mp hpS).1
  · rintro ⟨hfeasS, hlocS⟩
    refine ⟨(isFeasible_slack_iff.mp hfeasS).1, eventually_nhdsWithin_iff.mpr ?_⟩
    have hlift : ContinuousAt (fun z : X ↦ WithLp.toLp 2 (z, c z)) xStar :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.continuous.continuousAt.comp
        (continuousAt_id.prodMk hc)
    filter_upwards [hlift.eventually (eventually_nhdsWithin_iff.mp hlocS)] with z hz hzF
    have hle := hz (isFeasible_slack_iff.mpr ⟨hzF, rfl⟩)
    rwa [compositeObj_slack_apply, compositeObj_slack_apply] at hle

end TopologicalSlack

section HilbertSlack

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Explicit adjoint of the Fréchet derivative of `slackConstraint c : (x, s) ↦ (c(x) - s, s)`. -/
theorem fderiv_slackConstraint_adjoint {c : X → Y} {p : WithLp 2 (X × Y)}
    (hc : DifferentiableAt ℝ c p.fst) (y₁ y₂ : Y) :
    (fderiv ℝ (slackConstraint c) p).adjoint (WithLp.toLp 2 (y₁, y₂)) =
      WithLp.toLp 2 ((fderiv ℝ c p.fst).adjoint y₁, y₂ - y₁) := by
  let eX := (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).toContinuousLinearMap
  let eY := (WithLp.prodContinuousLinearEquiv 2 ℝ Y Y).symm.toContinuousLinearMap
  let pFst : WithLp 2 (X × Y) →L[ℝ] X := (ContinuousLinearMap.fst ℝ X Y).comp eX
  let pSnd : WithLp 2 (X × Y) →L[ℝ] Y := (ContinuousLinearMap.snd ℝ X Y).comp eX
  let L : WithLp 2 (X × Y) →L[ℝ] WithLp 2 (Y × Y) :=
    eY.comp (((fderiv ℝ c p.fst).comp pFst - pSnd).prod pSnd)
  have hderiv : HasFDerivAt (slackConstraint c) L p := by
    rw [slackConstraint_def]
    exact eY.hasFDerivAt.comp p
      ((((hc.hasFDerivAt.comp p pFst.hasFDerivAt).sub pSnd.hasFDerivAt).prodMk pSnd.hasFDerivAt))
  rw [hderiv.fderiv]
  refine ext_inner_right ℝ fun q ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [L, WithLp.prod_inner_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply, sub_apply, pFst, pSnd]
  have hp1 : ContinuousLinearMap.fst ℝ X Y (eX q) = q.fst := rfl
  have hp2 : ContinuousLinearMap.snd ℝ X Y (eX q) = q.snd := rfl
  rw [hp1, hp2]
  change ⟪y₁, fderiv ℝ c p.fst q.fst - q.snd⟫ + ⟪y₂, q.snd⟫ =
    ⟪(fderiv ℝ c p.fst).adjoint y₁, q.fst⟫ + ⟪y₂ - y₁, q.snd⟫
  rw [inner_sub_right, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  ring

/-- Limiting subdifferential of the slack composite objective `(x, s) ↦ q(x)` on
`WithLp 2 (X × Y)`. -/
theorem innerLimitingSubdiff_slackComposite (f : X → ℝ) (g : X → EReal)
    (p : WithLp 2 (X × Y)) :
    innerLimitingSubdiff (compositeObj (slackObjF f) (slackObjG g)) p =
      {v | v.fst ∈ innerLimitingSubdiff (compositeObj f g) p.fst ∧ v.snd = 0} := by
  have heq : compositeObj (slackObjF f) (slackObjG g) =
      augLagSlackNonsmooth (compositeObj f g) (Set.univ : Set Y) := by
    ext q; simp [compositeObj_apply, slackObjF_apply, slackObjG_apply, augLagSlackNonsmooth_apply]
  ext v
  rw [heq, mem_innerLimitingSubdiff_separable_charIndicator_iff isClosed_univ,
    innerLimitingNormalCone_univ, Set.mem_singleton_iff]
  rfl

private lemma mem_innerLimitingNormalCone_slackConstraintSet_iff {D : Set Y}
    {q y : WithLp 2 (Y × Y)} :
    y ∈ innerLimitingNormalCone (slackConstraintSet D) q ↔
      q.fst = 0 ∧ y.snd ∈ innerLimitingNormalCone D q.snd := by
  rw [slackConstraintSet_def, mem_innerLimitingNormalCone_prodLp_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hq0, h2⟩ ↦ ⟨?_, h2⟩⟩
  · rcases mem_innerLimitingNormalCone_iff_exists_seq.mp h1 with ⟨u, _, hu0, hu_lim, _, _⟩
    have hu_const : u = fun _ ↦ (0 : Y) := funext fun n ↦ Set.mem_singleton_iff.mp (hu0 n)
    exact ⟨tendsto_nhds_unique (hu_const ▸ hu_lim) tendsto_const_nhds, h2⟩
  · rw [hq0, innerLimitingNormalCone_singleton_self]; trivial

/-- **Section 3.0 (`ALM.tex:19`)**: M-stationarity equivalence between `(P)` and `(P_S)` when `c` is
differentiable at `x*`. -/
theorem isMStationary_iff_slack {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {xStar : X}
    (hc : DifferentiableAt ℝ c xStar) :
    IsMStationary f g c D xStar ↔
      IsMStationary (slackObjF f) (slackObjG g) (slackConstraint c) (slackConstraintSet D)
        (WithLp.toLp 2 (xStar, c xStar)) := by
  simp only [isMStationary_iff]
  constructor
  · rintro ⟨hfeas, y, hsub, hnorm⟩
    refine ⟨isFeasible_slack_iff.mpr ⟨hfeas, rfl⟩, WithLp.toLp 2 (y, y), ?_, ?_⟩
    · rw [fderiv_slackConstraint_adjoint hc y y, innerLimitingSubdiff_slackComposite]
      exact ⟨hsub, by change -(y - y) = 0; rw [sub_self, neg_zero]⟩
    · rw [mem_innerLimitingNormalCone_slackConstraintSet_iff, slackConstraint_apply]
      exact ⟨sub_self _, hnorm⟩
  · rintro ⟨hfeasS, yS, hsubS, hnormS⟩
    refine ⟨(isFeasible_slack_iff.mp hfeasS).1, yS.snd, ?_, ?_⟩
    · have hyS_eq : yS = WithLp.toLp 2 (yS.fst, yS.snd) := rfl
      rw [hyS_eq, fderiv_slackConstraint_adjoint hc yS.fst yS.snd,
        innerLimitingSubdiff_slackComposite] at hsubS
      have h1 :
          -((fderiv ℝ c xStar).adjoint yS.fst) ∈ innerLimitingSubdiff (compositeObj f g) xStar :=
        hsubS.1
      have h2 : -(yS.snd - yS.fst) = 0 := hsubS.2
      rwa [← (sub_eq_zero.mp (neg_eq_zero.mp h2)).symm]
    · rw [mem_innerLimitingNormalCone_slackConstraintSet_iff, slackConstraint_apply] at hnormS
      exact hnormS.2

/-- **Lemma 3.1 (`ALM.tex:23-57`)**: A feasible point `x*` of `(P)` is AM-stationary for `(P)` if
and only if `(x*, c(x*))` is AM-stationary for the slack reformulation `(P_S)`. -/
theorem isAMStationary_iff_slack {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {xStar : X}
    (hc : ContDiff ℝ 1 c) (hfeas : IsFeasible f g c D xStar) :
    IsAMStationary f g c D xStar ↔
      IsAMStationary (slackObjF f) (slackObjG g) (slackConstraint c) (slackConstraintSet D)
        (WithLp.toLp 2 (xStar, c xStar)) := by
  have hcont_toLpXY : Continuous (fun q : X × Y ↦ WithLp.toLp 2 q) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.continuous
  have hcont_toLpYY : Continuous (fun q : Y × Y ↦ WithLp.toLp 2 q) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Y Y).symm.continuous
  have hcont_fstXY : Continuous (@WithLp.fst 2 X Y) := WithLp.continuous_fst 2 X Y
  have hcont_sndXY : Continuous (@WithLp.snd 2 X Y) := WithLp.continuous_snd 2 X Y
  have hcont_sndYY : Continuous (@WithLp.snd 2 Y Y) := WithLp.continuous_snd 2 Y Y
  simp only [isAMStationary_iff]
  constructor
  · rintro ⟨_, xk, ηk, yk, ζk, hxk, hηk, hζk, hmem⟩
    refine ⟨isFeasible_slack_iff.mpr ⟨hfeas, rfl⟩,
      fun k ↦ WithLp.toLp 2 (xk k, c (xk k)),
      fun k ↦ WithLp.toLp 2 (ηk k, (0 : Y)),
      fun k ↦ WithLp.toLp 2 (yk k, yk k),
      fun k ↦ WithLp.toLp 2 ((0 : Y), ζk k), ?_, ?_, ?_, ?_⟩
    · rw [attentiveTendsto_iff] at hxk ⊢
      refine ⟨mem_effDomain_slackComposite_iff.mpr hxk.1,
        (hcont_toLpXY.tendsto (xStar, c xStar)).comp
          (hxk.2.1.prodMk_nhds ((hc.continuous.tendsto xStar).comp hxk.2.1)), ?_⟩
      have hval : (fun k ↦ compositeObj (slackObjF f) (slackObjG g)
          (WithLp.toLp 2 (xk k, c (xk k)))) = fun k ↦ compositeObj f g (xk k) :=
        funext fun k ↦ compositeObj_slack_apply f g (WithLp.toLp 2 (xk k, c (xk k)))
      rw [hval, compositeObj_slack_apply]; exact hxk.2.2
    · exact (hcont_toLpXY.tendsto ((0 : X), (0 : Y))).comp (hηk.prodMk_nhds tendsto_const_nhds)
    · exact (hcont_toLpYY.tendsto ((0 : Y), (0 : Y))).comp (tendsto_const_nhds.prodMk_nhds hζk)
    · intro k
      refine ⟨?_, ?_⟩
      · rw [fderiv_slackConstraint_adjoint (hc.differentiable (by decide) _) (yk k) (yk k),
          innerLimitingSubdiff_slackComposite]
        exact ⟨(hmem k).1, by change -(yk k - yk k) + 0 = 0; rw [sub_self, neg_zero, add_zero]⟩
      · rw [mem_innerLimitingNormalCone_slackConstraintSet_iff, slackConstraint_apply]
        exact ⟨by change (c (xk k) - c (xk k)) + 0 = 0; rw [sub_self, add_zero], (hmem k).2⟩
  · rintro ⟨_, pk, ηSk, ySk, ζSk, hpk, hηSk, hζSk, hmemS⟩
    rcases attentiveTendsto_iff.mp hpk with ⟨hpStar_dom, hpk_lim, hpk_val⟩
    let xk : ℕ → X := fun k ↦ (pk k).fst
    let sk : ℕ → Y := fun k ↦ (pk k).snd
    let η1 : ℕ → X := fun k ↦ (ηSk k).fst
    let η2 : ℕ → Y := fun k ↦ (ηSk k).snd
    let y1 : ℕ → Y := fun k ↦ (ySk k).fst
    let y2 : ℕ → Y := fun k ↦ (ySk k).snd
    let ζ2 : ℕ → Y := fun k ↦ (ζSk k).snd
    have hxk_lim : Tendsto xk atTop (𝓝 xStar) :=
      (hcont_fstXY.tendsto (WithLp.toLp 2 (xStar, c xStar))).comp hpk_lim
    have hsk_lim : Tendsto sk atTop (𝓝 (c xStar)) :=
      (hcont_sndXY.tendsto (WithLp.toLp 2 (xStar, c xStar))).comp hpk_lim
    have hη1_lim : Tendsto η1 atTop (𝓝 0) := (hcont_fstXY.tendsto 0).comp hηSk
    have hη2_lim : Tendsto η2 atTop (𝓝 0) := (hcont_sndXY.tendsto 0).comp hηSk
    have hζ2_lim : Tendsto ζ2 atTop (𝓝 0) := (hcont_sndYY.tendsto 0).comp hζSk
    refine ⟨hfeas, xk, fun k ↦ (fderiv ℝ c (xk k)).adjoint (η2 k) + η1 k, y2,
      fun k ↦ sk k - c (xk k) + ζ2 k, ?_, ?_, ?_, ?_⟩
    · rw [attentiveTendsto_iff]
      refine ⟨mem_effDomain_slackComposite_iff.mp hpStar_dom, hxk_lim, ?_⟩
      have hval : (fun k ↦ compositeObj (slackObjF f) (slackObjG g) (pk k)) =
          fun k ↦ compositeObj f g (xk k) :=
        funext fun k ↦ compositeObj_slack_apply f g (pk k)
      rwa [hval, compositeObj_slack_apply] at hpk_val
    · have hadj_cont : Continuous (fun x : X ↦ (fderiv ℝ c x).adjoint) :=
        (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := X) (F := Y)).continuous.comp
          (hc.continuous_fderiv (by decide))
      have hadj_lim := (hadj_cont.tendsto xStar).comp hxk_lim
      have hterm1 : Tendsto (fun k ↦ (fderiv ℝ c (xk k)).adjoint (η2 k)) atTop (𝓝 0) := by
        have h := (isBoundedBilinearMap_apply.continuous.tendsto
          ((fderiv ℝ c xStar).adjoint, (0 : Y))).comp (hadj_lim.prodMk_nhds hη2_lim)
        simpa only [Function.comp_def, map_zero] using h
      simpa only [add_zero] using hterm1.add hη1_lim
    · have hsub_lim : Tendsto (fun k ↦ sk k - c (xk k)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using
          hsk_lim.sub ((hc.continuous.tendsto xStar).comp hxk_lim)
      simpa only [add_zero] using hsub_lim.add hζ2_lim
    · intro k
      have hsubk := (hmemS k).1
      have hnormk := (hmemS k).2
      have hySk_eq : ySk k = WithLp.toLp 2 (y1 k, y2 k) := rfl
      rw [hySk_eq, fderiv_slackConstraint_adjoint (hc.differentiable (by decide) _) (y1 k) (y2 k),
        innerLimitingSubdiff_slackComposite] at hsubk
      have hx_in : -((fderiv ℝ c (xk k)).adjoint (y1 k)) + η1 k ∈
          innerLimitingSubdiff (compositeObj f g) (xk k) := hsubk.1
      have hs_eq : -(y2 k - y1 k) + η2 k = 0 := hsubk.2
      have hy1_eq : y1 k = y2 k - η2 k := by
        have h1 : y1 k - y2 k + η2 k = 0 := by simpa only [neg_sub] using hs_eq
        calc y1 k = (y1 k - y2 k + η2 k) + (y2 k - η2 k) := by abel
          _ = 0 + (y2 k - η2 k) := by rw [h1]
          _ = y2 k - η2 k := zero_add _
      rw [mem_innerLimitingNormalCone_slackConstraintSet_iff, slackConstraint_apply] at hnormk
      refine ⟨?_, ?_⟩
      · have hrearr :
            -((fderiv ℝ c (xk k)).adjoint (y2 k)) + ((fderiv ℝ c (xk k)).adjoint (η2 k) + η1 k) =
            -((fderiv ℝ c (xk k)).adjoint (y1 k)) + η1 k := by
          rw [hy1_eq, map_sub]; abel
        rwa [hrearr]
      · have hc_eq : c (xk k) + (sk k - c (xk k) + ζ2 k) = sk k + ζ2 k := by abel
        exact hc_eq ▸ hnormk.2

end HilbertSlack

end SlackEquivalences

end Papers.arxiv_2203_05276
