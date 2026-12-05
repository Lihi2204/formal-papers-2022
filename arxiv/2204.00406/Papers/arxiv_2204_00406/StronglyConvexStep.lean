module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Milzarek, Fabian Schaipp, Michael
   Ulbrich, "A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction",
   arXiv:2204.00406, https://arxiv.org/abs/2204.00406, DOI: https://doi.org/10.1137/22m1488181.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00406.AuxiliaryVariance
public import Papers.arxiv_2204_00406.NaturalResidualAndConjugate
public import Papers.arxiv_2204_00406.StochasticProcess
public import Papers.arxiv_2204_00406.SubproblemInexactness

import TauCeti.Analysis.Convex.Strong
import TauCeti.Probability.Independence.CondExp

/-!
# Strong-Convexity Step Analysis and Variance Helpers for SNSPP (Section 5.2 & Appendix C)

Formalizes the shared strong-convexity building blocks from Section 5.2 and Appendix C
(`proofs:str_convex`, `spp_article.tex:598-641, 1320-1540`) of `arXiv:2204.00406` (`v1`):

* Strong convexity of `ψ = f + φ` (`IsStrongConvexObj`), quadratic growth at minimizers,
  stationarity `F_nat(x⋆) = 0`, and natural residual bound `‖F_nat(z)‖ ≤ (2 + L) ‖z - x⋆‖`.
* Stochastic step approximation residual `e_k(z)` (`stochStepErr`), its integrability under
  `MemLp 2`, and conditional unbiasedness `E[e_k(z) | ℱ] = 0`.
* Pointwise strong-convexity subproblem descent (`eqn:strconvex_obj_start`,
  `spp_article.tex:1398-1403`, `strongConvex_snspp_step_pointwise_general` and
  `strongConvex_snspp_step_pointwise_le`) combining exact and inexact subproblem optimality with
  Young's inequalities.
* Inner-epoch `MemLp 2` / integrability propagation (`memLp_of_relTol_lt`), telescoping anchor
  sum bound (`sum_range_norm_sub_zero_sq_le`), and expected variance-reduced gradient bounds
  under Lipschitz continuity and convexity (`integral_vrGrad_norm_sq_lipschitz_le`,
  `integral_vrGrad_norm_sq_convex_le`).

## Main declarations

* `Papers.arxiv_2204_00406.IsStrongConvexObj`
* `Papers.arxiv_2204_00406.half_mul_norm_sq_le_psiObjReal_sub_of_isMinOn`
* `Papers.arxiv_2204_00406.fNat_eq_zero_of_isMinOn`,
  `Papers.arxiv_2204_00406.norm_fNat_le_of_isMinOn`
* `Papers.arxiv_2204_00406.stochStepErr`,
  `Papers.arxiv_2204_00406.integrable_stochStepErr_of_memLp`,
  `Papers.arxiv_2204_00406.condExp_stochStepErr_ae_eq_zero`
* `Papers.arxiv_2204_00406.strongConvex_snspp_step_pointwise_general`,
  `Papers.arxiv_2204_00406.strongConvex_snspp_step_pointwise_le`
* `Papers.arxiv_2204_00406.memLp_of_relTol_lt`,
  `Papers.arxiv_2204_00406.sum_range_norm_sub_zero_sq_le`,
  `Papers.arxiv_2204_00406.integral_vrGrad_norm_sq_lipschitz_le`,
  `Papers.arxiv_2204_00406.integral_vrGrad_norm_sq_convex_le`

## Source correspondence

Read against `spp_article.tex` (`arXiv:2204.00406`v1):

*  and  (lines 1334--1425):
  `stochStepErr`, `condExp_stochStepErr_ae_eq_zero`,
  `strongConvex_snspp_step_pointwise_general`, `strongConvex_snspp_step_pointwise_le`.
* Quadratic growth and natural residual bounds (lines 1422--1424, 1507):
  `half_mul_norm_sq_le_psiObjReal_sub_of_isMinOn`, `fNat_eq_zero_of_isMinOn`,
  `norm_fNat_le_of_isMinOn`.
* Inner-epoch `MemLp` and variance helpers (lines 1438--1536):
  `memLp_of_relTol_lt`, `sum_range_norm_sub_zero_sq_le`, `norm_grad_sub_vrShift_sq_eq`,
  `integral_vrGrad_norm_sq_lipschitz_le`, `integral_vrGrad_norm_sq_convex_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2204_00406

/-! ### Strong Convexity, Quadratic Growth, and Natural Residual Bounds -/

/-- `μ`-strong convexity of the extended-real composite objective `ψ = f + φ`
(`thm:str_convex_case_obj`, `thm:str_convex_case`, `spp_article.tex:609, 627`). -/
def IsStrongConvexObj {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (μ : ℝ) : Prop :=
  TauCeti.IsStrongConvexEReal μ (psiObj P)

/-- Unfolded definition of `IsStrongConvexObj`. -/
theorem isStrongConvexObj_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (μ : ℝ) :
    IsStrongConvexObj P μ = TauCeti.IsStrongConvexEReal μ (psiObj P) := by rfl

@[simp, grind =]
theorem isStrongConvexObj_iff {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (μ : ℝ) :
    IsStrongConvexObj P μ ↔ TauCeti.IsStrongConvexEReal μ (psiObj P) := Iff.rfl

/-- Every composite regularizer `P.phi` is `0`-strongly convex in `EReal`. -/
theorem isStrongConvexEReal_phi_zero {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) :
    TauCeti.IsStrongConvexEReal 0 P.phi :=
  TauCeti.isStrongConvexEReal_zero_of_convex_epigraph P.phi_proper.ne_bot P.phi_convex

/-- Effective domain equivalence `psiObj P z ≠ ⊤ ↔ P.phi z ≠ ⊤`. -/
theorem psiObj_ne_top_iff {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (z : EuclideanSpace ℝ (Fin n)) :
    psiObj P z ≠ ⊤ ↔ P.phi z ≠ ⊤ := by
  rw [psiObj_apply]
  cases hφz : P.phi z using EReal.rec with
  | bot => exact absurd hφz (P.phi_proper.ne_bot z)
  | top =>
    rw [EReal.coe_add_top]
  | coe r =>
    rw [← EReal.coe_add]
    exact ⟨fun _ ↦ EReal.coe_ne_top r, fun _ ↦ EReal.coe_ne_top _⟩

/-- Real-value identity `(psiObj P z).toReal = psiObjReal P z` on `dom(φ)`. -/
theorem psiObj_toReal_eq {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    {z : EuclideanSpace ℝ (Fin n)} (hz : P.phi z ≠ ⊤) :
    (psiObj P z).toReal = psiObjReal P z := by
  rw [psiObj_apply, psiObjReal_apply,
    EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hz (P.phi_proper.ne_bot z),
    EReal.toReal_coe]

/-- Quadratic growth at a global minimizer `xStar` when `ψ` is `μ`-strongly convex
(`spp_article.tex:1422, 1507`): `(μ / 2) * ‖x - xStar‖^2 ≤ ψ(x) - ψ(xStar)` for `x ∈ dom(φ)`. -/
theorem half_mul_norm_sq_le_psiObjReal_sub_of_isMinOn {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} {μ : ℝ} (hpsi : IsStrongConvexObj P μ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    {x : EuclideanSpace ℝ (Fin n)} (hx_dom : P.phi x ≠ ⊤) :
    (μ / 2) * ‖x - xStar‖ ^ 2 ≤ psiObjReal P x - psiObjReal P xStar := by
  have hsc := (TauCeti.isStrongConvexEReal_iff.mp hpsi).2
  have hdom_eq : {z : EuclideanSpace ℝ (Fin n) | psiObj P z ≠ ⊤} = {z | P.phi z ≠ ⊤} := by
    ext z; exact psiObj_ne_top_iff P z
  rw [hdom_eq] at hsc
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (μ / 2) * (1 - t) * ‖x - xStar‖ ^ 2 ≤ psiObjReal P x - psiObjReal P xStar := by
    intro t ht
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have hxt_dom : (1 - t) • xStar + t • x ∈ {z | P.phi z ≠ ⊤} :=
      hsc.1 hxStar_dom hx_dom h1t_pos.le ht.1.le (sub_add_cancel 1 t)
    have hmin : psiObjReal P xStar ≤ psiObjReal P ((1 - t) • xStar + t • x) :=
      hxStar_min hxt_dom
    have hconv := hsc.2 hxStar_dom hx_dom h1t_pos.le ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, psiObj_toReal_eq P hxStar_dom, psiObj_toReal_eq P hx_dom,
      psiObj_toReal_eq P hxt_dom, norm_sub_rev xStar x] at hconv
    have hmul : t * ((μ / 2) * (1 - t) * ‖x - xStar‖ ^ 2) ≤
        t * (psiObjReal P x - psiObjReal P xStar) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul ht.1
  have htend1 : Tendsto (fun t : ℝ ↦ (μ / 2) * (1 - t) * ‖x - xStar‖ ^ 2) (𝓝[>] 0)
      (𝓝 ((μ / 2) * (1 - 0) * ‖x - xStar‖ ^ 2)) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have htend2 : Tendsto (fun _ : ℝ ↦ psiObjReal P x - psiObjReal P xStar) (𝓝[>] 0)
      (𝓝 (psiObjReal P x - psiObjReal P xStar)) := tendsto_const_nhds
  simpa using le_of_tendsto_of_tendsto htend1 htend2
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)

/-- First-order stationarity at a global minimizer `xStar` on `dom(φ)`: `F_nat(xStar) = 0`
(`spp_article.tex:1424`). -/
theorem fNat_eq_zero_of_isMinOn {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar) :
    fNat (gradFFull P) P.phi xStar = 0 := by
  have hdom_conv : Convex ℝ {z : EuclideanSpace ℝ (Fin n) | P.phi z ≠ ⊤} :=
    TauCeti.convex_setOf_ne_top P.phi_convex
  have hphi_conv : ConvexOn ℝ {z : EuclideanSpace ℝ (Fin n) | P.phi z ≠ ⊤}
      (fun z ↦ (P.phi z).toReal) :=
    TauCeti.convexOn_toReal P.phi_convex P.phi_proper.ne_bot
  have hsub_all : ∀ z : EuclideanSpace ℝ (Fin n), P.phi z ≠ ⊤ →
      0 ≤ ⟪gradFFull P xStar, z - xStar⟫_ℝ + ((P.phi z).toReal - (P.phi xStar).toReal) := by
    intro z hz
    have hline : HasDerivAt (fun t : ℝ ↦ fFull P (xStar + t • (z - xStar)))
        ⟪gradFFull P xStar, z - xStar⟫_ℝ 0 := by
      have hid : HasDerivAt (fun t : ℝ ↦ xStar + t • (z - xStar)) (z - xStar) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - xStar)).const_add xStar
      have hf0 : HasFDerivAt (fFull P) (innerSL ℝ (gradFFull P xStar))
          (xStar + (0 : ℝ) • (z - xStar)) := by
        simpa only [zero_smul, add_zero] using hasFDerivAt_fFull P xStar
      have hcomp := hf0.comp_hasDerivAt 0 hid
      simp only [innerSL_apply_apply] at hcomp
      exact hcomp
    have hslope : Tendsto (fun t : ℝ ↦
        t⁻¹ * (fFull P (xStar + t • (z - xStar)) - fFull P xStar))
        (𝓝[>] 0) (𝓝 ⟪gradFFull P xStar, z - xStar⟫_ℝ) := by
      have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hline.hasDerivWithinAt
      have heq : slope (fun t : ℝ ↦ fFull P (xStar + t • (z - xStar))) 0 =
          fun t : ℝ ↦ t⁻¹ * (fFull P (xStar + t • (z - xStar)) - fFull P xStar) := by
        funext t; simp [slope, vsub_eq_sub, zero_smul, add_zero, sub_zero, smul_eq_mul]
      rwa [heq] at hs
    have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        0 ≤ t⁻¹ * (fFull P (xStar + t • (z - xStar)) - fFull P xStar) +
          ((P.phi z).toReal - (P.phi xStar).toReal) := by
      intro t ht
      have hcomb : xStar + t • (z - xStar) = (1 - t) • xStar + t • z := by module
      have hxt_dom : (1 - t) • xStar + t • z ∈ {w | P.phi w ≠ ⊤} :=
        hdom_conv hxStar_dom hz (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hmin : psiObjReal P xStar ≤ psiObjReal P ((1 - t) • xStar + t • z) :=
        hxStar_min (hcomb ▸ hxt_dom)
      have hcv := hphi_conv.2 hxStar_dom hz (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      simp only [psiObjReal_apply, smul_eq_mul] at hmin hcv
      have hmul : 0 ≤ (fFull P ((1 - t) • xStar + t • z) - fFull P xStar) +
          t * ((P.phi z).toReal - (P.phi xStar).toReal) := by linarith
      have hinv := mul_nonneg (inv_nonneg.mpr ht.1.le) hmul
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hinv
      rw [hcomb]
      exact hinv
    have htend : Tendsto (fun t : ℝ ↦
        t⁻¹ * (fFull P (xStar + t • (z - xStar)) - fFull P xStar) +
          ((P.phi z).toReal - (P.phi xStar).toReal))
        (𝓝[>] 0) (𝓝 (⟪gradFFull P xStar, z - xStar⟫_ℝ +
          ((P.phi z).toReal - (P.phi xStar).toReal))) :=
      hslope.add tendsto_const_nhds
    exact ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)
  have hmem_sub : -gradFFull P xStar ∈ TauCeti.subdifferential (innerₗ _) P.phi xStar := by
    have hcoe := (EReal.coe_toReal hxStar_dom (P.phi_proper.ne_bot xStar)).symm
    rw [TauCeti.mem_subdifferential_iff_forall_sub_le (innerₗ _) hcoe]
    intro z
    cases hφz : P.phi z using EReal.rec with
    | bot => exact absurd hφz (P.phi_proper.ne_bot z)
    | top => simp
    | coe r =>
      have hz : P.phi z ≠ ⊤ := by simp [hφz]
      have hb := hsub_all z hz
      rw [inner_sub_right] at hb
      simp only [innerₗ_apply_apply, hφz, EReal.toReal_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        inner_neg_right, real_inner_comm z (gradFFull P xStar),
        real_inner_comm xStar (gradFFull P xStar)] at hb ⊢
      linarith
  have hprox : xStar = TauCeti.proximalMap P.phi 1 (xStar - (1 : ℝ) • gradFFull P xStar) :=
    (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent P.phi_proper P.phi_convex P.phi_lsc
      zero_lt_one).mpr
      ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential P.phi_proper P.phi_convex
        zero_lt_one).mpr (by simpa using hmem_sub))
  rw [fNat_apply, ← one_smul ℝ (gradFFull P xStar), ← hprox, sub_self]

/-- Natural residual bound `‖F_nat(z)‖ ≤ (2 + L) * ‖z - xStar‖` (`spp_article.tex:1424`). -/
theorem norm_fNat_le_of_isMinOn {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m} {L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖fNat (gradFFull P) P.phi z‖ ≤ (2 + L) * ‖z - xStar‖ := by
  let L0 : ℝ≥0 := ⟨L, hL.nonneg⟩
  have hlip := lipschitzWith_fNat P.phi_proper P.phi_convex P.phi_lsc
    (LipschitzWith.of_dist_le_mul fun u w ↦ by
      simp only [dist_eq_norm]; exact hL.lipschitz u w) (L := L0)
  have hd := hlip.dist_le_mul z xStar
  rw [dist_eq_norm, dist_eq_norm, fNat_eq_zero_of_isMinOn hxStar_dom hxStar_min, sub_zero,
    NNReal.coe_add, NNReal.coe_ofNat] at hd
  exact hd

/-- Stochastic approximation residual `e_k(z)` (`spp_article.tex:1394`). -/
def stochStepErr {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (κ : Fin b → Fin N) (x xTilde z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sampledF P κ z - fFull P z + fFull P x - sampledF P κ x +
    ⟪vrShift P κ xTilde, z - x⟫_ℝ -
    (1 / 2 : ℝ) * (Matrix.weightedNorm (fullM P γ) (x - z) ^ 2 -
      Matrix.weightedNorm (sampledM P γ κ) (x - z) ^ 2)

/-- Unfolded definition of `stochStepErr`. -/
theorem stochStepErr_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (κ : Fin b → Fin N) (x xTilde z : EuclideanSpace ℝ (Fin n)) :
    stochStepErr P γ κ x xTilde z =
      sampledF P κ z - fFull P z + fFull P x - sampledF P κ x +
        ⟪vrShift P κ xTilde, z - x⟫_ℝ -
        (1 / 2 : ℝ) * (Matrix.weightedNorm (fullM P γ) (x - z) ^ 2 -
          Matrix.weightedNorm (sampledM P γ κ) (x - z) ^ 2) := by rfl

@[simp, grind =]
theorem stochStepErr_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (κ : Fin b → Fin N) (x xTilde z : EuclideanSpace ℝ (Fin n)) :
    stochStepErr P γ κ x xTilde z =
      sampledF P κ z - fFull P z + fFull P x - sampledF P κ x +
        ⟪vrShift P κ xTilde, z - x⟫_ℝ -
        (1 / 2 : ℝ) * (Matrix.weightedNorm (fullM P γ) (x - z) ^ 2 -
          Matrix.weightedNorm (sampledM P γ κ) (x - z) ^ 2) := by rfl

private lemma admissible_weightedNorm_sampledM_sq_expectation {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (hb : 0 < b)
    {ν : Measure (Fin b → Fin N)} (hν : IsAdmissibleSampling ν)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ κ, Matrix.weightedNorm (sampledM P MA.gamma κ) v ^ 2 ∂ν =
      Matrix.weightedNorm (fullM P MA.gamma) v ^ 2 := by
  obtain ⟨hν_prob, hν_exp⟩ := isAdmissibleSampling_iff.mp hν
  have : IsProbabilityMeasure ν := hν_prob
  have hval (κ : Fin b → Fin N) :
      Matrix.weightedNorm (sampledM P MA.gamma κ) v ^ 2 =
        (b : ℝ)⁻¹ * ∑ j : Fin b, MA.gamma (κ j) * ‖(P.A (κ j)).toEuclideanLin v‖ ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef (sampledM_posSemidef_and_norm_le MA hb κ).1,
      sampledM_apply, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      real_inner_smul_right, inner_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, Matrix.mul_toEuclideanLin_apply, real_inner_smul_right,
      real_inner_comm, ← Matrix.inner_toEuclideanLin_eq_inner_transpose (P.A (κ j)),
      real_inner_self_eq_norm_sq]
  have hfull : Matrix.weightedNorm (fullM P MA.gamma) v ^ 2 =
      (N : ℝ)⁻¹ * ∑ i : Fin N, MA.gamma i * ‖(P.A i).toEuclideanLin v‖ ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef (fullM_posSemidef_and_norm_le MA).1,
      fullM_apply, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      real_inner_smul_right, inner_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, Matrix.mul_toEuclideanLin_apply, real_inner_smul_right,
      real_inner_comm, ← Matrix.inner_toEuclideanLin_eq_inner_transpose (P.A i),
      real_inner_self_eq_norm_sq]
  have h1 := hν_exp (ℓ := 1)
    (fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ MA.gamma i * ‖(P.A i).toEuclideanLin v‖ ^ 2))
  have hcoord := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp) h1) 0
  let pr : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    { toFun := fun u ↦ u 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 }
  have hpr_l : pr (∫ κ, ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
      WithLp.toLp 2 (fun _ : Fin 1 ↦ MA.gamma (κ j) * ‖(P.A (κ j)).toEuclideanLin v‖ ^ 2) ∂ν) =
      Matrix.weightedNorm (fullM P MA.gamma) v ^ 2 := by
    change (∫ κ, ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
      WithLp.toLp 2 (fun _ : Fin 1 ↦ MA.gamma (κ j) * ‖(P.A (κ j)).toEuclideanLin v‖ ^ 2) ∂ν).ofLp
      0 = _
    rw [hcoord, hfull]; simp [smul_eq_mul]
  have hpr_r : ∫ κ, pr (((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
      WithLp.toLp 2 (fun _ : Fin 1 ↦ MA.gamma (κ j) * ‖(P.A (κ j)).toEuclideanLin v‖ ^ 2)) ∂ν =
      ∫ κ, Matrix.weightedNorm (sampledM P MA.gamma κ) v ^ 2 ∂ν := by
    refine integral_congr_ae (.of_forall fun κ ↦ ?_)
    change (((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
      WithLp.toLp 2 (fun _ : Fin 1 ↦ MA.gamma (κ j) * ‖(P.A (κ j)).toEuclideanLin v‖ ^ 2)).ofLp 0 =
      Matrix.weightedNorm (sampledM P MA.gamma κ) v ^ 2
    rw [hval κ]; simp [smul_eq_mul]
  have h_eval :
      pr (∫ κ, ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
        WithLp.toLp 2 (fun _ : Fin 1 ↦ MA.gamma (κ j) * ‖(P.A (κ j)).toEuclideanLin v‖ ^ 2) ∂ν) =
      ∫ κ, pr (((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
        WithLp.toLp 2 (fun _ : Fin 1 ↦ MA.gamma (κ j) * ‖(P.A (κ j)).toEuclideanLin v‖ ^ 2)) ∂ν :=
    (pr.integral_comp_comm Integrable.of_finite).symm
  rw [← hpr_r, ← h_eval, hpr_l]

private lemma integral_stochStepErr_eq_zero {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (hb : 0 < b)
    {ν : Measure (Fin b → Fin N)} (hν : IsAdmissibleSampling ν)
    (x xTilde z : EuclideanSpace ℝ (Fin n)) :
    ∫ κ, stochStepErr P MA.gamma κ x xTilde z ∂ν = 0 := by
  obtain ⟨hν_prob, _⟩ := isAdmissibleSampling_iff.mp hν
  have : IsProbabilityMeasure ν := hν_prob
  let Lz : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (z - x)
  have hvr : ∫ κ, ⟪vrShift P κ xTilde, z - x⟫_ℝ ∂ν = 0 := by
    have hcomm : ∀ κ : Fin b → Fin N, ⟪vrShift P κ xTilde, z - x⟫_ℝ = Lz (vrShift P κ xTilde) :=
      fun κ ↦ real_inner_comm _ _
    simp_rw [hcomm]
    rw [Lz.integral_comp_comm Integrable.of_finite]
    have hvr_int : ∫ κ, vrShift P κ xTilde ∂ν = 0 := by
      simp_rw [vrShift_apply]
      rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
        admissible_sampledGradF_expectation P hν xTilde, sub_self]
    rw [hvr_int, map_zero]
  simp_rw [stochStepErr_apply]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_sub (integrable_const _) Integrable.of_finite,
    integral_const, integral_const, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    admissible_sampledF_expectation P hν z, admissible_sampledF_expectation P hν x,
    hvr, admissible_weightedNorm_sampledM_sq_expectation MA hb hν (x - z)]
  ring

private lemma continuous_stochStepErr_pair {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (hb : 0 < b) (κ : Fin b → Fin N)
    (z : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      stochStepErr P MA.gamma κ p.1 p.2 z) := by
  have hf_cont : Continuous (fFull P) := (hasLipschitzGrad_fFull MA).2.continuous
  have hs_cont : Continuous (sampledF P κ) := (hasLipschitzGrad_sampledF MA hb κ).continuous
  have hvr_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      vrShift P κ p.2) := by
    simp_rw [vrShift_apply]
    exact ((hasLipschitzGrad_fFull MA).2.continuous_grad.comp continuous_snd).sub
      ((hasLipschitzGrad_sampledF MA hb κ).continuous_grad.comp continuous_snd)
  have hMfull : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Matrix.weightedNorm (fullM P MA.gamma) (p.1 - z) ^ 2) := by
    simp_rw [Matrix.weightedNorm_sq_of_posSemidef (fullM_posSemidef_and_norm_le MA).1]
    exact (continuous_fst.sub continuous_const).inner
      ((fullM P MA.gamma).toEuclideanLin.toContinuousLinearMap.continuous.comp
        (continuous_fst.sub continuous_const))
  have hMsamp : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Matrix.weightedNorm (sampledM P MA.gamma κ) (p.1 - z) ^ 2) := by
    simp_rw [Matrix.weightedNorm_sq_of_posSemidef (sampledM_posSemidef_and_norm_le MA hb κ).1]
    exact (continuous_fst.sub continuous_const).inner
      ((sampledM P MA.gamma κ).toEuclideanLin.toContinuousLinearMap.continuous.comp
        (continuous_fst.sub continuous_const))
  simp_rw [stochStepErr_apply]
  exact (((continuous_const.add (hf_cont.comp continuous_fst)).sub
    (hs_cont.comp continuous_fst)).add
    (hvr_cont.inner (continuous_const.sub continuous_fst))).sub
    (continuous_const.mul (hMfull.sub hMsamp))

private lemma stronglyMeasurable_stochStepErr_prod {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (hb : 0 < b)
    (z : EuclideanSpace ℝ (Fin n)) :
    StronglyMeasurable (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Fin b → Fin N) ↦ stochStepErr P MA.gamma p.2 p.1.1 p.1.2 z) := by
  classical
  have heq : (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Fin b → Fin N) ↦ stochStepErr P MA.gamma p.2 p.1.1 p.1.2 z) =
      fun p ↦ ∑ κ : Fin b → Fin N,
        if p.2 = κ then stochStepErr P MA.gamma κ p.1.1 p.1.2 z else 0 := by
    ext p; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun κ _ ↦
    ((continuous_stochStepErr_pair MA hb κ z).stronglyMeasurable.comp_measurable
      measurable_fst).ite (measurable_snd (measurableSet_singleton κ)) stronglyMeasurable_const

/-- Integrability of `ω ↦ stochStepErr P MA.gamma (S ω) (X ω) (XTilde ω) z` from `MemLp 2`. -/
theorem integrable_stochStepErr_of_memLp {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (hb : 0 < b)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {PMeas : Measure Ω} [IsProbabilityMeasure PMeas]
    {X XTilde : Ω → EuclideanSpace ℝ (Fin n)} {S : Ω → (Fin b → Fin N)}
    (hX : MemLp X 2 PMeas) (hXTilde : MemLp XTilde 2 PMeas) (hS : Measurable S)
    (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ stochStepErr P MA.gamma (S ω) (X ω) (XTilde ω) z) PMeas := by
  have haes := (stronglyMeasurable_stochStepErr_prod MA hb z).aestronglyMeasurable.comp_aemeasurable
    ((hX.aestronglyMeasurable.aemeasurable.prodMk
      hXTilde.aestronglyMeasurable.aemeasurable).prodMk hS.aemeasurable)
  let F0 : ℝ := Finset.univ.sup' ⟨fun _ ↦ ⟨0, P.N_pos⟩, Finset.mem_univ _⟩
    fun κ : Fin b → Fin N ↦ |sampledF P κ z| + |sampledF P κ 0|
  let G0 : ℝ := Finset.univ.sup' ⟨fun _ ↦ ⟨0, P.N_pos⟩, Finset.mem_univ _⟩
    fun κ : Fin b → Fin N ↦ ‖sampledGradF P κ 0‖
  have hF0 (κ : Fin b → Fin N) : |sampledF P κ z| + |sampledF P κ 0| ≤ F0 :=
    Finset.le_sup' (f := fun κ ↦ |sampledF P κ z| + |sampledF P κ 0|) (Finset.mem_univ κ)
  have hG0 (κ : Fin b → Fin N) : ‖sampledGradF P κ 0‖ ≤ G0 :=
    Finset.le_sup' (f := fun κ ↦ ‖sampledGradF P κ 0‖) (Finset.mem_univ κ)
  let V0 : ℝ := ‖gradFFull P 0‖ + G0
  let C0 : ℝ := F0 + |fFull P z| + |fFull P 0| + V0 * ‖z‖ +
    (1 / 2) * V0 ^ 2 + lBar P MA * ‖z‖ ^ 2 + mBar P MA * ‖z‖ ^ 2
  let C1 : ℝ := ‖gradFFull P 0‖ + G0
  let C2 : ℝ := lBar P MA + 1 + mBar P MA
  let C3 : ℝ := 2 * lBar P MA ^ 2 + lBar P MA
  have hdom : Integrable (fun ω ↦ C0 + C1 * ‖X ω‖ + C2 * ‖X ω‖ ^ 2 + C3 * ‖XTilde ω‖ ^ 2) PMeas :=
    (((integrable_const C0).add ((hX.integrable one_le_two).norm.const_mul C1)).add
      ((hX.integrable_norm_pow (by norm_num)).const_mul C2)).add
      ((hXTilde.integrable_norm_pow (by norm_num)).const_mul C3)
  refine hdom.mono' haes (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, stochStepErr_apply]
  have hf_lip := (hasLipschitzGrad_fFull MA).2
  have hs_lip := hasLipschitzGrad_sampledF MA hb (S ω)
  have hquad_f {g : EuclideanSpace ℝ (Fin n) → ℝ} {dg : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)} (hg : TauCeti.HasLipschitzGrad (lBar P MA) g dg) :
      |g (X ω)| ≤ |g 0| + ‖dg 0‖ * ‖X ω‖ + (lBar P MA / 2) * ‖X ω‖ ^ 2 := by
    have h1 := hg.abs_sub_sub_inner_le 0 (X ω); rw [sub_zero] at h1
    have hcs := abs_real_inner_le_norm (dg 0) (X ω)
    have hid : g (X ω) = (g (X ω) - g 0 - ⟪dg 0, X ω⟫_ℝ) + (g 0 + ⟪dg 0, X ω⟫_ℝ) := by ring
    linarith [abs_add_le (g (X ω) - g 0 - ⟪dg 0, X ω⟫_ℝ) (g 0 + ⟪dg 0, X ω⟫_ℝ),
      abs_add_le (g 0) ⟪dg 0, X ω⟫_ℝ, congrArg abs hid]
  have hfx := hquad_f hf_lip
  have hsx0 := hquad_f hs_lip
  have hsx : |sampledF P (S ω) (X ω)| ≤
      |sampledF P (S ω) 0| + G0 * ‖X ω‖ + (lBar P MA / 2) * ‖X ω‖ ^ 2 := by
    nlinarith [hG0 (S ω), norm_nonneg (X ω)]
  have hvr_norm : ‖vrShift P (S ω) (XTilde ω)‖ ≤ V0 + 2 * lBar P MA * ‖XTilde ω‖ := by
    have h1 := hf_lip.lipschitz (XTilde ω) 0; rw [sub_zero] at h1
    have h2 := hs_lip.lipschitz (XTilde ω) 0; rw [sub_zero] at h2
    rw [vrShift_apply]
    linarith [norm_sub_le (gradFFull P (XTilde ω)) (sampledGradF P (S ω) (XTilde ω)),
      norm_sub_norm_le (gradFFull P (XTilde ω)) (gradFFull P 0),
      norm_sub_norm_le (sampledGradF P (S ω) (XTilde ω)) (sampledGradF P (S ω) 0), hG0 (S ω)]
  have hV0 : 0 ≤ V0 :=
    add_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hG0 (fun _ ↦ ⟨0, P.N_pos⟩)))
  have hL_nn : 0 ≤ lBar P MA := lBar_nonneg MA
  have hM_nn : 0 ≤ mBar P MA := mBar_nonneg MA
  have hinner_abs : |⟪vrShift P (S ω) (XTilde ω), z - X ω⟫_ℝ| ≤
      (V0 * ‖z‖ + (1 / 2) * V0 ^ 2 + lBar P MA * ‖z‖ ^ 2) +
        ‖X ω‖ ^ 2 + (2 * lBar P MA ^ 2 + lBar P MA) * ‖XTilde ω‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm (vrShift P (S ω) (XTilde ω)) (z - X ω)
    have hprod := mul_le_mul hvr_norm (norm_sub_le z (X ω)) (norm_nonneg _)
      (add_nonneg hV0 (mul_nonneg (mul_nonneg zero_le_two hL_nn) (norm_nonneg _)))
    have hsq1 : 0 ≤ (1 / 2) * (V0 - ‖X ω‖) ^ 2 := by positivity
    have hsq2 : 0 ≤ (1 / 2) * (2 * lBar P MA * ‖XTilde ω‖ - ‖X ω‖) ^ 2 := by positivity
    have hsq3 : 0 ≤ lBar P MA * (‖XTilde ω‖ - ‖z‖) ^ 2 := mul_nonneg hL_nn (sq_nonneg _)
    have hid_poly : (V0 + 2 * lBar P MA * ‖XTilde ω‖) * (‖z‖ + ‖X ω‖) +
        (1 / 2) * (V0 - ‖X ω‖) ^ 2 +
        (1 / 2) * (2 * lBar P MA * ‖XTilde ω‖ - ‖X ω‖) ^ 2 +
        lBar P MA * (‖XTilde ω‖ - ‖z‖) ^ 2 =
        (V0 * ‖z‖ + (1 / 2) * V0 ^ 2 + lBar P MA * ‖z‖ ^ 2) +
          ‖X ω‖ ^ 2 + (2 * lBar P MA ^ 2 + lBar P MA) * ‖XTilde ω‖ ^ 2 := by
      ring
    linarith [hcs.trans hprod]
  have hzx_sq : ‖X ω - z‖ ^ 2 ≤ 2 * ‖X ω‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
    have h0 : 0 ≤ ‖X ω + z‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at h0; rw [norm_sub_sq_real]; linarith
  have hM_bnd {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
      (hMn : ∀ v, ‖M.toEuclideanLin v‖ ≤ mBar P MA * ‖v‖) :
      0 ≤ Matrix.weightedNorm M (X ω - z) ^ 2 ∧
        Matrix.weightedNorm M (X ω - z) ^ 2 ≤ mBar P MA * ‖X ω - z‖ ^ 2 := by
    refine ⟨sq_nonneg _, ?_⟩
    rw [Matrix.weightedNorm_sq_of_posSemidef hM]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hMn _) (norm_nonneg _)) |>.trans_eq (by ring)
  have hM_full := hM_bnd (fullM_posSemidef_and_norm_le MA).1 (fullM_posSemidef_and_norm_le MA).2.2.1
  have hM_samp := hM_bnd (sampledM_posSemidef_and_norm_le MA hb (S ω)).1
    (sampledM_posSemidef_and_norm_le MA hb (S ω)).2.2.1
  have h_abs_diff : |Matrix.weightedNorm (fullM P MA.gamma) (X ω - z) ^ 2 -
      Matrix.weightedNorm (sampledM P MA.gamma (S ω)) (X ω - z) ^ 2| ≤
      2 * mBar P MA * ‖X ω‖ ^ 2 + 2 * mBar P MA * ‖z‖ ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hF0_ω := hF0 (S ω)
  have htri1 := abs_sub
    (sampledF P (S ω) z - fFull P z + fFull P (X ω) - sampledF P (S ω) (X ω) +
      ⟪vrShift P (S ω) (XTilde ω), z - X ω⟫_ℝ)
    ((1 / 2 : ℝ) * (Matrix.weightedNorm (fullM P MA.gamma) (X ω - z) ^ 2 -
      Matrix.weightedNorm (sampledM P MA.gamma (S ω)) (X ω - z) ^ 2))
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri1
  dsimp only [C0, C1, C2, C3]
  linarith [abs_add_le (sampledF P (S ω) z - fFull P z + fFull P (X ω) - sampledF P (S ω) (X ω))
      ⟪vrShift P (S ω) (XTilde ω), z - X ω⟫_ℝ,
    abs_sub (sampledF P (S ω) z - fFull P z + fFull P (X ω)) (sampledF P (S ω) (X ω)),
    abs_add_le (sampledF P (S ω) z - fFull P z) (fFull P (X ω)),
    abs_sub (sampledF P (S ω) z) (fFull P z)]

/-- Conditional unbiasedness of the stochastic step residual `e_k(z)` (`spp_article.tex:1424`):
`E[e_k(z) | ℱ] = 0` a.s. and `E[e_k(z)] = 0`. -/
theorem condExp_stochStepErr_ae_eq_zero {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (hb : 0 < b)
    {Ω : Type*} {ℱ mΩ : MeasurableSpace Ω} (hm : ℱ ≤ mΩ) {PMeas : Measure Ω}
    [IsProbabilityMeasure PMeas] {X XTilde : Ω → EuclideanSpace ℝ (Fin n)}
    {S : Ω → (Fin b → Fin N)} (hX : Measurable[ℱ] X) (hXTilde : Measurable[ℱ] XTilde)
    (hS : Measurable S)
    (hindep : Indep ((inferInstance : MeasurableSpace (Fin b → Fin N)).comap S) ℱ PMeas)
    {ν : Measure (Fin b → Fin N)} (hmap : PMeas.map S = ν) (hν : IsAdmissibleSampling ν)
    (z : EuclideanSpace ℝ (Fin n))
    (hint : Integrable (fun ω ↦ stochStepErr P MA.gamma (S ω) (X ω) (XTilde ω) z) PMeas) :
    PMeas[fun ω ↦ stochStepErr P MA.gamma (S ω) (X ω) (XTilde ω) z | ℱ] =ᵐ[PMeas] 0 := by
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (m := ℱ) (mΩ := mΩ) hm (hX.prodMk hXTilde) hS hindep
    (stronglyMeasurable_stochStepErr_prod MA hb z) hint
  refine hcond.trans (Eventually.of_forall fun ω ↦ ?_)
  rw [hmap]; exact integral_stochStepErr_eq_zero MA hb hν (X ω) (XTilde ω) z

/-! ### Pointwise Strong-Convexity Subproblem Descent (`eqn:strconvex_obj_start`) -/

private lemma convexOn_subprobSmooth {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (hb : 0 < b) (κ : Fin b → Fin N)
    (x : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦
      sampledF P κ y + (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) (y - x) ^ 2) := by
  have hM := sampledM_posSemidef_and_norm_le MA hb κ
  have hsymm : (sampledM P MA.gamma κ).IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.1.isHermitian
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      sampledF P κ y + (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) (y - x) ^ 2) =
      (fun y ↦ sampledF P κ y +
        (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) y ^ 2) +
      (fun y ↦ (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) x ^ 2 -
        ⟪y, (sampledM P MA.gamma κ).toEuclideanLin x⟫_ℝ) := by
    ext y
    dsimp only [Pi.add_apply]
    rw [Matrix.weightedNorm_sq_of_posSemidef hM.1 (y - x),
      Matrix.weightedNorm_sq_of_posSemidef hM.1 y,
      Matrix.weightedNorm_sq_of_posSemidef hM.1 x,
      map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      Matrix.inner_toEuclideanLin_eq_inner_transpose (sampledM P MA.gamma κ) x y, hsymm.eq,
      real_inner_comm ((sampledM P MA.gamma κ).toEuclideanLin x) y]
    ring
  rw [heq]
  refine hM.2.2.2.add ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [smul_eq_mul]
  linarith [show (a + b) * ((1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) x ^ 2) =
    (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) x ^ 2 by rw [hab, one_mul]]

private lemma hasFDerivAt_subprobSmooth {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (hb : 0 < b) (κ : Fin b → Fin N)
    (x y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦
        sampledF P κ w + (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) (w - x) ^ 2)
      (innerSL ℝ (sampledGradF P κ y + (sampledM P MA.gamma κ).toEuclideanLin (y - x))) y := by
  have hM := sampledM_posSemidef_and_norm_le MA hb κ
  have hsymm : (sampledM P MA.gamma κ).IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.1.isHermitian
  let L := (sampledM P MA.gamma κ).toEuclideanLin.toContinuousLinearMap
  have hquad : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) (w - x) ^ 2)
      (innerSL ℝ ((sampledM P MA.gamma κ).toEuclideanLin (y - x))) y := by
    have h1 : HasFDerivAt (fun w ↦ ⟪w - x, L (w - x)⟫_ℝ)
        ((innerSL ℝ (L (y - x))) + ((innerSL ℝ (y - x)).comp L)) y := by
      refine (((hasFDerivAt_id y).sub_const x).inner (𝕜 := ℝ)
        (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x))).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, add_apply, innerSL_apply_apply,
        Function.comp_apply]
      rw [real_inner_comm v (L (y - x)), add_comm]
    have hfun : (fun w ↦ (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) (w - x) ^ 2) =
        fun w ↦ (1 / 2 : ℝ) * ⟪w - x, L (w - x)⟫_ℝ := by
      ext w; rw [Matrix.weightedNorm_sq_of_posSemidef hM.1]; rfl
    rw [hfun]
    refine (h1.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap']
    have hsymv : ⟪y - x, (sampledM P MA.gamma κ).toEuclideanLin v⟫_ℝ =
        ⟪(sampledM P MA.gamma κ).toEuclideanLin (y - x), v⟫_ℝ := by
      rw [Matrix.inner_toEuclideanLin_eq_inner_transpose _ (y - x) v, hsymm.eq,
        real_inner_comm v ((sampledM P MA.gamma κ).toEuclideanLin (y - x))]
    rw [hsymv]; ring
  exact ((hasFDerivAt_sampledF P κ y).add hquad).congr_fderiv (by rw [map_add (innerSL ℝ)])

private lemma batchAdjoint_eq_sampledGrad_add_sampledM {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (γ : Fin N → ℝ) (κ : Fin b → Fin N)
    (xHat : EuclideanSpace ℝ (Fin n))
    {xiExact : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hxiExact : ∀ j : Fin b, xiExact j = P.gradF (κ j) ((P.A (κ j)).toEuclideanLin xHat) +
      γ (κ j) • (P.A (κ j)).toEuclideanLin xHat) :
    batchAdjointCLM P κ xiExact =
      sampledGradF P κ xHat + (sampledM P γ κ).toEuclideanLin xHat := by
  have hM_lin : (sampledM P γ κ).toEuclideanLin xHat = ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
      γ (κ j) • (P.A (κ j))ᵀ.toEuclideanLin ((P.A (κ j)).toEuclideanLin xHat) := by
    rw [sampledM_apply, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, LinearMap.smul_apply, Matrix.mul_toEuclideanLin_apply])
  rw [batchAdjointCLM_apply, sampledGradF_apply, hM_lin]
  simp_rw [hxiExact, map_add, map_smul, Finset.sum_add_distrib, smul_add]

private lemma young_norm_add_sq_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w : E) {ρ₁ : ℝ} (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - ρ₁) * ‖u‖ ^ 2 + (1 - ρ₁⁻¹) * ‖w‖ ^ 2 ≤ ‖u + w‖ ^ 2 := by
  rw [norm_add_sq_real]
  have hcs : -(‖u‖ * ‖w‖) ≤ ⟪u, w⟫_ℝ := neg_le_of_abs_le (abs_real_inner_le_norm u w)
  have h0 : 0 ≤ (Real.sqrt ρ₁ * ‖u‖ - (Real.sqrt ρ₁)⁻¹ * ‖w‖) ^ 2 := sq_nonneg _
  have hs12 : Real.sqrt ρ₁ * (Real.sqrt ρ₁)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hρ₁.1)
  rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hρ₁.1.le] at h0
  have hcross : 2 * (Real.sqrt ρ₁ * ‖u‖) * ((Real.sqrt ρ₁)⁻¹ * ‖w‖) = 2 * (‖u‖ * ‖w‖) := by
    calc 2 * (Real.sqrt ρ₁ * ‖u‖) * ((Real.sqrt ρ₁)⁻¹ * ‖w‖)
        = 2 * (Real.sqrt ρ₁ * (Real.sqrt ρ₁)⁻¹) * (‖u‖ * ‖w‖) := by ring
      _ = 2 * (‖u‖ * ‖w‖) := by rw [hs12, mul_one]
  linarith

private lemma subprob_psi_diff_le {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {μPhi : ℝ}
    (hphi_sc : TauCeti.IsStrongConvexEReal μPhi P.phi) {α : ℝ≥0} (hα : 0 < α)
    (hb : 0 < b) (κ : Fin b → Fin N) (x xTilde u w : EuclideanSpace ℝ (Fin n))
    (hPlus : EuclideanSpace ℝ (Fin n))
    (hsub : (α : ℝ)⁻¹ • (x - u) -
      (sampledGradF P κ u + vrShift P κ xTilde + (sampledM P MA.gamma κ).toEuclideanLin (u - x)) -
      hPlus ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.phi u)
    (hw : P.phi w ≠ ⊤) :
    (sampledF P κ u + (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) (u - x) ^ 2 +
        (P.phi u).toReal + ⟪vrShift P κ xTilde, u - x⟫_ℝ) -
      (sampledF P κ w + (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) (w - x) ^ 2 +
        (P.phi w).toReal + ⟪vrShift P κ xTilde, w - x⟫_ℝ) ≤
    (1 / (2 * (α : ℝ))) * (‖x - w‖ ^ 2 - ‖u - x‖ ^ 2 - ‖w - u‖ ^ 2) +
      ⟪hPlus, w - u⟫_ℝ - (μPhi / 2) * ‖w - u‖ ^ 2 := by
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hphi_w := TauCeti.toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential
    hphi_sc hsub hw
  have hF_w := (convexOn_subprobSmooth MA hb κ x).add_inner_le_of_hasFDerivAt
    (g := fun y ↦ sampledGradF P κ y + (sampledM P MA.gamma κ).toEuclideanLin (y - x))
    (hasFDerivAt_subprobSmooth MA hb κ x u) w
  have hinner_w : -⟪w - u, (α : ℝ)⁻¹ • (x - u)⟫_ℝ =
      (1 / (2 * (α : ℝ))) * (‖x - w‖ ^ 2 - ‖u - x‖ ^ 2 - ‖w - u‖ ^ 2) := by
    have hcomm : ⟪w - u, x - u⟫_ℝ = ⟪x - u, w - u⟫_ℝ := real_inner_comm _ _
    rw [real_inner_smul_right, hcomm, show x - w = (x - u) - (w - u) by abel,
      norm_sub_sq_real, norm_sub_rev u x]
    field_simp [hα'.ne']; ring
  simp only [inner_sub_right, inner_add_right] at hphi_w
  have hc1 : ⟪w - u, vrShift P κ xTilde⟫_ℝ = ⟪vrShift P κ xTilde, w - u⟫_ℝ := real_inner_comm _ _
  have hc2 : ⟪w - u, hPlus⟫_ℝ = ⟪hPlus, w - u⟫_ℝ := real_inner_comm _ _
  have hc3 : ⟪sampledGradF P κ u, w - u⟫_ℝ = ⟪w - u, sampledGradF P κ u⟫_ℝ :=
    real_inner_comm _ _
  have hc4 : ⟪(sampledM P MA.gamma κ).toEuclideanLin (u - x), w - u⟫_ℝ =
      ⟪w - u, (sampledM P MA.gamma κ).toEuclideanLin (u - x)⟫_ℝ := real_inner_comm _ _
  rw [hc1, hc2] at hphi_w
  rw [inner_add_left, hc3, hc4] at hF_w
  have hv_diff : ⟪vrShift P κ xTilde, u - x⟫_ℝ - ⟪vrShift P κ xTilde, w - x⟫_ℝ =
      -⟪vrShift P κ xTilde, w - u⟫_ℝ := by
    rw [← inner_sub_right, show (u - x) - (w - x) = -(w - u) by abel, inner_neg_right]
  linarith

private lemma inner_sub_le_half_div_add_half_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u w : E) {ρ : ℝ}
    (hρ : 0 < ρ ∨ (ρ = 0 ∧ u = 0)) :
    ⟪u, w⟫_ℝ ≤ (1 / (2 * ρ)) * ‖u‖ ^ 2 + (ρ / 2) * ‖w‖ ^ 2 := by
  rcases hρ with hρ_pos | ⟨rfl, rfl⟩
  · have hle := (le_abs_self _).trans (abs_real_inner_le_norm u w)
    have hsq : 0 ≤ (1 / (2 * ρ)) * (‖u‖ - ρ * ‖w‖) ^ 2 := by positivity
    have h1 : (1 / (2 * ρ)) * (ρ * ‖w‖) ^ 2 = (ρ / 2) * ‖w‖ ^ 2 := by field_simp [hρ_pos.ne']
    have h2 : (1 / (2 * ρ)) * (2 * ‖u‖ * (ρ * ‖w‖)) = ‖u‖ * ‖w‖ := by field_simp [hρ_pos.ne']
    nlinarith
  · simp

/-- General pointwise strong-convexity subproblem descent inequality (`eqn:strconvex_obj_start`,
`spp_article.tex:1398-1403`), allowing `ρ₂ = 0` when the variance-reduced gradient error vanishes.
-/
theorem strongConvex_snspp_step_pointwise_general {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {L μPhi : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P)) (hμPhi : 0 ≤ μPhi)
    (hphi_sc : TauCeti.IsStrongConvexEReal μPhi P.phi) {α : ℝ≥0} (hα : 0 < α)
    {ε : ℝ} (hb : 0 < b) (κ : Fin b → Fin N)
    (x xTilde xPlus : EuclideanSpace ℝ (Fin n))
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hstep : IsInexactSNSSPStep P MA.gamma α ε (muStar MA) κ x xTilde xPlus ξ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : P.phi z ≠ ⊤)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hρ₂ : 0 < ρ₂ ∨ (ρ₂ = 0 ∧ gradFFull P x - sampledGradF P κ x - vrShift P κ xTilde = 0)) :
    let hatXPlus := snsppUpdate P MA.gamma α κ x xTilde
      ((isInexactSNSSPStep_iff P MA.gamma α ε (muStar MA) κ x xTilde xPlus ξ).mp hstep).2.choose
    (1 + (α : ℝ) * μPhi) * (1 - ρ₁) * ‖xPlus - z‖ ^ 2 - ‖x - z‖ ^ 2 ≤
      2 * (α : ℝ) * (psiObjReal P z - psiObjReal P xPlus) +
        2 * (α : ℝ) * stochStepErr P MA.gamma κ x xTilde z +
        (α : ℝ) * Matrix.weightedNorm (fullM P MA.gamma) (z - x) ^ 2 +
        ((α : ℝ) / ρ₂) * ‖gradFFull P x - sampledGradF P κ x - vrShift P κ xTilde‖ ^ 2 -
        (1 - (L + ρ₂) * (α : ℝ)) * ‖xPlus - x‖ ^ 2 +
        (α : ℝ) ^ 2 *
          ((1 + (α : ℝ) * (lBar P MA + mBar P MA)) *
            (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) * ε) ^ 2 +
        (1 + (α : ℝ) * μPhi) * (ρ₁⁻¹ - 1) * ‖hatXPlus - xPlus‖ ^ 2 := by
  intro hatXPlus
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hstep' := (isInexactSNSSPStep_iff P MA.gamma α ε (muStar MA) κ x xTilde xPlus ξ).mp hstep
  have hxPlus : xPlus = snsppUpdate P MA.gamma α κ x xTilde ξ := hstep'.1
  have hxiExact := hstep'.2.choose_spec.1
  have hnorm_xi : ‖ξ - hstep'.2.choose‖ ≤ ε / muStar MA := hstep'.2.choose_spec.2
  have hM := sampledM_posSemidef_and_norm_le MA hb κ
  have hfp : hatXPlus = TauCeti.proximalMap P.phi α
      (x - (α : ℝ) • (sampledGradF P κ hatXPlus + vrShift P κ xTilde) -
        (α : ℝ) • (sampledM P MA.gamma κ).toEuclideanLin (hatXPlus - x)) :=
    ((snsppUpdate_subdifferential_exact_iff MA α κ x xTilde hatXPlus hstep'.2.choose).mp
      ⟨rfl, fun j ↦ (mem_subdifferential_fenchelConjugate_hatFI_iff MA (κ j) _ _).mpr
        (hxiExact j)⟩).1
  have hxPlus_dom : P.phi xPlus ≠ ⊤ := by
    rw [hxPlus, snsppUpdate_apply]
    exact TauCeti.apply_proximalMap_ne_top P.phi_proper P.phi_convex P.phi_lsc hα _
  have hhat_dom : P.phi hatXPlus ≠ ⊤ := by
    rw [hfp]; exact TauCeti.apply_proximalMap_ne_top P.phi_proper P.phi_convex P.phi_lsc hα _
  let hPlus : EuclideanSpace ℝ (Fin n) :=
    batchAdjointCLM P κ (ξ - hstep'.2.choose) +
      (sampledGradF P κ hatXPlus - sampledGradF P κ xPlus) +
      (sampledM P MA.gamma κ).toEuclideanLin (hatXPlus - xPlus)
  have hhPlus_norm : ‖hPlus‖ ≤
      (1 + (α : ℝ) * (lBar P MA + mBar P MA)) *
        (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) * ε := by
    have herr_x : ‖hatXPlus - xPlus‖ ≤
        (α : ℝ) * Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ)) * ε := by
      rw [norm_sub_rev]
      exact norm_snsppUpdate_sub_exact_le P hα (muStar_pos MA) hb hxPlus hnorm_xi
    have hadj_err := norm_batchAdjointCLM_sub_le P (muStar_pos MA) hb hnorm_xi
    have hgrad_err := (hasLipschitzGrad_sampledF MA hb κ).lipschitz hatXPlus xPlus
    have hM_err := hM.2.2.1 (hatXPlus - xPlus)
    have htri := (norm_add_le (batchAdjointCLM P κ (ξ - hstep'.2.choose) +
        (sampledGradF P κ hatXPlus - sampledGradF P κ xPlus))
      ((sampledM P MA.gamma κ).toEuclideanLin (hatXPlus - xPlus))).trans
      (add_le_add (norm_add_le (batchAdjointCLM P κ (ξ - hstep'.2.choose))
        (sampledGradF P κ hatXPlus - sampledGradF P κ xPlus)) le_rfl)
    have h1 := mul_le_mul_of_nonneg_left herr_x (add_nonneg (lBar_nonneg MA) (mBar_nonneg MA))
    have hid_norm : Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ)) * ε +
        (lBar P MA + mBar P MA) *
          ((α : ℝ) * Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ)) * ε) =
        (1 + (α : ℝ) * (lBar P MA + mBar P MA)) *
          (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) * ε := by
      ring
    dsimp only [hPlus]; linarith only [htri, hadj_err, hgrad_err, hM_err, h1, hid_norm]
  have hsub_hat : (α : ℝ)⁻¹ • (x - hatXPlus) -
      (sampledGradF P κ hatXPlus + vrShift P κ xTilde +
        (sampledM P MA.gamma κ).toEuclideanLin (hatXPlus - x)) - 0 ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.phi hatXPlus := by
    rw [sub_zero]
    have hs := TauCeti.smul_sub_proximalMap_mem_subdifferential
      P.phi_proper P.phi_convex P.phi_lsc hα
      (x - (α : ℝ) • (sampledGradF P κ hatXPlus + vrShift P κ xTilde) -
        (α : ℝ) • (sampledM P MA.gamma κ).toEuclideanLin (hatXPlus - x))
    rw [← hfp] at hs
    convert hs using 1
    ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hα'.ne']; ring
  have hsub_plus : (α : ℝ)⁻¹ • (x - xPlus) -
      (sampledGradF P κ xPlus + vrShift P κ xTilde +
        (sampledM P MA.gamma κ).toEuclideanLin (xPlus - x)) - hPlus ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.phi xPlus := by
    have hs := TauCeti.smul_sub_proximalMap_mem_subdifferential
      P.phi_proper P.phi_convex P.phi_lsc hα
      (x - (α : ℝ) • batchAdjointCLM P κ ξ - hatVShift P MA.gamma α κ x xTilde)
    rw [← snsppUpdate_apply, ← hxPlus] at hs
    have hadj_split : batchAdjointCLM P κ ξ =
        batchAdjointCLM P κ (ξ - hstep'.2.choose) + batchAdjointCLM P κ hstep'.2.choose := by
      rw [← map_add, sub_add_cancel]
    rw [hadj_split, batchAdjoint_eq_sampledGrad_add_sampledM P MA.gamma κ hatXPlus hxiExact] at hs
    convert hs using 1
    rw [hatVShift_apply]
    ext i; simp only [hPlus, map_sub, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
      smul_eq_mul]; field_simp [hα'.ne']; ring
  have hPsi_hat_z := subprob_psi_diff_le MA hphi_sc hα hb κ x xTilde hatXPlus z 0
    hsub_hat hz
  simp only [inner_zero_left, add_zero] at hPsi_hat_z
  have hPsi_plus_hat := subprob_psi_diff_le MA hphi_sc hα hb κ x xTilde xPlus hatXPlus hPlus
    hsub_plus hhat_dom
  rw [norm_sub_rev x hatXPlus, norm_sub_rev hatXPlus xPlus] at hPsi_plus_hat
  have hyoung_hPlus :
      ⟪hPlus, hatXPlus - xPlus⟫_ℝ - (1 / (2 * (α : ℝ))) * ‖hatXPlus - xPlus‖ ^ 2 ≤
        ((α : ℝ) / 2) * ‖hPlus‖ ^ 2 := by
    have h := inner_sub_le_half_div_add_half_mul hPlus (hatXPlus - xPlus) (ρ := (α : ℝ)⁻¹)
      (Or.inl (inv_pos.mpr hα'))
    have h1 : 1 / (2 * (α : ℝ)⁻¹) = (α : ℝ) / 2 := by field_simp [hα'.ne']
    have h2 : (α : ℝ)⁻¹ / 2 = 1 / (2 * (α : ℝ)) := by field_simp [hα'.ne']
    rw [h1, h2] at h
    linarith only [h]
  have hstep_mid :
      (1 / (2 * (α : ℝ))) * ((1 + (α : ℝ) * μPhi) * ‖hatXPlus - z‖ ^ 2 - ‖x - z‖ ^ 2) ≤
        (sampledF P κ z + (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) (z - x) ^ 2 +
            (P.phi z).toReal + ⟪vrShift P κ xTilde, z - x⟫_ℝ) -
          (sampledF P κ xPlus +
            (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) (xPlus - x) ^ 2 +
            (P.phi xPlus).toReal + ⟪vrShift P κ xTilde, xPlus - x⟫_ℝ) -
          (1 / (2 * (α : ℝ))) * ‖xPlus - x‖ ^ 2 - (μPhi / 2) * ‖hatXPlus - xPlus‖ ^ 2 +
          ((α : ℝ) / 2) * ‖hPlus‖ ^ 2 := by
    have h3 : (1 / (2 * (α : ℝ))) * ((1 + (α : ℝ) * μPhi) * ‖hatXPlus - z‖ ^ 2 - ‖x - z‖ ^ 2) =
        (1 / (2 * (α : ℝ))) * (‖hatXPlus - z‖ ^ 2 - ‖x - z‖ ^ 2) +
          (μPhi / 2) * ‖hatXPlus - z‖ ^ 2 := by field_simp [hα'.ne']; ring
    rw [norm_sub_rev z hatXPlus] at hPsi_hat_z
    rw [norm_sub_rev xPlus hatXPlus] at hPsi_plus_hat
    rw [h3, mul_sub]
    rw [mul_sub, mul_sub] at hPsi_hat_z hPsi_plus_hat
    linarith only [hPsi_hat_z, hPsi_plus_hat, hyoung_hPlus]
  have hF_x_plus := (convexOn_subprobSmooth MA hb κ x).add_inner_le_of_hasFDerivAt
    (g := fun y ↦ sampledGradF P κ y + (sampledM P MA.gamma κ).toEuclideanLin (y - x))
    (hasFDerivAt_subprobSmooth MA hb κ x x) xPlus
  simp only [sub_self, map_zero, add_zero, Matrix.weightedNorm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hF_x_plus
  have hfull_lip := hL.apply_le_add_inner_add_div_norm_sq x xPlus
  have hyoung2 := inner_sub_le_half_div_add_half_mul
    (gradFFull P x - sampledGradF P κ x - vrShift P κ xTilde) (xPlus - x) hρ₂
  have hyoung1 : (1 - ρ₁) * ‖xPlus - z‖ ^ 2 + (1 - ρ₁⁻¹) * ‖hatXPlus - xPlus‖ ^ 2 ≤
      ‖hatXPlus - z‖ ^ 2 := by
    simpa [sub_add_add_cancel] using young_norm_add_sq_ge (xPlus - z) (hatXPlus - xPlus) hρ₁
  have hhPlus_sq : ((α : ℝ) / 2) * ‖hPlus‖ ^ 2 ≤
      ((α : ℝ) / 2) * ((1 + (α : ℝ) * (lBar P MA + mBar P MA)) *
        (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) * ε) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hhPlus_norm 2) (by positivity)
  have hPsi_diff_expand :
      (sampledF P κ z + (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) (z - x) ^ 2 +
          (P.phi z).toReal + ⟪vrShift P κ xTilde, z - x⟫_ℝ) -
        (sampledF P κ xPlus +
          (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) (xPlus - x) ^ 2 +
          (P.phi xPlus).toReal + ⟪vrShift P κ xTilde, xPlus - x⟫_ℝ) ≤
      (psiObjReal P z - psiObjReal P xPlus) + stochStepErr P MA.gamma κ x xTilde z +
        (1 / 2 : ℝ) * Matrix.weightedNorm (fullM P MA.gamma) (z - x) ^ 2 +
        (1 / (2 * ρ₂)) * ‖gradFFull P x - sampledGradF P κ x - vrShift P κ xTilde‖ ^ 2 +
        ((L + ρ₂) / 2) * ‖xPlus - x‖ ^ 2 := by
    have hv_xPlus : ⟪vrShift P κ xTilde, x - xPlus⟫_ℝ = -⟪vrShift P κ xTilde, xPlus - x⟫_ℝ := by
      rw [show x - xPlus = -(xPlus - x) by abel, inner_neg_right]
    have hg_xPlus : ⟪sampledGradF P κ x, x - xPlus⟫_ℝ = -⟪sampledGradF P κ x, xPlus - x⟫_ℝ := by
      rw [show x - xPlus = -(xPlus - x) by abel, inner_neg_right]
    have hinner_split :
        ⟪gradFFull P x - sampledGradF P κ x - vrShift P κ xTilde, xPlus - x⟫_ℝ =
        ⟪gradFFull P x, xPlus - x⟫_ℝ - ⟪sampledGradF P κ x, xPlus - x⟫_ℝ -
          ⟪vrShift P κ xTilde, xPlus - x⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]
    have hwn1 : Matrix.weightedNorm (fullM P MA.gamma) (x - z) =
        Matrix.weightedNorm (fullM P MA.gamma) (z - x) := by
      rw [← Matrix.weightedNorm_neg, neg_sub]
    have hwn2 : Matrix.weightedNorm (sampledM P MA.gamma κ) (x - z) =
        Matrix.weightedNorm (sampledM P MA.gamma κ) (z - x) := by
      rw [← Matrix.weightedNorm_neg, neg_sub]
    rw [psiObjReal_apply, psiObjReal_apply, stochStepErr_apply, hwn1, hwn2]
    linarith only [hF_x_plus, hfull_lip, hyoung2, hv_xPlus, hg_xPlus, hinner_split]
  have hmid2 : (1 / (2 * (α : ℝ))) * ((1 + (α : ℝ) * μPhi) *
      ((1 - ρ₁) * ‖xPlus - z‖ ^ 2 + (1 - ρ₁⁻¹) * ‖hatXPlus - xPlus‖ ^ 2) - ‖x - z‖ ^ 2) ≤
      (psiObjReal P z - psiObjReal P xPlus) + stochStepErr P MA.gamma κ x xTilde z +
        (1 / 2 : ℝ) * Matrix.weightedNorm (fullM P MA.gamma) (z - x) ^ 2 +
        (1 / (2 * ρ₂)) * ‖gradFFull P x - sampledGradF P κ x - vrShift P κ xTilde‖ ^ 2 +
        ((L + ρ₂) / 2) * ‖xPlus - x‖ ^ 2 -
        (1 / (2 * (α : ℝ))) * ‖xPlus - x‖ ^ 2 - (μPhi / 2) * ‖hatXPlus - xPlus‖ ^ 2 +
        ((α : ℝ) / 2) * ((1 + (α : ℝ) * (lBar P MA + mBar P MA)) *
          (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) * ε) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hyoung1 (by positivity : 0 ≤ 1 + (α : ℝ) * μPhi)
    have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 (‖x - z‖ ^ 2))
      (by positivity : 0 ≤ 1 / (2 * (α : ℝ)))
    linarith only [h2, hstep_mid, hPsi_diff_expand, hhPlus_sq]
  have hmul_2a := mul_le_mul_of_nonneg_left hmid2 (by positivity : 0 ≤ 2 * (α : ℝ))
  have hlhs_eq : 2 * (α : ℝ) * ((1 / (2 * (α : ℝ))) * ((1 + (α : ℝ) * μPhi) *
      ((1 - ρ₁) * ‖xPlus - z‖ ^ 2 + (1 - ρ₁⁻¹) * ‖hatXPlus - xPlus‖ ^ 2) - ‖x - z‖ ^ 2)) =
      (1 + (α : ℝ) * μPhi) * (1 - ρ₁) * ‖xPlus - z‖ ^ 2 - ‖x - z‖ ^ 2 +
        (1 + (α : ℝ) * μPhi) * (1 - ρ₁⁻¹) * ‖hatXPlus - xPlus‖ ^ 2 := by
    field_simp [hα'.ne']; ring
  have hrhs_eq : 2 * (α : ℝ) * ((psiObjReal P z - psiObjReal P xPlus) +
      stochStepErr P MA.gamma κ x xTilde z +
      (1 / 2 : ℝ) * Matrix.weightedNorm (fullM P MA.gamma) (z - x) ^ 2 +
      (1 / (2 * ρ₂)) * ‖gradFFull P x - sampledGradF P κ x - vrShift P κ xTilde‖ ^ 2 +
      ((L + ρ₂) / 2) * ‖xPlus - x‖ ^ 2 -
      (1 / (2 * (α : ℝ))) * ‖xPlus - x‖ ^ 2 - (μPhi / 2) * ‖hatXPlus - xPlus‖ ^ 2 +
      ((α : ℝ) / 2) * ((1 + (α : ℝ) * (lBar P MA + mBar P MA)) *
        (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) * ε) ^ 2) =
      2 * (α : ℝ) * (psiObjReal P z - psiObjReal P xPlus) +
        2 * (α : ℝ) * stochStepErr P MA.gamma κ x xTilde z +
        (α : ℝ) * Matrix.weightedNorm (fullM P MA.gamma) (z - x) ^ 2 +
        ((α : ℝ) / ρ₂) * ‖gradFFull P x - sampledGradF P κ x - vrShift P κ xTilde‖ ^ 2 -
        (1 - (L + ρ₂) * (α : ℝ)) * ‖xPlus - x‖ ^ 2 +
        (α : ℝ) ^ 2 * ((1 + (α : ℝ) * (lBar P MA + mBar P MA)) *
          (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) * ε) ^ 2 -
        (α : ℝ) * μPhi * ‖hatXPlus - xPlus‖ ^ 2 := by
    rcases hρ₂ with hρ₂_pos | ⟨rfl, hg0⟩
    · field_simp [hα'.ne', hρ₂_pos.ne']; ring
    · simp only [hg0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, div_zero, add_zero]
      field_simp [hα'.ne']; ring
  have hhat_coef : -((α : ℝ) * μPhi) - (1 + (α : ℝ) * μPhi) * (1 - ρ₁⁻¹) ≤
      (1 + (α : ℝ) * μPhi) * (ρ₁⁻¹ - 1) := by
    have hnn : 0 ≤ (α : ℝ) * μPhi := mul_nonneg α.coe_nonneg hμPhi
    linarith only [hnn, show -((α : ℝ) * μPhi) - (1 + (α : ℝ) * μPhi) * (1 - ρ₁⁻¹) =
      (1 + (α : ℝ) * μPhi) * (ρ₁⁻¹ - 1) - (α : ℝ) * μPhi by ring]
  have hhat_term := mul_le_mul_of_nonneg_right hhat_coef (sq_nonneg ‖hatXPlus - xPlus‖)
  linarith only [hmul_2a, hlhs_eq, hrhs_eq, hhat_term]

/-- Pointwise strong-convexity subproblem descent inequality (`eqn:strconvex_obj_start`,
`spp_article.tex:1398-1403`). -/
theorem strongConvex_snspp_step_pointwise_le {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {L μPhi : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P)) (hμPhi : 0 ≤ μPhi)
    (hphi_sc : TauCeti.IsStrongConvexEReal μPhi P.phi) {α : ℝ≥0} (hα : 0 < α)
    {ε : ℝ} (hb : 0 < b) (κ : Fin b → Fin N)
    (x xTilde xPlus : EuclideanSpace ℝ (Fin n))
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hstep : IsInexactSNSSPStep P MA.gamma α ε (muStar MA) κ x xTilde xPlus ξ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : P.phi z ≠ ⊤)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hρ₂ : 0 < ρ₂) :
    let hatXPlus := snsppUpdate P MA.gamma α κ x xTilde
      ((isInexactSNSSPStep_iff P MA.gamma α ε (muStar MA) κ x xTilde xPlus ξ).mp hstep).2.choose
    (1 + (α : ℝ) * μPhi) * (1 - ρ₁) * ‖xPlus - z‖ ^ 2 - ‖x - z‖ ^ 2 ≤
      2 * (α : ℝ) * (psiObjReal P z - psiObjReal P xPlus) +
        2 * (α : ℝ) * stochStepErr P MA.gamma κ x xTilde z +
        (α : ℝ) * Matrix.weightedNorm (fullM P MA.gamma) (z - x) ^ 2 +
        ((α : ℝ) / ρ₂) * ‖gradFFull P x - sampledGradF P κ x - vrShift P κ xTilde‖ ^ 2 -
        (1 - (L + ρ₂) * (α : ℝ)) * ‖xPlus - x‖ ^ 2 +
        (α : ℝ) ^ 2 *
          ((1 + (α : ℝ) * (lBar P MA + mBar P MA)) *
            (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) * ε) ^ 2 +
        (1 + (α : ℝ) * μPhi) * (ρ₁⁻¹ - 1) * ‖hatXPlus - xPlus‖ ^ 2 :=
  strongConvex_snspp_step_pointwise_general MA hL hμPhi hphi_sc hα hb κ x xTilde xPlus hstep hz
    hρ₁ (Or.inl hρ₂)

/-! ### Inner-Epoch Telescoping and Conditional Variance Helpers -/

/-- Propagates `MemLp 2` and objective integrability along an `SNSPPProcess` when inner-loop
stopping tolerances satisfy `run.tol s k ω ≤ δ s * ‖F_nat(xTilde s ω)‖` for `k < innerLen`. -/
theorem memLp_of_relTol_lt {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {MA : MainAssumptions P} {innerLen : ℕ} {innerLen_pos : 0 < innerLen}
    {α : ℕ → ℕ → ℝ≥0} {α_pos : ∀ s k, 0 < α s k} {b : ℕ} {hb_pos : 0 < b}
    {hb_le : b ≤ N} {option : SNSPPOption} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PMeas : Measure Ω} [IsProbabilityMeasure PMeas] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le option PMeas ℱ)
    {δ : ℕ → ℝ} (hδ_nn : ∀ s, 0 ≤ δ s)
    (htol : ∀ s k ω, k < innerLen →
      run.tol s k ω ≤ δ s * ‖fNat (gradFFull P) P.phi (run.xTilde s ω)‖) :
    (∀ s k, k ≤ innerLen → MemLp (run.xInner s k) 2 PMeas) ∧
      (∀ s, MemLp (run.xTilde s) 2 PMeas) ∧
      (∀ s k, k ≤ innerLen → Integrable (fun ω ↦ psiObjReal P (run.xInner s k ω)) PMeas) ∧
      (∀ s, Integrable (fun ω ↦ psiObjReal P (run.xTilde s ω)) PMeas) := by
  let run' : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le option PMeas ℱ :=
    { run with
      tol := fun s k ω ↦ if k < innerLen then run.tol s k ω else 0
      tol_nonneg := fun s k ω ↦ by
        split_ifs
        · exact run.tol_nonneg s k ω
        · exact le_rfl
      tol_meas := fun s k ↦ by
        by_cases hk : k < innerLen
        · simp only [hk, ↓reduceIte]; exact run.tol_meas s k
        · simp only [hk, ↓reduceIte]; exact measurable_const
      step_spec := fun s k ω hk ↦ by
        simp only [hk, ↓reduceIte]; exact run.step_spec s k ω hk }
  exact run'.memLp_of_relTol δ fun s k ω ↦ by
    dsimp only [run']
    by_cases hk : k < innerLen
    · simp only [hk, ↓reduceIte]; exact htol s k ω hk
    · simp only [hk, ↓reduceIte]; exact mul_nonneg (hδ_nn s) (norm_nonneg _)

/-- Deterministic telescoping bound relating anchor displacements `‖y k - y 0‖^2` to
consecutive step displacements `‖y (k + 1) - y k‖^2`. -/
theorem sum_range_norm_sub_zero_sq_le {E : Type*} [NormedAddCommGroup E]
    (y : ℕ → E) (m : ℕ) :
    ∑ k ∈ Finset.range m, ‖y k - y 0‖ ^ 2 ≤
      ((m : ℝ) * ((m : ℝ) - 1) / 2) *
        ∑ k ∈ Finset.range m, ‖y (k + 1) - y k‖ ^ 2 := by
  have hk_bound (k : ℕ) (hk : k < m) :
      ‖y k - y 0‖ ^ 2 ≤ (k : ℝ) * ∑ j ∈ Finset.range m, ‖y (j + 1) - y j‖ ^ 2 := by
    have htel : y k - y 0 = ∑ j ∈ Finset.range k, (y (j + 1) - y j) :=
      (Finset.sum_range_sub y k).symm
    rw [htel]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
      (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖y (j + 1) - y j‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hcs
    have h1 : ‖∑ j ∈ Finset.range k, (y (j + 1) - y j)‖ ^ 2 ≤
        (k : ℝ) * ∑ j ∈ Finset.range k, ‖y (j + 1) - y j‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs
    have hsub : ∑ j ∈ Finset.range k, ‖y (j + 1) - y j‖ ^ 2 ≤
        ∑ j ∈ Finset.range m, ‖y (j + 1) - y j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le) fun _ _ _ ↦ sq_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg k))
  have hsum : ∑ k ∈ Finset.range m, ‖y k - y 0‖ ^ 2 ≤
      (∑ k ∈ Finset.range m, (k : ℝ)) * ∑ j ∈ Finset.range m, ‖y (j + 1) - y j‖ ^ 2 := by
    calc ∑ k ∈ Finset.range m, ‖y k - y 0‖ ^ 2
        ≤ ∑ k ∈ Finset.range m, ((k : ℝ) * ∑ j ∈ Finset.range m, ‖y (j + 1) - y j‖ ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ hk_bound k (Finset.mem_range.mp hk)
      _ = (∑ k ∈ Finset.range m, (k : ℝ)) * ∑ j ∈ Finset.range m, ‖y (j + 1) - y j‖ ^ 2 := by
          rw [← Finset.sum_mul]
  have hid_nat := Finset.sum_range_id_mul_two m
  have hid_real : ∑ k ∈ Finset.range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hcast : ((∑ k ∈ Finset.range m, k : ℕ) : ℝ) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
        have h1 : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
        rw [← h1]
        exact_mod_cast hid_nat
      push_cast at hcast
      linarith
  rwa [hid_real] at hsum

/-- Algebraic identity relating the expanded variance-reduced gradient residual to `vrGrad`. -/
theorem norm_grad_sub_vrShift_sq_eq {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    ‖gradFFull P x - sampledGradF P κ x - vrShift P κ xTilde‖ ^ 2 =
      ‖vrGrad P κ x xTilde - gradFFull P x‖ ^ 2 := by
  rw [vrShift_apply, vrGrad_apply, ← norm_neg]
  congr 2; abel

/-- Expected variance-reduced gradient error bound via `L̄`-Lipschitz smoothness of `∇ f_i`. -/
theorem integral_vrGrad_norm_sq_lipschitz_le {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} {MA : MainAssumptions P}
    {innerLen : ℕ} {innerLen_pos : 0 < innerLen}
    {α : ℕ → ℕ → ℝ≥0} {α_pos : ∀ s k, 0 < α s k} {b : ℕ} {hb_pos : 0 < b}
    {hb_le : b ≤ N} {option : SNSPPOption} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PMeas : Measure Ω} [IsProbabilityMeasure PMeas] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le option PMeas ℱ)
    {s k : ℕ} (hk : k < innerLen) (hxInner : MemLp (run.xInner s k) 2 PMeas)
    (hxTilde : MemLp (run.xTilde s) 2 PMeas) :
    ∫ ω, ‖gradFFull P (run.xInner s k ω) - sampledGradF P (run.S s k ω) (run.xInner s k ω) -
        vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2 ∂PMeas ≤
      (lBar P MA ^ 2 / (b : ℝ)) *
        ∫ ω, ‖run.xInner s k ω - run.xTilde s ω‖ ^ 2 ∂PMeas := by
  simp_rw [norm_grad_sub_vrShift_sq_eq]
  have hS_meas : Measurable (run.S s k) := (run.S_meas s k).mono (ℱ.le _) le_rfl
  have hint := integrable_norm_vrGrad_sub_sq_of_memLp MA hxInner hxTilde hS_meas
  have hrhs_int : Integrable (fun ω ↦
      (lBar P MA ^ 2 * 1 / (b : ℝ)) * ‖run.xInner s k ω - run.xTilde s ω‖ ^ 2) PMeas :=
    ((hxInner.sub hxTilde).integrable_norm_pow (by norm_num)).const_mul _
  have hcond := condExp_norm_vrGrad_sub_sq_cor_c1_lipschitz MA hb_pos (ℱ.le (s * innerLen + k))
    (run.xInner_meas s k hk.le)
    ((run.xTilde_meas s).mono (ℱ.mono (Nat.le_add_right _ _)) le_rfl)
    hS_meas (run.S_indep s k) (Or.inl ⟨run.S_law s k, rfl⟩) hint
  have hmono := integral_mono_ae integrable_condExp hrhs_int hcond
  rw [integral_condExp (ℱ.le (s * innerLen + k)), integral_const_mul] at hmono
  simpa only [mul_one] using hmono

/-- Expected variance-reduced gradient error bound via convexity of each `f_i` (`Cor. C.1`). -/
theorem integral_vrGrad_norm_sq_convex_le {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} {MA : MainAssumptions P}
    {innerLen : ℕ} {innerLen_pos : 0 < innerLen}
    {α : ℕ → ℕ → ℝ≥0} {α_pos : ∀ s k, 0 < α s k} {b : ℕ} {hb_pos : 0 < b}
    {hb_le : b ≤ N} {option : SNSPPOption} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PMeas : Measure Ω} [IsProbabilityMeasure PMeas] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le option PMeas ℱ)
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (P.f i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    {s k : ℕ} (hk : k < innerLen) (hxInner : MemLp (run.xInner s k) 2 PMeas)
    (hxTilde : MemLp (run.xTilde s) 2 PMeas)
    (hpsi_inner : Integrable (fun ω ↦ psiObjReal P (run.xInner s k ω)) PMeas)
    (hpsi_tilde : Integrable (fun ω ↦ psiObjReal P (run.xTilde s ω)) PMeas) :
    ∫ ω, ‖gradFFull P (run.xInner s k ω) - sampledGradF P (run.S s k ω) (run.xInner s k ω) -
        vrShift P (run.S s k ω) (run.xTilde s ω)‖ ^ 2 ∂PMeas ≤
      (4 * lBar P MA / (b : ℝ)) *
        (∫ ω, (psiObjReal P (run.xInner s k ω) - psiObjReal P xStar) ∂PMeas +
          ∫ ω, (psiObjReal P (run.xTilde s ω) - psiObjReal P xStar) ∂PMeas) := by
  simp_rw [norm_grad_sub_vrShift_sq_eq]
  have hS_meas : Measurable (run.S s k) := (run.S_meas s k).mono (ℱ.le _) le_rfl
  have hint := integrable_norm_vrGrad_sub_sq_of_memLp MA hxInner hxTilde hS_meas
  have hdiff_in : Integrable (fun ω ↦ psiObjReal P (run.xInner s k ω) - psiObjReal P xStar) PMeas :=
    hpsi_inner.sub (integrable_const _)
  have hdiff_t : Integrable (fun ω ↦ psiObjReal P (run.xTilde s ω) - psiObjReal P xStar) PMeas :=
    hpsi_tilde.sub (integrable_const _)
  have hrhs_int : Integrable (fun ω ↦
      (4 * lBar P MA * 1 / (b : ℝ)) *
        (psiObjReal P (run.xInner s k ω) - psiObjReal P xStar +
          (psiObjReal P (run.xTilde s ω) - psiObjReal P xStar))) PMeas :=
    (hdiff_in.add hdiff_t).const_mul _
  have hcond := condExp_norm_vrGrad_sub_sq_cor_c1_convex MA hf_conv hxStar_dom hxStar_min hb_pos
    (ℱ.le (s * innerLen + k)) (run.xInner_meas s k hk.le)
    ((run.xTilde_meas s).mono (ℱ.mono (Nat.le_add_right _ _)) le_rfl)
    hS_meas (run.S_indep s k) (Or.inl ⟨run.S_law s k, rfl⟩) hint
    (.of_forall fun ω ↦ run.phi_xInner_ne_top s k ω hk.le)
    (.of_forall fun ω ↦ run.phi_xTilde_ne_top s ω)
  have hmono := integral_mono_ae integrable_condExp hrhs_int hcond
  rw [integral_condExp (ℱ.le (s * innerLen + k)), integral_const_mul,
    integral_add hdiff_in hdiff_t] at hmono
  simpa only [mul_one] using hmono

end Papers.arxiv_2204_00406
