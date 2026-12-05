module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.ModPhaseProduct
public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
public import PaperLib.Analysis.OperatorIdeal.RussoHausdorffYoung

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Localization Operators on $\ell^2(\mathbb{Z}^n)$: $L^1$/$L^\infty$ Foundations and Trace Class

This module formalizes the base $L^1(\mathbb{Z}^n \times \mathbb{T}^n)$ and
$L^\infty(\mathbb{Z}^n \times \mathbb{T}^n)$ localization operators from Section 4 / 4.1 of
`arXiv:2202.10791` (`main.tex:261-315`):
1. Canonical continuous inclusion `m1ToEll2` ($M^1 \hookrightarrow \ell^2$) and bounded
   sesquilinear operator builder `ell2OpOfSesquilinear`.
2. Localization operators `locOpLInf` and `locOpL1` (`eq41`, `eq42`), together with Proposition 4.1
   (`pro01`, `prop4_1_locOpLInf`) and exact adjoint formulas.
3. Exact Schatten-$1$ (trace-class) singular-value estimate `locOpL1_gauge_traceClass_le` for
   $\varsigma \in L^1(\mathbb{Z}^n \times \mathbb{T}^n)$ via finite-rank orthogonal projections and
   Schmidt decompositions.

## Main declarations

* `Papers.arxiv_2202_10791.m1ToEll2`: continuous inclusion $M^1(\mathbb{Z}^n) \hookrightarrow
  \ell^2(\mathbb{Z}^n)$.
* `Papers.arxiv_2202_10791.ell2OpOfSesquilinear`: bounded operator on $\ell^2(\mathbb{Z}^n)$
  associated with a bounded sesquilinear form.
* `Papers.arxiv_2202_10791.phaseLpConj`: pointwise complex conjugation on
  $L^p(\mathbb{Z}^n \times \mathbb{T}^n)$.
* `Papers.arxiv_2202_10791.locOpLInf`, `Papers.arxiv_2202_10791.locOpL1`:
  localization operators for $L^\infty$ and $L^1$ phase-space symbols.
* `Papers.arxiv_2202_10791.prop4_1_locOpLInf`: Proposition 4.1 (`pro01`).
* `Papers.arxiv_2202_10791.locOpL1_gauge_traceClass_le`,
  `Papers.arxiv_2202_10791.locOpL1_mem_traceClass`: Schatten-$1$ bound and trace-class
  membership for $L^1$ localization operators.

## Source correspondence

* `main.tex` (`arXiv:2202.10791`):
  * Section 4 Definition (`main.tex:265-274`, labels `eq41`, `eq42`).
  * Proposition 4.1 (`main.tex:293-314`, label `pro01`).
  * Trace-class $S_1$ membership for $L^1$ symbols (`main.tex:385-393`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

/-! ### 1. Canonical $M^1 \hookrightarrow \ell^2$ Inclusion and Sesquilinear Operator Builder -/

/-- Canonical continuous linear inclusion $M^1(\mathbb{Z}^n) \hookrightarrow \ell^2(\mathbb{Z}^n)$
with operator norm $\le 1$. -/
def m1ToEll2 (n : ℕ) : ModSpace n 1 →L[ℂ] ell2 n :=
  (ModSpace.toEllP n 2).toLinearIsometry.toContinuousLinearMap.comp
    (ModSpace.mono (by norm_num : (1 : ℝ≥0∞) ≤ 2))

@[simp]
theorem m1ToEll2_apply {n : ℕ} (g : ModSpace n 1) (k : Lat n) :
    m1ToEll2 n g k = ModSpace.toEllP n 1 g k := by
  rw [m1ToEll2, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, ModSpace.toEllP_apply, ModSpace.mono_toDual,
    ModSpace.toEllP_apply]

theorem norm_m1ToEll2_le {n : ℕ} (g : ModSpace n 1) : ‖m1ToEll2 n g‖ ≤ ‖g‖ := by
  rw [m1ToEll2, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, (ModSpace.toEllP n 2).norm_map]
  exact ModSpace.norm_mono_le _ g

theorem m1ToEll2_injective (n : ℕ) : Function.Injective (m1ToEll2 n) := by
  intro g₁ g₂ h
  apply (ModSpace.toEllP n 1).injective
  ext k
  have hk := congrArg (fun f : ell2 n ↦ f k) h
  simpa using hk

private def ell2Single {n : ℕ} (k : Lat n) : ell2 n :=
  ⟨fun j ↦ if j = k then 1 else 0, by
    have h0 : Memℓp (fun j : Lat n ↦ if j = k then (1 : ℂ) else 0) 0 := by
      refine memℓp_zero ((Set.finite_singleton k).subset fun j hj ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hj ⊢
      by_contra hne
      simp [hne] at hj
    exact h0.of_exponent_ge (by norm_num)⟩

@[simp]
private lemma ell2Single_apply {n : ℕ} (k j : Lat n) :
    ell2Single k j = if j = k then 1 else 0 := by
  simp [ell2Single]

private lemma inner_ell2Single_left {n : ℕ} (k : Lat n) (f : ell2 n) :
    ⟪ell2Single k, f⟫_ℂ = f k := by
  rw [lp.inner_eq_tsum, tsum_eq_single k]
  · simp [RCLike.inner_apply]
  · intro j hj; simp [RCLike.inner_apply, hj]

private lemma conj_stftFun_ell2Single {n : ℕ} (g : ell2 n) (k m : Lat n) (w : Torus n) :
    conj (stftFun (⇑g) (⇑(ell2Single k)) (m, w)) = modFun w (transFun m (⇑g)) k := by
  rw [stftFun_ell2_eq_inner, inner_conj_symm, inner_ell2Single_left, modOp_apply, transOp_apply,
    modFun_apply, transFun_apply]

/-- Construct a bounded linear operator `A : ell2 n →L[ℂ] ell2 n` representing a bounded
sesquilinear form `⟪h, A f⟫_ℂ = B f h`. -/
def ell2OpOfSesquilinear {n : ℕ} (B : ell2 n → ell2 n → ℂ)
    (hadd1 : ∀ f₁ f₂ h, B (f₁ + f₂) h = B f₁ h + B f₂ h)
    (hsmul1 : ∀ c f h, B (c • f) h = c * B f h)
    (hadd2 : ∀ f h₁ h₂, B f (h₁ + h₂) = B f h₁ + B f h₂)
    (hsmul2 : ∀ f c h, B f (c • h) = conj c * B f h)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ f h, ‖B f h‖ ≤ C * ‖f‖ * ‖h‖) :
    ell2 n →L[ℂ] ell2 n :=
  let φ : ell2 n → StrongDual ℂ (ell2 n) := fun f ↦
    LinearMap.mkContinuous
      { toFun := fun h ↦ conj (B f h)
        map_add' := fun h₁ h₂ ↦ by rw [hadd2, map_add]
        map_smul' := fun c h ↦ by
          rw [hsmul2, map_mul, starRingEnd_self_apply, RingHom.id_apply, smul_eq_mul] }
      (C * ‖f‖) fun h ↦ by
        change ‖conj (B f h)‖ ≤ (C * ‖f‖) * ‖h‖
        rw [Complex.norm_conj]
        exact hbound f h
  let op : ell2 n →ₗ[ℂ] ell2 n :=
    { toFun := fun f ↦ (InnerProductSpace.toDual ℂ (ell2 n)).symm (φ f)
      map_add' := fun f₁ f₂ ↦ by
        refine ext_inner_left ℂ fun h ↦ ?_
        have h1 : ∀ u : ell2 n,
            ⟪h, (InnerProductSpace.toDual ℂ (ell2 n)).symm (φ u)⟫_ℂ = B u h := fun u ↦ by
          rw [← inner_conj_symm h, InnerProductSpace.toDual_symm_apply]
          change conj (conj (B u h)) = B u h
          exact starRingEnd_self_apply _
        rw [inner_add_right, h1 (f₁ + f₂), h1 f₁, h1 f₂, hadd1]
      map_smul' := fun c f ↦ by
        refine ext_inner_left ℂ fun h ↦ ?_
        have h1 : ∀ u : ell2 n,
            ⟪h, (InnerProductSpace.toDual ℂ (ell2 n)).symm (φ u)⟫_ℂ = B u h := fun u ↦ by
          rw [← inner_conj_symm h, InnerProductSpace.toDual_symm_apply]
          change conj (conj (B u h)) = B u h
          exact starRingEnd_self_apply _
        rw [RingHom.id_apply, inner_smul_right, h1 (c • f), h1 f, hsmul1] }
  op.mkContinuous C fun f ↦ by
    change ‖(InnerProductSpace.toDual ℂ (ell2 n)).symm (φ f)‖ ≤ C * ‖f‖
    rw [(InnerProductSpace.toDual ℂ (ell2 n)).symm.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hC (norm_nonneg f)) _

theorem inner_ell2OpOfSesquilinear {n : ℕ} {B : ell2 n → ell2 n → ℂ}
    {hadd1 : ∀ f₁ f₂ h, B (f₁ + f₂) h = B f₁ h + B f₂ h}
    {hsmul1 : ∀ c f h, B (c • f) h = c * B f h}
    {hadd2 : ∀ f h₁ h₂, B f (h₁ + h₂) = B f h₁ + B f h₂}
    {hsmul2 : ∀ f c h, B f (c • h) = conj c * B f h}
    {C : ℝ} {hC : 0 ≤ C} {hbound : ∀ f h, ‖B f h‖ ≤ C * ‖f‖ * ‖h‖} (f h : ell2 n) :
    ⟪h, ell2OpOfSesquilinear B hadd1 hsmul1 hadd2 hsmul2 hC hbound f⟫_ℂ = B f h := by
  rw [ell2OpOfSesquilinear, LinearMap.mkContinuous_apply]
  change ⟪h, (InnerProductSpace.toDual ℂ (ell2 n)).symm _⟫_ℂ = _
  rw [← inner_conj_symm h, InnerProductSpace.toDual_symm_apply]
  exact starRingEnd_self_apply _

theorem norm_le_of_norm_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) {C : ℝ} (hC : 0 ≤ C) (h : ∀ y : E, ‖⟪y, x⟫_ℂ‖ ≤ C * ‖y‖) : ‖x‖ ≤ C := by
  by_cases hx : ‖x‖ = 0
  · rw [hx]; exact hC
  · have hle : ‖x‖ ^ 2 ≤ C * ‖x‖ := by
      calc ‖x‖ ^ 2 = ‖⟪x, x⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K]
        _ ≤ C * ‖x‖ := h x
    exact le_of_mul_le_mul_right (by simpa only [sq] using hle)
      (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx))

theorem norm_ell2OpOfSesquilinear_le {n : ℕ} {B : ell2 n → ell2 n → ℂ}
    {hadd1 : ∀ f₁ f₂ h, B (f₁ + f₂) h = B f₁ h + B f₂ h}
    {hsmul1 : ∀ c f h, B (c • f) h = c * B f h}
    {hadd2 : ∀ f h₁ h₂, B f (h₁ + h₂) = B f h₁ + B f h₂}
    {hsmul2 : ∀ f c h, B f (c • h) = conj c * B f h}
    {C : ℝ} {hC : 0 ≤ C} {hbound : ∀ f h, ‖B f h‖ ≤ C * ‖f‖ * ‖h‖} :
    ‖ell2OpOfSesquilinear B hadd1 hsmul1 hadd2 hsmul2 hC hbound‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦
    norm_le_of_norm_inner_le _ (mul_nonneg hC (norm_nonneg f)) fun h ↦ by
      rw [inner_ell2OpOfSesquilinear]
      exact (hbound f h).trans_eq (by ring)

/-! ### 2. $L^\infty$ and $L^1$ Localization Operators (`pro01`, `eq41`, `eq42`) -/

/-- Pointwise complex conjugation on $L^p(\mathbb{Z}^n \times \mathbb{T}^n)$. -/
def phaseLpConj {n : ℕ} {p : ℝ≥0∞} (ς : PhaseLp n p) : PhaseLp n p :=
  ((Lp.memLp ς).of_le_mul (c := 1)
    (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ς))
    (Eventually.of_forall fun z ↦ by simp)).toLp (fun z ↦ conj ((ς : Lat n × Torus n → ℂ) z))

theorem phaseLpConj_ae {n : ℕ} {p : ℝ≥0∞} (ς : PhaseLp n p) :
    (phaseLpConj ς : Lat n × Torus n → ℂ) =ᵐ[phaseMeas n]
      fun z ↦ conj ((ς : Lat n × Torus n → ℂ) z) :=
  MemLp.coeFn_toLp _

private lemma stftFun_add_left {n : ℕ} (g f₁ f₂ : ell2 n) (m : Lat n) (w : Torus n) :
    stftFun (⇑g) (⇑(f₁ + f₂)) (m, w) =
      stftFun (⇑g) (⇑f₁) (m, w) + stftFun (⇑g) (⇑f₂) (m, w) := by
  rw [stftFun_ell2_eq_inner g (f₁ + f₂) m w, inner_add_right, ← stftFun_ell2_eq_inner,
    ← stftFun_ell2_eq_inner]

private lemma stftFun_smul_left {n : ℕ} (c : ℂ) (g f : ell2 n) (m : Lat n) (w : Torus n) :
    stftFun (⇑g) (⇑(c • f)) (m, w) = c * stftFun (⇑g) (⇑f) (m, w) := by
  rw [stftFun_ell2_eq_inner g (c • f) m w, inner_smul_right, ← stftFun_ell2_eq_inner]

private lemma stftFun_conj_memLp2 {n : ℕ} (g h : ell2 n) :
    MemLp (fun z : Lat n × Torus n ↦ conj (stftFun (⇑g) (⇑h) z)) 2 (phaseMeas n) := by
  have hst := stftFun_memLp2 g h
  exact hst.of_le_mul (c := 1) (continuous_star.comp_aestronglyMeasurable hst.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ by simp)

private lemma stftFun_mul_conj_integrable_of_ell2 {n : ℕ} (g₁ g₂ f h : ell2 n) :
    Integrable (fun z : Lat n × Torus n ↦
      stftFun (⇑g₁) (⇑f) z * conj (stftFun (⇑g₂) (⇑h) z)) (phaseMeas n) :=
  (stftFun_memLp2 g₁ f).integrable_mul (stftFun_conj_memLp2 g₂ h)

private lemma ae_norm_le_lp_norm_top {n : ℕ} (ς : PhaseLp n ∞) :
    ∀ᵐ z ∂phaseMeas n, ‖(ς : Lat n × Torus n → ℂ) z‖ ≤ ‖ς‖ := by
  have hnorm : eLpNormEssSup (⇑ς) (phaseMeas n) = ENNReal.ofReal ‖ς‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable ς), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp ς).eLpNorm_lt_top.ne]
  filter_upwards [ae_le_eLpNormEssSup (f := ⇑ς) (μ := phaseMeas n)] with z hz
  rw [hnorm, ← ofReal_norm] at hz
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg ς)).mp hz

private lemma integrable_LInf_mul_stft {n : ℕ} (ς : PhaseLp n ∞) (g₁ g₂ f h : ell2 n) :
    Integrable (fun z : Lat n × Torus n ↦
      (ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑f) z * conj (stftFun (⇑g₂) (⇑h) z))
      (phaseMeas n) := by
  have hst := stftFun_mul_conj_integrable_of_ell2 g₁ g₂ f h
  refine Integrable.mono' (hst.norm.const_mul ‖ς‖) ?_ ?_
  · exact ((Lp.aestronglyMeasurable ς).mul (stftFun_memLp2 g₁ f).aestronglyMeasurable).mul
      (stftFun_conj_memLp2 g₂ h).aestronglyMeasurable
  · filter_upwards [ae_norm_le_lp_norm_top ς] with z hz
    rw [mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_right hz
      (norm_nonneg (stftFun (⇑g₁) (⇑f) z * conj (stftFun (⇑g₂) (⇑h) z)))

private lemma norm_integral_LInf_mul_stft_le {n : ℕ} (ς : PhaseLp n ∞) (g₁ g₂ f h : ell2 n) :
    ‖∫ z : Lat n × Torus n,
        (ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑f) z * conj (stftFun (⇑g₂) (⇑h) z)
        ∂phaseMeas n‖ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ * ‖f‖ * ‖h‖ := by
  have hae := ae_norm_le_lp_norm_top ς
  have hst_int : Integrable (fun z : Lat n × Torus n ↦
      ‖stftFun (⇑g₁) (⇑f) z‖ * ‖stftFun (⇑g₂) (⇑h) z‖) (phaseMeas n) := by
    simpa only [norm_mul, Complex.norm_conj] using
      (stftFun_mul_conj_integrable_of_ell2 g₁ g₂ f h).norm
  have hint_prod : (∫ z : Lat n × Torus n,
        ‖stftFun (⇑g₁) (⇑f) z‖ * ‖stftFun (⇑g₂) (⇑h) z‖ ∂phaseMeas n) ≤
      (‖f‖ * ‖g₁‖) * (‖h‖ * ‖g₂‖) := by
    let u₁ : PhaseLp n 2 := stftL2 g₁ f
    let u₂ : PhaseLp n 2 := stftL2 g₂ h
    have h1 : (fun z : Lat n × Torus n ↦ ‖stftFun (⇑g₁) (⇑f) z‖ * ‖stftFun (⇑g₂) (⇑h) z‖)
        =ᵐ[phaseMeas n] fun z ↦ ‖(u₁ : Lat n × Torus n → ℂ) z‖ *
          ‖(u₂ : Lat n × Torus n → ℂ) z‖ := by
      filter_upwards [stftL2_ae g₁ f, stftL2_ae g₂ h] with z hz₁ hz₂
      rw [hz₁, hz₂]
    rw [integral_congr_ae h1]
    have h2 : (ENNReal.ofReal (2 : ℝ) : ℝ≥0∞) = 2 := by norm_num
    have hu₁ : MemLp (fun z ↦ ‖(u₁ : Lat n × Torus n → ℂ) z‖) (ENNReal.ofReal 2) (phaseMeas n) := by
      rw [h2]; exact (Lp.memLp u₁).norm
    have hu₂ : MemLp (fun z ↦ ‖(u₂ : Lat n × Torus n → ℂ) z‖) (ENNReal.ofReal 2) (phaseMeas n) := by
      rw [h2]; exact (Lp.memLp u₂).norm
    have hn_sq : ∀ u : PhaseLp n 2,
        ∫ z : Lat n × Torus n, ‖(u : Lat n × Torus n → ℂ) z‖ ^ (2 : ℝ) ∂phaseMeas n =
          ‖u‖ ^ 2 := fun u ↦ by
      have hint : Integrable (fun z ↦ ⟪(u : Lat n × Torus n → ℂ) z,
          (u : Lat n × Torus n → ℂ) z⟫_ℂ) (phaseMeas n) := by
        have hsq : Integrable (fun z ↦ ‖(u : Lat n × Torus n → ℂ) z‖ *
            ‖(u : Lat n × Torus n → ℂ) z‖) (phaseMeas n) :=
          (Lp.memLp u).norm.integrable_mul (Lp.memLp u).norm
        refine (Complex.ofRealCLM.integrable_comp hsq).congr (Eventually.of_forall fun z ↦ ?_)
        simp [inner_self_eq_norm_sq_to_K, sq]
      have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def u u)
      rw [inner_self_eq_norm_sq (𝕜 := ℂ), ← integral_re hint] at h
      rw [h]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [Real.rpow_two, inner_self_eq_norm_sq (𝕜 := ℂ)]
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hu₁ hu₂
    have hcs_real : (∫ z, ‖(u₁ : Lat n × Torus n → ℂ) z‖ *
          ‖(u₂ : Lat n × Torus n → ℂ) z‖ ∂phaseMeas n) ≤ ‖u₁‖ * ‖u₂‖ := by
      have hr : (∫ z, ‖(u₁ : Lat n × Torus n → ℂ) z‖ ^ (2 : ℝ) ∂phaseMeas n) ^ (1 / 2 : ℝ) *
          (∫ z, ‖(u₂ : Lat n × Torus n → ℂ) z‖ ^ (2 : ℝ) ∂phaseMeas n) ^ (1 / 2 : ℝ) =
            ‖u₁‖ * ‖u₂‖ := by
        rw [hn_sq u₁, hn_sq u₂, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          Real.sqrt_sq (norm_nonneg u₁), Real.sqrt_sq (norm_nonneg u₂)]
      exact hcs.trans_eq hr
    calc _ ≤ ‖u₁‖ * ‖u₂‖ := hcs_real
      _ = (‖f‖ * ‖g₁‖) * (‖h‖ * ‖g₂‖) := by rw [prop2_1_plancherel, prop2_1_plancherel]
  calc ‖∫ z : Lat n × Torus n,
          (ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑f) z * conj (stftFun (⇑g₂) (⇑h) z)
          ∂phaseMeas n‖
      ≤ ∫ z : Lat n × Torus n,
          ‖(ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑f) z * conj (stftFun (⇑g₂) (⇑h) z)‖
          ∂phaseMeas n := norm_integral_le_integral_norm _
    _ ≤ ∫ z : Lat n × Torus n, ‖ς‖ * (‖stftFun (⇑g₁) (⇑f) z‖ * ‖stftFun (⇑g₂) (⇑h) z‖)
          ∂phaseMeas n := by
        refine integral_mono_ae (integrable_LInf_mul_stft ς g₁ g₂ f h).norm
          (hst_int.const_mul ‖ς‖) ?_
        filter_upwards [hae] with z hz
        rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
        exact mul_le_mul_of_nonneg_right hz (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖ς‖ * ∫ z : Lat n × Torus n,
          ‖stftFun (⇑g₁) (⇑f) z‖ * ‖stftFun (⇑g₂) (⇑h) z‖ ∂phaseMeas n :=
        integral_const_mul _ _
    _ ≤ ‖ς‖ * ((‖f‖ * ‖g₁‖) * (‖h‖ * ‖g₂‖)) :=
        mul_le_mul_of_nonneg_left hint_prod (norm_nonneg ς)
    _ = ‖ς‖ * ‖g₁‖ * ‖g₂‖ * ‖f‖ * ‖h‖ := by ring

/-- Localization operator $\mathfrak{L}^{g_1, g_2}_\varsigma$ on $\ell^2(\mathbb{Z}^n)$ for a
symbol $\varsigma \in L^\infty(\mathbb{Z}^n \times \mathbb{T}^n)$ and $\ell^2$ windows
$g_1, g_2 \in \ell^2(\mathbb{Z}^n)$ (`main.tex:266`, `eq41`, `eq42`, Proposition `pro01`, and
Section 7). -/
def locOpLInf {n : ℕ} (ς : PhaseLp n ∞) (g₁ g₂ : ell2 n) : ell2 n →L[ℂ] ell2 n :=
  ell2OpOfSesquilinear
    (fun f h ↦ ∫ z : Lat n × Torus n,
      (ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑f) z * conj (stftFun (⇑g₂) (⇑h) z)
      ∂phaseMeas n)
    (fun f₁ f₂ h ↦ by
      rw [← integral_add (integrable_LInf_mul_stft ς g₁ g₂ f₁ h)
        (integrable_LInf_mul_stft ς g₁ g₂ f₂ h)]
      refine integral_congr_ae (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
      dsimp only
      rw [stftFun_add_left g₁ f₁ f₂ m w]; ring)
    (fun c f h ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
      dsimp only
      rw [stftFun_smul_left c g₁ f m w]; ring)
    (fun f h₁ h₂ ↦ by
      rw [← integral_add (integrable_LInf_mul_stft ς g₁ g₂ f h₁)
        (integrable_LInf_mul_stft ς g₁ g₂ f h₂)]
      refine integral_congr_ae (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
      dsimp only
      rw [stftFun_add_left g₂ h₁ h₂ m w, map_add]; ring)
    (fun f c h ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
      dsimp only
      rw [stftFun_smul_left c g₂ h m w, map_mul]; ring)
    (mul_nonneg (mul_nonneg (norm_nonneg ς) (norm_nonneg g₁)) (norm_nonneg g₂))
    (norm_integral_LInf_mul_stft_le ς g₁ g₂)

theorem locOpLInf_inner {n : ℕ} (ς : PhaseLp n ∞) (g₁ g₂ f h : ell2 n) :
    ⟪h, locOpLInf ς g₁ g₂ f⟫_ℂ = ∑' m : Lat n, ∫ w : Torus n,
      (ς : Lat n × Torus n → ℂ) (m, w) * stftFun (⇑g₁) (⇑f) (m, w) *
        conj (stftFun (⇑g₂) (⇑h) (m, w)) := by
  rw [locOpLInf, inner_ell2OpOfSesquilinear]
  exact integral_phaseMeas (integrable_LInf_mul_stft ς g₁ g₂ f h)

theorem locOpLInf_apply {n : ℕ} (ς : PhaseLp n ∞) (g₁ g₂ f : ell2 n) (k : Lat n) :
    locOpLInf ς g₁ g₂ f k = ∑' m : Lat n, ∫ w : Torus n,
      (ς : Lat n × Torus n → ℂ) (m, w) * stftFun (⇑g₁) (⇑f) (m, w) *
        modFun w (transFun m (⇑g₂)) k := by
  rw [← inner_ell2Single_left k, locOpLInf_inner]
  refine tsum_congr fun m ↦ integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [conj_stftFun_ell2Single]

theorem locOpLInf_norm_le_ell2 {n : ℕ} (ς : PhaseLp n ∞) (g₁ g₂ : ell2 n) :
    ‖locOpLInf ς g₁ g₂‖ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ :=
  norm_ell2OpOfSesquilinear_le

/-- **Proposition 4.1** (`pro01`, `main.tex:293-314`): for $\varsigma \in L^\infty(\mathbb{Z}^n
\times \mathbb{T}^n)$ and $g_1, g_2 \in M^1(\mathbb{Z}^n)$,
$\Vert \mathfrak{L}^{g_1, g_2}_\varsigma \Vert_{\mathcal{B}(\ell^2)} \le
\Vert \varsigma \Vert_{L^\infty} \Vert g_1 \Vert_{M^1} \Vert g_2 \Vert_{M^1}$. -/
theorem prop4_1_locOpLInf {n : ℕ} (ς : PhaseLp n ∞) (g₁ g₂ : ModSpace n 1) :
    ‖locOpLInf ς (m1ToEll2 n g₁) (m1ToEll2 n g₂)‖ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ := by
  calc ‖locOpLInf ς (m1ToEll2 n g₁) (m1ToEll2 n g₂)‖
      ≤ ‖ς‖ * ‖m1ToEll2 n g₁‖ * ‖m1ToEll2 n g₂‖ := locOpLInf_norm_le_ell2 _ _ _
    _ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ := by
        gcongr
        · exact norm_m1ToEll2_le g₁
        · exact norm_m1ToEll2_le g₂

theorem locOpLInf_adjoint {n : ℕ} (ς : PhaseLp n ∞) (g₁ g₂ : ell2 n) :
    ContinuousLinearMap.adjoint (locOpLInf ς g₁ g₂) = locOpLInf (phaseLpConj ς) g₂ g₁ := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ ?_
  have h1 : ⟪f, locOpLInf ς g₁ g₂ h⟫_ℂ = ∫ z : Lat n × Torus n,
      (ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑h) z * conj (stftFun (⇑g₂) (⇑f) z)
      ∂phaseMeas n := by
    rw [locOpLInf, inner_ell2OpOfSesquilinear]
  have h2 : ⟪h, locOpLInf (phaseLpConj ς) g₂ g₁ f⟫_ℂ = ∫ z : Lat n × Torus n,
      (phaseLpConj ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₂) (⇑f) z *
        conj (stftFun (⇑g₁) (⇑h) z) ∂phaseMeas n := by
    rw [locOpLInf, inner_ell2OpOfSesquilinear]
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (locOpLInf ς g₁ g₂ h) f,
    h1, h2, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [phaseLpConj_ae ς] with z hz
  rw [hz, map_mul, map_mul, starRingEnd_self_apply]
  ring

private lemma integrable_L1_mul_stft {n : ℕ} (ς : PhaseLp n 1) (g₁ g₂ f h : ell2 n) :
    Integrable (fun z : Lat n × Torus n ↦
      (ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑f) z * conj (stftFun (⇑g₂) (⇑h) z))
      (phaseMeas n) := by
  have h1 : Integrable (⇑ς) (phaseMeas n) := memLp_one_iff_integrable.mp (Lp.memLp ς)
  have hb : Integrable (fun z : Lat n × Torus n ↦ (ς : Lat n × Torus n → ℂ) z *
      (stftFun (⇑g₁) (⇑f) z * conj (stftFun (⇑g₂) (⇑h) z))) (phaseMeas n) := by
    refine Integrable.mono' (h1.norm.mul_const (‖g₁‖ * ‖f‖ * (‖g₂‖ * ‖h‖))) ?_ ?_
    · exact (Lp.aestronglyMeasurable ς).mul
        (stftFun_mul_conj_integrable_of_ell2 g₁ g₂ f h).aestronglyMeasurable
    · refine Eventually.of_forall fun ⟨m, w⟩ ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, stftFun_ell2_eq_inner, stftFun_ell2_eq_inner]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
        (norm_nonneg _)
      · calc ‖⟪modOp w (transOp m g₁), f⟫_ℂ‖ ≤ ‖modOp w (transOp m g₁)‖ * ‖f‖ :=
              norm_inner_le_norm _ _
          _ = ‖g₁‖ * ‖f‖ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      · calc ‖⟪modOp w (transOp m g₂), h⟫_ℂ‖ ≤ ‖modOp w (transOp m g₂)‖ * ‖h‖ :=
              norm_inner_le_norm _ _
          _ = ‖g₂‖ * ‖h‖ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  simpa only [mul_assoc] using hb

private lemma norm_integral_L1_mul_stft_le {n : ℕ} (ς : PhaseLp n 1) (g₁ g₂ f h : ell2 n) :
    ‖∫ z : Lat n × Torus n,
        (ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑f) z * conj (stftFun (⇑g₂) (⇑h) z)
        ∂phaseMeas n‖ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ * ‖f‖ * ‖h‖ := by
  have h1 : Integrable (⇑ς) (phaseMeas n) := memLp_one_iff_integrable.mp (Lp.memLp ς)
  have hnorm1 : (∫ z : Lat n × Torus n, ‖(ς : Lat n × Torus n → ℂ) z‖ ∂phaseMeas n) = ‖ς‖ := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable ς),
      integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable ς)]
  calc ‖∫ z : Lat n × Torus n,
          (ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑f) z * conj (stftFun (⇑g₂) (⇑h) z)
          ∂phaseMeas n‖
      ≤ ∫ z : Lat n × Torus n,
          ‖(ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑f) z * conj (stftFun (⇑g₂) (⇑h) z)‖
          ∂phaseMeas n := norm_integral_le_integral_norm _
    _ ≤ ∫ z : Lat n × Torus n,
          ‖(ς : Lat n × Torus n → ℂ) z‖ * (‖g₁‖ * ‖f‖ * (‖g₂‖ * ‖h‖)) ∂phaseMeas n := by
        refine integral_mono (integrable_L1_mul_stft ς g₁ g₂ f h).norm
          (h1.norm.mul_const _) fun ⟨m, w⟩ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, stftFun_ell2_eq_inner, stftFun_ell2_eq_inner,
          mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
          (norm_nonneg _)
        · calc ‖⟪modOp w (transOp m g₁), f⟫_ℂ‖ ≤ ‖modOp w (transOp m g₁)‖ * ‖f‖ :=
                norm_inner_le_norm _ _
            _ = ‖g₁‖ * ‖f‖ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
        · calc ‖⟪modOp w (transOp m g₂), h⟫_ℂ‖ ≤ ‖modOp w (transOp m g₂)‖ * ‖h‖ :=
                norm_inner_le_norm _ _
            _ = ‖g₂‖ * ‖h‖ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    _ = ‖ς‖ * (‖g₁‖ * ‖f‖ * (‖g₂‖ * ‖h‖)) := by rw [integral_mul_const, hnorm1]
    _ = ‖ς‖ * ‖g₁‖ * ‖g₂‖ * ‖f‖ * ‖h‖ := by ring

/-- Localization operator $\mathfrak{L}^{g_1, g_2}_\varsigma$ on $\ell^2(\mathbb{Z}^n)$ for a
symbol $\varsigma \in L^1(\mathbb{Z}^n \times \mathbb{T}^n)$ (`main.tex:266`, `eq41`, `eq42`). -/
def locOpL1 {n : ℕ} (ς : PhaseLp n 1) (g₁ g₂ : ell2 n) : ell2 n →L[ℂ] ell2 n :=
  ell2OpOfSesquilinear
    (fun f h ↦ ∫ z : Lat n × Torus n,
      (ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑f) z * conj (stftFun (⇑g₂) (⇑h) z)
      ∂phaseMeas n)
    (fun f₁ f₂ h ↦ by
      rw [← integral_add (integrable_L1_mul_stft ς g₁ g₂ f₁ h)
        (integrable_L1_mul_stft ς g₁ g₂ f₂ h)]
      refine integral_congr_ae (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
      dsimp only
      rw [stftFun_add_left g₁ f₁ f₂ m w]; ring)
    (fun c f h ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
      dsimp only
      rw [stftFun_smul_left c g₁ f m w]; ring)
    (fun f h₁ h₂ ↦ by
      rw [← integral_add (integrable_L1_mul_stft ς g₁ g₂ f h₁)
        (integrable_L1_mul_stft ς g₁ g₂ f h₂)]
      refine integral_congr_ae (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
      dsimp only
      rw [stftFun_add_left g₂ h₁ h₂ m w, map_add]; ring)
    (fun f c h ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
      dsimp only
      rw [stftFun_smul_left c g₂ h m w, map_mul]; ring)
    (mul_nonneg (mul_nonneg (norm_nonneg ς) (norm_nonneg g₁)) (norm_nonneg g₂))
    (norm_integral_L1_mul_stft_le ς g₁ g₂)

theorem locOpL1_inner {n : ℕ} (ς : PhaseLp n 1) (g₁ g₂ f h : ell2 n) :
    ⟪h, locOpL1 ς g₁ g₂ f⟫_ℂ = ∑' m : Lat n, ∫ w : Torus n,
      (ς : Lat n × Torus n → ℂ) (m, w) * stftFun (⇑g₁) (⇑f) (m, w) *
        conj (stftFun (⇑g₂) (⇑h) (m, w)) := by
  rw [locOpL1, inner_ell2OpOfSesquilinear]
  exact integral_phaseMeas (integrable_L1_mul_stft ς g₁ g₂ f h)

theorem locOpL1_apply {n : ℕ} (ς : PhaseLp n 1) (g₁ g₂ f : ell2 n) (k : Lat n) :
    locOpL1 ς g₁ g₂ f k = ∑' m : Lat n, ∫ w : Torus n,
      (ς : Lat n × Torus n → ℂ) (m, w) * stftFun (⇑g₁) (⇑f) (m, w) *
        modFun w (transFun m (⇑g₂)) k := by
  rw [← inner_ell2Single_left k, locOpL1_inner]
  refine tsum_congr fun m ↦ integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [conj_stftFun_ell2Single]

theorem locOpL1_norm_le_ell2 {n : ℕ} (ς : PhaseLp n 1) (g₁ g₂ : ell2 n) :
    ‖locOpL1 ς g₁ g₂‖ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ :=
  norm_ell2OpOfSesquilinear_le

theorem locOpL1_eq_locOpLInf {n : ℕ} {ς₁ : PhaseLp n 1} {ςinf : PhaseLp n ∞}
    (hae : (ς₁ : Lat n × Torus n → ℂ) =ᵐ[phaseMeas n] (ςinf : Lat n × Torus n → ℂ))
    (g₁ g₂ : ell2 n) :
    locOpL1 ς₁ g₁ g₂ = locOpLInf ςinf g₁ g₂ := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ ?_
  rw [locOpL1, locOpLInf, inner_ell2OpOfSesquilinear, inner_ell2OpOfSesquilinear]
  refine integral_congr_ae ?_
  filter_upwards [hae] with z hz
  rw [hz]

theorem locOpL1_adjoint {n : ℕ} (ς : PhaseLp n 1) (g₁ g₂ : ell2 n) :
    ContinuousLinearMap.adjoint (locOpL1 ς g₁ g₂) = locOpL1 (phaseLpConj ς) g₂ g₁ := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ ?_
  have h1 : ⟪f, locOpL1 ς g₁ g₂ h⟫_ℂ = ∫ z : Lat n × Torus n,
      (ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑h) z * conj (stftFun (⇑g₂) (⇑f) z)
      ∂phaseMeas n := by
    rw [locOpL1, inner_ell2OpOfSesquilinear]
  have h2 : ⟪h, locOpL1 (phaseLpConj ς) g₂ g₁ f⟫_ℂ = ∫ z : Lat n × Torus n,
      (phaseLpConj ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₂) (⇑f) z *
        conj (stftFun (⇑g₁) (⇑h) z) ∂phaseMeas n := by
    rw [locOpL1, inner_ell2OpOfSesquilinear]
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (locOpL1 ς g₁ g₂ h) f,
    h1, h2, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [phaseLpConj_ae ς] with z hz
  rw [hz, map_mul, map_mul, starRingEnd_self_apply]
  ring

/-! ### 3. Trace-Class Bound for $L^1(\mathbb{Z}^n \times \mathbb{T}^n)$ Symbols -/

private lemma orthonormal_sum_sq_norm_inner_le {ι 𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {v : ι → E} (hv : Orthonormal 𝕜 v)
    (s : Finset ι) (x : E) :
    ∑ i ∈ s, ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let w : E := ∑ i ∈ s, ⟪v i, x⟫_𝕜 • v i
  have hw_sq : ‖w‖ ^ 2 = ∑ i ∈ s, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
    have hin : (⟪w, w⟫_𝕜 : 𝕜) = ((∑ i ∈ s, ‖⟪v i, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      dsimp only [w]
      rw [sum_inner, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_smul_left, inner_sum]
      have hsing : (∑ j ∈ s, ⟪v i, ⟪v j, x⟫_𝕜 • v j⟫_𝕜) = ⟪v i, x⟫_𝕜 := by
        rw [Finset.sum_eq_single i]
        · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hv.1 i]
          simp
        · intro j _ hji; rw [inner_smul_right, hv.2 hji.symm, mul_zero]
        · intro hi'; exact absurd hi hi'
      rw [hsing, mul_comm, RCLike.mul_conj, RCLike.ofReal_pow]
    have hnorm := congrArg RCLike.re hin
    rwa [inner_self_eq_norm_sq, RCLike.ofReal_re] at hnorm
  have hwx : ⟪w, x⟫_𝕜 = ((‖w‖ ^ 2 : ℝ) : 𝕜) := by
    have hw_in : ⟪w, x⟫_𝕜 = ∑ i ∈ s, (starRingEnd 𝕜) ⟪v i, x⟫_𝕜 * ⟪v i, x⟫_𝕜 := by
      simp only [w, sum_inner, inner_smul_left]
    rw [hw_in, hw_sq, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, RCLike.mul_conj, RCLike.ofReal_pow]
  have hle : ‖w‖ ^ 2 ≤ ‖w‖ * ‖x‖ := by
    calc ‖w‖ ^ 2 = ‖((‖w‖ ^ 2 : ℝ) : 𝕜)‖ := by
          rw [RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
      _ = ‖⟪w, x⟫_𝕜‖ := by rw [← hwx]
      _ ≤ ‖w‖ * ‖x‖ := norm_inner_le_norm w x
  have hwx_norm : ‖w‖ ≤ ‖x‖ := by
    rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
    · rw [← h0]; exact norm_nonneg x
    · exact le_of_mul_le_mul_left (by simpa only [sq] using hle) hpos
  rw [← hw_sq]
  exact pow_le_pow_left₀ (norm_nonneg w) hwx_norm 2

private lemma starProjection_idem {n : ℕ} (W : Submodule ℂ (ell2 n))
    [W.HasOrthogonalProjection] (x : ell2 n) :
    W.starProjection (W.starProjection x) = W.starProjection x :=
  congrArg (fun T : ell2 n →L[ℂ] ell2 n ↦ T x)
    (isStarProjection_starProjection (U := W)).isIdempotentElem.eq

/-- Trace-class Schatten $1$-gauge bound for $L^1$ localization operators:
$\Vert \mathfrak{L}^{g_1, g_2}_\varsigma \Vert_{S_1} \le
\Vert \varsigma \Vert_{L^1} \Vert g_1 \Vert_{\ell^2} \Vert g_2 \Vert_{\ell^2}$. -/
theorem locOpL1_gauge_traceClass_le {n : ℕ} (ς : PhaseLp n 1) (g₁ g₂ : ell2 n) :
    (TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (locOpL1 ς g₁ g₂) ≤
      ENNReal.ofReal (‖ς‖ * ‖g₁‖ * ‖g₂‖) := by
  classical
  refine TauCeti.OperatorIdealFamily.gauge_schatten_le_of_forall_finiteDimensional_starProjection
    le_rfl (locOpL1 ς g₁ g₂) fun U hU V hV ↦ ?_
  have := hU
  have := hV
  let B : ell2 n →L[ℂ] ell2 n := U.starProjection ∘L locOpL1 ς g₁ g₂ ∘L V.starProjection
  have hB_range : LinearMap.range (B : ell2 n →ₗ[ℂ] ell2 n) ≤ U := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.starProjection_eq_self_iff.mp (starProjection_idem U _)
  have hB_fin : Module.Finite ℂ (LinearMap.range (B : ell2 n →ₗ[ℂ] ell2 n)) :=
    Submodule.finiteDimensional_of_le hB_range
  have hBc : IsCompactOperator B :=
    LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hB_fin)
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, _, hsum, _⟩ :=
    IsCompactOperator.exists_orthonormal_hasSum_rankOne hBc
  have hfin_ι : Finite ι := by
    let f' : ι → LinearMap.range (B : ell2 n →ₗ[ℂ] ell2 n) := fun i ↦
      ⟨f i, ⟨((σ i)⁻¹ : ℂ) • e i, by
        have hBe : B (e i) = (σ i : ℂ) • f i :=
          (hsum.mapL (ContinuousLinearMap.apply ℂ (ell2 n) (e i))).unique
            ((hasSum_ite_eq i ((σ i : ℂ) • f i)).congr_fun fun j ↦ by
              by_cases hji : j = i
              · subst hji
                rw [ContinuousLinearMap.apply_apply, smul_apply,
                  InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he.1 j]
                simp
              · rw [ContinuousLinearMap.apply_apply, smul_apply,
                  InnerProductSpace.rankOne_apply, he.2 hji, zero_smul, smul_zero,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hji])
        change B (((σ i)⁻¹ : ℂ) • e i) = f i
        rw [map_smul, hBe, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ_pos i).ne'), one_smul]⟩⟩
    exact (LinearIndependent.of_comp (v := f')
      (LinearMap.range (B : ell2 n →ₗ[ℂ] ell2 n)).subtype hf.linearIndependent).finite
  cases nonempty_fintype ι
  have hB_eq : B = ∑ i : ι, (σ i : ℂ) • InnerProductSpace.rankOne ℂ (f i) (e i) :=
    hsum.unique (hasSum_fintype _)
  have hB_gauge : (TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge B =
      ENNReal.ofReal (∑ i : ι, σ i) := by
    have hnorm : ∀ i : ι, ‖(σ i : ℂ)‖ₑ ^ (1 : ℝ) = ENNReal.ofReal (σ i) := fun i ↦ by
      rw [ENNReal.rpow_one, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hσ_pos i).le]
    rw [hB_eq, TauCeti.gauge_schatten_sum_rankOne 1 le_rfl he hf, div_one, ENNReal.rpow_one,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hσ_pos i).le]
    exact Finset.sum_congr rfl fun i _ ↦ hnorm i
  rw [hB_gauge]
  refine ENNReal.ofReal_le_ofReal ?_
  have hBe : ∀ i : ι, B (e i) = (σ i : ℂ) • f i := fun i ↦ by
    rw [hB_eq, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [smul_apply, InnerProductSpace.rankOne_apply,
        inner_self_eq_norm_sq_to_K, he.1 i]
      simp
    · intro j _ hji
      rw [smul_apply, InnerProductSpace.rankOne_apply, he.2 hji, zero_smul,
        smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hf_in_U : ∀ i : ι, f i ∈ U := fun i ↦ by
    have hfi : f i = ((σ i)⁻¹ : ℂ) • B (e i) := by
      rw [hBe i, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ_pos i).ne'), one_smul]
    rw [hfi]
    exact U.smul_mem _ (hB_range ⟨e i, rfl⟩)
  have he_in_V : ∀ i : ι, e i ∈ V := fun i ↦ by
    let v : ell2 n := Vᗮ.starProjection (e i)
    have hv_orth : v ∈ Vᗮ := Submodule.starProjection_eq_self_iff.mp (starProjection_idem Vᗮ _)
    have hVv : V.starProjection v = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff V).mpr hv_orth
    have hBv : B v = 0 := by simp [B, hVv]
    have hev : ⟪e i, v⟫_ℂ = 0 := by
      have h0 : ⟪f i, B v⟫_ℂ = 0 := by rw [hBv, inner_zero_right]
      rw [hB_eq, FunLike.coe_sum, Finset.sum_apply, inner_sum] at h0
      have hsing : (∑ j : ι, ⟪f i, ((σ j : ℂ) • InnerProductSpace.rankOne ℂ (f j) (e j)) v⟫_ℂ) =
          (σ i : ℂ) * ⟪e i, v⟫_ℂ := by
        rw [Finset.sum_eq_single i]
        · rw [smul_apply, InnerProductSpace.rankOne_apply,
            inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1 i]
          simp
        · intro j _ hji
          rw [smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
            inner_smul_right, hf.2 hji.symm, mul_zero, mul_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsing] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (hσ_pos i).ne')
    have hv_in_V : V.starProjection (e i) ∈ V :=
      Submodule.starProjection_eq_self_iff.mp (starProjection_idem V _)
    have hvv : ⟪v, v⟫_ℂ = 0 := by
      have he_eq : v = e i - V.starProjection (e i) :=
        eq_sub_of_add_eq' (V.starProjection_add_starProjection_orthogonal (e i))
      conv_lhs => rw [he_eq]
      rw [inner_sub_left, ← he_eq, hev, zero_sub,
        (Submodule.mem_orthogonal V v).mp hv_orth _ hv_in_V, neg_zero]
    have hv0 : v = 0 := inner_self_eq_zero.mp hvv
    have hVi : V.starProjection (e i) = e i := by
      simpa [v, hv0] using V.starProjection_add_starProjection_orthogonal (e i)
    exact Submodule.starProjection_eq_self_iff.mp hVi
  have hσ_eq : ∀ i : ι, (σ i : ℂ) = ⟪f i, locOpL1 ς g₁ g₂ (e i)⟫_ℂ := fun i ↦ by
    have hinnerB : ⟪f i, B (e i)⟫_ℂ = (σ i : ℂ) := by
      rw [hBe i, inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1 i]
      simp
    rw [← hinnerB]
    have hPU : U.starProjection (f i) = f i := Submodule.starProjection_eq_self_iff.mpr (hf_in_U i)
    have hPV : V.starProjection (e i) = e i := Submodule.starProjection_eq_self_iff.mpr (he_in_V i)
    have hsym : ⟪f i, U.starProjection (locOpL1 ς g₁ g₂ (V.starProjection (e i)))⟫_ℂ =
        ⟪U.starProjection (f i), locOpL1 ς g₁ g₂ (V.starProjection (e i))⟫_ℂ :=
      (Submodule.starProjection_isSymmetric U (f i) _).symm
    change ⟪f i, U.starProjection (locOpL1 ς g₁ g₂ (V.starProjection (e i)))⟫_ℂ = _
    rw [hsym, hPU, hPV]
  have hsum_eq : (∑ i : ι, σ i) = ∑ i : ι, ‖⟪f i, locOpL1 ς g₁ g₂ (e i)⟫_ℂ‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hσ_eq i, Complex.norm_real, Real.norm_of_nonneg (hσ_pos i).le]
  rw [hsum_eq]
  have hpt : ∀ z : Lat n × Torus n,
      (∑ i : ι, ‖(ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑(e i)) z *
          conj (stftFun (⇑g₂) (⇑(f i)) z)‖) ≤
        ‖(ς : Lat n × Torus n → ℂ) z‖ * (‖g₁‖ * ‖g₂‖) := by
    intro ⟨m, w⟩
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i ↦ ‖stftFun (⇑g₁) (⇑(e i)) (m, w)‖) (fun i ↦ ‖stftFun (⇑g₂) (⇑(f i)) (m, w)‖)
    have h1 : (∑ i : ι, ‖stftFun (⇑g₁) (⇑(e i)) (m, w)‖ ^ 2) ≤ ‖g₁‖ ^ 2 := by
      calc (∑ i : ι, ‖stftFun (⇑g₁) (⇑(e i)) (m, w)‖ ^ 2)
          = ∑ i : ι, ‖⟪e i, modOp w (transOp m g₁)⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [stftFun_ell2_eq_inner, norm_inner_symm]
        _ ≤ ‖modOp w (transOp m g₁)‖ ^ 2 :=
            orthonormal_sum_sq_norm_inner_le he Finset.univ _
        _ = ‖g₁‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    have h2 : (∑ i : ι, ‖stftFun (⇑g₂) (⇑(f i)) (m, w)‖ ^ 2) ≤ ‖g₂‖ ^ 2 := by
      calc (∑ i : ι, ‖stftFun (⇑g₂) (⇑(f i)) (m, w)‖ ^ 2)
          = ∑ i : ι, ‖⟪f i, modOp w (transOp m g₂)⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [stftFun_ell2_eq_inner, norm_inner_symm]
        _ ≤ ‖modOp w (transOp m g₂)‖ ^ 2 :=
            orthonormal_sum_sq_norm_inner_le hf Finset.univ _
        _ = ‖g₂‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    have hprod_le : (∑ i : ι, ‖stftFun (⇑g₁) (⇑(e i)) (m, w)‖ *
          ‖stftFun (⇑g₂) (⇑(f i)) (m, w)‖) ≤ ‖g₁‖ * ‖g₂‖ := by
      have hsq : (∑ i : ι, ‖stftFun (⇑g₁) (⇑(e i)) (m, w)‖ *
            ‖stftFun (⇑g₂) (⇑(f i)) (m, w)‖) ^ 2 ≤ (‖g₁‖ * ‖g₂‖) ^ 2 := by
        calc _ ≤ (∑ i : ι, ‖stftFun (⇑g₁) (⇑(e i)) (m, w)‖ ^ 2) *
              (∑ i : ι, ‖stftFun (⇑g₂) (⇑(f i)) (m, w)‖ ^ 2) := hcs
          _ ≤ ‖g₁‖ ^ 2 * ‖g₂‖ ^ 2 :=
              mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
          _ = (‖g₁‖ * ‖g₂‖) ^ 2 := by ring
      exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg g₁) (norm_nonneg g₂))).mp hsq
    calc (∑ i : ι, ‖(ς : Lat n × Torus n → ℂ) (m, w) * stftFun (⇑g₁) (⇑(e i)) (m, w) *
            conj (stftFun (⇑g₂) (⇑(f i)) (m, w))‖)
        = ‖(ς : Lat n × Torus n → ℂ) (m, w)‖ * ∑ i : ι, ‖stftFun (⇑g₁) (⇑(e i)) (m, w)‖ *
            ‖stftFun (⇑g₂) (⇑(f i)) (m, w)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
      _ ≤ ‖(ς : Lat n × Torus n → ℂ) (m, w)‖ * (‖g₁‖ * ‖g₂‖) :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
  have hint_sum : Integrable (fun z : Lat n × Torus n ↦ ∑ i : ι,
      ‖(ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑(e i)) z *
        conj (stftFun (⇑g₂) (⇑(f i)) z)‖) (phaseMeas n) :=
    integrable_finsetSum _ fun i _ ↦ (integrable_L1_mul_stft ς g₁ g₂ (e i) (f i)).norm
  have hnorm1 : (∫ z : Lat n × Torus n, ‖(ς : Lat n × Torus n → ℂ) z‖ ∂phaseMeas n) = ‖ς‖ := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable ς),
      integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable ς)]
  calc (∑ i : ι, ‖⟪f i, locOpL1 ς g₁ g₂ (e i)⟫_ℂ‖)
      ≤ ∑ i : ι, ∫ z : Lat n × Torus n,
          ‖(ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑(e i)) z *
            conj (stftFun (⇑g₂) (⇑(f i)) z)‖ ∂phaseMeas n := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [locOpL1, inner_ell2OpOfSesquilinear]
        exact norm_integral_le_integral_norm _
    _ = ∫ z : Lat n × Torus n, ∑ i : ι,
          ‖(ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑(e i)) z *
            conj (stftFun (⇑g₂) (⇑(f i)) z)‖ ∂phaseMeas n := by
        rw [integral_finsetSum _ fun i _ ↦ (integrable_L1_mul_stft ς g₁ g₂ (e i) (f i)).norm]
    _ ≤ ∫ z : Lat n × Torus n, ‖(ς : Lat n × Torus n → ℂ) z‖ * (‖g₁‖ * ‖g₂‖) ∂phaseMeas n := by
        refine integral_mono hint_sum ((memLp_one_iff_integrable.mp (Lp.memLp ς)).norm.mul_const _)
          hpt
    _ = ‖ς‖ * (‖g₁‖ * ‖g₂‖) := by rw [integral_mul_const, hnorm1]
    _ = ‖ς‖ * ‖g₁‖ * ‖g₂‖ := by ring

theorem locOpL1_mem_traceClass {n : ℕ} (ς : PhaseLp n 1) (g₁ g₂ : ell2 n) :
    TauCeti.IsSchatten 1 le_rfl (locOpL1 ς g₁ g₂) := by
  refine TauCeti.OperatorGauge.mem_finiteSubmodule.mpr ?_
  rw [TauCeti.OperatorIdealFamily.operatorGauge_apply]
  exact (locOpL1_gauge_traceClass_le ς g₁ g₂).trans_lt ENNReal.ofReal_lt_top

end Papers.arxiv_2202_10791

end
