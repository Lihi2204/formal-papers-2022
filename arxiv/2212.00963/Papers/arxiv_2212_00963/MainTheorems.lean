module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makiko Sasada, Ryosuke Uozumi, "Yang-Baxter
   maps and independence preserving property", arXiv:2212.00963,
   https://arxiv.org/abs/2212.00963, DOI: https://doi.org/10.1214/24-ejp1107. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00963.Maps
public import Papers.arxiv_2212_00963.Distributions
public import Papers.arxiv_2212_00963.DistributionsLimits
public import Papers.arxiv_2212_00963.IndependencePreserving

import Papers.arxiv_2212_00963.YangBaxter
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Independence Preserving Property of Quadrirational Yang-Baxter Maps

Proves Theorem `thm:ip` (Parts (i)--(iii)) of Sasada & Uozumi (`arXiv:2212.00963`,
`Yang-Baxter_submit_ver2.tex`, `sec:proof`) under standard Lean axioms:

1. **Part (i) (`H_I^{+,\alpha,\beta}`)**: direct Jacobian (`hasFDerivWithinAt_HIPlus`,
   `abs_det_fderiv_HIPlus`), `genBetaPrimeKernel_prod_HIPlus`, 2D change of variables
   (`integral_image_eq_integral_abs_det_fderiv_smul`), and `detailedBalance_of_jacobian`.
2. **Part (ii) (`H_{II}^{+,\alpha,\beta}`)**: Section 4.2 limit via `tendsto_HIPlus_scale`,
   `DistributionsLimits`, and `detailedBalance_of_tendsto_density_pointwise`.
3. **Part (iii) (`H_{III,A}^{\alpha,\beta}`)**: Section 4.2 limit via `tendsto_HIIPlus_scale`,
   `map_scaleMap_kummerMeasure`, `kummerMeasure_mul_left`, `DistributionsLimits`, and
   `detailedBalance_of_tendsto_density_pointwise`, with `gigPaperMeasure` / `gigMeasure` forms.
-/

public section

namespace Papers.arxiv_2212_00963

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Private calculus, algebra, scaling, and measure-support helpers -/

private abbrev clm₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
private abbrev clm₂ := ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma ae_mem_IoiProd {μ ν : Measure ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ)) (hν : ∀ᵐ y ∂ν, y ∈ Ioi (0 : ℝ)) :
    ∀ᵐ z ∂(μ.prod ν), z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0 :=
  (Measure.quasiMeasurePreserving_fst.ae hμ).and (Measure.quasiMeasurePreserving_snd.ae hν)

private lemma hasFDerivAt_bilinearPoly (A B C D x y : ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ A + B * z.1 + C * z.2 + D * z.1 * z.2)
      ((B + D * y) • clm₁ + (C + D * x) • clm₂) (x, y) := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ A + B * z.1 + C * z.2) (B • clm₁ + C • clm₂) (x, y) :=
    (((hasFDerivAt_const A (x, y)).add (hasFDerivAt_fst.const_mul B)).add
      (hasFDerivAt_snd.const_mul C)).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp)
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ D * z.1 * z.2) ((D * y) • clm₁ + (D * x) • clm₂) (x, y) :=
    ((hasFDerivAt_fst.const_mul D).mul hasFDerivAt_snd).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp; ring)
  exact (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp; ring)

private lemma hasFDerivAt_quot_clm {f g : ℝ × ℝ → ℝ} {fx fy gx gy : ℝ} {z : ℝ × ℝ}
    (hf : HasFDerivAt f (fx • clm₁ + fy • clm₂) z)
    (hg : HasFDerivAt g (gx • clm₁ + gy • clm₂) z) (hg0 : g z ≠ 0) :
    HasFDerivAt (fun w ↦ f w / g w)
      (((fx * g z - f z * gx) / g z ^ 2) • clm₁ +
        ((fy * g z - f z * gy) / g z ^ 2) • clm₂) z := by
  refine ((hf.mul ((hasFDerivAt_inv hg0).comp z hg)).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ div_eq_mul_inv _ _)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp; field_simp; ring)

private lemma hasFDerivAt_mul_clm {f g : ℝ × ℝ → ℝ} {fx fy gx gy : ℝ} {z : ℝ × ℝ}
    (hf : HasFDerivAt f (fx • clm₁ + fy • clm₂) z)
    (hg : HasFDerivAt g (gx • clm₁ + gy • clm₂) z) :
    HasFDerivAt (fun w ↦ f w * g w)
      ((fx * g z + f z * gx) • clm₁ + (fy * g z + f z * gy) • clm₂) z :=
  (hf.mul hg).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp; ring)

private lemma det_prod_clm (u₁ u₂ v₁ v₂ : ℝ) :
    ((u₁ • clm₁ + u₂ • clm₂).prod (v₁ • clm₁ + v₂ • clm₂)).det = u₁ * v₂ - u₂ * v₁ := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]; simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
      Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]

private lemma rpow_sum_eq_zero3 {x : ℝ} (hx : 0 < x) {a b c : ℝ} (h : a + b + c = 0) :
    x ^ a * (x ^ b * x ^ c) = 1 := by
  rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← add_assoc, h, Real.rpow_zero]
private lemma rpow_sum_eq_zero4 {x : ℝ} (hx : 0 < x) {a b c d : ℝ} (h : a + b + c + d = 0) :
    x ^ a * x ^ b * x ^ c * x ^ d = 1 := by
  rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx, h, Real.rpow_zero]
private lemma rpow_split_div {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (e : ℝ) :
    (A / B) ^ e = A ^ e * B ^ (-e) := by
  rw [Real.div_rpow hA.le hB.le, div_eq_mul_inv, ← Real.rpow_neg hB.le]
private lemma rpow_split_mul4 {A B C D : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < D) (e : ℝ) : ((A * B) / (C * D)) ^ e = A ^ e * B ^ e * C ^ (-e) * D ^ (-e) := by
  rw [rpow_split_div (mul_pos hA hB) (mul_pos hC hD), Real.mul_rpow hA.le hB.le,
    Real.mul_rpow hC.le hD.le]; ring

private lemma setIntegral_Ioi_genBetaPrime_pos (lam a b : ℝ) {p : ℝ} (hp : 0 < p)
    (hlam1 : -b < lam / 2) (hlam2 : lam / 2 < a) :
    0 < ∫ t in Ioi (0 : ℝ), genBetaPrimeKernel lam a b p 1 t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun x hx ↦ (genBetaPrimeKernel_pos lam a b hp.le zero_le_one hx).le)
    ((integrableOn_genBetaPrimeKernel_Ioi_iff lam a b hp.le zero_le_one).mpr
      (Or.inl ⟨hp, zero_lt_one, hlam1, hlam2⟩))]
  exact lt_of_lt_of_le (by simp) (measure_mono fun x hx ↦
    ⟨(genBetaPrimeKernel_pos lam a b hp.le zero_le_one hx).ne', hx⟩)

private lemma isProb_genBetaPrime (lam a b : ℝ) {p : ℝ} (hp : 0 < p) (hl : -b < lam / 2)
    (hu : lam / 2 < a) : IsProbabilityMeasure (genBetaPrimeMeasure lam a b p 1) :=
  (isProbabilityMeasure_genBetaPrimeMeasure_iff _ _ _ _ _).mpr (Or.inl ⟨hp, zero_lt_one, hl, hu⟩)
private lemma isProb_genBetaPrime_of_min (lam a b p : ℝ) (hp : 0 < p)
    (h1 : -min a b < lam / 2) (h2 : lam / 2 < min a b) :
    IsProbabilityMeasure (genBetaPrimeMeasure lam a b p 1) :=
  isProb_genBetaPrime lam a b hp ((neg_le_neg (min_le_right a b)).trans_lt h1)
    (h2.trans_le (min_le_left a b))
private lemma isProb_kummer (lam a b : ℝ) (ha : 0 < a) {p : ℝ} (hp : 0 < p) (hl : -b < lam / 2) :
    IsProbabilityMeasure (kummerMeasure lam a b p 1) :=
  (isProbabilityMeasure_kummerMeasure_iff _ _ _ _ _).mpr ⟨ha, Or.inl ⟨hp, zero_lt_one, hl⟩⟩
private lemma isProb_gig5 (lam a b : ℝ) (ha : 0 < a) (hb : 0 < b) {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure (gig5Measure lam a b p 1) :=
  (isProbabilityMeasure_gig5Measure_iff _ _ _ _ _).mpr
    ⟨ha.le, hb.le, hp.le, zero_le_one, Or.inl ⟨mul_pos ha hp, mul_pos hb one_pos⟩⟩

private lemma genBetaPrime_wd_Ioi (lam a b p q : ℝ) : genBetaPrimeMeasure lam a b p q =
    (volume.restrict (Ioi 0)).withDensity
      (fun x ↦ ENNReal.ofReal (genBetaPrimePDFReal lam a b p q x)) :=
  (genBetaPrimeMeasure_eq_withDensity_restrict_Ioi _ _ _ _ _).trans
    (congrArg _ (funext (genBetaPrimePDF_eq_ofReal _ _ _ _ _)))
private lemma genBetaPrime_wd (lam a b p q : ℝ) : genBetaPrimeMeasure lam a b p q =
    volume.withDensity (fun x ↦ ENNReal.ofReal (genBetaPrimePDFReal lam a b p q x)) :=
  (genBetaPrimeMeasure_eq_withDensity _ _ _ _ _).trans
    (congrArg _ (funext (genBetaPrimePDF_eq_ofReal _ _ _ _ _)))
private lemma kummer_wd (lam a b p q : ℝ) : kummerMeasure lam a b p q =
    volume.withDensity (fun x ↦ ENNReal.ofReal (kummerPDFReal lam a b p q x)) :=
  (kummerMeasure_eq_withDensity _ _ _ _ _).trans
    (congrArg _ (funext (kummerPDF_eq_ofReal _ _ _ _ _)))
private lemma gig5_wd (lam a b p q : ℝ) : gig5Measure lam a b p q =
    volume.withDensity (fun x ↦ ENNReal.ofReal (gig5PDFReal lam a b p q x)) :=
  (gig5Measure_eq_withDensity _ _ _ _ _).trans
    (congrArg _ (funext (gig5PDF_eq_ofReal _ _ _ _ _)))

private lemma indepFun_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ × ℝ → ℝ × ℝ} (hFm : Measurable F)
    {μ ν μ' ν' : Measure ℝ} [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    {X Y : Ω → ℝ} (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hXY : IndepFun X Y P)
    (hmap : (μ.prod ν).map F = μ'.prod ν') :
    IndepFun (fun ω ↦ (F (X ω, Y ω)).1) (fun ω ↦ (F (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (F (X ω, Y ω)).1) μ' P ∧ HasLaw (fun ω ↦ (F (X ω, Y ω)).2) ν' P :=
  let ⟨hU, hV, hUV⟩ := (detailedBalance_iff_indepFun hFm hX hY hXY).mp hmap
  ⟨hUV, hU, hV⟩

private def mkPosIntervalBijection (F : ℝ × ℝ → ℝ × ℝ) (hFm : Measurable F)
    (hmap : MapsTo F (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0))
    (hinv : ∀ z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0, F (F z) = z) : IntervalBijection :=
  let hmap' : MapsTo F (openIntervalPos.carrier ×ˢ openIntervalPos.carrier)
      (openIntervalPos.carrier ×ˢ openIntervalPos.carrier) := by
    simpa only [openIntervalPos_carrier] using hmap
  let hinv' : ∀ z ∈ openIntervalPos.carrier ×ˢ openIntervalPos.carrier, F (F z) = z := by
    simpa only [openIntervalPos_carrier] using hinv
  { I₁ := openIntervalPos, I₂ := openIntervalPos, J₁ := openIntervalPos, J₂ := openIntervalPos
    toEquiv :=
      { toFun := fun z ↦ ⟨F z.1, hmap' z.2⟩, invFun := fun w ↦ ⟨F w.1, hmap' w.2⟩
        left_inv := fun z ↦ Subtype.ext (hinv' z.1 z.2)
        right_inv := fun w ↦ Subtype.ext (hinv' w.1 w.2)
        measurable_toFun := (hFm.comp measurable_subtype_coe).subtype_mk
        measurable_invFun := (hFm.comp measurable_subtype_coe).subtype_mk } }

private lemma mkPosIntervalBijection_toFun (F : ℝ × ℝ → ℝ × ℝ) (hFm : Measurable F)
    (hmap : MapsTo F (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0))
    (hinv : ∀ z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0, F (F z) = z) {z : ℝ × ℝ}
    (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) : (mkPosIntervalBijection F hFm hmap hinv).toFun z = F z :=
  IntervalBijection.toFun_eq _ (by
    simpa only [show (mkPosIntervalBijection F hFm hmap hinv).I₁ = openIntervalPos by rfl,
      show (mkPosIntervalBijection F hFm hmap hinv).I₂ = openIntervalPos by rfl,
      openIntervalPos_carrier] using hz)

private lemma mkPosIntervalBijection_detailedBalance (F : ℝ × ℝ → ℝ × ℝ) (hFm : Measurable F)
    (hmapF : MapsTo F (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0))
    (hinv : ∀ z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0, F (F z) = z) {μ ν μ' ν' : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ']
    [IsProbabilityMeasure ν'] [NullSingletonClass μ] [NullSingletonClass ν]
    [NullSingletonClass μ'] [NullSingletonClass ν'] (hμ : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ))
    (hν : ∀ᵐ y ∂ν, y ∈ Ioi (0 : ℝ)) (hmap : (μ.prod ν).map F = μ'.prod ν') :
    IsDetailedBalanceIntervalSolution (mkPosIntervalBijection F hFm hmapF hinv) μ ν μ' ν' := by
  let B := mkPosIntervalBijection F hFm hmapF hinv
  have hmap' := (Measure.map_congr ((ae_mem_IoiProd hμ hν).mono fun z hz ↦
    mkPosIntervalBijection_toFun F hFm hmapF hinv hz)).trans hmap
  refine isDetailedBalanceIntervalSolution_of_domain_support B ?_
    (by rw [show B.I₁ = openIntervalPos from rfl, openIntervalPos_carrier]; exact ae_iff.mp hμ)
    (by rw [show B.I₂ = openIntervalPos from rfl, openIntervalPos_carrier]; exact ae_iff.mp hν)
  rw [isDetailedBalanceSolution_def]
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    isNonDirac_of_nullSingletonClass μ, isNonDirac_of_nullSingletonClass ν,
    isNonDirac_of_nullSingletonClass μ', isNonDirac_of_nullSingletonClass ν', hmap'⟩

private def clampEps (c lam ε : ℝ) : ℝ :=
  let ε₀ := min 1 (c / (2 * (|lam| + 1)))
  if 0 < ε ∧ ε < ε₀ then ε else ε₀ / 2
private lemma clampEps_pos {c : ℝ} (hc : 0 < c) (lam ε : ℝ) : 0 < clampEps c lam ε := by
  have hε₀ : 0 < min 1 (c / (2 * (|lam| + 1))) := lt_min zero_lt_one (div_pos hc (by positivity))
  dsimp only [clampEps]; split_ifs with h <;> [exact h.1; positivity]
private lemma clampEps_ev {c : ℝ} (hc : 0 < c) (lam : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, clampEps c lam ε = ε := by
  have hε₀ : 0 < min 1 (c / (2 * (|lam| + 1))) := lt_min zero_lt_one (div_pos hc (by positivity))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hε₀)] with ε h1 h2
  exact ite_eq_left ⟨h1, h2⟩
private lemma clampEps_bound {c : ℝ} (hc : 0 < c) (lam ε : ℝ) :
    -(c / clampEps c lam ε) < lam / 2 ∧ lam / 2 < c / clampEps c lam ε := by
  let ε₀ := min 1 (c / (2 * (|lam| + 1)))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (div_pos hc (by positivity))
  have hlt : clampEps c lam ε < ε₀ := by
    dsimp only [clampEps]; split_ifs with h <;> [exact h.2; linarith]
  have hεp := clampEps_pos hc lam ε
  have h2 : ε₀ * (2 * (|lam| + 1)) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hεc : clampEps c lam ε * (2 * (|lam| + 1)) < c := by nlinarith
  exact abs_lt.mp (by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), lt_div_iff₀ hεp]; nlinarith [abs_nonneg lam])

private lemma isProb_gbp_clamp {a b p lam s : ℝ} (ha : 0 < a) (hp : 0 < p) (h1 : -b < lam / 2)
    (h2 : lam / 2 < b) (hs : s = lam ∨ s = -lam) (ε : ℝ) :
    IsProbabilityMeasure
      (genBetaPrimeMeasure s (a / clampEps a lam ε) b (clampEps a lam ε * p) 1) := by
  have hb := clampEps_bound ha lam ε
  refine isProb_genBetaPrime s (a / clampEps a lam ε) b (mul_pos (clampEps_pos ha lam ε) hp) ?_ ?_
    <;> rcases hs with rfl | rfl <;> linarith

private lemma isProb_kummer_clamp (s lam : ℝ) {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hs : s = lam ∨ s = -lam) (ε : ℝ) :
    IsProbabilityMeasure (kummerMeasure s a (b / clampEps b lam ε) p (clampEps b lam ε)) := by
  have hε := clampEps_pos hb lam ε; have hbnd := clampEps_bound hb lam ε
  exact (isProbabilityMeasure_kummerMeasure_iff _ _ _ _ _).mpr
    ⟨ha, Or.inl ⟨hp, hε, by rcases hs with rfl | rfl <;> linarith⟩⟩

private lemma detailedBalance_nhdsGT_prob {μs νs μ's ν's : ℝ → Measure ℝ}
    {μ₀ ν₀ μ'₀ ν'₀ : Measure ℝ} [∀ ε, IsProbabilityMeasure (μs ε)]
    [∀ ε, IsProbabilityMeasure (νs ε)] [∀ ε, IsProbabilityMeasure (μ's ε)]
    [∀ ε, IsProbabilityMeasure (ν's ε)] [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ'₀] [IsProbabilityMeasure ν'₀] {f g : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hf : ∀ ε, Integrable (f ε)) (hf₀ : Integrable f₀) (hg : ∀ ε, Integrable (g ε))
    (hg₀ : Integrable g₀) (hf_nn : ∀ ε x, 0 ≤ f ε x) (hf₀_nn : ∀ x, 0 ≤ f₀ x)
    (hg_nn : ∀ ε y, 0 ≤ g ε y) (hg₀_nn : ∀ y, 0 ≤ g₀ y)
    (hμs : ∀ ε, μs ε = volume.withDensity fun x ↦ ENNReal.ofReal (f ε x))
    (hμ₀ : μ₀ = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
    (hνs : ∀ ε, νs ε = volume.withDensity fun y ↦ ENNReal.ofReal (g ε y))
    (hν₀ : ν₀ = volume.withDensity fun y ↦ ENNReal.ofReal (g₀ y))
    (hf_lim : Tendsto (fun ε ↦ ∫ x, ‖f ε x - f₀ x‖) (𝓝[>] 0) (𝓝 0))
    (hg_lim : Tendsto (fun ε ↦ ∫ y, ‖g ε y - g₀ y‖) (𝓝[>] 0) (𝓝 0))
    (hμ' : Tendsto (fun ε ↦ (μ's ε).toProbabilityMeasure) (𝓝[>] 0) (𝓝 μ'₀.toProbabilityMeasure))
    (hν' : Tendsto (fun ε ↦ (ν's ε).toProbabilityMeasure) (𝓝[>] 0) (𝓝 ν'₀.toProbabilityMeasure))
    {F : ℝ → ℝ × ℝ → ℝ × ℝ} {F₀ : ℝ × ℝ → ℝ × ℝ} (hFm : ∀ ε, Measurable (F ε))
    (hF₀m : Measurable F₀) (hDB : ∀ ε, ((μs ε).prod (νs ε)).map (F ε) = (μ's ε).prod (ν's ε))
    (hF_lim : ∀ᵐ z ∂(μ₀.prod ν₀), Tendsto (fun ε ↦ F ε z) (𝓝[>] 0) (𝓝 (F₀ z))) :
    (μ₀.prod ν₀).map F₀ = μ'₀.prod ν'₀ := by
  simpa only [Measure.coe_toProbabilityMeasure] using
    detailedBalance_of_tendsto_density_pointwise (m₁ := volume) (m₂ := volume)
      (μs := fun ε ↦ (μs ε).toProbabilityMeasure) (νs := fun ε ↦ (νs ε).toProbabilityMeasure)
      (μ's := fun ε ↦ (μ's ε).toProbabilityMeasure) (ν's := fun ε ↦ (ν's ε).toProbabilityMeasure)
      (μ₀ := μ₀.toProbabilityMeasure) (ν₀ := ν₀.toProbabilityMeasure)
      (μ'₀ := μ'₀.toProbabilityMeasure) (ν'₀ := ν'₀.toProbabilityMeasure) hf hf₀ hg hg₀
      (fun ε ↦ ae_of_all _ (hf_nn ε)) (ae_of_all _ hf₀_nn) (fun ε ↦ ae_of_all _ (hg_nn ε))
      (ae_of_all _ hg₀_nn) hμs hμ₀ hνs hν₀ hf_lim hg_lim hμ' hν' hFm hF₀m
      (fun ε ↦ by simpa only [Measure.coe_toProbabilityMeasure] using hDB ε)
      (by simpa only [Measure.coe_toProbabilityMeasure] using hF_lim)

/-! ### Part (i): Jacobian and algebraic identity for `H_I^{+,\alpha,\beta}` -/

/-- Explicit Fréchet derivative of `H_I^{+,\alpha,\beta}` at `z = (x, y)`. -/
def HIPlusFDeriv (α β : ℝ) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  let x := z.1; let y := z.2; let s1 := sigma1 α β x y; let s2 := sigma2 β x y
  let s3 := sigma3 α β x y; let s4 := sigma4 α x y
  let du1 := (y / α) * (((α + α * β * y) * s2 - s1 * (1 + β * y)) / s2 ^ 2)
  let du2 := α⁻¹ * (s1 / s2) + (y / α) * (((β + α * β * x) * s2 - s1 * (1 + β * x)) / s2 ^ 2)
  let dv1 := β⁻¹ * (s3 / s4) + (x / β) * (((α + α * β * y) * s4 - s3 * (1 + α * y)) / s4 ^ 2)
  let dv2 := (x / β) * (((β + α * β * x) * s4 - s3 * (1 + α * x)) / s4 ^ 2)
  (du1 • ContinuousLinearMap.fst ℝ ℝ ℝ + du2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (dv1 • ContinuousLinearMap.fst ℝ ℝ ℝ + dv2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem HIPlusFDeriv_def (α β : ℝ) (z : ℝ × ℝ) :
    HIPlusFDeriv α β z =
      let x := z.1; let y := z.2; let s1 := sigma1 α β x y; let s2 := sigma2 β x y
      let s3 := sigma3 α β x y; let s4 := sigma4 α x y
      let du1 := (y / α) * (((α + α * β * y) * s2 - s1 * (1 + β * y)) / s2 ^ 2)
      let du2 := α⁻¹ * (s1 / s2) +
        (y / α) * (((β + α * β * x) * s2 - s1 * (1 + β * x)) / s2 ^ 2)
      let dv1 := β⁻¹ * (s3 / s4) +
        (x / β) * (((α + α * β * y) * s4 - s3 * (1 + α * y)) / s4 ^ 2)
      let dv2 := (x / β) * (((β + α * β * x) * s4 - s3 * (1 + α * x)) / s4 ^ 2)
      (du1 • ContinuousLinearMap.fst ℝ ℝ ℝ + du2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (dv1 • ContinuousLinearMap.fst ℝ ℝ ℝ + dv2 • ContinuousLinearMap.snd ℝ ℝ ℝ) := by rfl

/-- Differentiability of `H_I^{+,\alpha,\beta}` on `(0, \infty) \times (0, \infty)` with
explicit Fréchet derivative `HIPlusFDeriv`. -/
theorem hasFDerivWithinAt_HIPlus {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    HasFDerivWithinAt (HIPlus α β) (HIPlusFDeriv α β z) (Ioi 0 ×ˢ Ioi 0) z := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  have hs2 : sigma2 β x y ≠ 0 := (sigma2_pos hβ.le hx hy).ne'
  have hs4 : sigma4 α x y ≠ 0 := (sigma4_pos hα.le hx hy).ne'
  rw [HIPlusFDeriv_def, show HIPlus α β = fun w ↦ ((w.2 / α) * (sigma1 α β w.1 w.2 /
    sigma2 β w.1 w.2), (w.1 / β) * (sigma3 α β w.1 w.2 / sigma4 α w.1 w.2)) from
    funext (HIPlus_def α β)]
  simp only [sigma1_apply, sigma2_apply, sigma3_apply, sigma4_apply] at hs2 hs4 ⊢
  have hyα : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 / α) ((0 : ℝ) • clm₁ + α⁻¹ • clm₂) (x, y) := by
    simpa only [div_eq_inv_mul, zero_smul, zero_add] using hasFDerivAt_snd.const_mul α⁻¹
  have hxβ : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 / β) (β⁻¹ • clm₁ + (0 : ℝ) • clm₂) (x, y) := by
    simpa only [div_eq_inv_mul, zero_smul, add_zero] using hasFDerivAt_fst.const_mul β⁻¹
  have hprod := ((hasFDerivAt_mul_clm hyα (hasFDerivAt_quot_clm
    (hasFDerivAt_bilinearPoly β α β (α * β) x y)
    (by simpa only [one_mul] using hasFDerivAt_bilinearPoly 1 1 1 β x y)
    (by simpa only [one_mul] using hs2))).prodMk (hasFDerivAt_mul_clm hxβ (hasFDerivAt_quot_clm
      (hasFDerivAt_bilinearPoly α α β (α * β) x y)
      (by simpa only [one_mul] using hasFDerivAt_bilinearPoly 1 1 1 α x y)
      (by simpa only [one_mul] using hs4)))).hasFDerivWithinAt (s := Ioi 0 ×ˢ Ioi 0)
  simpa only [zero_mul, zero_add, one_mul] using hprod

/-- Determinant of the Jacobian matrix of `H_I^{+,\alpha,\beta}` on `(0, \infty)^2`. -/
theorem det_fderiv_HIPlus {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    (HIPlusFDeriv α β z).det =
      -(sigma1 α β z.1 z.2 * sigma3 α β z.1 z.2 /
        (α * β * sigma2 β z.1 z.2 * sigma4 α z.1 z.2)) := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  have hs2 : sigma2 β x y ≠ 0 := (sigma2_pos hβ.le hx hy).ne'
  have hs4 : sigma4 α x y ≠ 0 := (sigma4_pos hα.le hx hy).ne'
  have ha := hα.ne'; have hb := hβ.ne'
  rw [HIPlusFDeriv_def]; dsimp only; rw [det_prod_clm]
  simp only [sigma1_apply, sigma2_apply, sigma3_apply, sigma4_apply] at hs2 hs4 ⊢; field_simp; ring

/-- Absolute Jacobian determinant `J_{H_I^+}(x, y) = \sigma_1 \sigma_3 / (\alpha \beta \sigma_2
\sigma_4)` on `(0, \infty)^2`. -/
theorem abs_det_fderiv_HIPlus {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    |(HIPlusFDeriv α β z).det| =
      sigma1 α β z.1 z.2 * sigma3 α β z.1 z.2 /
        (α * β * sigma2 β z.1 z.2 * sigma4 α z.1 z.2) := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  have := sigma1_pos hα hβ hx hy; have := sigma2_pos hβ.le hx hy
  have := sigma3_pos hα hβ hx hy; have := sigma4_pos hα.le hx hy
  rw [det_fderiv_HIPlus hα hβ (mk_mem_prod hx hy), abs_neg, abs_of_nonneg (by positivity)]

/-- Kernel transformation identity for `genBetaPrimeKernel` under `H_I^{+,\alpha,\beta}`. -/
theorem genBetaPrimeKernel_prod_HIPlus {α β a b lam x y : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) (hy : 0 < y) :
    genBetaPrimeKernel lam a b α 1 x * genBetaPrimeKernel (-lam) a b β 1 y =
      (α ^ (-lam) * β ^ lam) *
        ((sigma1 α β x y * sigma3 α β x y / (α * β * sigma2 β x y * sigma4 α x y)) *
          (genBetaPrimeKernel (-lam) a b α 1 (HIPlus α β (x, y)).1 *
            genBetaPrimeKernel lam a b β 1 (HIPlus α β (x, y)).2)) := by
  have huv := HIPlus_mapsTo_IoiProd hα hβ (mk_mem_prod hx hy); simp only [mem_prod, mem_Ioi] at huv
  have hs1 := sigma1_pos hα hβ hx hy; have hs2 := sigma2_pos hβ.le hx hy
  have hs3 := sigma3_pos hα hβ hx hy; have hs4 := sigma4_pos hα.le hx hy
  have h1x : 0 < 1 + x := (by positivity); have h1y : 0 < 1 + y := (by positivity)
  have h1ax : 0 < 1 + α * x := (by positivity); have h1by : 0 < 1 + β * y := (by positivity)
  rw [genBetaPrimeKernel_of_pos lam a b α 1 hx, genBetaPrimeKernel_of_pos (-lam) a b β 1 hy,
    genBetaPrimeKernel_of_pos (-lam) a b α 1 huv.1,
    genBetaPrimeKernel_of_pos lam a b β 1 huv.2, HIPlus_apply]; dsimp only
  have h1au : 1 + α * ((y / α) * (sigma1 α β x y / sigma2 β x y)) =
      (sigma4 α x y * (1 + β * y)) / sigma2 β x y := by
    have := sigma_id1 α β x y; field_simp [hα.ne', hs2.ne']; linarith
  have h1iu : 1 + 1 * ((y / α) * (sigma1 α β x y / sigma2 β x y))⁻¹ =
      (sigma3 α β x y * (1 + y)) / (y * sigma1 α β x y) := by
    have := sigma_id2 α β x y; field_simp [hα.ne', hy.ne', hs1.ne', hs2.ne']; linarith
  have h1bv : 1 + β * ((x / β) * (sigma3 α β x y / sigma4 α x y)) =
      (sigma2 β x y * (1 + α * x)) / sigma4 α x y := by
    have := sigma_id3 α β x y; field_simp [hβ.ne', hs4.ne']; linarith
  have h1iv : 1 + 1 * ((x / β) * (sigma3 α β x y / sigma4 α x y))⁻¹ =
      (sigma1 α β x y * (1 + x)) / (x * sigma3 α β x y) := by
    have := sigma_id4 α β x y; field_simp [hβ.ne', hx.ne', hs3.ne', hs4.ne']; linarith
  have h1ix : 1 + 1 * x⁻¹ = (1 + x) / x := by field_simp [hx.ne']; ring
  have h1iy : 1 + 1 * y⁻¹ = (1 + y) / y := by field_simp [hy.ne']; ring
  rw [h1ix, h1iy, rpow_split_div h1x hx, rpow_split_div h1y hy, h1au, h1iu, h1bv, h1iv,
    div_mul_div_comm y, div_mul_div_comm x, rpow_split_mul4 hy hs1 hα hs2,
    rpow_split_div (mul_pos hs4 h1by) hs2, Real.mul_rpow hs4.le h1by.le,
    rpow_split_mul4 hs3 h1y hy hs1, rpow_split_mul4 hx hs3 hβ hs4,
    rpow_split_div (mul_pos hs2 h1ax) hs4, Real.mul_rpow hs2.le h1ax.le,
    rpow_split_mul4 hs1 h1x hx hs3]
  set s1 := sigma1 α β x y; set s2 := sigma2 β x y
  set s3 := sigma3 α β x y; set s4 := sigma4 α x y
  rw [show s1 * s3 / (α * β * s2 * s4) = s1 ^ (1 : ℝ) * s3 ^ (1 : ℝ) * s2 ^ (-1 : ℝ) *
      s4 ^ (-1 : ℝ) * α ^ (-1 : ℝ) * β ^ (-1 : ℝ) by
    simp only [Real.rpow_one, Real.rpow_neg_one]; ring]
  have h_rearrange : (α ^ (-lam) * β ^ lam) * ((s1 ^ (1 : ℝ) * s3 ^ (1 : ℝ) * s2 ^ (-1 : ℝ) *
      s4 ^ (-1 : ℝ) * α ^ (-1 : ℝ) * β ^ (-1 : ℝ)) * ((y ^ (-lam - 1) * s1 ^ (-lam - 1) *
      α ^ (-(-lam - 1)) * s2 ^ (-(-lam - 1)) * (s4 ^ (-a - -lam / 2) *
      (1 + β * y) ^ (-a - -lam / 2) * s2 ^ (-(-a - -lam / 2))) * (s3 ^ (-b + -lam / 2) *
      (1 + y) ^ (-b + -lam / 2) * y ^ (-(-b + -lam / 2)) * s1 ^ (-(-b + -lam / 2)))) *
      (x ^ (lam - 1) * s3 ^ (lam - 1) * β ^ (-(lam - 1)) * s4 ^ (-(lam - 1)) *
      (s2 ^ (-a - lam / 2) * (1 + α * x) ^ (-a - lam / 2) * s4 ^ (-(-a - lam / 2))) *
      (s1 ^ (-b + lam / 2) * (1 + x) ^ (-b + lam / 2) * x ^ (-(-b + lam / 2)) *
      s3 ^ (-(-b + lam / 2)))))) =
    (α ^ (-lam) * (α ^ (-1 : ℝ) * α ^ (-(-lam - 1)))) * (β ^ lam * (β ^ (-1 : ℝ) *
    β ^ (-(lam - 1)))) * (s1 ^ (1 : ℝ) * s1 ^ (-lam - 1) * s1 ^ (-(-b + -lam / 2)) *
    s1 ^ (-b + lam / 2)) * (s2 ^ (-1 : ℝ) * s2 ^ (-(-lam - 1)) * s2 ^ (-(-a - -lam / 2)) *
    s2 ^ (-a - lam / 2)) * (s3 ^ (1 : ℝ) * s3 ^ (-b + -lam / 2) * s3 ^ (lam - 1) *
    s3 ^ (-(-b + lam / 2))) * (s4 ^ (-1 : ℝ) * s4 ^ (-a - -lam / 2) * s4 ^ (-(lam - 1)) *
    s4 ^ (-(-a - lam / 2))) * (x ^ (lam - 1) * (1 + α * x) ^ (-a - lam / 2) *
    ((1 + x) ^ (-b + lam / 2) * x ^ (-(-b + lam / 2))) * (y ^ (-lam - 1) *
    (1 + β * y) ^ (-a - -lam / 2) * ((1 + y) ^ (-b + -lam / 2) *
    y ^ (-(-b + -lam / 2))))) := by ring
  rw [h_rearrange, rpow_sum_eq_zero3 hα (by ring), rpow_sum_eq_zero3 hβ (by ring),
    rpow_sum_eq_zero4 hs1 (by ring), rpow_sum_eq_zero4 hs2 (by ring),
    rpow_sum_eq_zero4 hs3 (by ring), rpow_sum_eq_zero4 hs4 (by ring)]; ring

private lemma HIPlus_injOn_IoiProd {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    InjOn (HIPlus α β) (Ioi 0 ×ˢ Ioi 0) := fun _ hz₁ _ hz₂ h ↦ by
  rw [← HIPlus_involutive hα hβ hz₁, h, HIPlus_involutive hα hβ hz₂]
private lemma HIPlus_image_IoiProd {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HIPlus α β '' (Ioi 0 ×ˢ Ioi 0) = Ioi 0 ×ˢ Ioi 0 :=
  Subset.antisymm (HIPlus_mapsTo_IoiProd hα hβ).image_subset
    fun z hz ↦ ⟨HIPlus α β z, HIPlus_mapsTo_IoiProd hα hβ hz, HIPlus_involutive hα hβ hz⟩

/-- Normalization constant identity for `H_I^{+,\alpha,\beta}` via 2D change of variables. -/
theorem integral_genBetaPrimeKernel_prod_HIPlus {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∫ x in Ioi (0 : ℝ), genBetaPrimeKernel lam a b α 1 x) *
        (∫ y in Ioi (0 : ℝ), genBetaPrimeKernel (-lam) a b β 1 y) =
      (α ^ (-lam) * β ^ lam) *
        ((∫ u in Ioi (0 : ℝ), genBetaPrimeKernel (-lam) a b α 1 u) *
          (∫ v in Ioi (0 : ℝ), genBetaPrimeKernel lam a b β 1 v)) := by
  let S : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  have hS : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioi
  let g : ℝ × ℝ → ℝ := fun z ↦
    genBetaPrimeKernel (-lam) a b α 1 z.1 * genBetaPrimeKernel lam a b β 1 z.2
  have hcov := (HIPlus_image_IoiProd hα hβ) ▸
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := (volume : Measure ℝ).prod (volume : Measure ℝ)) hS
      (fun _ hz ↦ hasFDerivWithinAt_HIPlus hα hβ hz) (HIPlus_injOn_IoiProd hα hβ) g
  have hRHS : (α ^ (-lam) * β ^ lam) * (∫ z in S, |(HIPlusFDeriv α β z).det| • g (HIPlus α β z)
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      ∫ z in S, genBetaPrimeKernel lam a b α 1 z.1 * genBetaPrimeKernel (-lam) a b β 1 z.2
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun hS fun z hz ↦ ?_
    simp only [smul_eq_mul, g]; rw [abs_det_fderiv_HIPlus hα hβ hz]
    exact (genBetaPrimeKernel_prod_HIPlus hα hβ hz.1 hz.2).symm
  rw [← MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := volume),
    ← MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := volume), ← hRHS, ← hcov]

/-! ### Theorem 1(i): `H_I^{+,\alpha,\beta}` on Generalized Beta Prime distributions -/

/-- Theorem 1(i) (`thm:ip`), measure pushforward form: `H_I^{+,\alpha,\beta}` preserves the
product `\mathrm{Be}'(\pm\lambda, a, b; p, 1)` up to `\lambda \mapsto -\lambda`
(note `0 < a, b` follow from `-\min\{a, b\} < \lambda / 2 < \min\{a, b\}`). -/
theorem thm_ip_i_map {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hmin1 : -min a b < lam / 2) (hmin2 : lam / 2 < min a b) :
    ((genBetaPrimeMeasure lam a b α 1).prod (genBetaPrimeMeasure (-lam) a b β 1)).map
        (HIPlus α β) =
      (genBetaPrimeMeasure (-lam) a b α 1).prod (genBetaPrimeMeasure lam a b β 1) := by
  have hla : -a < lam / 2 := (neg_le_neg (min_le_left a b)).trans_lt hmin1
  have hlb : -b < lam / 2 := (neg_le_neg (min_le_right a b)).trans_lt hmin1
  have hua : lam / 2 < a := hmin2.trans_le (min_le_left a b)
  have hub : lam / 2 < b := hmin2.trans_le (min_le_right a b)
  have hZX := setIntegral_Ioi_genBetaPrime_pos lam a b hα hlb hua
  have hZY := setIntegral_Ioi_genBetaPrime_pos (-lam) a b hβ (by linarith) (by linarith)
  have hZU := setIntegral_Ioi_genBetaPrime_pos (-lam) a b hα (by linarith) (by linarith)
  have hZV := setIntegral_Ioi_genBetaPrime_pos lam a b hβ hlb hua
  have hint {s p : ℝ} (hp : 0 < p) (hl : -b < s / 2) (hu : s / 2 < a) :=
    (integrableOn_genBetaPrimeKernel_Ioi_iff s a b hp.le zero_le_one).mpr
      (Or.inl ⟨hp, zero_lt_one, hl, hu⟩)
  let J : ℝ × ℝ → ℝ := fun z ↦
    sigma1 α β z.1 z.2 * sigma3 α β z.1 z.2 / (α * β * sigma2 β z.1 z.2 * sigma4 α z.1 z.2)
  have hJm : Measurable J := by
    dsimp [J]; simp only [sigma1_apply, sigma2_apply, sigma3_apply, sigma4_apply]; fun_prop
  refine detailedBalance_of_jacobian measurableSet_Ioi measurableSet_Ioi measurableSet_Ioi
    measurableSet_Ioi (measurable_HIPlus α β) hJm (HIPlus_injOn_IoiProd hα hβ)
    (HIPlus_image_IoiProd hα hβ) (fun _ hz ↦ hasFDerivWithinAt_HIPlus hα hβ hz)
    (fun _ hz ↦ abs_det_fderiv_HIPlus hα hβ hz) (measurable_genBetaPrimePDFReal _ _ _ _ _)
    (measurable_genBetaPrimePDFReal _ _ _ _ _) (measurable_genBetaPrimePDFReal _ _ _ _ _)
    (measurable_genBetaPrimePDFReal _ _ _ _ _) (fun _ _ ↦ genBetaPrimePDFReal_nonneg _ _ _ _ _ _)
    (fun _ _ ↦ genBetaPrimePDFReal_nonneg _ _ _ _ _ _) (genBetaPrime_wd_Ioi _ _ _ _ _)
    (genBetaPrime_wd_Ioi _ _ _ _ _) (genBetaPrime_wd_Ioi _ _ _ _ _) (genBetaPrime_wd_Ioi _ _ _ _ _)
    fun x hx y hy ↦ ?_
  have huv := HIPlus_mapsTo_IoiProd hα hβ (mk_mem_prod hx hy); simp only [mem_prod, mem_Ioi] at huv
  rw [genBetaPrimePDFReal_of_pos hα.le zero_le_one (hint hα hlb hua) hx,
    genBetaPrimePDFReal_of_pos hβ.le zero_le_one (hint hβ (by linarith) (by linarith)) hy,
    genBetaPrimePDFReal_of_pos hα.le zero_le_one (hint hα (by linarith) (by linarith)) huv.1,
    genBetaPrimePDFReal_of_pos hβ.le zero_le_one (hint hβ hlb hua) huv.2]
  dsimp only [J]; rw [div_mul_div_comm, div_mul_div_comm, mul_div_assoc',
    div_eq_div_iff (mul_ne_zero hZX.ne' hZY.ne') (mul_ne_zero hZU.ne' hZV.ne'),
    genBetaPrimeKernel_prod_HIPlus (a := a) (b := b) (lam := lam) hα hβ hx hy,
    integral_genBetaPrimeKernel_prod_HIPlus (a := a) (b := b) (lam := lam) hα hβ]; ring

/-- `H_I^{+,\alpha,\beta}` as an element of `IntervalBijection` on `(0, \infty)^2`. -/
def HIPlusPosIntervalBijection {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : IntervalBijection :=
  mkPosIntervalBijection (HIPlus α β) (measurable_HIPlus α β) (HIPlus_mapsTo_IoiProd hα hβ)
    fun _ hz ↦ HIPlus_involutive hα hβ hz

@[simp] theorem HIPlusPosIntervalBijection_I₁ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HIPlusPosIntervalBijection hα hβ).I₁ = openIntervalPos := by rfl
@[simp] theorem HIPlusPosIntervalBijection_I₂ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HIPlusPosIntervalBijection hα hβ).I₂ = openIntervalPos := by rfl
@[simp] theorem HIPlusPosIntervalBijection_J₁ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HIPlusPosIntervalBijection hα hβ).J₁ = openIntervalPos := by rfl
@[simp] theorem HIPlusPosIntervalBijection_J₂ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HIPlusPosIntervalBijection hα hβ).J₂ = openIntervalPos := by rfl
@[simp] theorem HIPlusPosIntervalBijection_toFun {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    (HIPlusPosIntervalBijection hα hβ).toFun z = HIPlus α β z :=
  mkPosIntervalBijection_toFun _ _ _ _ hz

/-- Theorem 1(i) (`thm:ip`), bundled `IsDetailedBalanceIntervalSolution` form. -/
theorem thm_ip_i_detailedBalance {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hmin1 : -min a b < lam / 2) (hmin2 : lam / 2 < min a b) :
    IsDetailedBalanceIntervalSolution (HIPlusPosIntervalBijection hα hβ)
      (genBetaPrimeMeasure lam a b α 1) (genBetaPrimeMeasure (-lam) a b β 1)
      (genBetaPrimeMeasure (-lam) a b α 1) (genBetaPrimeMeasure lam a b β 1) := by
  have := isProb_genBetaPrime_of_min lam a b α hα hmin1 hmin2
  have := isProb_genBetaPrime_of_min (-lam) a b β hβ (by linarith) (by linarith)
  have := isProb_genBetaPrime_of_min (-lam) a b α hα (by linarith) (by linarith)
  have := isProb_genBetaPrime_of_min lam a b β hβ hmin1 hmin2
  exact mkPosIntervalBijection_detailedBalance _ _ _ _ (ae_mem_Ioi_genBetaPrimeMeasure _ _ _ _ _)
    (ae_mem_Ioi_genBetaPrimeMeasure _ _ _ _ _) (thm_ip_i_map hα hβ hmin1 hmin2)

/-- For all `\alpha, \beta > 0`, `H_I^{+,\alpha,\beta}` has the IP property on `(0, \infty)^2`. -/
theorem HIPlus_hasIPProperty {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasIPProperty (HIPlusPosIntervalBijection hα hβ) := by
  rw [hasIPProperty_def]; exact ⟨_, _, _, _,
    thm_ip_i_detailedBalance (a := 1) (b := 1) (lam := 0) hα hβ (by norm_num) (by norm_num)⟩

/-- Theorem 1(i) (`thm:ip`), random-variable `IndepFun` / `HasLaw` form. -/
theorem thm_ip_i_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hmin1 : -min a b < lam / 2) (hmin2 : lam / 2 < min a b)
    {X Y : Ω → ℝ} (hX : HasLaw X (genBetaPrimeMeasure lam a b α 1) P)
    (hY : HasLaw Y (genBetaPrimeMeasure (-lam) a b β 1) P) (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (HIPlus α β (X ω, Y ω)).1) (fun ω ↦ (HIPlus α β (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (HIPlus α β (X ω, Y ω)).1) (genBetaPrimeMeasure (-lam) a b α 1) P ∧
      HasLaw (fun ω ↦ (HIPlus α β (X ω, Y ω)).2) (genBetaPrimeMeasure lam a b β 1) P := by
  have := isProb_genBetaPrime_of_min (-lam) a b α hα (by linarith) (by linarith)
  have := isProb_genBetaPrime_of_min lam a b β hβ hmin1 hmin2
  exact indepFun_of_map (measurable_HIPlus α β) hX hY hXY (thm_ip_i_map hα hβ hmin1 hmin2)

/-! ### Theorem 1(ii): `H_{II}^{+,\alpha,\beta}` via the Section 4.2 scaling limit -/

/-- Theorem 1(ii) (`thm:ip`), measure pushforward form via the Section 4.2 scaling limit from
`H_I^{+,\varepsilon\alpha,\varepsilon\beta}` and `\mathrm{Be}'` to `\mathrm{K}(\pm\lambda, a,
b; p, 1)` (note `0 < b` follows from `-b < \lambda / 2 < b`). -/
theorem thm_ip_ii_map {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (hlam1 : -b < lam / 2) (hlam2 : lam / 2 < b) :
    ((kummerMeasure lam a b α 1).prod (kummerMeasure (-lam) a b β 1)).map (HIIPlus α β) =
      (kummerMeasure (-lam) a b α 1).prod (kummerMeasure lam a b β 1) := by
  let r := clampEps a lam
  have hr_pos : ∀ ε, 0 < r ε := clampEps_pos ha lam
  have hr_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, r ε = ε := clampEps_ev ha lam
  have hr_bound : ∀ ε, -min (a / r ε) b < lam / 2 ∧ lam / 2 < min (a / r ε) b := fun ε ↦
    ⟨neg_lt.mp (lt_min (neg_lt.mpr (clampEps_bound ha lam ε).1) (neg_lt.mpr hlam1)),
      lt_min (clampEps_bound ha lam ε).2 hlam2⟩
  have hpg (s p : ℝ) (hp : 0 < p) (hs : s = lam ∨ s = -lam) :=
    isProb_gbp_clamp ha hp hlam1 hlam2 hs
  have := hpg lam α hα (Or.inl rfl); have := hpg (-lam) β hβ (Or.inr rfl)
  have := hpg (-lam) α hα (Or.inr rfl); have := hpg lam β hβ (Or.inl rfl)
  have := isProb_kummer lam a b ha hα hlam1; have := isProb_kummer (-lam) a b ha hβ (by linarith)
  have := isProb_kummer (-lam) a b ha hα (by linarith); have := isProb_kummer lam a b ha hβ hlam1
  refine detailedBalance_nhdsGT_prob
    (μs := fun ε ↦ genBetaPrimeMeasure lam (a / r ε) b (r ε * α) 1)
    (νs := fun ε ↦ genBetaPrimeMeasure (-lam) (a / r ε) b (r ε * β) 1)
    (μ's := fun ε ↦ genBetaPrimeMeasure (-lam) (a / r ε) b (r ε * α) 1)
    (ν's := fun ε ↦ genBetaPrimeMeasure lam (a / r ε) b (r ε * β) 1)
    (fun _ ↦ integrable_genBetaPrimePDFReal _ _ _ _ _) (integrable_kummerPDFReal _ _ _ _ _)
    (fun _ ↦ integrable_genBetaPrimePDFReal _ _ _ _ _) (integrable_kummerPDFReal _ _ _ _ _)
    (fun _ ↦ genBetaPrimePDFReal_nonneg _ _ _ _ _) (kummerPDFReal_nonneg _ _ _ _ _)
    (fun _ ↦ genBetaPrimePDFReal_nonneg _ _ _ _ _) (kummerPDFReal_nonneg _ _ _ _ _)
    (fun _ ↦ genBetaPrime_wd _ _ _ _ _) (kummer_wd _ _ _ _ _) (fun _ ↦ genBetaPrime_wd _ _ _ _ _)
    (kummer_wd _ _ _ _ _) ((tendsto_l1_genBetaPrimePDFReal_nhdsGT_kummerPDFReal lam a b α 1 ha hα
      one_pos hlam1).congr' (hr_ev.mono fun ε hε ↦ by dsimp only; rw [hε]))
    ((tendsto_l1_genBetaPrimePDFReal_nhdsGT_kummerPDFReal (-lam) a b β 1 ha hβ one_pos
      (by linarith)).congr' (hr_ev.mono fun ε hε ↦ by dsimp only; rw [hε]))
    (tendsto_probMeasure_genBetaPrimeMeasure_nhdsGT_kummerMeasure tendsto_id ha hα one_pos
      (by linarith) (hr_ev.mono fun ε hε ↦ by simp [hε]) rfl)
    (tendsto_probMeasure_genBetaPrimeMeasure_nhdsGT_kummerMeasure tendsto_id ha hβ one_pos
      hlam1 (hr_ev.mono fun ε hε ↦ by simp [hε]) rfl) (fun _ ↦ measurable_HIPlus _ _)
    (measurable_HIIPlus α β) (fun ε ↦ thm_ip_i_map (mul_pos (hr_pos ε) hα)
      (mul_pos (hr_pos ε) hβ) (hr_bound ε).1 (hr_bound ε).2)
    ((ae_mem_IoiProd (ae_mem_Ioi_kummerMeasure _ _ _ _ _)
      (ae_mem_Ioi_kummerMeasure _ _ _ _ _)).mono fun z hz ↦
      (tendsto_HIPlus_scale hα hβ hz).congr' (hr_ev.mono fun ε hε ↦ by dsimp only; rw [hε]))

/-- `H_{II}^{+,\alpha,\beta}` as an element of `IntervalBijection` on `(0, \infty)^2`. -/
def HIIPlusPosIntervalBijection {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : IntervalBijection :=
  mkPosIntervalBijection (HIIPlus α β) (measurable_HIIPlus α β) (HIIPlus_mapsTo_IoiProd hα hβ)
    fun _ hz ↦ HIIPlus_involutive hα hβ hz

@[simp] theorem HIIPlusPosIntervalBijection_I₁ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HIIPlusPosIntervalBijection hα hβ).I₁ = openIntervalPos := by rfl
@[simp] theorem HIIPlusPosIntervalBijection_I₂ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HIIPlusPosIntervalBijection hα hβ).I₂ = openIntervalPos := by rfl
@[simp] theorem HIIPlusPosIntervalBijection_J₁ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HIIPlusPosIntervalBijection hα hβ).J₁ = openIntervalPos := by rfl
@[simp] theorem HIIPlusPosIntervalBijection_J₂ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HIIPlusPosIntervalBijection hα hβ).J₂ = openIntervalPos := by rfl
@[simp] theorem HIIPlusPosIntervalBijection_toFun {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    (HIIPlusPosIntervalBijection hα hβ).toFun z = HIIPlus α β z :=
  mkPosIntervalBijection_toFun _ _ _ _ hz

/-- Theorem 1(ii) (`thm:ip`), bundled `IsDetailedBalanceIntervalSolution` form. -/
theorem thm_ip_ii_detailedBalance {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 < a) (hlam1 : -b < lam / 2) (hlam2 : lam / 2 < b) :
    IsDetailedBalanceIntervalSolution (HIIPlusPosIntervalBijection hα hβ)
      (kummerMeasure lam a b α 1) (kummerMeasure (-lam) a b β 1)
      (kummerMeasure (-lam) a b α 1) (kummerMeasure lam a b β 1) := by
  have := isProb_kummer lam a b ha hα hlam1; have := isProb_kummer (-lam) a b ha hβ (by linarith)
  have := isProb_kummer (-lam) a b ha hα (by linarith); have := isProb_kummer lam a b ha hβ hlam1
  exact mkPosIntervalBijection_detailedBalance _ _ _ _ (ae_mem_Ioi_kummerMeasure _ _ _ _ _)
    (ae_mem_Ioi_kummerMeasure _ _ _ _ _) (thm_ip_ii_map hα hβ ha hlam1 hlam2)

/-- `H_{II}^{+,\alpha,\beta}` has the IP property on `(0, \infty)^2` for `\alpha, \beta > 0`. -/
theorem HIIPlus_hasIPProperty {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasIPProperty (HIIPlusPosIntervalBijection hα hβ) := by
  rw [hasIPProperty_def]; exact ⟨_, _, _, _,
    thm_ip_ii_detailedBalance (b := 1) (lam := 0) hα hβ zero_lt_one (by norm_num) (by norm_num)⟩

/-- Theorem 1(ii) (`thm:ip`), random-variable `IndepFun` / `HasLaw` form. -/
theorem thm_ip_ii_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 < a) (hlam1 : -b < lam / 2) (hlam2 : lam / 2 < b)
    {X Y : Ω → ℝ} (hX : HasLaw X (kummerMeasure lam a b α 1) P)
    (hY : HasLaw Y (kummerMeasure (-lam) a b β 1) P) (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (HIIPlus α β (X ω, Y ω)).1) (fun ω ↦ (HIIPlus α β (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (HIIPlus α β (X ω, Y ω)).1) (kummerMeasure (-lam) a b α 1) P ∧
      HasLaw (fun ω ↦ (HIIPlus α β (X ω, Y ω)).2) (kummerMeasure lam a b β 1) P := by
  have := isProb_kummer (-lam) a b ha hα (by linarith); have := isProb_kummer lam a b ha hβ hlam1
  exact indepFun_of_map (measurable_HIIPlus α β) hX hY hXY (thm_ip_ii_map hα hβ ha hlam1 hlam2)

/-! ### Theorem 1(iii): `H_{III,A}^{\alpha,\beta}` via the Section 4.2 scaling limit -/

/-- Theorem 1(iii) (`thm:ip`), measure pushforward form via the Section 4.2 scaling limit from
`H_{II}^{+,\alpha,\beta}` and `\mathrm{K}(\pm\lambda, a, b/\varepsilon; p, \varepsilon) \to
\mathrm{GIG}(\pm\lambda, a, b; p, 1)`. -/
theorem thm_ip_iii_map {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b) :
    ((gig5Measure lam a b α 1).prod (gig5Measure (-lam) a b β 1)).map (HIIIA α β) =
      (gig5Measure (-lam) a b α 1).prod (gig5Measure lam a b β 1) := by
  let r := clampEps b lam
  have hr_pos : ∀ ε, 0 < r ε := clampEps_pos hb lam
  have hr_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, r ε = ε := clampEps_ev hb lam
  have hr_bound : ∀ ε, -(b / r ε) < lam / 2 ∧ lam / 2 < b / r ε := clampEps_bound hb lam
  have hscale_eq (s p ε) : (kummerMeasure s (a * r ε) (b / r ε) p 1).map (scaleMap (r ε)) =
      kummerMeasure s a (b / r ε) p (r ε) := by
    rw [map_scaleMap_kummerMeasure _ _ _ _ _ (hr_pos ε), mul_one,
      kummerMeasure_mul_left _ _ _ _ _ (hr_pos ε)]
  have hpk (s p : ℝ) (hp : 0 < p) (hs : s = lam ∨ s = -lam) :=
    isProb_kummer_clamp s lam ha hb hp hs
  have := hpk lam α hα (Or.inl rfl); have := hpk (-lam) β hβ (Or.inr rfl)
  have := hpk (-lam) α hα (Or.inr rfl); have := hpk lam β hβ (Or.inl rfl)
  have := isProb_gig5 lam a b ha hb hα; have := isProb_gig5 (-lam) a b ha hb hβ
  have := isProb_gig5 (-lam) a b ha hb hα; have := isProb_gig5 lam a b ha hb hβ
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun ε z ↦ Prod.map (scaleMap (r ε)) (scaleMap (r ε))
    (HIIPlus α β (Prod.map (scaleMap (r ε)⁻¹) (scaleMap (r ε)⁻¹) z))
  have hFm : ∀ ε, Measurable (F ε) := fun ε ↦ ((measurable_scaleMap _).prodMap
    (measurable_scaleMap _)).comp ((measurable_HIIPlus α β).comp
      ((measurable_scaleMap _).prodMap (measurable_scaleMap _)))
  refine detailedBalance_nhdsGT_prob
    (μs := fun ε ↦ kummerMeasure lam a (b / r ε) α (r ε))
    (νs := fun ε ↦ kummerMeasure (-lam) a (b / r ε) β (r ε))
    (μ's := fun ε ↦ kummerMeasure (-lam) a (b / r ε) α (r ε))
    (ν's := fun ε ↦ kummerMeasure lam a (b / r ε) β (r ε))
    (fun _ ↦ integrable_kummerPDFReal _ _ _ _ _) (integrable_gig5PDFReal _ _ _ _ _)
    (fun _ ↦ integrable_kummerPDFReal _ _ _ _ _) (integrable_gig5PDFReal _ _ _ _ _)
    (fun _ ↦ kummerPDFReal_nonneg _ _ _ _ _) (gig5PDFReal_nonneg _ _ _ _ _)
    (fun _ ↦ kummerPDFReal_nonneg _ _ _ _ _) (gig5PDFReal_nonneg _ _ _ _ _)
    (fun _ ↦ kummer_wd _ _ _ _ _) (gig5_wd _ _ _ _ _) (fun _ ↦ kummer_wd _ _ _ _ _)
    (gig5_wd _ _ _ _ _) ((tendsto_l1_kummerPDFReal_nhdsGT_gig5PDFReal lam a b α 1 ha hb hα
      one_pos).congr' (hr_ev.mono fun ε hε ↦ by simp only [hε, mul_one]))
    ((tendsto_l1_kummerPDFReal_nhdsGT_gig5PDFReal (-lam) a b β 1 ha hb hβ one_pos).congr'
      (hr_ev.mono fun ε hε ↦ by simp only [hε, mul_one]))
    (tendsto_probMeasure_kummerMeasure_nhdsGT_gig5Measure tendsto_id ha hb hα one_pos
      (hr_ev.mono fun ε hε ↦ by simp [hε]) rfl)
    (tendsto_probMeasure_kummerMeasure_nhdsGT_gig5Measure tendsto_id ha hb hβ one_pos
      (hr_ev.mono fun ε hε ↦ by simp [hε]) rfl) hFm (measurable_HIIIA α β) ?_
    ((ae_mem_IoiProd (ae_mem_Ioi_gig5Measure _ _ _ _ _)
      (ae_mem_Ioi_gig5Measure _ _ _ _ _)).mono fun z hz ↦
      (tendsto_HIIPlus_scale hα hβ hz).congr' (hr_ev.mono fun ε hε ↦ by simp only [F, hε]))
  intro ε
  have hS : Measurable (Prod.map (scaleMap (r ε)) (scaleMap (r ε))) :=
    (measurable_scaleMap _).prodMap (measurable_scaleMap _)
  rw [← hscale_eq lam α ε, ← hscale_eq (-lam) β ε, ← hscale_eq (-lam) α ε, ← hscale_eq lam β ε,
    Measure.map_prod_map _ _ (measurable_scaleMap _) (measurable_scaleMap _),
    Measure.map_prod_map _ _ (measurable_scaleMap _) (measurable_scaleMap _),
    Measure.map_map (hFm ε) hS, show F ε ∘ Prod.map (scaleMap (r ε)) (scaleMap (r ε)) =
      Prod.map (scaleMap (r ε)) (scaleMap (r ε)) ∘ HIIPlus α β from funext fun ⟨x, y⟩ ↦ by
        simp only [F, Function.comp_apply, Prod.map_apply, inv_comp_scaleMap (hr_pos ε).ne'],
    ← Measure.map_map hS (measurable_HIIPlus α β),
    thm_ip_ii_map hα hβ (mul_pos ha (hr_pos ε)) (hr_bound ε).1 (hr_bound ε).2]

/-- Theorem 1(iii) (`thm:ip`), three-parameter `gigPaperMeasure` form. -/
theorem thm_ip_iii_map_gigPaperMeasure {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 < a) (hb : 0 < b) :
    ((gigPaperMeasure lam (a * α) b).prod (gigPaperMeasure (-lam) (a * β) b)).map (HIIIA α β) =
      (gigPaperMeasure (-lam) (a * α) b).prod (gigPaperMeasure lam (a * β) b) := by
  simpa only [gig5Measure_eq_gigPaperMeasure ha.le hb.le hα.le zero_le_one,
    gig5Measure_eq_gigPaperMeasure ha.le hb.le hβ.le zero_le_one, mul_one] using
    thm_ip_iii_map (lam := lam) hα hβ ha hb

/-- Theorem 1(iii) (`thm:ip`), canonical `ProbabilityTheory.gigMeasure` form. -/
theorem thm_ip_iii_map_gigMeasure {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 < a) (hb : 0 < b) :
    ((ProbabilityTheory.gigMeasure lam (2 * a * α) (2 * b)).prod
        (ProbabilityTheory.gigMeasure (-lam) (2 * a * β) (2 * b))).map (HIIIA α β) =
      (ProbabilityTheory.gigMeasure (-lam) (2 * a * α) (2 * b)).prod
        (ProbabilityTheory.gigMeasure lam (2 * a * β) (2 * b)) := by
  simpa only [gig5Measure_eq_gigMeasure ha hb hα one_pos,
    gig5Measure_eq_gigMeasure ha hb hβ one_pos, mul_one] using
    thm_ip_iii_map (lam := lam) hα hβ ha hb

/-- `H_{III,A}^{\alpha,\beta}` as an element of `IntervalBijection` on `(0, \infty)^2`. -/
def HIIIAPosIntervalBijection {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : IntervalBijection :=
  mkPosIntervalBijection (HIIIA α β) (measurable_HIIIA α β) (HIIIA_mapsTo_IoiProd hα hβ)
    fun _ hz ↦ HIIIA_involutive hα hβ hz

@[simp] theorem HIIIAPosIntervalBijection_I₁ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HIIIAPosIntervalBijection hα hβ).I₁ = openIntervalPos := by rfl
@[simp] theorem HIIIAPosIntervalBijection_I₂ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HIIIAPosIntervalBijection hα hβ).I₂ = openIntervalPos := by rfl
@[simp] theorem HIIIAPosIntervalBijection_J₁ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HIIIAPosIntervalBijection hα hβ).J₁ = openIntervalPos := by rfl
@[simp] theorem HIIIAPosIntervalBijection_J₂ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (HIIIAPosIntervalBijection hα hβ).J₂ = openIntervalPos := by rfl
@[simp] theorem HIIIAPosIntervalBijection_toFun {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    (HIIIAPosIntervalBijection hα hβ).toFun z = HIIIA α β z :=
  mkPosIntervalBijection_toFun _ _ _ _ hz

/-- Theorem 1(iii) (`thm:ip`), bundled `IsDetailedBalanceIntervalSolution` form. -/
theorem thm_ip_iii_detailedBalance {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 < a) (hb : 0 < b) :
    IsDetailedBalanceIntervalSolution (HIIIAPosIntervalBijection hα hβ)
      (gig5Measure lam a b α 1) (gig5Measure (-lam) a b β 1)
      (gig5Measure (-lam) a b α 1) (gig5Measure lam a b β 1) := by
  have := isProb_gig5 lam a b ha hb hα; have := isProb_gig5 (-lam) a b ha hb hβ
  have := isProb_gig5 (-lam) a b ha hb hα; have := isProb_gig5 lam a b ha hb hβ
  exact mkPosIntervalBijection_detailedBalance _ _ _ _ (ae_mem_Ioi_gig5Measure _ _ _ _ _)
    (ae_mem_Ioi_gig5Measure _ _ _ _ _) (thm_ip_iii_map hα hβ ha hb)

/-- `H_{III,A}^{\alpha,\beta}` has the IP property on `(0, \infty)^2` for `\alpha, \beta > 0`. -/
theorem HIIIA_hasIPProperty {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasIPProperty (HIIIAPosIntervalBijection hα hβ) := by
  rw [hasIPProperty_def]
  exact ⟨_, _, _, _, thm_ip_iii_detailedBalance (lam := 0) hα hβ zero_lt_one zero_lt_one⟩

/-- Theorem 1(iii) (`thm:ip`), random-variable `IndepFun` / `HasLaw` form. -/
theorem thm_ip_iii_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 < a) (hb : 0 < b) {X Y : Ω → ℝ}
    (hX : HasLaw X (gig5Measure lam a b α 1) P)
    (hY : HasLaw Y (gig5Measure (-lam) a b β 1) P) (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (HIIIA α β (X ω, Y ω)).1) (fun ω ↦ (HIIIA α β (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (HIIIA α β (X ω, Y ω)).1) (gig5Measure (-lam) a b α 1) P ∧
      HasLaw (fun ω ↦ (HIIIA α β (X ω, Y ω)).2) (gig5Measure lam a b β 1) P := by
  have := isProb_gig5 (-lam) a b ha hb hα; have := isProb_gig5 lam a b ha hb hβ
  exact indepFun_of_map (measurable_HIIIA α β) hX hY hXY (thm_ip_iii_map hα hβ ha hb)

/-- Theorem 1(iii) (`thm:ip`), `IndepFun` / `HasLaw` form for `gigPaperMeasure`. -/
theorem thm_ip_iii_indepFun_gigPaperMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 < a) (hb : 0 < b) {X Y : Ω → ℝ}
    (hX : HasLaw X (gigPaperMeasure lam (a * α) b) P)
    (hY : HasLaw Y (gigPaperMeasure (-lam) (a * β) b) P) (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (HIIIA α β (X ω, Y ω)).1) (fun ω ↦ (HIIIA α β (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (HIIIA α β (X ω, Y ω)).1) (gigPaperMeasure (-lam) (a * α) b) P ∧
      HasLaw (fun ω ↦ (HIIIA α β (X ω, Y ω)).2) (gigPaperMeasure lam (a * β) b) P := by
  have e {s p : ℝ} (hp : 0 ≤ p) : gig5Measure s a b p 1 = gigPaperMeasure s (a * p) b := by
    simpa only [mul_one] using gig5Measure_eq_gigPaperMeasure ha.le hb.le hp zero_le_one
  rw [← e hα.le] at hX; rw [← e hβ.le] at hY; rw [← e hα.le, ← e hβ.le]
  exact thm_ip_iii_indepFun hα hβ ha hb hX hY hXY

/-- Theorem 1(iii) (`thm:ip`), `IndepFun` / `HasLaw` form for `ProbabilityTheory.gigMeasure`. -/
theorem thm_ip_iii_indepFun_gigMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α β a b lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 < a) (hb : 0 < b) {X Y : Ω → ℝ}
    (hX : HasLaw X (ProbabilityTheory.gigMeasure lam (2 * a * α) (2 * b)) P)
    (hY : HasLaw Y (ProbabilityTheory.gigMeasure (-lam) (2 * a * β) (2 * b)) P)
    (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (HIIIA α β (X ω, Y ω)).1) (fun ω ↦ (HIIIA α β (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (HIIIA α β (X ω, Y ω)).1)
        (ProbabilityTheory.gigMeasure (-lam) (2 * a * α) (2 * b)) P ∧
      HasLaw (fun ω ↦ (HIIIA α β (X ω, Y ω)).2)
        (ProbabilityTheory.gigMeasure lam (2 * a * β) (2 * b)) P := by
  have e {s p : ℝ} (hp : 0 < p) :
      gig5Measure s a b p 1 = ProbabilityTheory.gigMeasure s (2 * a * p) (2 * b) := by
    simpa only [mul_one] using gig5Measure_eq_gigMeasure ha hb hp one_pos
  rw [← e hα] at hX; rw [← e hβ] at hY; rw [← e hα, ← e hβ]
  exact thm_ip_iii_indepFun hα hβ ha hb hX hY hXY

end

end Papers.arxiv_2212_00963
