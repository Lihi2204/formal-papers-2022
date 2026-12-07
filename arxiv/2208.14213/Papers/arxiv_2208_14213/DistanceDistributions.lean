module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Harpreet
   S. Dhillon, Leandros Tassiulas, "Fundamentals of Clustered Molecular Nanonetworks",
   arXiv:2208.14213 (v2), https://arxiv.org/abs/2208.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_14213.SystemModel

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Three-Dimensional Conditional Distance Distributions for Poisson Cluster Processes

General 3D PCP distance theory (`arXiv:2208.14213v2`, Section III & Appendix A):
Eq. (36), Theorem 1  Eq. (6), Corollary 1 Eq. (8), and radial integration.

## Main declarations

- `Papers.arxiv_2208_14213.point3OfCoords`, `Papers.arxiv_2208_14213.pcpConditionalDistanceCdf`,
  `Papers.arxiv_2208_14213.pcpConditionalDistancePdf`,
  `Papers.arxiv_2208_14213.pcpOriginDistancePdf`: coordinate embedding and 3D PCP conditional and
  origin distance CDF/PDFs.
- `Papers.arxiv_2208_14213.pcpConditionalDistanceCdf_eq_integral_pdf`,
  `Papers.arxiv_2208_14213.hasDerivAt_pcpConditionalDistanceCdf`,
  `Papers.arxiv_2208_14213.pcpConditionalDistancePdf_eq_deriv_cdf`,
  `Papers.arxiv_2208_14213.pcpOriginDistancePdf_eq_deriv_cdf`: Theorem 1 (Eq. (6)) and
  Corollary 1 (Eq. (8)) radial-integral and derivative identities.

## Source correspondence

- `Bio_Nano_SG_Revised.tex` (`arXiv:2208.14213v2`, Section III &
  Appendix A): Eq. (36), Theorem 1 Eq. (6), Corollary 1
  Eq. (8).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2208_14213

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

/-! ### 1. Coordinate embedding into `Point3` and orthogonal invariance -/

/-- Construct a vector `(z₁, z₂, z₃)` in `Point3 = EuclideanSpace ℝ (Fin 3)`. -/
def point3OfCoords (z₁ z₂ z₃ : ℝ) : Point3 := WithLp.toLp 2 ![z₁, z₂, z₃]

/-- Unfolding lemma for `point3OfCoords`. -/
theorem point3OfCoords_def (z₁ z₂ z₃ : ℝ) :
    point3OfCoords z₁ z₂ z₃ = WithLp.toLp 2 ![z₁, z₂, z₃] := by rfl

@[simp] theorem point3OfCoords_zero (z₁ z₂ z₃ : ℝ) : point3OfCoords z₁ z₂ z₃ 0 = z₁ := by
  rw [point3OfCoords_def]; simp
@[simp] theorem point3OfCoords_one (z₁ z₂ z₃ : ℝ) : point3OfCoords z₁ z₂ z₃ 1 = z₂ := by
  rw [point3OfCoords_def]; simp
@[simp] theorem point3OfCoords_two (z₁ z₂ z₃ : ℝ) : point3OfCoords z₁ z₂ z₃ 2 = z₃ := by
  rw [point3OfCoords_def]; simp

/-- Euclidean norm squared of `point3OfCoords z₁ z₂ z₃`. -/
theorem norm_sq_point3OfCoords (z₁ z₂ z₃ : ℝ) :
    ‖point3OfCoords z₁ z₂ z₃‖ ^ 2 = z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 := by rw [norm_sq_point3]; simp

/-- Norm of `point3OfCoords r 0 0` for `0 ≤ r`. -/
theorem norm_point3OfCoords_fst {r : ℝ} (hr : 0 ≤ r) : ‖point3OfCoords r 0 0‖ = r := by
  have hsq : ‖point3OfCoords r 0 0‖ ^ 2 = r ^ 2 := by rw [norm_sq_point3OfCoords]; ring
  nlinarith [norm_nonneg (point3OfCoords r 0 0)]

private lemma continuous_point3OfCoords_comp {α : Type*} [TopologicalSpace α] {f₁ f₂ f₃ : α → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃) :
    Continuous (fun a ↦ point3OfCoords (f₁ a) (f₂ a) (f₃ a)) := by
  simp only [point3OfCoords_def]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

private def householderEquiv {v : Point3} (hv : v ≠ 0) : Point3 ≃ₗᵢ[ℝ] Point3 :=
  let R (z : Point3) := z - ((2 * inner ℝ v z) / ‖v‖ ^ 2) • v
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have hinv (z : Point3) : R (R z) = z := by
    have hin : inner ℝ v (R z) = -inner ℝ v z := by
      dsimp [R]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp; ring
    dsimp [R]; rw [hin, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
  { toFun := R, invFun := R, left_inv := hinv, right_inv := hinv
    map_add' := fun _ _ ↦ by dsimp [R]; rw [inner_add_right, mul_add, add_div, add_smul]; abel
    map_smul' := fun _ _ ↦ by
      dsimp [R]; simp only [inner_smul_right, smul_sub, smul_smul]; congr 2; ring
    norm_map' := fun z ↦ by
      have hsq : ‖R z‖ ^ 2 = ‖z‖ ^ 2 := by
        dsimp [R]; rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm]; field_simp; ring
      change ‖R z‖ = ‖z‖; nlinarith [norm_nonneg (R z), norm_nonneg z] }

private lemma exists_linearIsometryEquiv_map_fst (x : Point3) :
    ∃ U : Point3 ≃ₗᵢ[ℝ] Point3, U (point3OfCoords ‖x‖ 0 0) = x := by
  let e₀ := point3OfCoords ‖x‖ 0 0; let v := e₀ - x
  by_cases hv : v = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ Point3, sub_eq_zero.1 hv⟩
  · have he₀ : ‖e₀‖ = ‖x‖ := norm_point3OfCoords_fst (norm_nonneg x)
    have hv2 : ‖v‖ ^ 2 = 2 * inner ℝ v e₀ := by
      dsimp [v]
      rw [norm_sub_sq_real, he₀, inner_sub_left, real_inner_self_eq_norm_sq, he₀,
        real_inner_comm x e₀]; ring
    refine ⟨householderEquiv hv, ?_⟩; change e₀ - ((2 * inner ℝ v e₀) / ‖v‖ ^ 2) • v = x
    rw [← hv2, div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hv)), one_smul]; dsimp [v]; abel

/-! ### 2. Conditional distance CDF, probability link, and Eq. (36) -/

/-- Conditional CDF `F_d(y | x) = ℙ(‖x + Y‖ ≤ y | x)` (, Eq. (36)). -/
def pcpConditionalDistanceCdf (fY : Point3 → ℝ) (x : Point3) (y : ℝ) : ℝ :=
  ∫ z in Metric.closedBall (0 : Point3) y, fY (z - x)

/-- Unfolding lemma for `pcpConditionalDistanceCdf`. -/
theorem pcpConditionalDistanceCdf_def (fY : Point3 → ℝ) (x : Point3) (y : ℝ) :
    pcpConditionalDistanceCdf fY x y =
      ∫ z in Metric.closedBall (0 : Point3) y, fY (z - x) := by rfl

/-- For `y ≤ 0`, `pcpConditionalDistanceCdf fY x y = 0`. -/
theorem pcpConditionalDistanceCdf_eq_zero_of_nonpos (fY : Point3 → ℝ) (x : Point3) {y : ℝ}
    (hy : y ≤ 0) : pcpConditionalDistanceCdf fY x y = 0 := by
  rw [pcpConditionalDistanceCdf_def]
  rcases eq_or_lt_of_le hy with rfl | _ <;> simp [Metric.closedBall_zero, *]

@[simp] theorem pcpConditionalDistanceCdf_zero_right (fY : Point3 → ℝ) (x : Point3) :
    pcpConditionalDistanceCdf fY x 0 = 0 := pcpConditionalDistanceCdf_eq_zero_of_nonpos fY x le_rfl

/-- `pcpConditionalDistanceCdf fY x y ≥ 0` whenever `0 ≤ fY`. -/
theorem pcpConditionalDistanceCdf_nonneg {fY : Point3 → ℝ} (hfY : ∀ v, 0 ≤ fY v)
    (x : Point3) (y : ℝ) : 0 ≤ pcpConditionalDistanceCdf fY x y :=
  setIntegral_nonneg measurableSet_closedBall fun z _ ↦ hfY (z - x)

/-- `pcpConditionalDistanceCdf fY x y ≤ 1` when `0 ≤ fY` and `∫ v : Point3, fY v = 1`. -/
theorem pcpConditionalDistanceCdf_le_one {fY : Point3 → ℝ} (hfY : ∀ v, 0 ≤ fY v)
    (hint : ∫ v : Point3, fY v = 1) (x : Point3) (y : ℝ) :
    pcpConditionalDistanceCdf fY x y ≤ 1 := by
  rw [pcpConditionalDistanceCdf_def]
  calc ∫ z in Metric.closedBall (0 : Point3) y, fY (z - x)
      ≤ ∫ z : Point3, fY (z - x) := setIntegral_le_integral
        ((integrable_of_integral_eq_one hint).comp_sub_right x) (Eventually.of_forall fun _ ↦ hfY _)
    _ = 1 := (integral_sub_right_eq_self fY x).trans hint

/-- **Appendix A, step `(a)`**: under rotational invariance of `fY`,
`pcpConditionalDistanceCdf fY x y` depends on `x` solely through `‖x‖`. -/
theorem pcpConditionalDistanceCdf_eq_norm {fY : Point3 → ℝ} (hfY : IsRotationallyInvariantPdf fY)
    (x : Point3) (y : ℝ) :
    pcpConditionalDistanceCdf fY x y =
      pcpConditionalDistanceCdf fY (point3OfCoords ‖x‖ 0 0) y := by
  obtain ⟨U, hUx⟩ := exists_linearIsometryEquiv_map_fst x
  have hpre : U ⁻¹' Metric.closedBall (0 : Point3) y = Metric.closedBall (0 : Point3) y := by
    ext z; simp [Metric.mem_closedBall, dist_zero_right]
  rw [pcpConditionalDistanceCdf_def, pcpConditionalDistanceCdf_def,
    ← U.measurePreserving.setIntegral_preimage_emb U.toHomeomorph.measurableEmbedding
      (fun z ↦ fY (z - x)) (Metric.closedBall (0 : Point3) y), hpre]
  refine setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
  rw [isRotationallyInvariantPdf_def] at hfY
  exact hfY _ _ (by rw [← U.norm_map (z - point3OfCoords ‖x‖ 0 0), map_sub, hUx])

private lemma ball_ae_closedBall (x : Point3) (y : ℝ) :
    Metric.ball x y =ᵐ[volume] Metric.closedBall x y :=
  ae_iff.2 (measure_mono_null (fun v hv ↦ by
    simp only [mem_ofPred_eq, Metric.mem_ball, Metric.mem_closedBall, Metric.mem_sphere] at hv ⊢
    by_contra hne; exact hv ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hne⟩)
    (Measure.addHaar_sphere volume x y))

/-- Exact probability link `ℙ(‖x + Y‖ ≤ y) = pcpConditionalDistanceCdf fY x y`. -/
theorem pcpConditionalDistanceCdf_eq_prob_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → Point3} {fY : Point3 → ℝ} (hY : Measurable Y)
    (hfY_meas : Measurable fY) (hfY_nonneg : ∀ v, 0 ≤ fY v)
    (hmap : P.map Y = volume.withDensity (fun v ↦ ENNReal.ofReal (fY v)))
    (x : Point3) (y : ℝ) : P.real {ω | ‖x + Y ω‖ ≤ y} = pcpConditionalDistanceCdf fY x y := by
  have hint : IntegrableOn fY (Metric.closedBall (-x) y) := ⟨hfY_meas.aestronglyMeasurable, by
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hfY_nonneg _)] using
      (by rw [← withDensity_apply _ measurableSet_closedBall, ← hmap,
        Measure.map_apply hY measurableSet_closedBall]; exact measure_lt_top P _ :
        ∫⁻ v in Metric.closedBall (-x) y, ENNReal.ofReal (fY v) < ⊤)⟩
  rw [show {ω | ‖x + Y ω‖ ≤ y} = Y ⁻¹' Metric.closedBall (-x) y by
      ext ω; simp [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm],
    Measure.real_def, ← Measure.map_apply hY measurableSet_closedBall, hmap,
    withDensity_apply _ measurableSet_closedBall, ← integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_closedBall fun v _ ↦ hfY_nonneg v) hint.1,
    ← integral_indicator measurableSet_closedBall, ← integral_sub_right_eq_self _ x,
    pcpConditionalDistanceCdf_def, ← integral_indicator measurableSet_closedBall]
  congr 1; ext z; simp [Set.indicator, Metric.mem_closedBall, dist_eq_norm]

/-- Strict inequality probability link `ℙ(‖x + Y‖ < y) = pcpConditionalDistanceCdf fY x y`. -/
theorem pcpConditionalDistanceCdf_eq_prob_add_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → Point3} {fY : Point3 → ℝ} (hY : Measurable Y)
    (hfY_meas : Measurable fY) (hfY_nonneg : ∀ v, 0 ≤ fY v)
    (hmap : P.map Y = volume.withDensity (fun v ↦ ENNReal.ofReal (fY v)))
    (x : Point3) (y : ℝ) : P.real {ω | ‖x + Y ω‖ < y} = pcpConditionalDistanceCdf fY x y := by
  rw [← pcpConditionalDistanceCdf_eq_prob_add hY hfY_meas hfY_nonneg hmap x y,
    show {ω | ‖x + Y ω‖ < y} = Y ⁻¹' Metric.ball (-x) y by
      ext ω; simp [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm],
    show {ω | ‖x + Y ω‖ ≤ y} = Y ⁻¹' Metric.closedBall (-x) y by
      ext ω; simp [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm],
    Measure.real_def, Measure.real_def, ← Measure.map_apply hY measurableSet_ball,
    ← Measure.map_apply hY measurableSet_closedBall, hmap, withDensity_apply _ measurableSet_ball,
    withDensity_apply _ measurableSet_closedBall, setLIntegral_congr (ball_ae_closedBall (-x) y)]

private abbrev disk2 (a : ℝ) : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 < a ^ 2}
private lemma measurableSet_disk2 (a : ℝ) : MeasurableSet (disk2 a) :=
  measurableSet_lt (by fun_prop) measurable_const
private lemma disk2_zero : disk2 0 = ∅ := by
  ext z; simp [disk2, not_lt.2 (add_nonneg (sq_nonneg z.1) (sq_nonneg z.2))]
private lemma mem_Ioo_sqrt_iff {c w : ℝ} (hc : 0 < c) :
    w ^ 2 < c ↔ w ∈ Ioo (-Real.sqrt c) (Real.sqrt c) := by
  rw [mem_Ioo, ← abs_lt, ← sq_lt_sq₀ (abs_nonneg w) (Real.sqrt_nonneg c),
    sq_abs, Real.sq_sqrt hc.le]
private lemma intervalIntegral_eq_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma integral_indicator_slice_Ioo {α : Type*} (S : Set (α × ℝ)) (A : Set α)
    (l u : α → ℝ) (hlu : ∀ a ∈ A, l a ≤ u a)
    (hmem : ∀ a ∈ A, ∀ w : ℝ, (a, w) ∈ S ↔ w ∈ Ioo (l a) (u a))
    (hout : ∀ a ∉ A, ∀ w : ℝ, (a, w) ∉ S) (g : α × ℝ → ℝ) (a : α) :
    (∫ w : ℝ, S.indicator g (a, w)) = A.indicator (fun x ↦ ∫ w in l x..u x, g (x, w)) a := by
  by_cases ha : a ∈ A
  · have hcongr (w : ℝ) : S.indicator g (a, w) = (Ioo (l a) (u a)).indicator (fun w ↦ g (a, w))
        w := by by_cases hw : w ∈ Ioo (l a) (u a) <;> simp [Set.indicator, hw, hmem a ha w]
    simp_rw [hcongr]; rw [integral_indicator measurableSet_Ioo,
      ← intervalIntegral_eq_Ioo (hlu a ha), indicator_of_mem ha]
  · simp [indicator_of_notMem (hout a ha _) _, ha]

private lemma setIntegral_disk_eq_intervalIntegral {a : ℝ} (ha : 0 ≤ a) {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F (disk2 a)) : ∫ u in disk2 a, F u = ∫ z₁ in (-a)..a,
      ∫ z₂ in (-Real.sqrt (a ^ 2 - z₁ ^ 2))..(Real.sqrt (a ^ 2 - z₁ ^ 2)), F (z₁, z₂) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [disk2_zero]; simp
  have houter := integral_indicator_slice_Ioo (disk2 a) (Ioo (-a) a)
    (fun x ↦ -Real.sqrt (a ^ 2 - x ^ 2)) (fun x ↦ Real.sqrt (a ^ 2 - x ^ 2))
    (fun x _ ↦ by linarith [Real.sqrt_nonneg (a ^ 2 - x ^ 2)])
    (fun x hx w ↦ by
      have hx2 : 0 < a ^ 2 - x ^ 2 := by have := abs_lt.2 hx; nlinarith [sq_abs x, abs_nonneg x]
      simpa only [disk2, mem_ofPred_eq, lt_sub_iff_add_lt'] using mem_Ioo_sqrt_iff hx2)
    (fun x hx w (h : x ^ 2 + w ^ 2 < a ^ 2) ↦
      hx (abs_lt.1 ((sq_lt_sq.1 (by nlinarith [sq_nonneg w])).trans_eq (abs_of_pos ha_pos)))) F
  rw [← integral_indicator (measurableSet_disk2 a), Measure.volume_eq_prod, integral_prod _
    (by rw [← Measure.volume_eq_prod]; exact hF.integrable_indicator (measurableSet_disk2 a))]
  simp_rw [houter]
  rw [integral_indicator measurableSet_Ioo, ← intervalIntegral_eq_Ioo (by linarith)]

private lemma pcpConditionalDistanceCdf_eq_disk_and_integrable {fY : Point3 → ℝ}
    (hfY : Continuous fY) (x₁ x₂ x₃ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    pcpConditionalDistanceCdf fY (point3OfCoords x₁ x₂ x₃) y = ∫ z in disk2 y,
      ∫ z₃ in (-Real.sqrt (y ^ 2 - z.1 ^ 2 - z.2 ^ 2))..(Real.sqrt (y ^ 2 - z.1 ^ 2 - z.2 ^ 2)),
        fY (point3OfCoords (z.1 - x₁) (z.2 - x₂) (z₃ - x₃)) ∧
      IntegrableOn (fun z : ℝ × ℝ ↦ ∫ z₃ in (-Real.sqrt (y ^ 2 - z.1 ^ 2 - z.2 ^ 2))..
        (Real.sqrt (y ^ 2 - z.1 ^ 2 - z.2 ^ 2)),
        fY (point3OfCoords (z.1 - x₁) (z.2 - x₂) (z₃ - x₃))) (disk2 y) := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [disk2_zero]; simp [IntegrableOn]
  let e : (ℝ × ℝ) × ℝ ≃ᵐ Point3 := (MeasurableEquiv.prodAssoc.trans
    TauCeti.finThreeArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have hmp : MeasurePreserving e volume volume := ((PiLp.volume_preserving_toLp (Fin 3)).comp
    (TauCeti.measurePreserving_finThreeArrow volume).symm).comp
    ⟨MeasurableEquiv.prodAssoc.measurable, by simp [Measure.volume_eq_prod, Measure.prodAssoc_prod]⟩
  have happly (p : (ℝ × ℝ) × ℝ) : e p = point3OfCoords p.1.1 p.1.2 p.2 := by
    ext i; simp [e, point3OfCoords, MeasurableEquiv.prodAssoc, TauCeti.finThreeArrow_symm_apply]
  let B3 : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 < y ^ 2}
  let g (p : (ℝ × ℝ) × ℝ) := fY (point3OfCoords (p.1.1 - x₁) (p.1.2 - x₂) (p.2 - x₃))
  have hB3_meas : MeasurableSet B3 := measurableSet_lt (by fun_prop) measurable_const
  have hB3_int : Integrable (B3.indicator g) (volume.prod volume) := by
    have hb {t : ℝ} (ht : t ^ 2 < y ^ 2) : t ∈ Icc (-y) y :=
      abs_le.1 ((sq_lt_sq.1 ht).le.trans_eq (abs_of_pos hy_pos))
    have hsub : B3 ⊆ (Icc (-y) y ×ˢ Icc (-y) y) ×ˢ Icc (-y) y := fun p (hp : _ < y ^ 2) ↦
      ⟨⟨hb (by nlinarith [sq_nonneg p.1.2, sq_nonneg p.2]),
        hb (by nlinarith [sq_nonneg p.1.1, sq_nonneg p.2])⟩,
        hb (by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2])⟩
    rw [← Measure.volume_eq_prod]
    exact (((hfY.comp (continuous_point3OfCoords_comp (by fun_prop) (by fun_prop)
      (by fun_prop))).continuousOn.integrableOn_compact ((isCompact_Icc.prod
      isCompact_Icc).prod isCompact_Icc)).mono_set hsub).integrable_indicator hB3_meas
  have hslice := integral_indicator_slice_Ioo B3 (disk2 y)
    (fun z ↦ -Real.sqrt (y ^ 2 - z.1 ^ 2 - z.2 ^ 2))
    (fun z ↦ Real.sqrt (y ^ 2 - z.1 ^ 2 - z.2 ^ 2))
    (fun z _ ↦ by linarith [Real.sqrt_nonneg (y ^ 2 - z.1 ^ 2 - z.2 ^ 2)])
    (fun z (hz : z.1 ^ 2 + z.2 ^ 2 < y ^ 2) _ ↦ by
      simpa only [B3, mem_ofPred_eq, lt_sub_iff_add_lt', ← add_assoc] using
        mem_Ioo_sqrt_iff (by linarith : 0 < y ^ 2 - z.1 ^ 2 - z.2 ^ 2))
    (fun z hz z₃ (h : z.1 ^ 2 + z.2 ^ 2 + z₃ ^ 2 < y ^ 2) ↦
      hz (show z.1 ^ 2 + z.2 ^ 2 < y ^ 2 by nlinarith [sq_nonneg z₃])) g
  have hpre : e ⁻¹' Metric.ball (0 : Point3) y = B3 := by
    ext p; simp only [mem_preimage, Metric.mem_ball, dist_zero_right, happly, B3, mem_ofPred_eq]
    rw [← sq_lt_sq₀ (norm_nonneg _) hy, norm_sq_point3OfCoords]
  refine ⟨?_, (hB3_int.integral_prod_left.integrableOn).congr_fun
    (fun z hz ↦ by dsimp only; rw [hslice z, indicator_of_mem hz]) (measurableSet_disk2 y)⟩
  rw [pcpConditionalDistanceCdf_def, ← setIntegral_congr_set (ball_ae_closedBall 0 y),
    ← hmp.setIntegral_preimage_emb e.measurableEmbedding _ (Metric.ball (0 : Point3) y), hpre,
    show ∫ p in B3, fY (e p - point3OfCoords x₁ x₂ x₃) = ∫ p in B3, g p from
      setIntegral_congr_fun hB3_meas fun p _ ↦ by congr 1; ext i; fin_cases i <;> simp [happly],
    ← integral_indicator hB3_meas, Measure.volume_eq_prod, integral_prod _ hB3_int]
  simp_rw [hslice]; exact integral_indicator (measurableSet_disk2 y)

/-- **Appendix A, Eq. (36)**: Cartesian triple iterated integral representation
of `pcpConditionalDistanceCdf fY (point3OfCoords x₁ x₂ x₃) y` for continuous `fY` and `y ≥ 0`. -/
theorem pcpConditionalDistanceCdf_eq_tripleIntegral {fY : Point3 → ℝ} (hfY : Continuous fY)
    (x₁ x₂ x₃ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    pcpConditionalDistanceCdf fY (point3OfCoords x₁ x₂ x₃) y = ∫ z₁ in (-y)..y,
      ∫ z₂ in (-Real.sqrt (y ^ 2 - z₁ ^ 2))..(Real.sqrt (y ^ 2 - z₁ ^ 2)),
        ∫ z₃ in (-Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2))..(Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2)),
          fY (point3OfCoords (z₁ - x₁) (z₂ - x₂) (z₃ - x₃)) :=
  let ⟨heq, hint⟩ := pcpConditionalDistanceCdf_eq_disk_and_integrable hfY x₁ x₂ x₃ hy
  heq.trans (setIntegral_disk_eq_intervalIntegral hy hint)

/-! ### 3. General 3D PCP conditional distance PDF and Theorem 1 Eq. (6) -/

/-- General 3D PCP conditional distance PDF `f_d(y | r)` (, Eq. (6)) at
radius `y ≥ 0` conditioned on parent distance `r = ‖x‖`. -/
def pcpConditionalDistancePdf (fY : Point3 → ℝ) (r y : ℝ) : ℝ :=
  ∫ z₁ in (-y)..y, ∫ z₂ in (-Real.sqrt (y ^ 2 - z₁ ^ 2))..(Real.sqrt (y ^ 2 - z₁ ^ 2)),
    (y / Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2)) *
      (fY (point3OfCoords (z₁ - r) z₂ (Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2))) +
        fY (point3OfCoords (z₁ - r) z₂ (-Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2))))

/-- Unfolding lemma for `pcpConditionalDistancePdf`. -/
theorem pcpConditionalDistancePdf_def (fY : Point3 → ℝ) (r y : ℝ) :
    pcpConditionalDistancePdf fY r y =
      ∫ z₁ in (-y)..y, ∫ z₂ in (-Real.sqrt (y ^ 2 - z₁ ^ 2))..(Real.sqrt (y ^ 2 - z₁ ^ 2)),
        (y / Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2)) *
          (fY (point3OfCoords (z₁ - r) z₂ (Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2))) +
            fY (point3OfCoords (z₁ - r) z₂ (-Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2)))) := by rfl

@[simp] theorem pcpConditionalDistancePdf_zero_right (fY : Point3 → ℝ) (r : ℝ) :
    pcpConditionalDistancePdf fY r 0 = 0 := by simp [pcpConditionalDistancePdf_def]

/-- Non-negativity of `pcpConditionalDistancePdf fY r y` when `0 ≤ fY` and `0 ≤ y`. -/
theorem pcpConditionalDistancePdf_nonneg {fY : Point3 → ℝ} (hfY : ∀ v, 0 ≤ fY v)
    (r : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ pcpConditionalDistancePdf fY r y := by
  rw [pcpConditionalDistancePdf_def]
  refine intervalIntegral.integral_nonneg (by linarith) fun z₁ _ ↦
    intervalIntegral.integral_nonneg (by linarith [Real.sqrt_nonneg (y ^ 2 - z₁ ^ 2)]) fun z₂ _ ↦
      mul_nonneg (div_nonneg hy (Real.sqrt_nonneg _)) (add_nonneg (hfY _) (hfY _))

/-- Reference-cluster (origin) distance PDF `f_d(y | 0)` for a general 3D PCP (Corollary 1,
Eq. (8)). -/
def pcpOriginDistancePdf (fY : Point3 → ℝ) (y : ℝ) : ℝ := pcpConditionalDistancePdf fY 0 y

/-- Unfolding lemma for `pcpOriginDistancePdf`. -/
theorem pcpOriginDistancePdf_def (fY : Point3 → ℝ) (y : ℝ) :
    pcpOriginDistancePdf fY y = pcpConditionalDistancePdf fY 0 y := by rfl

@[simp] theorem pcpOriginDistancePdf_zero_right (fY : Point3 → ℝ) :
    pcpOriginDistancePdf fY 0 = 0 := by simp [pcpOriginDistancePdf_def]

private lemma integrableOn_Ioo_one_div_sqrt_sq_sub_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : ℝ ↦ (Real.sqrt (a ^ 2 - z ^ 2))⁻¹) (Ioo (-a) a) ∧
      ∫ z in (-a)..a, (Real.sqrt (a ^ 2 - z ^ 2))⁻¹ = π := by
  have hsqrt (z : ℝ) : Real.sqrt (a ^ 2 - z ^ 2) = a * Real.sqrt (1 - (z / a) ^ 2) := by
    rw [show a ^ 2 - z ^ 2 = a ^ 2 * (1 - (z / a) ^ 2) by field_simp [ha.ne'],
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  refine ⟨(((TauCeti.integrable_one_div_sqrt_one_sub_sq.comp_div ha.ne').const_mul a⁻¹).congr
    (ae_of_all _ fun z ↦ by dsimp only; rw [hsqrt z, one_div, mul_inv])).integrableOn, ?_⟩
  have hcomp := intervalIntegral.integral_comp_div (f := fun u : ℝ ↦ 1 / Real.sqrt (1 - u ^ 2))
    ha.ne' (a := -a) (b := a)
  rw [neg_div, div_self ha.ne', smul_eq_mul, TauCeti.integral_one_div_sqrt_one_sub_sq,
    Real.arcsin_one, Real.arcsin_neg, Real.arcsin_one] at hcomp
  rw [show ∫ z in (-a)..a, (Real.sqrt (a ^ 2 - z ^ 2))⁻¹ =
      a⁻¹ * ∫ z in (-a)..a, 1 / Real.sqrt (1 - (z / a) ^ 2) by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ ↦ by rw [hsqrt z, one_div, mul_inv], hcomp]
  field_simp [ha.ne']; ring

/-- Semicircular arcsine integral `∫_{-a}^{a} (a² - z²)⁻¹/² dz = π` for `a > 0`. -/
theorem integral_one_div_sqrt_sq_sub_sq {a : ℝ} (ha : 0 < a) :
    ∫ z in (-a)..a, (Real.sqrt (a ^ 2 - z ^ 2))⁻¹ = π :=
  (integrableOn_Ioo_one_div_sqrt_sq_sub_sq ha).2

private def hemisphereSum (fY : Point3 → ℝ) (r t z₁ z₂ : ℝ) : ℝ :=
  fY (point3OfCoords (z₁ - r) z₂ (Real.sqrt (t ^ 2 - z₁ ^ 2 - z₂ ^ 2))) +
    fY (point3OfCoords (z₁ - r) z₂ (-Real.sqrt (t ^ 2 - z₁ ^ 2 - z₂ ^ 2)))

private lemma continuous_hemisphereSum {α : Type*} [TopologicalSpace α] {fY : Point3 → ℝ}
    (hfY : Continuous fY) (r : ℝ) {ft f₁ f₂ : α → ℝ} (ht : Continuous ft)
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun a ↦ hemisphereSum fY r (ft a) (f₁ a) (f₂ a)) :=
  (hfY.comp (continuous_point3OfCoords_comp (by fun_prop) h₂ (by fun_prop))).add
    (hfY.comp (continuous_point3OfCoords_comp (by fun_prop) h₂ (by fun_prop)))

/-- Unit-disk rescaling `(z₁, z₂) = (y u₁, y u₂)` of `pcpConditionalDistancePdf` for `0 < y`. -/
theorem pcpConditionalDistancePdf_eq_unitDisk (fY : Point3 → ℝ) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    pcpConditionalDistancePdf fY r y =
      y ^ 2 * ∫ u₁ in (-1 : ℝ)..1,
        ∫ u₂ in (-Real.sqrt (1 - u₁ ^ 2))..(Real.sqrt (1 - u₁ ^ 2)),
          (1 / Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2)) *
            (fY (point3OfCoords (y * u₁ - r) (y * u₂) (y * Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2))) +
              fY (point3OfCoords (y * u₁ - r) (y * u₂)
                (-(y * Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2))))) := by
  have hsc {a b : ℝ} (φ : ℝ → ℝ) : ∫ t in (y * a)..(y * b), φ t = y * ∫ u in a..b, φ (y * u) := by
    have h := intervalIntegral.integral_comp_mul_left φ hy.ne' (a := a) (b := b)
    rw [smul_eq_mul] at h; rw [h, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]
  have hrt (s : ℝ) : Real.sqrt (y ^ 2 * s) = y * Real.sqrt s := by
    rw [Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]
  have h1 := hsc (a := (-1 : ℝ)) (b := 1) fun z₁ ↦
    ∫ z₂ in (-Real.sqrt (y ^ 2 - z₁ ^ 2))..(Real.sqrt (y ^ 2 - z₁ ^ 2)),
      (y / Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2)) * hemisphereSum fY r y z₁ z₂
  rw [mul_neg, mul_one] at h1; rw [pcpConditionalDistancePdf_def]
  change ∫ z₁ in (-y)..y, ∫ z₂ in (-Real.sqrt (y ^ 2 - z₁ ^ 2))..(Real.sqrt (y ^ 2 - z₁ ^ 2)),
    (y / Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2)) * hemisphereSum fY r y z₁ z₂ = _
  rw [h1]; conv_rhs => rw [sq, mul_assoc]
  congr 1; rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr
    fun u₁ _ ↦ ?_
  have h2 := hsc (a := -Real.sqrt (1 - u₁ ^ 2)) (b := Real.sqrt (1 - u₁ ^ 2)) fun z₂ ↦
    (y / Real.sqrt (y ^ 2 - (y * u₁) ^ 2 - z₂ ^ 2)) * hemisphereSum fY r y (y * u₁) z₂
  have hrt1 : Real.sqrt (y ^ 2 - (y * u₁) ^ 2) = y * Real.sqrt (1 - u₁ ^ 2) := by
    rw [show y ^ 2 - (y * u₁) ^ 2 = y ^ 2 * (1 - u₁ ^ 2) by ring, hrt]
  rw [mul_neg] at h2
  change ∫ z₂ in (-Real.sqrt (y ^ 2 - (y * u₁) ^ 2))..(Real.sqrt (y ^ 2 - (y * u₁) ^ 2)),
    (y / Real.sqrt (y ^ 2 - (y * u₁) ^ 2 - z₂ ^ 2)) * hemisphereSum fY r y (y * u₁) z₂ = _
  rw [hrt1, h2]; congr 1; refine intervalIntegral.integral_congr fun u₂ _ ↦ ?_
  rw [hemisphereSum, show y ^ 2 - (y * u₁) ^ 2 - (y * u₂) ^ 2 = y ^ 2 * (1 - u₁ ^ 2 - u₂ ^ 2) by
    ring, hrt]
  by_cases hs : Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2) = 0
  · simp [hs]
  · field_simp [hy.ne', hs]

private lemma lintegral_disk_div_sqrt {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ z in disk2 a, ENNReal.ofReal (a / Real.sqrt (a ^ 2 - z.1 ^ 2 - z.2 ^ 2)) =
      ENNReal.ofReal (2 * π * a ^ 2) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [disk2_zero]; simp
  let k (z : ℝ × ℝ) := a / Real.sqrt (a ^ 2 - z.1 ^ 2 - z.2 ^ 2)
  have hinner (z₁ : ℝ) : (∫⁻ z₂ : ℝ, (disk2 a).indicator (fun z ↦ ENNReal.ofReal (k z))
      (z₁, z₂)) = (Ioo (-a) a).indicator (fun _ ↦ ENNReal.ofReal (a * π)) z₁ := by
    by_cases hz₁ : z₁ ∈ Ioo (-a) a
    · have hb_sq : 0 < a ^ 2 - z₁ ^ 2 := by
        have := abs_lt.2 hz₁; nlinarith [sq_abs z₁, abs_nonneg z₁]
      let b := Real.sqrt (a ^ 2 - z₁ ^ 2)
      obtain ⟨hint_b, heq_b⟩ := integrableOn_Ioo_one_div_sqrt_sq_sub_sq (Real.sqrt_pos.2 hb_sq)
      have hcongr (z₂ : ℝ) : (disk2 a).indicator (fun z ↦ ENNReal.ofReal (k z)) (z₁, z₂) =
          (Ioo (-b) b).indicator (fun w ↦ ENNReal.ofReal (a * (Real.sqrt (b ^ 2 - w ^ 2))⁻¹))
            z₂ := by
        have hmem : (z₁, z₂) ∈ disk2 a ↔ z₂ ∈ Ioo (-b) b := by
          simpa only [disk2, mem_ofPred_eq, b, lt_sub_iff_add_lt'] using mem_Ioo_sqrt_iff hb_sq
        have hsq_b : b ^ 2 = a ^ 2 - z₁ ^ 2 := Real.sq_sqrt hb_sq.le
        by_cases hz₂ : z₂ ∈ Ioo (-b) b <;>
          simp [Set.indicator, hz₂, hmem, k, hsq_b, sub_sub, div_eq_mul_inv]
      rw [lintegral_congr hcongr, lintegral_indicator measurableSet_Ioo,
        ← ofReal_integral_eq_lintegral_ofReal (hint_b.const_mul a)
          (ae_of_all _ fun _ ↦ mul_nonneg ha (inv_nonneg.2 (Real.sqrt_nonneg _))),
        integral_const_mul, ← intervalIntegral_eq_Ioo (neg_le_self (Real.sqrt_nonneg _)), heq_b,
        indicator_of_mem hz₁]
    · have h0 (z₂ : ℝ) : (disk2 a).indicator (fun z ↦ ENNReal.ofReal (k z)) (z₁, z₂) = 0 :=
        indicator_of_notMem (fun (h : z₁ ^ 2 + z₂ ^ 2 < a ^ 2) ↦ hz₁ (abs_lt.1 ((sq_lt_sq.1
          (by nlinarith [sq_nonneg z₂])).trans_eq (abs_of_pos ha_pos)))) _
      simp [h0, hz₁]
  change ∫⁻ z in disk2 a, ENNReal.ofReal (k z) = _
  rw [← lintegral_indicator (measurableSet_disk2 a), Measure.volume_eq_prod, lintegral_prod _
    (Measurable.indicator (by fun_prop) (measurableSet_disk2 a)).aemeasurable]
  simp_rw [hinner]; rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma integrableOn_disk_div_sqrt {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun z : ℝ × ℝ ↦ a / Real.sqrt (a ^ 2 - z.1 ^ 2 - z.2 ^ 2)) (disk2 a) :=
  ⟨(by fun_prop : Measurable fun z : ℝ × ℝ ↦
    a / Real.sqrt (a ^ 2 - z.1 ^ 2 - z.2 ^ 2)).aestronglyMeasurable.restrict, by
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (div_nonneg ha (Real.sqrt_nonneg _))] using
      (by rw [lintegral_disk_div_sqrt ha]; exact ENNReal.ofReal_lt_top :
        ∫⁻ z in disk2 a, ENNReal.ofReal _ < ⊤)⟩

private lemma exists_bound_hemisphereSum {fY : Point3 → ℝ} (hfY : Continuous fY) (r R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ⦃z₁ z₂ t : ℝ⦄, 0 ≤ t → t ≤ R → z₁ ^ 2 + z₂ ^ 2 ≤ t ^ 2 →
      ‖hemisphereSum fY r t z₁ z₂‖ ≤ 2 * M := by
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (-point3OfCoords r 0 0) R).exists_bound_of_continuousOn hfY.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun z₁ z₂ t ht0 htR hsq ↦ ?_⟩
  have hmem (s : ℝ) (hs : s ^ 2 = t ^ 2 - z₁ ^ 2 - z₂ ^ 2) :
      point3OfCoords (z₁ - r) z₂ s ∈ Metric.closedBall (-point3OfCoords r 0 0) R := by
    have hv : point3OfCoords (z₁ - r) z₂ s + point3OfCoords r 0 0 = point3OfCoords z₁ z₂ s := by
      ext i; fin_cases i <;> simp
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, hv,
      ← sq_le_sq₀ (norm_nonneg _) (ht0.trans htR), norm_sq_point3OfCoords,
      show z₁ ^ 2 + z₂ ^ 2 + s ^ 2 = t ^ 2 by linarith]; nlinarith
  have hs2 := Real.sq_sqrt (by linarith : 0 ≤ t ^ 2 - z₁ ^ 2 - z₂ ^ 2)
  exact (norm_add_le _ _).trans (by linarith [(hM₀ _ (hmem _ hs2)).trans (le_max_left M₀ 0),
    (hM₀ _ (hmem _ ((neg_sq _).trans hs2))).trans (le_max_left M₀ 0)])

/-- Continuity of `pcpConditionalDistancePdf fY r` on `[0, ∞)` when `fY : Point3 → ℝ` is
continuous, proved via Dominated Convergence on the unit disk. -/
theorem continuousOn_pcpConditionalDistancePdf {fY : Point3 → ℝ} (hfY : Continuous fY) (r : ℝ) :
    ContinuousOn (pcpConditionalDistancePdf fY r) (Ici 0) := by
  let k (u : ℝ × ℝ) := 1 / Real.sqrt (1 - u.1 ^ 2 - u.2 ^ 2)
  let ps (s : ℝ) (p : ℝ × (ℝ × ℝ)) := fY (point3OfCoords (p.1 * p.2.1 - r) (p.1 * p.2.2)
    (s * p.1 * Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2)))
  let Φ (y : ℝ) (u : ℝ × ℝ) := k u * (ps 1 (y, u) + ps (-1) (y, u))
  have hps (s : ℝ) : Continuous (ps s) :=
    hfY.comp (continuous_point3OfCoords_comp (by fun_prop) (by fun_prop) (by fun_prop))
  have hk_int : IntegrableOn k (disk2 1) := by
    simpa only [disk2, one_pow] using integrableOn_disk_div_sqrt zero_le_one
  have hΦ_meas (y : ℝ) : Measurable (Φ y) := (by fun_prop : Measurable k).mul
    (((hps 1).comp (continuous_const.prodMk continuous_id)).measurable.add
      ((hps (-1)).comp (continuous_const.prodMk continuous_id)).measurable)
  have hbound (R : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Icc 0 R, ∀ u ∈ disk2 1, ‖Φ y u‖ ≤ (2 * M) * k u := by
    obtain ⟨M, hM0, hM⟩ := exists_bound_hemisphereSum hfY r R
    refine ⟨M, hM0, fun y hy u (hu : u.1 ^ 2 + u.2 ^ 2 < 1 ^ 2) ↦ ?_⟩
    have hsq : Real.sqrt (y ^ 2 - (y * u.1) ^ 2 - (y * u.2) ^ 2) =
        y * Real.sqrt (1 - u.1 ^ 2 - u.2 ^ 2) := by
      rw [show y ^ 2 - (y * u.1) ^ 2 - (y * u.2) ^ 2 = y ^ 2 * (1 - u.1 ^ 2 - u.2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.1]
    have hle := hM hy.1 hy.2 (show (y * u.1) ^ 2 + (y * u.2) ^ 2 ≤ y ^ 2 by nlinarith [sq_nonneg y])
    have hk_nn : 0 ≤ k u := div_nonneg zero_le_one (Real.sqrt_nonneg _)
    rw [show Φ y u = k u * hemisphereSum fY r y (y * u.1) (y * u.2) by
        simp [Φ, ps, hemisphereSum, hsq], norm_mul, Real.norm_of_nonneg hk_nn, mul_comm (2 * M)]
    exact mul_le_mul_of_nonneg_left hle hk_nn
  have hpdf_eq (y : ℝ) (hy : y ∈ Ici (0 : ℝ)) :
      pcpConditionalDistancePdf fY r y = y ^ 2 * ∫ u in disk2 1, Φ y u := by
    rcases eq_or_lt_of_le (mem_Ici.1 hy) with rfl | hy_pos
    · simp
    · obtain ⟨M, _, hM⟩ := hbound y
      have hint_D : IntegrableOn (Φ y) (disk2 1) := (hk_int.const_mul (2 * M)).mono'
        (hΦ_meas y).aestronglyMeasurable.restrict (ae_restrict_of_forall_mem (measurableSet_disk2 1)
          fun u hu ↦ hM y ⟨hy_pos.le, le_rfl⟩ u hu)
      have hdisk := setIntegral_disk_eq_intervalIntegral zero_le_one hint_D
      simp only [one_pow] at hdisk; rw [pcpConditionalDistancePdf_eq_unitDisk fY r hy_pos]
      simpa only [Φ, ps, k, disk2, one_mul, neg_one_mul, neg_mul] using
        congr_arg (HMul.hMul (y ^ 2)) hdisk.symm
  intro y₀ hy₀; obtain ⟨M, _, hM⟩ := hbound (y₀ + 1)
  have hlim_int : Tendsto (fun y ↦ ∫ u in disk2 1, Φ y u) (𝓝[Ici 0] y₀)
      (𝓝 (∫ u in disk2 1, Φ y₀ u)) :=
    tendsto_integral_filter_of_dominated_convergence (fun u ↦ (2 * M) * k u)
      (Eventually.of_forall fun y ↦ (hΦ_meas y).aestronglyMeasurable.restrict)
      (Eventually.mono (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith [mem_Ici.1 hy₀])))
        fun y hy ↦ ae_restrict_of_forall_mem (measurableSet_disk2 1)
          fun u hu ↦ hM y ⟨hy.1, hy.2.le⟩ u hu)
      (hk_int.const_mul (2 * M)) (Eventually.of_forall fun u ↦ (continuous_const.mul
        (((hps 1).comp (continuous_id.prodMk continuous_const)).add
          ((hps (-1)).comp (continuous_id.prodMk continuous_const)))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
  have hlim := (((continuous_pow 2).continuousAt.tendsto (x := y₀)).mono_left
    nhdsWithin_le_nhds).mul hlim_int
  rw [← hpdf_eq y₀ hy₀] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hpdf_eq y hy).symm)

private lemma intervalIntegral_eq_hemisphere {g : ℝ → ℝ} (hg : Continuous g) {ρ y : ℝ}
    (hρ0 : 0 ≤ ρ) (hρy : ρ < y) :
    ∫ z₃ in (-Real.sqrt (y ^ 2 - ρ ^ 2))..(Real.sqrt (y ^ 2 - ρ ^ 2)), g z₃ =
      ∫ t in ρ..y, (t / Real.sqrt (t ^ 2 - ρ ^ 2)) *
        (g (Real.sqrt (t ^ 2 - ρ ^ 2)) + g (-Real.sqrt (t ^ 2 - ρ ^ 2))) := by
  let b := Real.sqrt (y ^ 2 - ρ ^ 2); let φ (t : ℝ) := Real.sqrt (t ^ 2 - ρ ^ 2)
  let φ' (t : ℝ) := t / φ t
  have hφ_deriv t (ht : t ∈ Ioo (min ρ y) (max ρ y)) : HasDerivAt φ (φ' t) t := by
    rw [min_eq_left hρy.le, max_eq_right hρy.le] at ht
    have hp : 0 < t ^ 2 - ρ ^ 2 := by nlinarith [ht.1]
    refine ((((hasDerivAt_id t).pow 2).sub_const _).sqrt hp.ne').congr_deriv ?_
    dsimp [φ', φ]; field_simp [(Real.sqrt_pos.2 hp).ne']
  have hφ'_nn t (ht : t ∈ Ioo (min ρ y) (max ρ y)) : 0 ≤ φ' t := by
    rw [min_eq_left hρy.le, max_eq_right hρy.le] at ht
    exact div_nonneg (hρ0.trans ht.1.le) (Real.sqrt_nonneg _)
  have hhalf (G : ℝ → ℝ) (hG : Continuous G) :
      (∫ t in ρ..y, (G ∘ φ) t * φ' t = ∫ u in (0 : ℝ)..b, G u) ∧
        IntervalIntegrable (fun t ↦ (G ∘ φ) t * φ' t) volume ρ y := by
    have hφρ : φ ρ = 0 := by simp [φ]
    have h1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (by fun_prop) hφ_deriv
      hφ'_nn (g := G)
    exact ⟨by rwa [hφρ] at h1, (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (by fun_prop) hφ_deriv hφ'_nn (g := G)).2 (by rw [hφρ]; exact hG.intervalIntegrable 0 b)⟩
  obtain ⟨hup, hup_int⟩ := hhalf g hg
  obtain ⟨hdn0, hdn_int⟩ := hhalf (fun u ↦ g (-u)) (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hg.intervalIntegrable (-b) 0) (hg.intervalIntegrable 0 b),
    ← (by rw [hdn0, intervalIntegral.integral_comp_neg, neg_zero] :
      ∫ t in ρ..y, ((fun u ↦ g (-u)) ∘ φ) t * φ' t = ∫ u in (-b)..0, g u),
    ← hup, ← intervalIntegral.integral_add hdn_int hup_int]
  exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [φ', φ, Function.comp_def]; ring

private lemma integrableOn_cone_div_sqrt (y : ℝ) :
    IntegrableOn (fun p : ℝ × (ℝ × ℝ) ↦ p.1 / Real.sqrt (p.1 ^ 2 - p.2.1 ^ 2 - p.2.2 ^ 2))
      {p : ℝ × (ℝ × ℝ) | p.1 ∈ Ioo 0 y ∧ p.2 ∈ disk2 p.1} := by
  let K : Set (ℝ × (ℝ × ℝ)) := {p | p.1 ∈ Ioo 0 y ∧ p.2 ∈ disk2 p.1}
  let k₃ (p : ℝ × (ℝ × ℝ)) := p.1 / Real.sqrt (p.1 ^ 2 - p.2.1 ^ 2 - p.2.2 ^ 2)
  have hK_meas : MeasurableSet K := (measurableSet_Ioo.preimage measurable_fst).inter
    (measurableSet_lt (by fun_prop : Measurable fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 ^ 2 + p.2.2 ^ 2)
      (by fun_prop : Measurable fun p : ℝ × (ℝ × ℝ) ↦ p.1 ^ 2))
  have hslice (t : ℝ) : (∫⁻ z : ℝ × ℝ, K.indicator (fun q ↦ ENNReal.ofReal (k₃ q)) (t, z)) ≤
      (Ioo 0 y).indicator (fun _ ↦ ENNReal.ofReal (2 * π * y ^ 2)) t := by
    by_cases ht : t ∈ Ioo 0 y
    · have hcongr (z : ℝ × ℝ) : K.indicator (fun q ↦ ENNReal.ofReal (k₃ q)) (t, z) =
          (disk2 t).indicator (fun z ↦ ENNReal.ofReal (t / Real.sqrt (t ^ 2 - z.1 ^ 2 - z.2 ^ 2)))
            z := by
        by_cases hz : z.1 ^ 2 + z.2 ^ 2 < t ^ 2 <;>
          simp [Set.indicator, K, mem_Ioo.1 ht, hz, k₃, disk2]
      simp_rw [hcongr]; rw [lintegral_indicator (measurableSet_disk2 t),
        lintegral_disk_div_sqrt ht.1.le, indicator_of_mem ht]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le 2) (by positivity))
    · simp [indicator_of_notMem (fun (h : (t, _) ∈ K) ↦ ht h.1)]
  have hfin : ∫⁻ p in K, ENNReal.ofReal (k₃ p) < ⊤ := by
    rw [← lintegral_indicator hK_meas, Measure.volume_eq_prod, lintegral_prod _
      (Measurable.indicator (by fun_prop) hK_meas).aemeasurable]
    refine (lintegral_mono hslice).trans_lt ?_
    rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
  refine ⟨(by fun_prop : Measurable k₃).aestronglyMeasurable.restrict,
    lt_of_le_of_lt (lintegral_mono_ae ?_) hfin⟩
  filter_upwards [ae_restrict_mem hK_meas] with p hp
  rw [Real.eNorm_eq_ofReal (div_nonneg hp.1.1.le (Real.sqrt_nonneg _))]

/-- General 3D PCP conditional distance CDF equals the interval integral of
`pcpConditionalDistancePdf` for continuous `fY` and `0 ≤ y`. -/
theorem pcpConditionalDistanceCdf_eq_intervalIntegral_pdf {fY : Point3 → ℝ} (hfY : Continuous fY)
    (r : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    pcpConditionalDistanceCdf fY (point3OfCoords r 0 0) y =
      ∫ t in (0 : ℝ)..y, pcpConditionalDistancePdf fY r t := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  let K : Set (ℝ × (ℝ × ℝ)) := {p | p.1 ∈ Ioo 0 y ∧ p.2 ∈ disk2 p.1}
  let k₃ (p : ℝ × (ℝ × ℝ)) := p.1 / Real.sqrt (p.1 ^ 2 - p.2.1 ^ 2 - p.2.2 ^ 2)
  let H (t : ℝ) (z : ℝ × ℝ) := k₃ (t, z) * hemisphereSum fY r t z.1 z.2
  have hK_meas : MeasurableSet K := (measurableSet_Ioo.preimage measurable_fst).inter
    (measurableSet_lt (by fun_prop : Measurable fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 ^ 2 + p.2.2 ^ 2)
      (by fun_prop : Measurable fun p : ℝ × (ℝ × ℝ) ↦ p.1 ^ 2))
  have hH_meas : Measurable (Function.uncurry H) := (by fun_prop : Measurable k₃).mul
    (continuous_hemisphereSum hfY r continuous_fst (by fun_prop) (by fun_prop)).measurable
  obtain ⟨M, _, hM⟩ := exists_bound_hemisphereSum hfY r y
  have hH_bound (p : ℝ × (ℝ × ℝ)) (hp : p ∈ K) : ‖H p.1 p.2‖ ≤ (2 * M) * k₃ p := by
    have hk_nn : 0 ≤ k₃ p := div_nonneg hp.1.1.le (Real.sqrt_nonneg _)
    rw [show H p.1 p.2 = k₃ p * hemisphereSum fY r p.1 p.2.1 p.2.2 from rfl, norm_mul,
      Real.norm_of_nonneg hk_nn, mul_comm (2 * M)]
    exact mul_le_mul_of_nonneg_left (hM hp.1.1.le hp.1.2.le hp.2.le) hk_nn
  have hK_int : Integrable (K.indicator (Function.uncurry H)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact IntegrableOn.integrable_indicator (((integrableOn_cone_div_sqrt y).const_mul
      (2 * M)).mono' hH_meas.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem hK_meas hH_bound)) hK_meas
  have hsub_z (z : ℝ × ℝ) : (∫ t : ℝ, K.indicator (Function.uncurry H) (t, z)) =
      (disk2 y).indicator (fun z : ℝ × ℝ ↦ ∫ z₃ in (-Real.sqrt (y ^ 2 - z.1 ^ 2 - z.2 ^ 2))..
        (Real.sqrt (y ^ 2 - z.1 ^ 2 - z.2 ^ 2)),
        fY (point3OfCoords (z.1 - r) (z.2 - 0) (z₃ - 0))) z := by
    by_cases hz : z ∈ disk2 y
    · let ρ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2); have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
      have hρ_lt : ρ < y := by rw [← Real.sqrt_sq hy]; exact Real.sqrt_lt_sqrt (by positivity) hz
      have hρ2 : ρ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
      have hcongr (t : ℝ) : K.indicator (Function.uncurry H) (t, z) =
          (Ioo ρ y).indicator (fun t ↦ (t / Real.sqrt (t ^ 2 - ρ ^ 2)) *
            (fY (point3OfCoords (z.1 - r) z.2 (Real.sqrt (t ^ 2 - ρ ^ 2))) +
              fY (point3OfCoords (z.1 - r) z.2 (-Real.sqrt (t ^ 2 - ρ ^ 2))))) t := by
        have hmem : (t, z) ∈ K ↔ t ∈ Ioo ρ y :=
          ⟨fun h ↦ ⟨(sq_lt_sq₀ hρ_nn h.1.1.le).1 (by
              have hk : z.1 ^ 2 + z.2 ^ 2 < t ^ 2 := h.2; rwa [← hρ2] at hk), h.1.2⟩,
            fun h ↦ ⟨⟨hρ_nn.trans_lt h.1, h.2⟩, show z.1 ^ 2 + z.2 ^ 2 < t ^ 2 by
              rw [← hρ2]; nlinarith [h.1]⟩⟩
        by_cases htρ : t ∈ Ioo ρ y <;>
          simp [Set.indicator, htρ, hmem, H, k₃, hemisphereSum, hρ2, sub_sub]
      simp_rw [hcongr]; rw [integral_indicator measurableSet_Ioo,
        ← intervalIntegral_eq_Ioo hρ_lt.le, indicator_of_mem hz]
      simp only [sub_zero]; rw [show y ^ 2 - z.1 ^ 2 - z.2 ^ 2 = y ^ 2 - ρ ^ 2 by linarith]
      exact (intervalIntegral_eq_hemisphere (g := fun z₃ ↦ fY (point3OfCoords (z.1 - r) z.2 z₃))
        (hfY.comp (continuous_point3OfCoords_comp continuous_const continuous_const continuous_id))
        hρ_nn hρ_lt).symm
    · have h0 (t : ℝ) : K.indicator (Function.uncurry H) (t, z) = 0 := indicator_of_notMem
        (fun (h : (t, z) ∈ K) ↦ hz (lt_trans h.2 (pow_lt_pow_left₀ h.1.2 h.1.1.le two_ne_zero))) _
      simp [h0, hz]
  have hsub_t (t : ℝ) : (∫ z : ℝ × ℝ, K.indicator (Function.uncurry H) (t, z)) =
      (Ioo 0 y).indicator (pcpConditionalDistancePdf fY r) t := by
    by_cases ht : t ∈ Ioo 0 y
    · have hDt_int : IntegrableOn (H t) (disk2 t) := ((integrableOn_disk_div_sqrt ht.1.le).const_mul
        (2 * M)).mono' (hH_meas.comp (measurable_const.prodMk
          measurable_id)).aestronglyMeasurable.restrict (ae_restrict_of_forall_mem
            (measurableSet_disk2 t) fun z hz ↦ hH_bound (t, z) ⟨ht, hz⟩)
      have hcongr (z : ℝ × ℝ) : K.indicator (Function.uncurry H) (t, z) =
          (disk2 t).indicator (H t) z := by
        by_cases hz : z ∈ disk2 t
        · simp [Set.indicator, hz, K, mem_Ioo.1 ht, disk2, show z.1 ^ 2 + z.2 ^ 2 < t ^ 2 from hz]
        · have hz' : ¬ z.1 ^ 2 + z.2 ^ 2 < t ^ 2 := hz; simp [Set.indicator, hz, K, disk2, hz']
      simp_rw [hcongr]; rw [integral_indicator (measurableSet_disk2 t),
        setIntegral_disk_eq_intervalIntegral ht.1.le hDt_int, indicator_of_mem ht]; rfl
    · simp [indicator_of_notMem (fun (h : (t, _) ∈ K) ↦ ht h.1), ht]
  have hswap :=
    integral_integral_swap (f := fun t z ↦ K.indicator (Function.uncurry H) (t, z)) hK_int
  simp_rw [hsub_t, hsub_z] at hswap
  rw [(pcpConditionalDistanceCdf_eq_disk_and_integrable hfY r 0 0 hy).1,
    ← integral_indicator (measurableSet_disk2 y), ← hswap,
    integral_indicator measurableSet_Ioo, ← intervalIntegral_eq_Ioo hy]

/-- For continuous rotationally invariant `fY`, `pcpConditionalDistanceCdf fY x y` equals
`∫ t in (0 : ℝ)..y, pcpConditionalDistancePdf fY ‖x‖ t` for every `x : Point3` and `y ≥ 0`. -/
theorem pcpConditionalDistanceCdf_eq_integral_pdf {fY : Point3 → ℝ} (hfY : Continuous fY)
    (hfY_rot : IsRotationallyInvariantPdf fY) (x : Point3) {y : ℝ} (hy : 0 ≤ y) :
    pcpConditionalDistanceCdf fY x y =
      ∫ t in (0 : ℝ)..y, pcpConditionalDistancePdf fY ‖x‖ t := by
  rw [pcpConditionalDistanceCdf_eq_norm hfY_rot x y,
    pcpConditionalDistanceCdf_eq_intervalIntegral_pdf hfY ‖x‖ hy]

/-- **Theorem 1 (, Eq. (6)) along the first coordinate axis**: for any
continuous `fY : Point3 → ℝ`, `r : ℝ`, and `y > 0`, `t ↦ pcpConditionalDistanceCdf fY
(point3OfCoords r 0 0) t` has derivative `pcpConditionalDistancePdf fY r y` at `y`. -/
theorem hasDerivAt_pcpConditionalDistanceCdf_at_coords {fY : Point3 → ℝ} (hfY : Continuous fY)
    (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ pcpConditionalDistanceCdf fY (point3OfCoords r 0 0) t)
      (pcpConditionalDistancePdf fY r y) y := by
  have hcont := continuousOn_pcpConditionalDistancePdf hfY r
  refine (intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono (by rw [uIcc_of_le hy.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
    (((hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi) y hy)
    (hcont.continuousAt (Ici_mem_nhds hy))).congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds hy] with t ht
  exact pcpConditionalDistanceCdf_eq_intervalIntegral_pdf hfY r ht

/-- **Theorem 1 (, Eq. (6))**: for continuous rotationally invariant `fY`,
`y ↦ pcpConditionalDistanceCdf fY x y` has derivative `pcpConditionalDistancePdf fY ‖x‖ y` at
every `y > 0`. -/
theorem hasDerivAt_pcpConditionalDistanceCdf {fY : Point3 → ℝ} (hfY : Continuous fY)
    (hfY_rot : IsRotationallyInvariantPdf fY) (x : Point3) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ pcpConditionalDistanceCdf fY x t)
      (pcpConditionalDistancePdf fY ‖x‖ y) y := by
  refine (hasDerivAt_pcpConditionalDistanceCdf_at_coords hfY ‖x‖ hy).congr_of_eventuallyEq ?_
  filter_upwards with t
  exact pcpConditionalDistanceCdf_eq_norm hfY_rot x t

/-- **Theorem 1 (, Eq. (6))**: for continuous rotationally invariant `fY` and
`y > 0`, `deriv (fun t ↦ pcpConditionalDistanceCdf fY x t) y = pcpConditionalDistancePdf fY ‖x‖ y`.
-/
theorem pcpConditionalDistancePdf_eq_deriv_cdf {fY : Point3 → ℝ} (hfY : Continuous fY)
    (hfY_rot : IsRotationallyInvariantPdf fY) (x : Point3) {y : ℝ} (hy : 0 < y) :
    deriv (fun t ↦ pcpConditionalDistanceCdf fY x t) y = pcpConditionalDistancePdf fY ‖x‖ y :=
  (hasDerivAt_pcpConditionalDistanceCdf hfY hfY_rot x hy).deriv

/-- **Corollary 1 (Eq. (8))**: for continuous `fY` and `y > 0`, the reference-cluster origin
distance PDF equals `deriv (fun t ↦ pcpConditionalDistanceCdf fY 0 t) y`. -/
theorem pcpOriginDistancePdf_eq_deriv_cdf {fY : Point3 → ℝ} (hfY : Continuous fY)
    {y : ℝ} (hy : 0 < y) :
    deriv (fun t ↦ pcpConditionalDistanceCdf fY 0 t) y = pcpOriginDistancePdf fY y := by
  have h0 : point3OfCoords 0 0 0 = (0 : Point3) := by
    ext i; fin_cases i <;> simp
  have hd := hasDerivAt_pcpConditionalDistanceCdf_at_coords hfY 0 hy
  rw [h0] at hd
  exact hd.deriv.trans (pcpOriginDistancePdf_def fY y).symm

/-! ### 4. Three-dimensional spherical radial integration -/

private lemma three_mul_volume_real_unit_ball_point3 :
    (3 : ℝ) * (volume : Measure Point3).real (Metric.ball (0 : Point3) 1) = 4 * π := by
  have hfin : Module.finrank ℝ Point3 = 3 := finrank_euclideanSpace_fin
  have h1 : (volume : Measure Point3).toSphere.real univ =
      (3 : ℝ) * (volume : Measure Point3).real (Metric.ball (0 : Point3) 1) := by
    rw [Measure.toSphere_real_apply_univ, hfin]; norm_num
  have hval : 2 * π ^ ((3 : ℝ) / 2) / Real.Gamma ((3 : ℝ) / 2) = 4 * π := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add Real.pi_pos,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']; ring
  rw [← h1, Measure.real, (by simpa [hfin, hval] using
    (TauCeti.toSphere_volume_apply_univ (E := Point3)) :
      (volume : Measure Point3).toSphere univ = ENNReal.ofReal (4 * π)),
    ENNReal.toReal_ofReal (by positivity)]

/-- Three-dimensional radial integration on `Point3`:
`∫ x : Point3, h ‖x‖ = (4 * π) * ∫ y in Ioi (0 : ℝ), y ^ 2 * h y`. -/
theorem integral_point3_radial (h : ℝ → ℝ) :
    ∫ x : Point3, h ‖x‖ = (4 * π) * ∫ y in Ioi (0 : ℝ), y ^ 2 * h y := by
  rw [integral_fun_norm_addHaar (μ := volume) h, finrank_euclideanSpace_fin]
  simp only [Nat.reduceSubDiff, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, ← mul_assoc]
  rw [three_mul_volume_real_unit_ball_point3]

/-- Three-dimensional exterior-ball radial integration on `{x : Point3 | r < ‖x‖}` for `0 ≤ r`:
`∫ x in {x : Point3 | r < ‖x‖}, h ‖x‖ = (4 * π) * ∫ y in Ioi r, y ^ 2 * h y`. -/
theorem integral_point3_shell_radial {r : ℝ} (hr : 0 ≤ r) (h : ℝ → ℝ) :
    ∫ x in ({x : Point3 | r < ‖x‖} : Set Point3), h ‖x‖ =
      (4 * π) * ∫ y in Ioi r, y ^ 2 * h y := by
  rw [← integral_indicator (E := ℝ) (measurableSet_lt measurable_const continuous_norm.measurable),
    show (fun x : Point3 ↦ ({x : Point3 | r < ‖x‖} : Set Point3).indicator (fun z ↦ h ‖z‖) x) =
      fun x : Point3 ↦ ({u : ℝ | r < u}.indicator h) ‖x‖ by ext x; simp [Set.indicator],
    integral_point3_radial]
  congr 1
  have h_ind : ∀ y ∈ Ioi (0 : ℝ),
      y ^ 2 * ({u : ℝ | r < u}.indicator h) y = (Ioi r).indicator (fun t ↦ t ^ 2 * h t) y :=
    fun y _ ↦ by
      by_cases hy : r < y <;> simp [Set.indicator, hy, show y ∈ Ioi r ↔ r < y from Iff.rfl]
  rw [setIntegral_congr_fun measurableSet_Ioi h_ind, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.2 (Ioi_subset_Ioi hr)]

end Papers.arxiv_2208_14213
