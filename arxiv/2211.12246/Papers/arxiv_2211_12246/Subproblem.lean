module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Wachsmuth, "A topological
   derivative-based algorithm to solve optimal control problems with $L^0(\Omega)$ control
   cost", arXiv:2211.12246 (v7), https://arxiv.org/abs/2211.12246, DOI:
   https://doi.org/10.46298/jnsao-2024-12366. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2211_12246.Defs

import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Subproblem Well-Posedness, Optimality Conditions & Uniform Bounds (`arXiv:2211.12246v7`, §2, §5)

Existence, uniqueness, support property, first-order optimality conditions (Fréchet derivative,
pointwise subdifferential inclusion, Pontryagin maximum principle), and uniform $L^2$ / $L^q$
bounds for the fixed-support subproblem $(P_A)$ (`controlObj`), under `(A1)`–`(A5)` as well as the
non-strongly-convex `(A4')` existence theorem.

## Main declarations

- `Papers.arxiv_2211_12246.lowerSemicontinuous_costIntegral`,
  `Papers.arxiv_2211_12246.convex_epigraph_costIntegral`,
  `Papers.arxiv_2211_12246.lowerSemicontinuous_controlObj`,
  `Papers.arxiv_2211_12246.convex_epigraph_controlObj`: norm lower semicontinuity and convex
  epigraph of `costIntegral` and `controlObj`.
- `Papers.arxiv_2211_12246.chiMulCLM_eq_self_of_isSubproblemMin`,
  `Papers.arxiv_2211_12246.existsUnique_subproblemMin` (Proposition 2.4, Eq. (2.3)),
  `Papers.arxiv_2211_12246.exists_subproblemMin_of_hasBoundedDom`: existence, uniqueness under
  `(A4)`, support property $\chi_A u_A = u_A$, and existence under `(A4')`.
- `Papers.arxiv_2211_12246.half_norm_sq_state_sub` (Eq. (2.6)),
  `Papers.arxiv_2211_12246.hasFDerivAt_tracking`,
  `Papers.arxiv_2211_12246.subproblemMin_ae_mem_realSubdiff` (Eq. (2.7)),
  `Papers.arxiv_2211_12246.subproblemMin_ae_isMinOn_hamiltonian` (Eq. (2.8)),
  `Papers.arxiv_2211_12246.subproblemMin_ae_unique_hamiltonian`: first-order optimality
  conditions for $(P_A)$.
- `Papers.arxiv_2211_12246.boundM`, `Papers.arxiv_2211_12246.lem_bound_uy` (`lem_bound_uy`),
  `Papers.arxiv_2211_12246.boundP`, `Papers.arxiv_2211_12246.memLp_p_of_isSubproblemMin`,
  `Papers.arxiv_2211_12246.memLp_u_of_isSubproblemMin`,
  `Papers.arxiv_2211_12246.cor_linfty_bound` (`cor_linfty_bound`): uniform bounds on
  $(u_A, y_A - y_d, p_A)$ in $L^2(\Omega)$, $Y$, and $L^q(\Omega)$ (including $q = \infty$).

## Source correspondence

Corresponds to `top.tex` (`arXiv:2211.12246v7`), Sections 2.1–2.3
and Section 5:
- Proposition 2.4 (`top.tex:395–403`): `existsUnique_subproblemMin`
- Eq. (2.3) (`top.tex:399–401`): `chiMulCLM_eq_self_of_isSubproblemMin`,
  `existsUnique_subproblemMin`
- Eq. (2.6) (`top.tex:430–435`): `half_norm_sq_state_sub`
- Eq. (2.7) (`top.tex:449–451`): `subproblemMin_ae_mem_realSubdiff`
- Eq. (2.8) (`top.tex:453–455`): `subproblemMin_ae_isMinOn_hamiltonian`
- Lemma 2.6 (`top.tex:472–478`): `lem_bound_uy`
- Corollary 2.7 (`top.tex:489–495`): `cor_linfty_bound`
- Proposition 5.1 (`top.tex:992–995`): `exists_subproblemMin_of_hasBoundedDom`

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2211_12246

section DirectMethodExistence

private lemma lowerSemicontinuous_toENNReal_cost {g : ℝ → EReal} (hg : IsAdmissibleCost g) :
    LowerSemicontinuous (fun r : ℝ ↦ (g r).toENNReal) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  have hpre : (fun r : ℝ ↦ (g r).toENNReal) ⁻¹' Iic c = g ⁻¹' Iic (c : EReal) := by
    ext r
    simp only [mem_preimage, mem_Iic]
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal (hg.nonneg r)]
  rw [hpre]
  exact lowerSemicontinuous_iff_isClosed_preimage.mp hg.lowerSemicontinuous (c : EReal)

/-- Under `(A3)`, the extended-real cost integral `costIntegral μ g` is norm-lower-semicontinuous
on `Lp ℝ 2 μ`. -/
theorem lowerSemicontinuous_costIntegral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) :
    LowerSemicontinuous (costIntegral μ g) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a with
  | top =>
    have huniv : costIntegral μ g ⁻¹' Iic ⊤ = univ := by ext; simp
    exact huniv ▸ isClosed_univ
  | bot =>
    have hempty : costIntegral μ g ⁻¹' Iic ⊥ = ∅ := by
      ext u
      simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      exact costIntegral_ne_bot μ g u
    exact hempty ▸ isClosed_empty
  | coe r =>
    by_cases hr : r < 0
    · have hempty : costIntegral μ g ⁻¹' Iic (r : EReal) = ∅ := by
        ext u
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact (EReal.coe_lt_coe_iff.mpr hr).trans_le (costIntegral_nonneg μ g u)
      exact hempty ▸ isClosed_empty
    · push Not at hr
      let c : ℝ≥0∞ := ENNReal.ofReal r
      have hc_eq : (c : EReal) = (r : EReal) := by
        rw [show c = ENNReal.ofReal r from rfl, ← EReal.real_coe_toENNReal,
          EReal.coe_toENNReal (EReal.coe_nonneg.mpr hr)]
      have hpre : costIntegral μ g ⁻¹' Iic (r : EReal) =
          {u : Lp ℝ 2 μ | ∫⁻ x, (g (u x)).toENNReal ∂μ ≤ c} := by
        ext u
        rw [mem_preimage, mem_Iic, costIntegral_def, ← hc_eq,
          EReal.coe_ennreal_le_coe_ennreal_iff, mem_ofPred_eq]
      rw [hpre]
      refine isSeqClosed_iff_isClosed.mp fun u u₀ hu hlim ↦ ?_
      obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
      have hlsc_g : LowerSemicontinuous (fun y : ℝ ↦ (g y).toENNReal) :=
        lowerSemicontinuous_toENNReal_cost hg
      have hae : ∀ᵐ x ∂μ, (g (u₀ x)).toENNReal ≤
          liminf (fun k ↦ (g (u (φ k) x)).toENNReal) atTop := by
        filter_upwards [hφ] with x hx
        have hcomp : liminf (fun y : ℝ ↦ (g y).toENNReal)
            (Filter.map (fun k ↦ u (φ k) x) atTop) =
            liminf (fun k ↦ (g (u (φ k) x)).toENNReal) atTop := by
          simp [Filter.liminf, Filter.limsInf, Filter.map_map, Function.comp_def]
        exact hcomp ▸ (hlsc_g.le_liminf (u₀ x)).trans (liminf_le_liminf_of_le hx)
      have hae_meas (k : ℕ) : AEMeasurable (fun x ↦ (g (u (φ k) x)).toENNReal) μ :=
        hg.measurable.ereal_toENNReal.comp_aemeasurable
          (Lp.aestronglyMeasurable (u (φ k))).aemeasurable
      have hlim_le : liminf (fun k ↦ ∫⁻ x, (g (u (φ k) x)).toENNReal ∂μ) atTop ≤ c :=
        liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ hu (φ k))
      exact (lintegral_mono_ae hae).trans ((MeasureTheory.lintegral_liminf_le' hae_meas).trans
        hlim_le)

/-- Under `(A3)`, `costIntegral μ g` has a convex real epigraph in `Lp ℝ 2 μ × ℝ`. -/
theorem convex_epigraph_costIntegral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) :
    Convex ℝ {p : Lp ℝ 2 μ × ℝ | costIntegral μ g p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases p₁ with ⟨u, r₁⟩
  rcases p₂ with ⟨v, r₂⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hp₁ hp₂ ⊢
  have hu_nt : costIntegral μ g u ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r₁) hp₁
  have hv_nt : costIntegral μ g v ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r₂) hp₂
  obtain ⟨hu_top, hu_int, hu_eq⟩ := costIntegral_integrable_of_ne_top hg hu_nt
  obtain ⟨hv_top, hv_int, hv_eq⟩ := costIntegral_integrable_of_ne_top hg hv_nt
  have hu_le : ∫ x, (g (u x)).toReal ∂μ ≤ r₁ := by
    rw [hu_eq, EReal.coe_le_coe_iff] at hp₁; exact hp₁
  have hv_le : ∫ x, (g (v x)).toReal ∂μ ≤ r₂ := by
    rw [hv_eq, EReal.coe_le_coe_iff] at hp₂; exact hp₂
  let h : E → ℝ := fun x ↦ a * (g (u x)).toReal + b * (g (v x)).toReal
  have hh_nonneg : ∀ x, 0 ≤ h x := fun x ↦ by
    dsimp [h]
    exact add_nonneg (mul_nonneg ha (EReal.toReal_nonneg (hg.nonneg _)))
      (mul_nonneg hb (EReal.toReal_nonneg (hg.nonneg _)))
  have hh_int : Integrable h μ := (hu_int.const_mul a).add (hv_int.const_mul b)
  have hae_le : ∀ᵐ x ∂μ, (g ((a • u + b • v) x)).toENNReal ≤ ENNReal.ofReal (h x) := by
    filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v,
      hu_top, hv_top] with x hxadd hxa hxb hux hvx
    have hx_eq : (a • u + b • v) x = a • u x + b • v x := by
      rw [hxadd, Pi.add_apply, hxa, hxb, Pi.smul_apply, Pi.smul_apply]
    rw [hx_eq]
    have hcvx := TauCeti.le_coe_of_convex_epigraph hg.convex_epigraph hux hvx ha hb hab
    have hle := EReal.toENNReal_le_toENNReal hcvx
    simpa only [smul_eq_mul, EReal.real_coe_toENNReal] using hle
  have hint_le : ∫⁻ x, (g ((a • u + b • v) x)).toENNReal ∂μ ≤ ENNReal.ofReal (a * r₁ + b * r₂) := by
    calc ∫⁻ x, (g ((a • u + b • v) x)).toENNReal ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂μ := lintegral_mono_ae hae_le
      _ = ENNReal.ofReal (∫ x, h x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hh_int (Eventually.of_forall hh_nonneg)).symm
      _ ≤ ENNReal.ofReal (a * r₁ + b * r₂) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [h]
          rw [integral_add (hu_int.const_mul a) (hv_int.const_mul b),
            integral_const_mul, integral_const_mul]
          nlinarith
  have hr_nonneg : 0 ≤ a * r₁ + b * r₂ := by
    have hr₁ : 0 ≤ r₁ := EReal.coe_nonneg.mp ((costIntegral_nonneg μ g u).trans hp₁)
    have hr₂ : 0 ≤ r₂ := EReal.coe_nonneg.mp ((costIntegral_nonneg μ g v).trans hp₂)
    positivity
  rw [costIntegral_def]
  calc ((∫⁻ x, (g ((a • u + b • v) x)).toENNReal ∂μ : ℝ≥0∞) : EReal)
      ≤ ((ENNReal.ofReal (a * r₁ + b * r₂) : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hint_le
    _ = ((a * r₁ + b * r₂ : ℝ) : EReal) := by
        rw [← EReal.real_coe_toENNReal, EReal.coe_toENNReal (EReal.coe_nonneg.mpr hr_nonneg)]

private lemma convexOn_tracking {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω)) :
    ConvexOn ℝ univ (fun u : Lp ℝ 2 (volume.restrict Ω) ↦
      (1 / 2 : ℝ) * ‖S (chiMulCLM (volume.restrict Ω) hA u) - yd‖ ^ 2 +
        ∫ x in A, β x ∂(volume.restrict Ω)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  let T : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y := S.comp (chiMulCLM (volume.restrict Ω) hA)
  have hdecomp : T (a • u + b • v) - yd = a • (T u - yd) + b • (T v - yd) := by
    rw [map_add, map_smul, map_smul]
    calc a • T u + b • T v - yd = a • T u + b • T v - (a + b) • yd := by rw [hab, one_smul]
      _ = a • (T u - yd) + b • (T v - yd) := by rw [add_smul, smul_sub, smul_sub]; abel
  have htri : ‖T (a • u + b • v) - yd‖ ≤ a * ‖T u - yd‖ + b * ‖T v - yd‖ := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
  have hsq : ‖T (a • u + b • v) - yd‖ ^ 2 ≤ (a * ‖T u - yd‖ + b * ‖T v - yd‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : 0 ≤ a * b * (‖T u - yd‖ - ‖T v - yd‖) ^ 2 := by positivity
  have hmain : (a * ‖T u - yd‖ + b * ‖T v - yd‖) ^ 2 =
      a * ‖T u - yd‖ ^ 2 + b * ‖T v - yd‖ ^ 2 - a * b * (‖T u - yd‖ - ‖T v - yd‖) ^ 2 := by
    have h1 : a ^ 2 = a - a * b := by nlinarith
    have h2 : b ^ 2 = b - a * b := by nlinarith
    nlinarith
  dsimp only [smul_eq_mul]
  change (1 / 2 : ℝ) * ‖T (a • u + b • v) - yd‖ ^ 2 + ∫ x in A, β x ∂(volume.restrict Ω) ≤
    a * ((1 / 2 : ℝ) * ‖T u - yd‖ ^ 2 + ∫ x in A, β x ∂(volume.restrict Ω)) +
      b * ((1 / 2 : ℝ) * ‖T v - yd‖ ^ 2 + ∫ x in A, β x ∂(volume.restrict Ω))
  have hc : a * (∫ x in A, β x ∂(volume.restrict Ω)) +
      b * (∫ x in A, β x ∂(volume.restrict Ω)) = ∫ x in A, β x ∂(volume.restrict Ω) := by
    linear_combination (∫ x in A, β x ∂(volume.restrict Ω)) * hab
  linarith

private lemma continuous_tracking {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω)) :
    Continuous (fun u : Lp ℝ 2 (volume.restrict Ω) ↦
      (1 / 2 : ℝ) * ‖S (chiMulCLM (volume.restrict Ω) hA u) - yd‖ ^ 2 +
        ∫ x in A, β x ∂(volume.restrict Ω)) := by
  have hcont : Continuous (fun u : Lp ℝ 2 (volume.restrict Ω) ↦
      S (chiMulCLM (volume.restrict Ω) hA u) - yd) :=
    (S.continuous.comp (chiMulCLM (volume.restrict Ω) hA).continuous).sub continuous_const
  exact (continuous_const.mul (hcont.norm.pow 2)).add continuous_const

/-- Under `(A2)` and `(A3)`, `controlObj Ω S yd g β A hA` has a convex real epigraph. -/
theorem convex_epigraph_controlObj {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω)) :
    Convex ℝ {p : Lp ℝ 2 (volume.restrict Ω) × ℝ |
      controlObj Ω S yd g β A hA p.1 ≤ (p.2 : EReal)} := by
  let f : Lp ℝ 2 (volume.restrict Ω) → ℝ := fun u ↦
    (1 / 2 : ℝ) * ‖S (chiMulCLM (volume.restrict Ω) hA u) - yd‖ ^ 2 +
      ∫ x in A, β x ∂(volume.restrict Ω)
  have hf_conv := convexOn_tracking Ω S yd β A hA
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases p₁ with ⟨u, r₁⟩
  rcases p₂ with ⟨v, r₂⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hp₁ hp₂ ⊢
  rw [controlObj_def] at hp₁ hp₂ ⊢
  have hu_nt : costIntegral (volume.restrict Ω) g u ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_add_top] at hp₁
    exact (EReal.coe_lt_top r₁).not_ge hp₁
  have hv_nt : costIntegral (volume.restrict Ω) g v ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_add_top] at hp₂
    exact (EReal.coe_lt_top r₂).not_ge hp₂
  have hc₁ : costIntegral (volume.restrict Ω) g u =
      ((costIntegral (volume.restrict Ω) g u).toReal : EReal) :=
    (EReal.coe_toReal hu_nt (costIntegral_ne_bot _ _ _)).symm
  have hc₂ : costIntegral (volume.restrict Ω) g v =
      ((costIntegral (volume.restrict Ω) g v).toReal : EReal) :=
    (EReal.coe_toReal hv_nt (costIntegral_ne_bot _ _ _)).symm
  have h1 : f u + (costIntegral (volume.restrict Ω) g u).toReal ≤ r₁ := by
    rw [hc₁, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₁; exact hp₁
  have h2 : f v + (costIntegral (volume.restrict Ω) g v).toReal ≤ r₂ := by
    rw [hc₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₂; exact hp₂
  have hf_mid : (f (a • u + b • v) : EReal) ≤ ((a * f u + b * f v : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (hf_conv.2 (mem_univ u) (mem_univ v) ha hb hab)
  have hcost_mid : costIntegral (volume.restrict Ω) g (a • u + b • v) ≤
      ((a * (costIntegral (volume.restrict Ω) g u).toReal +
        b * (costIntegral (volume.restrict Ω) g v).toReal : ℝ) : EReal) :=
    TauCeti.le_coe_of_convex_epigraph (convex_epigraph_costIntegral hg) hu_nt hv_nt ha hb hab
  calc (f (a • u + b • v) : EReal) + costIntegral (volume.restrict Ω) g (a • u + b • v)
      ≤ ((a * f u + b * f v : ℝ) : EReal) +
          ((a * (costIntegral (volume.restrict Ω) g u).toReal +
            b * (costIntegral (volume.restrict Ω) g v).toReal : ℝ) : EReal) :=
        add_le_add hf_mid hcost_mid
    _ = ((a * (f u + (costIntegral (volume.restrict Ω) g u).toReal) +
          b * (f v + (costIntegral (volume.restrict Ω) g v).toReal) : ℝ) : EReal) := by
        rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
    _ ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]; nlinarith

/-- Under `(A2)` and `(A3)`, `controlObj Ω S yd g β A hA` is norm-lower-semicontinuous on
`Lp ℝ 2 (volume.restrict Ω)`. -/
theorem lowerSemicontinuous_controlObj {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω)) :
    LowerSemicontinuous (controlObj Ω S yd g β A hA) := by
  let f : Lp ℝ 2 (volume.restrict Ω) → ℝ := fun u ↦
    (1 / 2 : ℝ) * ‖S (chiMulCLM (volume.restrict Ω) hA u) - yd‖ ^ 2 +
      ∫ x in A, β x ∂(volume.restrict Ω)
  have hf_lsc : LowerSemicontinuous (fun u ↦ (f u : EReal)) :=
    (continuous_coe_real_ereal.comp (continuous_tracking Ω S yd β A hA)).lowerSemicontinuous
  have hf_conv :
      Convex ℝ {p : Lp ℝ 2 (volume.restrict Ω) × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
    have heq : {p : Lp ℝ 2 (volume.restrict Ω) × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} =
        {p : Lp ℝ 2 (volume.restrict Ω) × ℝ | p.1 ∈ univ ∧ f p.1 ≤ p.2} := by
      ext p; simp only [mem_ofPred_eq, mem_univ, true_and, EReal.coe_le_coe_iff]
    exact heq ▸ (convexOn_iff_convex_epigraph.mp (convexOn_tracking Ω S yd β A hA))
  have hf_weak : TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (f u : EReal)) :=
    hf_lsc.isWeakSeqLowerSemicontinuous_of_convex_epigraph hf_conv
  have hg_weak : TauCeti.IsWeakSeqLowerSemicontinuous (costIntegral (volume.restrict Ω) g) :=
    (lowerSemicontinuous_costIntegral hg).isWeakSeqLowerSemicontinuous_of_convex_epigraph
      (convex_epigraph_costIntegral hg)
  have hobj_eq : controlObj Ω S yd g β A hA =
      fun u ↦ (f u : EReal) + costIntegral (volume.restrict Ω) g u := by
    ext u; exact controlObj_def Ω S yd g β A hA u
  rw [hobj_eq]
  exact (hf_weak.add hg_weak).lowerSemicontinuous

/-- Under `(A3)` and `IsStrongConvexCost g μc`, `costIntegral μ g u ≥ (μc / 2) * ‖u‖ ^ 2`. -/
theorem coe_mul_norm_sq_le_costIntegral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {g : ℝ → EReal} {μc : ℝ} (hg : IsAdmissibleCost g) (hμ : IsStrongConvexCost g μc)
    (u : Lp ℝ 2 μ) :
    ((μc / 2 * ‖u‖ ^ 2 : ℝ) : EReal) ≤ costIntegral μ g u := by
  have hμ0 : 0 ≤ μc := hμ.mu_nonneg
  have hsq : ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
    calc ‖u‖ ^ 2 = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
      _ = ∫ x, ⟪u x, u x⟫_ℝ ∂μ := L2.inner_def u u
      _ = ∫ x, (u x) ^ 2 ∂μ := integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [RCLike.inner_apply, conj_trivial, sq])
  have hint_sq : Integrable (fun x ↦ (u x) ^ 2) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) u u).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, sq]
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ μc / 2 * (u x) ^ 2 :=
    Eventually.of_forall fun x ↦ by positivity
  have hofReal : ENNReal.ofReal (μc / 2 * ‖u‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (μc / 2 * (u x) ^ 2) ∂μ := by
    rw [hsq, ← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hint_sq.const_mul (μc / 2)) hnonneg
  have hmono : ∫⁻ x, ENNReal.ofReal (μc / 2 * (u x) ^ 2) ∂μ ≤
      ∫⁻ x, (g (u x)).toENNReal ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    rw [← EReal.real_coe_toENNReal]
    exact EReal.toENNReal_le_toENNReal (hμ.coercive hg (u x))
  have hm_nonneg : 0 ≤ μc / 2 * ‖u‖ ^ 2 := by positivity
  calc ((μc / 2 * ‖u‖ ^ 2 : ℝ) : EReal)
      = ((ENNReal.ofReal (μc / 2 * ‖u‖ ^ 2) : ℝ≥0∞) : EReal) := by
        rw [← EReal.real_coe_toENNReal, EReal.coe_toENNReal (EReal.coe_nonneg.mpr hm_nonneg)]
    _ ≤ ((∫⁻ x, (g (u x)).toENNReal ∂μ : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hofReal.symm ▸ hmono)
    _ = costIntegral μ g u := (costIntegral_def μ g u).symm

/-- Under `(A2)` and `(A3)`, every minimizer `uA` of `controlObj Ω S yd g β A hA` satisfies
`chiMulCLM (volume.restrict Ω) hA uA = uA` (Eq. (2.3), `top.tex:399–401`). -/
theorem chiMulCLM_eq_self_of_isSubproblemMin {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    chiMulCLM (volume.restrict Ω) hA uA = uA := by
  let μ := volume.restrict Ω
  let v := chiMulCLM μ hA uA
  have hle₁ : controlObj Ω S yd g β A hA uA ≤ controlObj Ω S yd g β A hA v :=
    isSubproblemMin_iff.mp hmin v
  have hle₂ : controlObj Ω S yd g β A hA v ≤ controlObj Ω S yd g β A hA uA :=
    controlObj_chi_le S yd hg β hA uA
  have heq : controlObj Ω S yd g β A hA v = controlObj Ω S yd g β A hA uA :=
    le_antisymm hle₂ hle₁
  have hcost_uA_nt : costIntegral μ g uA ≠ ⊤ := (controlObj_ne_top_of_isMin hg hmin).2
  have hcost_eq : costIntegral μ g v = costIntegral μ g uA := by
    let c : ℝ := (1 / 2 : ℝ) * ‖S v - yd‖ ^ 2 + ∫ x in A, β x ∂μ
    have hv_eq : controlObj Ω S yd g β A hA v = (c : EReal) + costIntegral μ g v := by
      rw [controlObj_def, chiMulCLM_idem]
    have hu_eq : controlObj Ω S yd g β A hA uA = (c : EReal) + costIntegral μ g uA := by
      rw [controlObj_def]
    rw [hv_eq, hu_eq] at heq
    calc costIntegral μ g v
        = (c : EReal) + costIntegral μ g v - (c : EReal) := EReal.add_sub_cancel_left.symm
      _ = (c : EReal) + costIntegral μ g uA - (c : EReal) := by rw [heq]
      _ = costIntegral μ g uA := EReal.add_sub_cancel_left
  have hlin_eq : ∫⁻ x, (g (A.indicator uA x)).toENNReal ∂μ =
      ∫⁻ x, (g (uA x)).toENNReal ∂μ := by
    have h1 := costIntegral_eq_lintegral_of_ae_eq (μ := μ) g (chiMulCLM_coeFn μ hA uA).symm
    have h2 := costIntegral_def μ g uA
    exact EReal.coe_ennreal_injective (by rw [← h1, hcost_eq, h2])
  have hsplit : ∀ x, (g (uA x)).toENNReal =
      (g (A.indicator uA x)).toENNReal + Aᶜ.indicator (fun y ↦ (g (uA y)).toENNReal) x := by
    intro x
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx, hg.map_zero]
  have hae_m₁ : AEMeasurable (fun x ↦ (g (A.indicator uA x)).toENNReal) μ :=
    hg.measurable.ereal_toENNReal.comp_aemeasurable
      ((Lp.aestronglyMeasurable uA).indicator₀ hA).aemeasurable
  have hae_m₂ : AEMeasurable (Aᶜ.indicator (fun x ↦ (g (uA x)).toENNReal)) μ :=
    (hg.measurable.ereal_toENNReal.comp_aemeasurable
      (Lp.aestronglyMeasurable uA).aemeasurable).indicator₀ hA.compl
  have hsum_int : ∫⁻ x, (g (uA x)).toENNReal ∂μ =
      (∫⁻ x, (g (A.indicator uA x)).toENNReal ∂μ) +
        ∫⁻ x, Aᶜ.indicator (fun y ↦ (g (uA y)).toENNReal) x ∂μ := by
    rw [lintegral_congr hsplit, lintegral_add_left' hae_m₁]
  have hfin : ∫⁻ x, (g (A.indicator uA x)).toENNReal ∂μ ≠ ⊤ := by
    rw [hlin_eq]
    intro htop
    apply hcost_uA_nt
    rw [costIntegral_def, htop, EReal.coe_ennreal_top]
  have hzero_int : ∫⁻ x, Aᶜ.indicator (fun y ↦ (g (uA y)).toENNReal) x ∂μ = 0 := by
    rw [hlin_eq] at hsum_int
    have hfin' : ∫⁻ x, (g (uA x)).toENNReal ∂μ ≠ ⊤ := hlin_eq ▸ hfin
    exact (ENNReal.add_right_inj hfin').mp (by simpa only [add_zero] using hsum_int.symm)
  have hae_zero : ∀ᵐ x ∂μ, Aᶜ.indicator (fun y ↦ (g (uA y)).toENNReal) x = 0 :=
    (lintegral_eq_zero_iff' hae_m₂).mp hzero_int
  refine (chiMulCLM_eq_self_iff μ hA uA).mpr ?_
  filter_upwards [hae_zero] with x hx
  by_cases hxA : x ∈ A
  · rw [charFun_of_mem hxA, one_mul]
  · rw [indicator_of_mem hxA] at hx
    have hle0 : g (uA x) ≤ 0 := EReal.toENNReal_eq_zero_iff.mp hx
    have heq0 : g (uA x) = 0 := le_antisymm hle0 (hg.nonneg (uA x))
    rw [(hg.eq_zero_iff (uA x)).mp heq0, mul_zero]

/-- **Existence and uniqueness of subproblem minimizers** (Proposition 2.4, Eq. (2.3),
`top.tex:395–403`): under `(A2)`, `(A3)`, and `(A4)`, `controlObj Ω S yd g β A hA`
admits a unique minimizer `uA`, and every minimizer satisfies `chiMulCLM _ hA uA = uA`. -/
theorem existsUnique_subproblemMin {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    (β : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω)) :
    (∃! uA : Lp ℝ 2 (volume.restrict Ω), IsSubproblemMin Ω S yd g β A hA uA) ∧
      ∀ uA : Lp ℝ 2 (volume.restrict Ω),
        IsSubproblemMin Ω S yd g β A hA uA →
        chiMulCLM (volume.restrict Ω) hA uA = uA := by
  let μ_vol := volume.restrict Ω
  have hcoerc : TauCeti.IsNormCoerciveOn (controlObj Ω S yd g β A hA) univ := by
    refine TauCeti.isNormCoerciveOn_of_rpow_norm_le (half_pos hμ.mu_pos) (by norm_num : (1 : ℝ) ≤ 2)
      (β := - ∫ x in A, β x ∂μ_vol) fun u _ ↦ ?_
    rw [Real.rpow_two, controlObj_def]
    have htrack : ((∫ x in A, β x ∂μ_vol : ℝ) : EReal) ≤
        (((1 / 2 : ℝ) * ‖S (chiMulCLM μ_vol hA u) - yd‖ ^ 2 +
          ∫ x in A, β x ∂μ_vol : ℝ) : EReal) := by
      rw [EReal.coe_le_coe_iff]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖S (chiMulCLM μ_vol hA u) - yd‖ ^ 2 by positivity]
    have hcost := coe_mul_norm_sq_le_costIntegral hg hμ.toIsStrongConvexCost u
    calc ((μ / 2 * ‖u‖ ^ 2 - -∫ x in A, β x ∂μ_vol : ℝ) : EReal)
        = ((∫ x in A, β x ∂μ_vol : ℝ) : EReal) + ((μ / 2 * ‖u‖ ^ 2 : ℝ) : EReal) := by
          rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
      _ ≤ (((1 / 2 : ℝ) * ‖S (chiMulCLM μ_vol hA u) - yd‖ ^ 2 +
            ∫ x in A, β x ∂μ_vol : ℝ) : EReal) + costIntegral μ_vol g u :=
          add_le_add htrack hcost
  obtain ⟨uA, -, huA_min, -⟩ := TauCeti.exists_isMinOn_of_convex_epigraph
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := Lp ℝ 2 μ_vol))
    (Set.univ_nonempty) isClosed_univ convex_univ
    (convex_epigraph_controlObj Ω S yd hg β A hA)
    (lowerSemicontinuous_controlObj Ω S yd hg β A hA)
    (Or.inr hcoerc)
  have huA_min : IsSubproblemMin Ω S yd g β A hA uA :=
    isSubproblemMin_iff.mpr (isMinOn_univ_iff.mp huA_min)
  have huniq : ∀ v : Lp ℝ 2 μ_vol, IsSubproblemMin Ω S yd g β A hA v → v = uA := by
    intro v hv_min
    have hcost_uA_nt : costIntegral μ_vol g uA ≠ ⊤ := (controlObj_ne_top_of_isMin hg huA_min).2
    have hcost_v_nt : costIntegral μ_vol g v ≠ ⊤ := (controlObj_ne_top_of_isMin hg hv_min).2
    obtain ⟨huA_top, huA_int, huA_eq⟩ := costIntegral_integrable_of_ne_top hg hcost_uA_nt
    obtain ⟨hv_top, hv_int, hv_eq⟩ := costIntegral_integrable_of_ne_top hg hcost_v_nt
    let w : Lp ℝ 2 μ_vol := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • uA
    have hw_top : ∀ᵐ x ∂μ_vol, g (w x) ≠ ⊤ := by
      filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • uA),
        Lp.coeFn_smul (1 / 2 : ℝ) v, Lp.coeFn_smul (1 / 2 : ℝ) uA, hv_top, huA_top]
        with x hadd hs1 hs2 hvt huAt
      have hwx : w x = (1 / 2 : ℝ) • v x + (1 / 2 : ℝ) • uA x := by
        rw [show w = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • uA from rfl, hadd, Pi.add_apply,
          hs1, hs2, Pi.smul_apply, Pi.smul_apply]
      rw [hwx]
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _)
        (TauCeti.le_coe_of_convex_epigraph hg.convex_epigraph hvt huAt
          (by norm_num) (by norm_num) (by norm_num))
    have hae_sc : ∀ᵐ x ∂μ_vol, μ / 8 * (v x - uA x) ^ 2 + (g (w x)).toReal ≤
        (1 / 2 : ℝ) * (g (v x)).toReal + (1 / 2 : ℝ) * (g (uA x)).toReal := by
      filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • uA),
        Lp.coeFn_smul (1 / 2 : ℝ) v, Lp.coeFn_smul (1 / 2 : ℝ) uA,
        hv_top, huA_top, hw_top] with x hadd hs1 hs2 hvt huAt hwt
      have hwx : w x = (1 / 2 : ℝ) * v x + (1 - 1 / 2 : ℝ) * uA x := by
        rw [show w = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • uA from rfl, hadd, Pi.add_apply,
          hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      have hsc := hμ.strong_convex hvt huAt (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      rw [← hwx, ← EReal.coe_toReal hwt (hg.ne_bot _), ← EReal.coe_toReal hvt (hg.ne_bot _),
        ← EReal.coe_toReal huAt (hg.ne_bot _), ← EReal.coe_add, ← EReal.coe_mul,
        ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsc
      linarith
    have hw_int : Integrable (fun x ↦ (g (w x)).toReal) μ_vol := by
      have haesm : AEStronglyMeasurable (fun x ↦ (g (w x)).toReal) μ_vol :=
        (hg.measurable.ereal_toReal.comp_aemeasurable
          (Lp.aestronglyMeasurable w).aemeasurable).aestronglyMeasurable
      refine ((hv_int.const_mul (1 / 2)).add (huA_int.const_mul (1 / 2))).mono' haesm ?_
      filter_upwards [hae_sc] with x hx
      rw [Real.norm_of_nonneg (EReal.toReal_nonneg (hg.nonneg _))]
      simp only [Pi.add_apply]
      have hsq_nn : 0 ≤ μ / 8 * (v x - uA x) ^ 2 := by
        have := hμ.mu_pos; positivity
      linarith
    have hcost_w_eq : costIntegral μ_vol g w = ((∫ x, (g (w x)).toReal ∂μ_vol : ℝ) : EReal) :=
      costIntegral_eq_coe_of_integrable hg hw_top hw_int
    have hnorm_sq : ‖v - uA‖ ^ 2 = ∫ x, (v x - uA x) ^ 2 ∂μ_vol := by
      calc ‖v - uA‖ ^ 2 = ⟪v - uA, v - uA⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ∫ x, ⟪(v - uA) x, (v - uA) x⟫_ℝ ∂μ_vol := L2.inner_def _ _
        _ = ∫ x, (v x - uA x) ^ 2 ∂μ_vol := integral_congr_ae (by
            filter_upwards [Lp.coeFn_sub v uA] with x hx
            rw [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq])
    have hint_diff : Integrable (fun x ↦ μ / 8 * (v x - uA x) ^ 2) μ_vol := by
      have hi : Integrable (fun x ↦ (v x - uA x) ^ 2) μ_vol := by
        refine (L2.integrable_inner (𝕜 := ℝ) (v - uA) (v - uA)).congr ?_
        filter_upwards [Lp.coeFn_sub v uA] with x hx
        rw [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq]
      exact hi.const_mul (μ / 8)
    have hint_sc : μ / 8 * ‖v - uA‖ ^ 2 + ∫ x, (g (w x)).toReal ∂μ_vol ≤
        (1 / 2 : ℝ) * ∫ x, (g (v x)).toReal ∂μ_vol +
          (1 / 2 : ℝ) * ∫ x, (g (uA x)).toReal ∂μ_vol := by
      have h1 := integral_mono_ae (hint_diff.add hw_int)
        ((hv_int.const_mul (1 / 2)).add (huA_int.const_mul (1 / 2))) hae_sc
      simp only [Pi.add_apply] at h1
      rw [integral_add hint_diff hw_int, integral_const_mul, ← hnorm_sq,
        integral_add (hv_int.const_mul (1 / 2)) (huA_int.const_mul (1 / 2)),
        integral_const_mul, integral_const_mul] at h1
      exact h1
    have htrack := (convexOn_tracking Ω S yd β A hA).2 (mem_univ v) (mem_univ uA)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hw_min_le : controlObj Ω S yd g β A hA uA ≤ controlObj Ω S yd g β A hA w :=
      isSubproblemMin_iff.mp huA_min w
    have hv_eq_uA : controlObj Ω S yd g β A hA v = controlObj Ω S yd g β A hA uA :=
      le_antisymm (isSubproblemMin_iff.mp hv_min uA) (isSubproblemMin_iff.mp huA_min v)
    dsimp only [μ_vol] at hcost_w_eq huA_eq hv_eq
    rw [controlObj_def, controlObj_def, hcost_w_eq, huA_eq, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hw_min_le
    rw [controlObj_def, controlObj_def, hv_eq, huA_eq, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] at hv_eq_uA
    have hmul_le : μ / 8 * ‖v - uA‖ ^ 2 ≤ 0 := by
      dsimp only [smul_eq_mul] at htrack
      linarith
    have hnorm_zero : ‖v - uA‖ = 0 := by
      have hsq_nonpos : ‖v - uA‖ ^ 2 ≤ 0 := by nlinarith [hμ.mu_pos]
      nlinarith [sq_nonneg ‖v - uA‖, norm_nonneg (v - uA)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  exact ⟨⟨uA, huA_min, huniq⟩, fun _ hmin ↦ chiMulCLM_eq_self_of_isSubproblemMin hg hmin⟩

/-- **Existence under `(A4')`** (Proposition 5.1, `top.tex:992–995`): under `(A1)`–`(A3)` and
`(A4')` (`HasBoundedDom g`), there exists a minimizer `uA` of `controlObj Ω S yd g β A hA`, and
`chiMulCLM _ hA uA` is also a minimizer and equals `uA`. -/
theorem exists_subproblemMin_of_hasBoundedDom {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω) {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    (β : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω)) :
    ∃ uA : Lp ℝ 2 (volume.restrict Ω),
      IsSubproblemMin Ω S yd g β A hA uA ∧
      IsSubproblemMin Ω S yd g β A hA (chiMulCLM (volume.restrict Ω) hA uA) ∧
      chiMulCLM (volume.restrict Ω) hA uA = uA := by
  let μ := volume.restrict Ω
  let _ : IsFiniteMeasure μ := hΩ.isFiniteMeasure_restrict
  let R : ℝ := domBound g
  let C : Set (Lp ℝ 2 μ) := {u : Lp ℝ 2 μ | ∀ᵐ x ∂μ, ‖u x‖ ≤ R}
  have hC_ne : C.Nonempty := by
    refine ⟨0, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx, Pi.zero_apply, norm_zero]
    exact zero_le_one.trans (one_le_domBound g)
  have hC_closed : IsClosed C := TauCeti.isClosed_setOf_ae_norm_le_Lp R
  have hC_conv : Convex ℝ C := TauCeti.convex_setOf_ae_norm_le_Lp R
  have hC_bdd : Bornology.IsBounded C := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨(μ Set.univ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal R).toReal, fun u hu ↦ ?_⟩
    rw [Lp.norm_def]
    refine ENNReal.toReal_mono ?_ ?_
    · exact ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ))
        ENNReal.ofReal_ne_top
    · have hle := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable u) hu
      have htwo : (2 : ℝ≥0∞).toReal = 2 := by simp
      rwa [htwo] at hle
  obtain ⟨uA, -, huA_minC, -⟩ := TauCeti.exists_isMinOn_of_convex_epigraph
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := Lp ℝ 2 μ))
    hC_ne hC_closed hC_conv
    (convex_epigraph_controlObj Ω S yd hg β A hA)
    (lowerSemicontinuous_controlObj Ω S yd hg β A hA)
    (Or.inl hC_bdd)
  have huA_min : IsSubproblemMin Ω S yd g β A hA uA := by
    refine isSubproblemMin_iff.mpr fun u ↦ ?_
    by_cases htop : controlObj Ω S yd g β A hA u = ⊤
    · rw [htop]; exact le_top
    · have hcost_nt : costIntegral μ g u ≠ ⊤ := by
        intro hc
        apply htop
        rw [controlObj_def, hc, EReal.coe_add_top]
      obtain ⟨hu_top, -, -⟩ := costIntegral_integrable_of_ne_top hg hcost_nt
      have huC : u ∈ C := by
        filter_upwards [hu_top] with x hx
        rw [Real.norm_eq_abs]
        exact hbdd.abs_le_domBound (mem_effDom_iff_ne_top.mpr hx)
      exact isMinOn_iff.mp huA_minC u huC
  have hchi_eq : chiMulCLM (volume.restrict Ω) hA uA = uA :=
    chiMulCLM_eq_self_of_isSubproblemMin hg huA_min
  have hchi_min : IsSubproblemMin Ω S yd g β A hA (chiMulCLM (volume.restrict Ω) hA uA) := by
    rw [hchi_eq]
    exact huA_min
  exact ⟨uA, huA_min, hchi_min, hchi_eq⟩

end DirectMethodExistence

section OptimalityConditions

/-- Exact Hilbert expansion Eq. `(2.6)` (`top.tex:430`):
`1/2 * ‖y - yd‖^2 - 1/2 * ‖yA - yd‖^2 = ⟪pA, χ_B u - χ_A uA⟫ + 1/2 * ‖y - yA‖^2`. -/
theorem half_norm_sq_state_sub {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω))
    (uA u : Lp ℝ 2 (volume.restrict Ω)) :
    (1 / 2 : ℝ) * ‖stateOf Ω S B hB u - yd‖ ^ 2 -
      (1 / 2 : ℝ) * ‖stateOf Ω S A hA uA - yd‖ ^ 2 =
      ⟪adjointOf Ω S yd A hA uA,
        chiMulCLM (volume.restrict Ω) hB u - chiMulCLM (volume.restrict Ω) hA uA⟫_ℝ +
        (1 / 2 : ℝ) * ‖stateOf Ω S B hB u - stateOf Ω S A hA uA‖ ^ 2 := by
  have hsplit : stateOf Ω S B hB u - yd =
      (stateOf Ω S A hA uA - yd) + (stateOf Ω S B hB u - stateOf Ω S A hA uA) := by abel
  have hnorm : ‖stateOf Ω S B hB u - yd‖ ^ 2 =
      ‖stateOf Ω S A hA uA - yd‖ ^ 2 +
        2 * ⟪stateOf Ω S A hA uA - yd, stateOf Ω S B hB u - stateOf Ω S A hA uA⟫_ℝ +
        ‖stateOf Ω S B hB u - stateOf Ω S A hA uA‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
  have hadj : ⟪stateOf Ω S A hA uA - yd, stateOf Ω S B hB u - stateOf Ω S A hA uA⟫_ℝ =
      ⟪adjointOf Ω S yd A hA uA,
        chiMulCLM (volume.restrict Ω) hB u - chiMulCLM (volume.restrict Ω) hA uA⟫_ℝ := by
    calc ⟪stateOf Ω S A hA uA - yd, stateOf Ω S B hB u - stateOf Ω S A hA uA⟫_ℝ
        = ⟪stateOf Ω S A hA uA - yd,
            S (chiMulCLM (volume.restrict Ω) hB u - chiMulCLM (volume.restrict Ω) hA uA)⟫_ℝ := by
          rw [stateOf_def, stateOf_def, map_sub]
      _ = ⟪S.adjoint (stateOf Ω S A hA uA - yd),
            chiMulCLM (volume.restrict Ω) hB u - chiMulCLM (volume.restrict Ω) hA uA⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪adjointOf Ω S yd A hA uA,
            chiMulCLM (volume.restrict Ω) hB u - chiMulCLM (volume.restrict Ω) hA uA⟫_ℝ := by
          rw [adjointOf_def]
  linarith

/-- Fréchet derivative of the tracking functional `u ↦ 1/2 * ‖S(χ_A u) - y_d‖^2` at `uA` is
`⟪χ_A p_A, ·⟫`. -/
theorem hasFDerivAt_tracking {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    (uA : Lp ℝ 2 (volume.restrict Ω)) :
    HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖S (chiMulCLM (volume.restrict Ω) hA u) - yd‖ ^ 2)
      (innerSL ℝ (chiMulCLM (volume.restrict Ω) hA (adjointOf Ω S yd A hA uA))) uA := by
  let μ := volume.restrict Ω
  let T : Lp ℝ 2 μ →L[ℝ] Y := S.comp (chiMulCLM μ hA)
  have hT : HasFDerivAt (fun u ↦ T u - yd) T uA := T.hasFDerivAt.sub_const yd
  have hsq : HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖T u - yd‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (T uA - yd)).comp T)) uA :=
    hT.norm_sq.const_mul (1 / 2 : ℝ)
  have hderiv_eq : (1 / 2 : ℝ) • (2 • (innerSL ℝ (T uA - yd)).comp T) =
      innerSL ℝ (chiMulCLM μ hA (adjointOf Ω S yd A hA uA)) := by
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, T]
    have hhalf : (1 / 2 : ℝ) * (2 * ⟪S (chiMulCLM μ hA uA) - yd, S (chiMulCLM μ hA v)⟫_ℝ) =
        ⟪S (chiMulCLM μ hA uA) - yd, S (chiMulCLM μ hA v)⟫_ℝ := by ring
    rw [hhalf, ← ContinuousLinearMap.adjoint_inner_left, ← stateOf_def, ← adjointOf_def,
      chiMulCLM_inner_left]
  rwa [hderiv_eq] at hsq

private lemma finite_sdiff_interior_of_convex_real {D : Set ℝ} (hD : Convex ℝ D) :
    (D \ interior D).Finite := by
  by_contra hinf
  obtain ⟨s, hs_sub, hs_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq 3
  let e : Fin 3 ↪o ℝ := s.orderEmbOfFin hs_card
  have h0 : e 0 ∈ D := (hs_sub (Finset.orderEmbOfFin_mem s hs_card 0)).1
  have h1_not : e 1 ∉ interior D := (hs_sub (Finset.orderEmbOfFin_mem s hs_card 1)).2
  have h2 : e 2 ∈ D := (hs_sub (Finset.orderEmbOfFin_mem s hs_card 2)).1
  have hlt01 : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 3) < 1)
  have hlt12 : e 1 < e 2 := e.strictMono (by decide : (1 : Fin 3) < 2)
  have hIcc : Icc (e 0) (e 2) ⊆ D := (convex_iff_ordConnected.mp hD).out h0 h2
  have h1_int : e 1 ∈ interior D :=
    mem_interior.mpr ⟨Ioo (e 0) (e 2), Ioo_subset_Icc_self.trans hIcc, isOpen_Ioo,
      ⟨hlt01, hlt12⟩⟩
  exact h1_not h1_int

private lemma ae_variational_ineq_of_isSubproblemMin {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA)
    {u : Lp ℝ 2 (volume.restrict Ω)} (hu_nt : costIntegral (volume.restrict Ω) g u ≠ ⊤) :
    0 ≤ ∫ x, ((g (u x)).toReal - (g (uA x)).toReal +
      (charFun A x * adjointOf Ω S yd A hA uA x) * (u x - uA x)) ∂(volume.restrict Ω) := by
  let μ := volume.restrict Ω
  let pA := adjointOf Ω S yd A hA uA
  have huA_nt : costIntegral μ g uA ≠ ⊤ := (controlObj_ne_top_of_isMin hg hmin).2
  obtain ⟨-, huA_int, huA_eq⟩ := costIntegral_integrable_of_ne_top hg huA_nt
  obtain ⟨-, hu_int, hu_eq⟩ := costIntegral_integrable_of_ne_top hg hu_nt
  let F : Lp ℝ 2 μ → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖S (chiMulCLM μ hA w) - yd‖ ^ 2
  have hdiff : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ (F (uA + t • (u - uA)) - F uA) / t +
        ((costIntegral μ g u).toReal - (costIntegral μ g uA).toReal) := by
    intro t ⟨ht0, ht1⟩
    let w : Lp ℝ 2 μ := (1 - t) • uA + t • u
    have hw_eq : uA + t • (u - uA) = w := by
      dsimp [w]
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hmin_t := isSubproblemMin_iff.mp hmin w
    have hcost_conv : costIntegral μ g w ≤
        (((1 - t) * (costIntegral μ g uA).toReal + t * (costIntegral μ g u).toReal : ℝ) : EReal) :=
      TauCeti.le_coe_of_convex_epigraph (convex_epigraph_costIntegral hg)
        huA_nt hu_nt (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    rw [controlObj_def, controlObj_def] at hmin_t
    have h1 : (((F uA + ∫ x in A, β x ∂μ : ℝ) : EReal)) +
        ((costIntegral μ g uA).toReal : EReal) ≤
        (((F w + ∫ x in A, β x ∂μ : ℝ) : EReal)) +
          (((1 - t) * (costIntegral μ g uA).toReal +
            t * (costIntegral μ g u).toReal : ℝ) : EReal) := by
      rw [EReal.coe_toReal huA_nt (costIntegral_ne_bot _ _ _)]
      exact hmin_t.trans (add_le_add le_rfl hcost_conv)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have hmul : 0 ≤ (F w - F uA) +
        t * ((costIntegral μ g u).toReal - (costIntegral μ g uA).toReal) := by linarith
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr ht0).le
    rw [mul_zero, mul_add, ← div_eq_inv_mul, inv_mul_cancel_left₀ ht0.ne', ← hw_eq] at hdiv
    exact hdiv
  have hlim_F : Tendsto (fun t : ℝ ↦ (F (uA + t • (u - uA)) - F uA) / t) (𝓝[>] 0)
      (𝓝 ⟪pA, chiMulCLM μ hA (u - uA)⟫_ℝ) := by
    have hexpr : ∀ t ∈ Ioi (0 : ℝ), (F (uA + t • (u - uA)) - F uA) / t =
        ⟪pA, chiMulCLM μ hA (u - uA)⟫_ℝ +
          t * ((1 / 2 : ℝ) * ‖S (chiMulCLM μ hA (u - uA))‖ ^ 2) := by
      intro t (ht : 0 < t)
      have hexp := half_norm_sq_state_sub S yd hA hA uA (uA + t • (u - uA))
      have hF : F (uA + t • (u - uA)) - F uA =
          (1 / 2 : ℝ) * ‖stateOf Ω S A hA (uA + t • (u - uA)) - yd‖ ^ 2 -
            (1 / 2 : ℝ) * ‖stateOf Ω S A hA uA - yd‖ ^ 2 := by
        dsimp only [F, μ]
        rw [stateOf_def, stateOf_def]
      have hchi_sub : chiMulCLM μ hA (uA + t • (u - uA)) - chiMulCLM μ hA uA =
          t • chiMulCLM μ hA (u - uA) := by
        rw [map_add, map_smul, add_sub_cancel_left]
      have hy_sub : stateOf Ω S A hA (uA + t • (u - uA)) - stateOf Ω S A hA uA =
          t • S (chiMulCLM μ hA (u - uA)) := by
        rw [stateOf_def, stateOf_def, ← map_sub, hchi_sub, map_smul]
      rw [hF, hexp, hchi_sub, hy_sub, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht.le, mul_pow]
      field_simp [ht.ne']
      ring
    have hcont : Continuous (fun t : ℝ ↦
        ⟪pA, chiMulCLM μ hA (u - uA)⟫_ℝ +
          t * ((1 / 2 : ℝ) * ‖S (chiMulCLM μ hA (u - uA))‖ ^ 2)) := by fun_prop
    have hlim0 : Tendsto (fun t : ℝ ↦
        ⟪pA, chiMulCLM μ hA (u - uA)⟫_ℝ +
          t * ((1 / 2 : ℝ) * ‖S (chiMulCLM μ hA (u - uA))‖ ^ 2)) (𝓝[>] 0)
        (𝓝 ⟪pA, chiMulCLM μ hA (u - uA)⟫_ℝ) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim0.congr' (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hexpr t ht).symm)
  have hlim := hlim_F.add_const ((costIntegral μ g u).toReal - (costIntegral μ g uA).toReal)
  have hineq : 0 ≤ ⟪pA, chiMulCLM μ hA (u - uA)⟫_ℝ +
      ((costIntegral μ g u).toReal - (costIntegral μ g uA).toReal) :=
    ge_of_tendsto hlim (Eventually.mono (Ioo_mem_nhdsGT one_pos) fun t ht ↦ hdiff t ht)
  have hinner_eq : ⟪pA, chiMulCLM μ hA (u - uA)⟫_ℝ =
      ∫ x, (charFun A x * pA x) * (u x - uA x) ∂μ := by
    rw [inner_chiMulCLM]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u uA] with x hx
    rw [hx, Pi.sub_apply]
  have hcost_eq : (costIntegral μ g u).toReal - (costIntegral μ g uA).toReal =
      ∫ x, ((g (u x)).toReal - (g (uA x)).toReal) ∂μ := by
    rw [hu_eq, huA_eq, EReal.toReal_coe, EReal.toReal_coe, integral_sub hu_int huA_int]
  have hint_prod : Integrable (fun x ↦ (charFun A x * pA x) * (u x - uA x)) μ := by
    have hchi_int : Integrable (fun x ↦ ⟪(chiMulCLM μ hA pA : _ → ℝ) x, (u - uA) x⟫_ℝ) μ :=
      L2.integrable_inner (𝕜 := ℝ) (chiMulCLM μ hA pA) (u - uA)
    refine hchi_int.congr ?_
    filter_upwards [chiMulCLM_coeFn_mul μ hA pA, Lp.coeFn_sub u uA] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2, Pi.sub_apply]
    ring
  have hsub_int : Integrable (fun x ↦ (g (u x)).toReal - (g (uA x)).toReal)
      (volume.restrict Ω) :=
    hu_int.sub huA_int
  dsimp only [μ] at hinner_eq hcost_eq hint_prod
  rw [hinner_eq, hcost_eq, add_comm, ← integral_add hsub_int hint_prod] at hineq
  exact hineq

private lemma ae_subdiff_at_point {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA)
    {v : ℝ} (hv : v ∈ effDom g) :
    ∀ᵐ x ∂(volume.restrict Ω),
      0 ≤ (g v).toReal - (g (uA x)).toReal +
        (charFun A x * adjointOf Ω S yd A hA uA x) * (v - uA x) := by
  classical
  let μ := volume.restrict Ω
  let _ : IsFiniteMeasure μ := hΩ.isFiniteMeasure_restrict
  let pA := adjointOf Ω S yd A hA uA
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (g v).toReal - (g (uA x)).toReal + (charFun A x * pA x) * (v - uA x)
  have huA_nt : costIntegral μ g uA ≠ ⊤ := (controlObj_ne_top_of_isMin hg hmin).2
  obtain ⟨-, huA_int, -⟩ := costIntegral_integrable_of_ne_top hg huA_nt
  have hφ_int : Integrable φ μ := by
    have hconst : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (g v).toReal) μ :=
      integrable_const _
    have hprod : Integrable (fun x ↦ (charFun A x * pA x) * (v - uA x)) μ := by
      have hmv : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ v) 2 μ := memLp_const v
      have hdiff_lp : MemLp (fun x ↦ v - uA x) 2 μ := hmv.sub (Lp.memLp uA)
      have hchi_lp : MemLp (fun x ↦ charFun A x * pA x) 2 μ :=
        (Lp.memLp (chiMulCLM μ hA pA)).ae_eq (chiMulCLM_coeFn_mul μ hA pA)
      refine (hchi_lp.integrable_inner hdiff_lp).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    exact (hconst.sub huA_int).add hprod
  refine ae_nonneg_of_forall_setIntegral_nonneg hφ_int fun E hE _ ↦ ?_
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if x ∈ E then v else uA x
  have hw_eq : w = E.indicator (fun _ ↦ v) + Eᶜ.indicator uA := by
    ext x
    by_cases hx : x ∈ E <;> simp [w, hx]
  have hw_mem : MemLp w 2 μ := by
    rw [hw_eq]
    exact ((memLp_const v).indicator hE.nullMeasurableSet).add
      ((Lp.memLp uA).indicator hE.compl.nullMeasurableSet)
  let u : Lp ℝ 2 μ := hw_mem.toLp w
  have hu_nt : costIntegral μ g u ≠ ⊤ := by
    rw [costIntegral_eq_lintegral_of_ae_eq (μ := μ) g hw_mem.coeFn_toLp.symm]
    have hle : (fun x ↦ (g (w x)).toENNReal) ≤
        fun x ↦ (g v).toENNReal + (g (uA x)).toENNReal := fun x ↦ by
      by_cases hx : x ∈ E <;> simp [w, hx]
    have hgv_nt : (g v).toENNReal ≠ ⊤ :=
      EReal.toENNReal_ne_top_iff.mpr (mem_effDom_iff_ne_top.mp hv)
    have h1_lt : ∫⁻ _ : EuclideanSpace ℝ (Fin d), (g v).toENNReal ∂μ ≠ ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top hgv_nt (measure_ne_top μ Set.univ)
    have h2_lt : ∫⁻ x, (g (uA x)).toENNReal ∂μ ≠ ⊤ := by
      intro htop
      apply huA_nt
      rw [costIntegral_def, htop, EReal.coe_ennreal_top]
    have hsum_lt : ∫⁻ x, ((g v).toENNReal + (g (uA x)).toENNReal) ∂μ ≠ ⊤ := by
      have hm_uA : AEMeasurable (fun x ↦ (g (uA x)).toENNReal) μ :=
        hg.measurable.ereal_toENNReal.comp_aemeasurable (Lp.aestronglyMeasurable uA).aemeasurable
      rw [lintegral_add_right' _ hm_uA]
      exact ENNReal.add_ne_top.mpr ⟨h1_lt, h2_lt⟩
    have hint_lt : ∫⁻ x, (g (w x)).toENNReal ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top hsum_lt (lintegral_mono hle)
    rw [ne_eq, EReal.coe_ennreal_eq_top_iff]
    exact hint_lt
  have hineq := ae_variational_ineq_of_isSubproblemMin hg hmin hu_nt
  have hcongr : (fun x ↦ (g (u x)).toReal - (g (uA x)).toReal +
      (charFun A x * pA x) * (u x - uA x)) =ᵐ[μ] E.indicator φ := by
    filter_upwards [hw_mem.coeFn_toLp] with x hx
    rw [hx]
    by_cases hxE : x ∈ E
    · simp [w, φ, hxE]
    · simp [w, hxE]
  rw [integral_congr_ae hcongr, integral_indicator hE] at hineq
  exact hineq

/-- **Pointwise subdifferential optimality condition** (Proposition 2.5, Eq. `(2.7)`,
`top.tex:444–456`): under `(A1)`–`(A3)`, if `uA` minimizes `controlObj Ω S yd g β A hA`, then for
almost every `x ∈ Ω`, `-(χ_A(x) * p_A(x)) ∈ ∂g(u_A(x))`. -/
theorem subproblemMin_ae_mem_realSubdiff {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    ∀ᵐ x ∂(volume.restrict Ω),
      -(charFun A x * adjointOf Ω S yd A hA uA x) ∈ realSubdiff g (uA x) := by
  let μ := volume.restrict Ω
  let pA := adjointOf Ω S yd A hA uA
  have huA_nt : costIntegral μ g uA ≠ ⊤ := (controlObj_ne_top_of_isMin hg hmin).2
  obtain ⟨huA_top, -, -⟩ := costIntegral_integrable_of_ne_top hg huA_nt
  let D : Set ℝ := effDom g
  let Q : Set ℝ := ((Rat.cast '' (univ : Set ℚ)) ∩ interior D) ∪ (D \ interior D)
  have hQ_count : Q.Countable :=
    ((Set.countable_univ.image Rat.cast).mono inter_subset_left).union
      (finite_sdiff_interior_of_convex_real hg.convex_effDom).countable
  have hQ_sub : Q ⊆ D := union_subset (inter_subset_right.trans interior_subset) sdiff_subset
  have hQ_ae : ∀ᵐ x ∂μ, ∀ v ∈ Q,
      0 ≤ (g v).toReal - (g (uA x)).toReal + (charFun A x * pA x) * (v - uA x) :=
    (ae_ball_iff hQ_count).mpr fun v hv ↦ ae_subdiff_at_point hΩ hg hmin (hQ_sub hv)
  have hg_conv : ConvexOn ℝ D (fun y ↦ (g y).toReal) := by
    have heq : D = {y | g y ≠ ⊤} := by
      ext y; exact mem_effDom_iff_ne_top
    exact heq ▸ TauCeti.convexOn_toReal hg.convex_epigraph hg.ne_bot
  have hg_cont : ContinuousOn (fun y ↦ (g y).toReal) (interior D) := hg_conv.continuousOn_interior
  filter_upwards [huA_top, hQ_ae] with x hux hQx
  refine mem_realSubdiff_iff.mpr ⟨hg.ne_bot _, hux, fun v ↦ ?_⟩
  by_cases hv : v ∈ D
  · have hreal : (g (uA x)).toReal + (v - uA x) * (-(charFun A x * pA x)) ≤ (g v).toReal := by
      by_cases hv_int : v ∈ interior D
      · have hrats : ∀ n : ℕ, ∃ q : ℚ, v < (q : ℝ) ∧ (q : ℝ) < v + 1 / ((n : ℝ) + 1) :=
          fun n ↦ exists_rat_btwn (lt_add_of_pos_right v (by positivity))
        choose q hq_gt hq_lt using hrats
        have hlim_rhs : Tendsto (fun n : ℕ ↦ v + 1 / ((n : ℝ) + 1)) atTop (𝓝 v) := by
          simpa only [add_zero] using
            tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 v) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
            (fun n ↦ (hq_gt n).le) (fun n ↦ (hq_lt n).le)
        have hq_mem_int : ∀ᶠ n in atTop, (q n : ℝ) ∈ interior D :=
          hq_lim.eventually (isOpen_interior.mem_nhds hv_int)
        have hq_within : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝[interior D] v) :=
          tendsto_nhdsWithin_iff.mpr ⟨hq_lim, hq_mem_int⟩
        have hq_glim : Tendsto (fun n : ℕ ↦ (g (q n : ℝ)).toReal) atTop (𝓝 (g v).toReal) :=
          (hg_cont v hv_int).tendsto.comp hq_within
        have hq_lhs_lim : Tendsto (fun n : ℕ ↦
            (g (uA x)).toReal + ((q n : ℝ) - uA x) * (-(charFun A x * pA x))) atTop
            (𝓝 ((g (uA x)).toReal + (v - uA x) * (-(charFun A x * pA x)))) :=
          tendsto_const_nhds.add ((hq_lim.sub_const _).mul_const _)
        have hq_ineq : ∀ᶠ n in atTop,
            (g (uA x)).toReal + ((q n : ℝ) - uA x) * (-(charFun A x * pA x)) ≤
              (g (q n : ℝ)).toReal := by
          filter_upwards [hq_mem_int] with n hn
          have hqQ : (q n : ℝ) ∈ Q := Or.inl ⟨⟨q n, mem_univ _, rfl⟩, hn⟩
          linarith [hQx (q n : ℝ) hqQ]
        exact le_of_tendsto_of_tendsto hq_lhs_lim hq_glim hq_ineq
      · have hvQ : v ∈ Q := Or.inr ⟨hv, hv_int⟩
        linarith [hQx v hvQ]
    have hv_nt : g v ≠ ⊤ := mem_effDom_iff_ne_top.mp hv
    rw [← EReal.coe_toReal hux (hg.ne_bot _), ← EReal.coe_toReal hv_nt (hg.ne_bot _),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hreal
  · have hv_top : g v = ⊤ := by
      by_contra hnt
      exact hv (mem_effDom_iff_ne_top.mpr hnt)
    rw [hv_top]
    exact le_top

private lemma mem_realSubdiff_iff_isMinOn_hamiltonian {g : ℝ → EReal}
    (hg : IsAdmissibleCost g) {u c : ℝ} :
    -c ∈ realSubdiff g u ↔ IsMinOn (fun v : ℝ ↦ ((c * v : ℝ) : EReal) + g v) Set.univ u := by
  rw [mem_realSubdiff_iff, isMinOn_univ_iff]
  refine ⟨fun ⟨hbot, htop, hle⟩ v ↦ ?_, fun hmin ↦ ?_⟩
  · induction hgv : g v with
    | top => rw [EReal.coe_add_top]; exact le_top
    | bot => exact False.elim (hg.ne_bot v hgv)
    | coe s =>
      have h1 := hle v
      rw [hgv, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · have h0 := hmin 0
    rw [mul_zero, EReal.coe_zero, zero_add, hg.map_zero] at h0
    have htop : g u ≠ ⊤ := by
      intro hu
      rw [hu, EReal.coe_add_top] at h0
      exact (EReal.coe_lt_top (0 : ℝ)).not_ge (by simp at h0)
    refine ⟨hg.ne_bot u, htop, fun v ↦ ?_⟩
    induction hgv : g v with
    | top => exact le_top
    | bot => exact False.elim (hg.ne_bot v hgv)
    | coe s =>
      have hv := hmin v
      rw [hgv, ← EReal.coe_toReal htop (hg.ne_bot u), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hv
      rw [← EReal.coe_toReal htop (hg.ne_bot u), ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- **Pontryagin maximum principle** (Proposition 2.5, Eq. `(2.8)`, `top.tex:444–456`): under
`(A1)`–`(A3)`, every minimizer `uA` of `(P_A)` minimizes `v ↦ χ_A(x) * p_A(x) * v + g(v)`
pointwise a.e. -/
theorem subproblemMin_ae_isMinOn_hamiltonian {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    ∀ᵐ x ∂(volume.restrict Ω),
      IsMinOn (fun v : ℝ ↦ ((charFun A x * adjointOf Ω S yd A hA uA x * v : ℝ) : EReal) + g v)
        Set.univ (uA x) := by
  filter_upwards [subproblemMin_ae_mem_realSubdiff hΩ hg hmin] with x hx
  exact (mem_realSubdiff_iff_isMinOn_hamiltonian hg).mp hx

/-- Under `(A1)`–`(A4)`, the pointwise Hamiltonian minimizer in
`subproblemMin_ae_isMinOn_hamiltonian` is uniquely attained at `uA x` for almost every
`x ∈ Ω`. -/
theorem subproblemMin_ae_unique_hamiltonian {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    ∀ᵐ x ∂(volume.restrict Ω),
      IsMinOn (fun v : ℝ ↦ ((charFun A x * adjointOf Ω S yd A hA uA x * v : ℝ) : EReal) + g v)
        Set.univ (uA x) ∧
      ∃! v : ℝ, IsMinOn
        (fun w : ℝ ↦ ((charFun A x * adjointOf Ω S yd A hA uA x * w : ℝ) : EReal) + g w)
        Set.univ v := by
  filter_upwards [subproblemMin_ae_mem_realSubdiff hΩ hg hmin] with x hx_sub
  have hx_min := (mem_realSubdiff_iff_isMinOn_hamiltonian hg).mp hx_sub
  refine ⟨hx_min, uA x, hx_min, fun w hw_min ↦ ?_⟩
  have hw_sub := (mem_realSubdiff_iff_isMinOn_hamiltonian hg).mpr hw_min
  have hmono := hμ.toIsStrongConvexCost.subgrad_mono hg hx_sub hw_sub
  have hsq : μ * (w - uA x) ^ 2 ≤ 0 := by linarith
  have hzero : (w - uA x) ^ 2 = 0 := by nlinarith [hμ.mu_pos, sq_nonneg (w - uA x)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)

end OptimalityConditions

section UniformBounds

/-- Canonical uniform bound `M(y_d, μ) := ‖y_d‖ + ‖y_d‖ / √μ + 1` on `‖y_A - y_d‖ + ‖u_A‖`. -/
def boundM {Y : Type*} [NormedAddCommGroup Y] (yd : Y) (μ : ℝ) : ℝ :=
  ‖yd‖ + ‖yd‖ / Real.sqrt μ + 1

/-- Definitional unfolding of `boundM`. -/
theorem boundM_def {Y : Type*} [NormedAddCommGroup Y] (yd : Y) (μ : ℝ) :
    boundM yd μ = ‖yd‖ + ‖yd‖ / Real.sqrt μ + 1 := by rfl

/-- Positivity `0 < boundM yd μ`. -/
theorem boundM_pos {Y : Type*} [NormedAddCommGroup Y] (yd : Y) (μ : ℝ) :
    0 < boundM yd μ := by
  rw [boundM_def]
  have h1 : 0 ≤ ‖yd‖ := norm_nonneg yd
  have h2 : 0 ≤ ‖yd‖ / Real.sqrt μ := div_nonneg (norm_nonneg yd) (Real.sqrt_nonneg μ)
  linarith

/-- **Uniform $L^2(\Omega)$ and tracking bound** (Lemma 2.6, `top.tex:472–478`): under
`(A2)`–`(A4)`, every minimizer `uA` of `(P_A)` satisfies `‖y_A - y_d‖ + ‖u_A‖ ≤ boundM yd μ`. -/
theorem lem_bound_uy {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    ‖stateOf Ω S A hA uA - yd‖ + ‖uA‖ ≤ boundM yd μ := by
  have hle : controlObj Ω S yd g β A hA uA ≤ controlObj Ω S yd g β A hA 0 :=
    isSubproblemMin_iff.mp hmin 0
  rw [controlObj_zero S yd hg.map_zero β hA, controlObj_def, ← stateOf_def] at hle
  have hcoerc := coe_mul_norm_sq_le_costIntegral hg hμ.toIsStrongConvexCost uA
  have hcomb : (((1 / 2 : ℝ) * ‖stateOf Ω S A hA uA - yd‖ ^ 2 +
      ∫ x in A, β x ∂(volume.restrict Ω) : ℝ) : EReal) + ((μ / 2 * ‖uA‖ ^ 2 : ℝ) : EReal) ≤
      (((1 / 2 : ℝ) * ‖yd‖ ^ 2 + ∫ x in A, β x ∂(volume.restrict Ω) : ℝ) : EReal) :=
    (add_le_add le_rfl hcoerc).trans hle
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hcomb
  have hsum : ‖stateOf Ω S A hA uA - yd‖ ^ 2 + μ * ‖uA‖ ^ 2 ≤ ‖yd‖ ^ 2 := by linarith
  have hy_sq : ‖stateOf Ω S A hA uA - yd‖ ^ 2 ≤ ‖yd‖ ^ 2 := by
    have hnn : 0 ≤ μ * ‖uA‖ ^ 2 := mul_nonneg hμ.mu_pos.le (sq_nonneg _)
    linarith
  have hy : ‖stateOf Ω S A hA uA - yd‖ ≤ ‖yd‖ := by
    nlinarith [norm_nonneg (stateOf Ω S A hA uA - yd), norm_nonneg yd]
  have hu_sq : μ * ‖uA‖ ^ 2 ≤ ‖yd‖ ^ 2 := by
    have hnn : 0 ≤ ‖stateOf Ω S A hA uA - yd‖ ^ 2 := sq_nonneg _
    linarith
  have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ.mu_pos
  have hu_mul : Real.sqrt μ * ‖uA‖ ≤ ‖yd‖ := by
    have hsq' : (Real.sqrt μ * ‖uA‖) ^ 2 ≤ ‖yd‖ ^ 2 := by
      calc (Real.sqrt μ * ‖uA‖) ^ 2 = (Real.sqrt μ) ^ 2 * ‖uA‖ ^ 2 := by ring
        _ = μ * ‖uA‖ ^ 2 := by rw [Real.sq_sqrt hμ.mu_pos.le]
        _ ≤ ‖yd‖ ^ 2 := hu_sq
    nlinarith [mul_nonneg hsqrt_pos.le (norm_nonneg uA), norm_nonneg yd]
  have hu : ‖uA‖ ≤ ‖yd‖ / Real.sqrt μ := (le_div_iff₀' hsqrt_pos).mpr hu_mul
  rw [boundM_def]
  linarith

/-- Canonical uniform $L^q(\Omega)$ bound `boundP hS μ := 2 * max 1 (max P₀ (2 / μ * P₀))`, where
`P₀ := ‖sstarSLift hS‖ * boundM yd μ + ‖hS.memLp_adjoint_yd.toLp (S.adjoint yd : ...)‖`.
The factor `2` ensures both `‖uA‖_{L^q}, ‖pA‖_{L^q} ≤ boundP / 2` and pairwise envelope bounds
`‖max(|u_1|, |u_2|)‖_{L^q} ≤ boundP`. -/
def boundP {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasSmoothingOperator S yd q) (μ : ℝ) : ℝ :=
  let P₀ : ℝ := ‖sstarSLift hS‖ * boundM yd μ +
    ‖hS.memLp_adjoint_yd.toLp (S.adjoint yd : EuclideanSpace ℝ (Fin d) → ℝ)‖
  2 * max 1 (max P₀ (2 / μ * P₀))

/-- Definitional unfolding of `boundP`. -/
theorem boundP_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasSmoothingOperator S yd q) (μ : ℝ) :
    boundP hS μ =
      let P₀ : ℝ := ‖sstarSLift hS‖ * boundM yd μ +
        ‖hS.memLp_adjoint_yd.toLp (S.adjoint yd : EuclideanSpace ℝ (Fin d) → ℝ)‖
      2 * max 1 (max P₀ (2 / μ * P₀)) := by rfl

/-- Positivity `0 < boundP hS μ`. -/
theorem boundP_pos {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasSmoothingOperator S yd q) (μ : ℝ) :
    0 < boundP hS μ := by
  rw [boundP_def]
  exact mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

private lemma coeFn_sub_ae_eq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {q : ℝ≥0∞} {a b : Lp ℝ q μ} {a' b' : Lp ℝ 2 μ}
    (ha : ⇑a =ᵐ[μ] ⇑a') (hb : ⇑b =ᵐ[μ] ⇑b') :
    ⇑(a - b) =ᵐ[μ] ⇑(a' - b') := by
  filter_upwards [Lp.coeFn_sub a b, Lp.coeFn_sub a' b', ha, hb] with x hx1 hx2 hxa hxb
  rw [hx1, hx2, Pi.sub_apply, Pi.sub_apply, hxa, hxb]

private lemma adjointOf_memLp_and_bound_aux {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    MemLp (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω) ∧
      (eLpNorm (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) q
        (volume.restrict Ω)).toReal ≤
        ‖sstarSLift hS‖ * boundM yd μ +
          ‖hS.memLp_adjoint_yd.toLp (S.adjoint yd : EuclideanSpace ℝ (Fin d) → ℝ)‖ := by
  let pLq : Lp ℝ q (volume.restrict Ω) :=
    sstarSLift hS (chiMulCLM (volume.restrict Ω) hA uA) -
      hS.memLp_adjoint_yd.toLp (S.adjoint yd : EuclideanSpace ℝ (Fin d) → ℝ)
  have hadj : adjointOf Ω S yd A hA uA =
      S.adjoint (S (chiMulCLM (volume.restrict Ω) hA uA)) - S.adjoint yd := by
    rw [adjointOf_def, stateOf_def]
    exact ContinuousLinearMap.map_sub _ _ _
  have hpLq : (pLq : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
      ⇑(S.adjoint (S (chiMulCLM (volume.restrict Ω) hA uA)) - S.adjoint yd) :=
    coeFn_sub_ae_eq (sstarSLift_coeFn hS (chiMulCLM (volume.restrict Ω) hA uA))
      hS.memLp_adjoint_yd.coeFn_toLp
  have hae : (pLq : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
      (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) :=
    hpLq.trans (Filter.EventuallyEq.of_eq
      (congrArg (fun f : Lp ℝ 2 (volume.restrict Ω) ↦ (f : EuclideanSpace ℝ (Fin d) → ℝ))
        hadj.symm))
  have hmem : MemLp (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) q
      (volume.restrict Ω) :=
    (Lp.memLp pLq).ae_eq hae
  have hnorm_eq : (eLpNorm (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) q
      (volume.restrict Ω)).toReal = ‖pLq‖ := by
    rw [eLpNorm_congr_ae hae.symm, Lp.norm_def]
  have huA_le : ‖uA‖ ≤ boundM yd μ := by
    have huy := lem_bound_uy hg hμ hmin
    linarith [norm_nonneg (stateOf Ω S A hA uA - yd)]
  have hchi_le : ‖chiMulCLM (volume.restrict Ω) hA uA‖ ≤ boundM yd μ :=
    (norm_chiMulCLM_le (volume.restrict Ω) hA uA).trans huA_le
  have hlift_le : ‖sstarSLift hS (chiMulCLM (volume.restrict Ω) hA uA)‖ ≤
      ‖sstarSLift hS‖ * boundM yd μ :=
    ((sstarSLift hS).le_opNorm _).trans (mul_le_mul_of_nonneg_left hchi_le (norm_nonneg _))
  have hpLq_le : ‖pLq‖ ≤ ‖sstarSLift hS‖ * boundM yd μ +
      ‖hS.memLp_adjoint_yd.toLp (S.adjoint yd : EuclideanSpace ℝ (Fin d) → ℝ)‖ :=
    (norm_sub_le _ _).trans (add_le_add hlift_le le_rfl)
  rw [← hnorm_eq] at hpLq_le
  exact ⟨hmem, hpLq_le⟩

/-- Under `(A2)`–`(A5)`, `adjointOf Ω S yd A hA uA` lies in `L^q(Ω)` (including `q = ⊤`) with
norm at most `boundP hS μ / 2`. -/
theorem memLp_p_of_isSubproblemMin {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    MemLp (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω) ∧
      (eLpNorm (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) q
        (volume.restrict Ω)).toReal ≤ boundP hS μ / 2 := by
  obtain ⟨hmem, hle⟩ := adjointOf_memLp_and_bound_aux hg hμ hS hmin
  refine ⟨hmem, hle.trans ?_⟩
  rw [boundP_def]
  have hmax : ∀ a b : ℝ, a ≤ 2 * max 1 (max a b) / 2 := fun a b ↦ by
    have : a ≤ max a b := le_max_left a b
    have : max a b ≤ max 1 (max a b) := le_max_right 1 _
    linarith
  exact hmax _ _

/-- Under `(A1)`–`(A5)`, every minimizer `uA` of `(P_A)` lies in `L^q(Ω)` (including `q = ⊤`)
with norm at most `boundP hS μ / 2`. -/
theorem memLp_u_of_isSubproblemMin {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    MemLp (uA : EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω) ∧
      (eLpNorm (uA : EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω)).toReal ≤
        boundP hS μ / 2 := by
  let μ_vol := volume.restrict Ω
  let pA := adjointOf Ω S yd A hA uA
  obtain ⟨hpA_mem, hpA_P₀⟩ := adjointOf_memLp_and_bound_aux hg hμ hS hmin
  have hae_bound : ∀ᵐ x ∂μ_vol, ‖uA x‖ ≤ ‖((2 / μ) • (pA : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ := by
    filter_upwards [subproblemMin_ae_isMinOn_hamiltonian hΩ hg hmin] with x hx
    have h0 := isMinOn_iff.mp hx 0 (mem_univ 0)
    rw [mul_zero, EReal.coe_zero, zero_add, hg.map_zero] at h0
    have hgt : g (uA x) ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_add_top] at h0
      exact (EReal.coe_lt_top (0 : ℝ)).not_ge (by simp at h0)
    have hcoerc := hμ.toIsStrongConvexCost.coercive hg (uA x)
    rw [← EReal.coe_toReal hgt (hg.ne_bot _), ← EReal.coe_add, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at h0
    rw [← EReal.coe_toReal hgt (hg.ne_bot _), EReal.coe_le_coe_iff] at hcoerc
    have hquad : μ / 2 * |uA x| ^ 2 ≤ |pA x| * |uA x| := by
      rw [sq_abs]
      have h1 : μ / 2 * (uA x) ^ 2 ≤ -(charFun A x * pA x * uA x) := by linarith
      have h2 : -(charFun A x * pA x * uA x) ≤ |charFun A x * pA x * uA x| := neg_le_abs _
      have hchi := charFun_nonneg_le_one A x
      have h3 : |charFun A x * pA x * uA x| ≤ |pA x| * |uA x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hchi.1]
        have hpa : 0 ≤ |pA x| * |uA x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        calc charFun A x * |pA x| * |uA x|
            ≤ 1 * |pA x| * |uA x| := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hchi.2 (abs_nonneg _)) (abs_nonneg _)
          _ = |pA x| * |uA x| := by rw [one_mul]
      exact h1.trans (h2.trans h3)
    have hu_le : |uA x| ≤ (2 / μ) * |pA x| := by
      rcases eq_or_lt_of_le (abs_nonneg (uA x)) with h0 | hpos
      · rw [← h0]; exact mul_nonneg (div_nonneg zero_le_two hμ.mu_pos.le) (abs_nonneg _)
      · have h1 : μ / 2 * |uA x| ≤ |pA x| := by
          have hmul : (μ / 2 * |uA x|) * |uA x| ≤ |pA x| * |uA x| := by
            calc (μ / 2 * |uA x|) * |uA x| = μ / 2 * |uA x| ^ 2 := by ring
              _ ≤ |pA x| * |uA x| := hquad
          exact le_of_mul_le_mul_right hmul hpos
        have h2 := mul_le_mul_of_nonneg_left h1 (div_pos zero_lt_two hμ.mu_pos).le
        have h3 : (2 / μ) * (μ / 2 * |uA x|) = |uA x| := by
          have hμne : μ ≠ 0 := hμ.mu_pos.ne'
          field_simp [hμne]
        rwa [h3] at h2
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos zero_lt_two hμ.mu_pos)]
    exact hu_le
  have hu_mem : MemLp (uA : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol :=
    MemLp.mono (hpA_mem.const_smul (2 / μ)) (Lp.aestronglyMeasurable uA) hae_bound
  have heLp_le : eLpNorm (uA : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol ≤
      ENNReal.ofReal (2 / μ) * eLpNorm (pA : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol := by
    calc eLpNorm (uA : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol
        ≤ eLpNorm ((2 / μ) • (pA : EuclideanSpace ℝ (Fin d) → ℝ)) q μ_vol :=
          eLpNorm_mono_ae (Lp.aestronglyMeasurable uA) hae_bound
      _ = ‖(2 / μ : ℝ)‖ₑ * eLpNorm (pA : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol :=
          eLpNorm_const_smul (2 / μ) (pA : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol
      _ = ENNReal.ofReal (2 / μ) * eLpNorm (pA : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol := by
          rw [Real.eNorm_of_nonneg (div_pos zero_lt_two hμ.mu_pos).le]
  have hmul_nt : ENNReal.ofReal (2 / μ) * eLpNorm (pA : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpA_mem.eLpNorm_lt_top.ne
  have htoReal : (eLpNorm (uA : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol).toReal ≤
      (2 / μ) * (eLpNorm (pA : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol).toReal := by
    have h1 := ENNReal.toReal_mono hmul_nt heLp_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos zero_lt_two hμ.mu_pos).le] at h1
  refine ⟨hu_mem, htoReal.trans ?_⟩
  have hscaled : (2 / μ) * (eLpNorm (pA : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol).toReal ≤
      (2 / μ) * (‖sstarSLift hS‖ * boundM yd μ +
        ‖hS.memLp_adjoint_yd.toLp (S.adjoint yd : EuclideanSpace ℝ (Fin d) → ℝ)‖) :=
    mul_le_mul_of_nonneg_left hpA_P₀ (div_pos zero_lt_two hμ.mu_pos).le
  refine hscaled.trans ?_
  rw [boundP_def]
  have hmax : ∀ a b : ℝ, b ≤ 2 * max 1 (max a b) / 2 := fun a b ↦ by
    have : b ≤ max a b := le_max_right a b
    have : max a b ≤ max 1 (max a b) := le_max_right 1 _
    linarith
  exact hmax _ _

/-- **Uniform $L^q(\Omega)$ control and adjoint bounds** (Corollary 2.7, `top.tex:489–495`): under
`(A1)`–`(A5)` (for all `q : ℝ≥0∞` with `6 < q`, including `q = ⊤`), both `uA` and
`adjointOf Ω S yd A hA uA` belong to `L^q(Ω)` with `L^q`-norm bounded uniformly in `A` by
`boundP hS μ / 2 ≤ boundP hS μ`. -/
theorem cor_linfty_bound {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    MemLp (uA : EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω) ∧
      (eLpNorm (uA : EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω)).toReal ≤
        boundP hS μ / 2 ∧
      (eLpNorm (uA : EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω)).toReal ≤ boundP hS μ ∧
      MemLp (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω) ∧
      (eLpNorm (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) q
        (volume.restrict Ω)).toReal ≤ boundP hS μ / 2 ∧
      (eLpNorm (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) q
        (volume.restrict Ω)).toReal ≤ boundP hS μ := by
  obtain ⟨hu_mem, hu_le⟩ := memLp_u_of_isSubproblemMin hΩ hg hμ hS hmin
  obtain ⟨hp_mem, hp_le⟩ := memLp_p_of_isSubproblemMin hg hμ hS hmin
  have hhalf : boundP hS μ / 2 ≤ boundP hS μ := by linarith [boundP_pos hS μ]
  exact ⟨hu_mem, hu_le, hu_le.trans hhalf, hp_mem, hp_le, hp_le.trans hhalf⟩

end UniformBounds

end Papers.arxiv_2211_12246

end
