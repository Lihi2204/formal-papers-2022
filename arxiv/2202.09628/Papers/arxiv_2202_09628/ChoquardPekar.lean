module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bailleul, H. Eulry, T. Robert,
   "Variational methods for some singular stochastic elliptic PDEs", arXiv:2202.09628v2,
   https://arxiv.org/abs/2202.09628. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.BallAnnulusBounds
public import PaperLib.Geometry.Riemannian.FlatTorus
public import PaperLib.Optimization.Minimax.KyFanMinimax
public import Papers.arxiv_2202_09628.Defs
public import Papers.arxiv_2202_09628.EnergyRegularity
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Non-Variational Singular Choquard–Pekar Equations on $\mathbb{T}^2$ (`arXiv:2202.09628v2`)

Formalization of Section 4 (, `main.tex:1148-1267`) of
I. Bailleul, H. Eulry, and T. Robert, *Variational methods for some singular stochastic elliptic
PDEs* (`arXiv:2202.09628v2`), establishing Ghoussoub's self-dual variational principle on real
Hilbert spaces, Young's $L^1 * L^2 \to L^2$ convolution inequality on the flat 2-torus
$\mathbb{T}^2$, and existence of weak solutions to the non-variational singular Choquard–Pekar
equation $(-H_c + a) u = (w \star |u|^p) |u|^{q - 2} u$ and its general extension
$(-H_c + a) u = (w \star f(u)) g(u)$.

## Main declarations

- `Papers.arxiv_2202_09628.thm_ghoussoub`: Theorem 15 (,
  `main.tex:1181-1194`), specializing Ghoussoub's self-dual variational principle to real Hilbert
  spaces with the repaired conjugate argument $-\Lambda u$.
- `Papers.arxiv_2202_09628.torusConv`, `Papers.arxiv_2202_09628.torusConv_def`,
  `Papers.arxiv_2202_09628.torusConv_nonpos`, `Papers.arxiv_2202_09628.memLp_two_torusConv`,
  `Papers.arxiv_2202_09628.eLpNorm_torusConv_two_le`,
  `Papers.arxiv_2202_09628.norm_toLp_torusConv_le`: convolution on the flat 2-torus
  `UnitAddTorus.FlatRiemannian 2`, sign preservation, and Young's $L^1 * L^2 \to L^2$ bound.
- `Papers.arxiv_2202_09628.signedPow`, `Papers.arxiv_2202_09628.signedPow_def`,
  `Papers.arxiv_2202_09628.abs_signedPow`, `Papers.arxiv_2202_09628.signedPow_mul_self`,
  `Papers.arxiv_2202_09628.continuous_signedPow`: signed power nonlinearity
  $z \mapsto |z|^{q - 2} z$ for $q > 1$.
- `Papers.arxiv_2202_09628.IsWeakChoquardPekarSolution`,
  `Papers.arxiv_2202_09628.IsWeakChoquardPekarGeneralSolution`: weak solution predicates for
  Equation `\eqref{EqChoquardPekar}` and its general $(w \star f(u)) g(u)$ form.
- `Papers.arxiv_2202_09628.thm_choquard_pekar_general`,
  `Papers.arxiv_2202_09628.thm_choquard_pekar`: Theorem 16 (,
  `main.tex:1214-1258`) and the general nonlinearity extension (`main.tex:1262-1266`).

## Source correspondence & formalization notes

- Section 4, Theorem 15 (, `main.tex:1181-1194`): `thm_ghoussoub`.
- Section 4, Equation `\eqref{EqChoquardPekar}` (`main.tex:1154-1156`):
  `IsWeakChoquardPekarSolution`.
- Section 4, Theorem 16 (, `main.tex:1214-1258`) and general extension
  (`main.tex:1262-1266`): `thm_choquard_pekar`, `IsWeakChoquardPekarGeneralSolution`,
  `thm_choquard_pekar_general`.
- See `Papers/arxiv_2202_09628/README.md` (`## Formalization Notes`) for the sign $-\Lambda u$ in
  Theorem 15 and the explicit sign/coercivity assumptions on $f, g$ in the general extension.
-/

public section

open Bundle ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2202_09628

/-! ### 1. Theorem 15: Ghoussoub's self-dual variational principle -/

section GhoussoubHilbert

/-- **Theorem 15 (, `main.tex:1181-1194`)**: let $E$ be a real Hilbert
space, $\varphi : E \to \mathbb{R}$ be lower semicontinuous and convex, and
$\Lambda : E \to E'$ be weakly regular on balls. Then Ghoussoub's self-dual functional satisfies
$I(u) = \varphi(u) + \varphi^*(-\Lambda u) + (\Lambda u)(u) \ge 0$ for all $u \in E$, and if
$\varphi(u) + (\Lambda u)(u) \to +\infty$ as $\|u\|_E \to +\infty$, then $I$ attains its minimum
$0$ at some point $\bar{u} \in E$ where $-\Lambda \bar{u} \in \partial \varphi(\bar{u})$. -/
theorem thm_ghoussoub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : E → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ)
    {Λ : E → StrongDual ℝ E} (hΛ : Optimization.IsWeaklyRegularOnBalls Λ)
    (hcoerc : Tendsto (fun u : E ↦ φ u + Λ u u) (Bornology.cobounded E) atTop) :
    (∀ u : E, Optimization.ghoussoubFunctional φ Λ u =
        (φ u : EReal) +
          TauCeti.fenchelConjugate (Optimization.dualEvalBilin E) (fun v ↦ (φ v : EReal)) (-Λ u) +
          (Λ u u : EReal)) ∧
      (∀ u : E, 0 ≤ Optimization.ghoussoubFunctional φ Λ u) ∧
      ∃ uBar : E, Optimization.ghoussoubFunctional φ Λ uBar = 0 ∧
        -Λ uBar ∈ TauCeti.subdifferential (Optimization.dualEvalBilin E)
          (fun v ↦ (φ v : EReal)) uBar :=
  ⟨Optimization.ghoussoubFunctional_eq_add_fenchelConjugate φ Λ,
   Optimization.ghoussoubFunctional_nonneg φ Λ,
   Optimization.ghoussoub_selfDual_minimization_of_tendsto_cobounded hφ_conv hφ_lsc hΛ hcoerc⟩

private lemma fderiv_eq_of_mem_subdifferential {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {φ' : StrongDual ℝ E} {u : E} (hφ_deriv : HasFDerivAt φ φ' u)
    {p : StrongDual ℝ E}
    (hp : p ∈ TauCeti.subdifferential (Optimization.dualEvalBilin E) (fun v ↦ (φ v : EReal)) u) :
    ∀ h : E, φ' h = p h := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hp
  have hle : ∀ h : E, p h ≤ φ' h := fun h ↦ by
    let g : ℝ → ℝ := fun t ↦ φ (u + t • h)
    have hg_deriv : HasDerivAt g (φ' h) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ u + t • h) (0 + (1 : ℝ) • h) 0 :=
        (hasDerivAt_const (0 : ℝ) u).add ((hasDerivAt_id (0 : ℝ)).smul_const h)
      rw [zero_add, one_smul] at hlin
      have hφ0 : HasFDerivAt φ φ' (u + (0 : ℝ) • h) := by simpa using hφ_deriv
      exact hφ0.comp_hasDerivAt 0 hlin
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (g t - g 0)) (𝓝[>] (0 : ℝ)) (𝓝 (φ' h)) := by
      have hs := hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv
      simp_rw [zero_add] at hs
      exact hs.mono_left (nhdsWithin_mono 0 fun _ (ht : (0 : ℝ) < _) ↦ ht.ne')
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hslope ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Set.Ioi (0 : ℝ))
    have h1 := hp (u + t • h)
    rw [Optimization.dualEvalBilin_apply, add_sub_cancel_left, map_smul, smul_eq_mul] at h1
    have h2 : t * p h ≤ g t - g 0 := by dsimp [g]; simp only [zero_smul, add_zero]; linarith
    rw [smul_eq_mul, le_inv_mul_iff₀ ht]
    linarith
  intro h
  refine le_antisymm ?_ (hle h)
  have hneg := hle (-h)
  rw [map_neg, map_neg] at hneg
  linarith

end GhoussoubHilbert

/-! ### 2. Convolution on $\mathbb{T}^2$ and Young's $L^1 * L^2 \to L^2$ inequality -/

section TorusConvolution

private noncomputable def torusVol2 : Measure (UnitAddTorus.FlatRiemannian 2) :=
  TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
    (UnitAddTorus.FlatRiemannian 2)

private noncomputable def flatTorusMeasEquiv :
    UnitAddTorus.FlatRiemannian 2 ≃ᵐ UnitAddTorus (Fin 2) :=
  (TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric 2)).toMeasurableEquiv

private lemma flatTorusMeasEquiv_apply (x : UnitAddTorus.FlatRiemannian 2) :
    flatTorusMeasEquiv x = x.ofWithMetric := by
  simp [flatTorusMeasEquiv]

private lemma flatTorusMeasEquiv_symm_apply (z : UnitAddTorus (Fin 2)) :
    flatTorusMeasEquiv.symm z =
      TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2) z := by
  simp [flatTorusMeasEquiv]

private lemma measurePreserving_flatTorusMeasEquiv :
    MeasurePreserving flatTorusMeasEquiv torusVol2 (volume : Measure (UnitAddTorus (Fin 2))) where
  measurable := flatTorusMeasEquiv.measurable
  map_eq := by
    have hfn : (⇑flatTorusMeasEquiv : UnitAddTorus.FlatRiemannian 2 → UnitAddTorus (Fin 2)) =
        TauCeti.WithMetric.ofWithMetric := funext flatTorusMeasEquiv_apply
    rw [hfn]
    exact (UnitAddTorus.measurePreserving_ofWithMetric_flatRiemannian 2).map_eq

private lemma measurePreserving_flatTorusMeasEquiv_symm :
    MeasurePreserving flatTorusMeasEquiv.symm (volume : Measure (UnitAddTorus (Fin 2)))
      torusVol2 :=
  measurePreserving_flatTorusMeasEquiv.symm

private lemma measurePreserving_torus_sub_left (x : UnitAddTorus (Fin 2)) :
    MeasurePreserving (fun y : UnitAddTorus (Fin 2) ↦ x - y)
      (volume : Measure (UnitAddTorus (Fin 2))) (volume : Measure (UnitAddTorus (Fin 2))) := by
  have : (volume : Measure (UnitAddTorus (Fin 2))).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular volume
  exact Measure.measurePreserving_sub_left volume x

/-- Convolution $(w \star g)(x) = \int_{\mathbb{T}^2} w(x - y) g(y)\,\mathrm{d}y$ on the flat
2-dimensional unit torus `UnitAddTorus.FlatRiemannian 2`. -/
noncomputable def torusConv (w g : UnitAddTorus.FlatRiemannian 2 → ℝ)
    (x : UnitAddTorus.FlatRiemannian 2) : ℝ :=
  ∫ y, w (TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
      (x.ofWithMetric - y.ofWithMetric)) * g y
    ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))

/-- Definitional characterization of `torusConv`. -/
theorem torusConv_def (w g : UnitAddTorus.FlatRiemannian 2 → ℝ)
    (x : UnitAddTorus.FlatRiemannian 2) :
    torusConv w g x =
      ∫ y, w (TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
          (x.ofWithMetric - y.ofWithMetric)) * g y
        ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2)) := by
  rfl

/-- If $w \le 0$ a.e. and $g \ge 0$ a.e. on $\mathbb{T}^2$, then $(w \star g)(x) \le 0$ for every
$x \in \mathbb{T}^2$. -/
theorem torusConv_nonpos {w g : UnitAddTorus.FlatRiemannian 2 → ℝ}
    (hw_nonpos : ∀ᵐ x ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)), w x ≤ 0)
    (hg_nonneg : ∀ᵐ x ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)), 0 ≤ g x)
    (x : UnitAddTorus.FlatRiemannian 2) :
    torusConv w g x ≤ 0 := by
  let shift : UnitAddTorus.FlatRiemannian 2 → UnitAddTorus.FlatRiemannian 2 :=
    fun y ↦ flatTorusMeasEquiv.symm (x.ofWithMetric - flatTorusMeasEquiv y)
  have hmp_shift : MeasurePreserving shift torusVol2 torusVol2 :=
    measurePreserving_flatTorusMeasEquiv_symm.comp
      ((measurePreserving_torus_sub_left x.ofWithMetric).comp measurePreserving_flatTorusMeasEquiv)
  have hw_shift : ∀ᵐ y ∂torusVol2, w (shift y) ≤ 0 :=
    hmp_shift.quasiMeasurePreserving.ae hw_nonpos
  rw [torusConv_def]
  refine integral_nonpos_of_ae ?_
  filter_upwards [hw_shift, hg_nonneg] with y hwy hgy
  dsimp only [shift] at hwy
  rw [flatTorusMeasEquiv_apply, flatTorusMeasEquiv_symm_apply] at hwy
  exact mul_nonpos_of_nonpos_of_nonneg hwy hgy

private lemma conv_abs_lintegral_ne_top {a b : UnitAddTorus (Fin 2) → ℝ}
    (ha_meas : Measurable a) (hb_meas : Measurable b)
    (ha : Integrable a (volume : Measure (UnitAddTorus (Fin 2))))
    (hb : Integrable b (volume : Measure (UnitAddTorus (Fin 2)))) :
    (∫⁻ p : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2),
        ENNReal.ofReal (|a (p.1 - p.2)| * |b p.2|)
          ∂((volume : Measure (UnitAddTorus (Fin 2))).prod volume) =
        ENNReal.ofReal ((∫ x, |a x|) * ∫ y, |b y|)) ∧
      ∀ᵐ z : UnitAddTorus (Fin 2),
        (∫⁻ y, ENNReal.ofReal (|a (z - y)| * |b y|)) ≠ ∞ := by
  let ν : Measure (UnitAddTorus (Fin 2)) := volume
  have hprod_meas : Measurable (fun p : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
      |a (p.1 - p.2)| * |b p.2|) :=
    ((ha_meas.comp (measurable_fst.sub measurable_snd)).norm).mul
      (hb_meas.comp measurable_snd).norm
  have hW_lint : ∫⁻ x, ENNReal.ofReal |a x| ∂ν = ENNReal.ofReal (∫ x, |a x| ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal ha.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
  have hM_lint : ∫⁻ y, ENNReal.ofReal |b y| ∂ν = ENNReal.ofReal (∫ y, |b y| ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hb.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
  have hprod_lint :
      ∫⁻ p : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2),
        ENNReal.ofReal (|a (p.1 - p.2)| * |b p.2|) ∂(ν.prod ν) =
        ENNReal.ofReal ((∫ x, |a x| ∂ν) * ∫ y, |b y| ∂ν) := by
    rw [lintegral_prod_symm' _ hprod_meas.ennreal_ofReal]
    have hinner : ∀ y : UnitAddTorus (Fin 2),
        (∫⁻ x, ENNReal.ofReal (|a (x - y)| * |b y|) ∂ν) =
          ENNReal.ofReal (∫ x, |a x| ∂ν) * ENNReal.ofReal |b y| := fun y ↦ by
      simp_rw [ENNReal.ofReal_mul (abs_nonneg (a _))]
      rw [lintegral_mul_const (f := fun x ↦ ENNReal.ofReal |a (x - y)|) _
          ((ha_meas.comp (measurable_id.sub measurable_const)).norm.ennreal_ofReal),
        (measurePreserving_sub_right ν y).lintegral_comp_emb
          (MeasurableEquiv.subRight y).measurableEmbedding (fun u ↦ ENNReal.ofReal |a u|),
        hW_lint]
    simp_rw [hinner]
    rw [lintegral_const_mul (f := fun y ↦ ENNReal.ofReal |b y|) _ hb_meas.norm.ennreal_ofReal,
      hM_lint, ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _)]
  refine ⟨hprod_lint, ?_⟩
  rw [lintegral_prod _ hprod_meas.ennreal_ofReal.aemeasurable] at hprod_lint
  have hne : (∫⁻ z, ∫⁻ y, ENNReal.ofReal (|a (z - y)| * |b y|) ∂ν ∂ν) ≠ ∞ := by
    rw [hprod_lint]; exact ENNReal.ofReal_ne_top
  exact (ae_lt_top (Measurable.lintegral_prod_right' hprod_meas.ennreal_ofReal) hne).mono
    fun _ h ↦ h.ne

private lemma toReal_eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ (2 : ℝ) = ∫ x, |f x| ^ (2 : ℝ) ∂μ := by
  have hf_sq : Integrable (fun x ↦ |f x| ^ (2 : ℝ)) μ := by
    simpa [Real.norm_eq_abs] using hf.integrable_norm_rpow (by norm_num) (by simp)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hlint_eq : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, ENNReal.ofReal (|f x| ^ (2 : ℝ)) ∂μ :=
    lintegral_congr fun _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
  rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ |f x| ^ (2 : ℝ)) hf_sq
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), ENNReal.toReal_rpow,
    ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]

private lemma young_L1_L2_unitAddTorus {w₀ g₀ : UnitAddTorus (Fin 2) → ℝ}
    (hw₀ : Integrable w₀ (volume : Measure (UnitAddTorus (Fin 2))))
    (hg₀ : MemLp g₀ 2 (volume : Measure (UnitAddTorus (Fin 2)))) :
    MemLp (fun x : UnitAddTorus (Fin 2) ↦ ∫ y, w₀ (x - y) * g₀ y) 2
        (volume : Measure (UnitAddTorus (Fin 2))) ∧
      eLpNorm (fun x : UnitAddTorus (Fin 2) ↦ ∫ y, w₀ (x - y) * g₀ y) 2
          (volume : Measure (UnitAddTorus (Fin 2))) ≤
        ENNReal.ofReal
          ((∫ x, |w₀ x| ∂(volume : Measure (UnitAddTorus (Fin 2)))) *
            (eLpNorm g₀ 2 (volume : Measure (UnitAddTorus (Fin 2)))).toReal) := by
  let ν : Measure (UnitAddTorus (Fin 2)) := volume
  let w₁ : UnitAddTorus (Fin 2) → ℝ := hw₀.aestronglyMeasurable.mk w₀
  let g₁ : UnitAddTorus (Fin 2) → ℝ := hg₀.aestronglyMeasurable.mk g₀
  have hw_ae : w₀ =ᵐ[ν] w₁ := hw₀.aestronglyMeasurable.ae_eq_mk
  have hg_ae : g₀ =ᵐ[ν] g₁ := hg₀.aestronglyMeasurable.ae_eq_mk
  have hw₁_meas : Measurable w₁ := hw₀.aestronglyMeasurable.measurable_mk
  have hg₁_meas : Measurable g₁ := hg₀.aestronglyMeasurable.measurable_mk
  have hw₁_int : Integrable w₁ ν := hw₀.congr hw_ae
  have hg₁_lp : MemLp g₁ 2 ν := hg₀.ae_eq hg_ae
  let W₁ : ℝ := ∫ x, |w₁ x| ∂ν
  let G₂ : ℝ := ∫ x, |g₁ x| ^ (2 : ℝ) ∂ν
  have hg₁_sq_int : Integrable (fun x ↦ |g₁ x| ^ (2 : ℝ)) ν := by
    simpa [Real.norm_eq_abs] using hg₁_lp.integrable_norm_rpow (by norm_num) (by simp)
  have hsq_abs : ∀ y, |(|g₁ y| ^ (2 : ℝ))| = |g₁ y| ^ (2 : ℝ) := fun y ↦
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨hprod_lint, hae_fin⟩ := conv_abs_lintegral_ne_top (b := fun y ↦ |g₁ y| ^ (2 : ℝ))
    hw₁_meas ((continuous_abs.measurable.comp hg₁_meas).pow_const 2) hw₁_int hg₁_sq_int
  simp_rw [hsq_abs] at hprod_lint hae_fin
  have hprod_meas : Measurable (fun p : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
      |w₁ (p.1 - p.2)| * |g₁ p.2| ^ (2 : ℝ)) :=
    ((hw₁_meas.comp (measurable_fst.sub measurable_snd)).norm).mul
      ((hg₁_meas.comp measurable_snd).norm.pow_const 2)
  have hprod_int : Integrable (fun p : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
      |w₁ (p.1 - p.2)| * |g₁ p.2| ^ (2 : ℝ)) (ν.prod ν) := by
    refine ⟨hprod_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun p : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
        ‖|w₁ (p.1 - p.2)| * |g₁ p.2| ^ (2 : ℝ)‖ₑ) =
        fun p ↦ ENNReal.ofReal (|w₁ (p.1 - p.2)| * |g₁ p.2| ^ (2 : ℝ)) :=
      funext fun p ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    rw [heq, hprod_lint]; exact ENNReal.ofReal_lt_top
  let conv₁ : UnitAddTorus (Fin 2) → ℝ := fun x ↦ ∫ y, w₁ (x - y) * g₁ y ∂ν
  have hconv_ae : (fun x ↦ ∫ y, w₀ (x - y) * g₀ y ∂ν) =ᵐ[ν] conv₁ := by
    refine Eventually.of_forall fun x ↦ integral_congr_ae ?_
    filter_upwards [(measurePreserving_torus_sub_left x).quasiMeasurePreserving.ae hw_ae,
      hg_ae] with y hwy hgy
    rw [hwy, hgy]
  have hconv₁_meas : StronglyMeasurable conv₁ :=
    (((hw₁_meas.comp (measurable_fst.sub measurable_snd)).mul
      (hg₁_meas.comp measurable_snd)).stronglyMeasurable).integral_prod_right'
  have hpt_sq : ∀ᵐ x ∂ν, |conv₁ x| ^ (2 : ℝ) ≤
      W₁ * ∫ y, |w₁ (x - y)| * |g₁ y| ^ (2 : ℝ) ∂ν := by
    filter_upwards [hae_fin] with x hx_fin
    have hsq_meas : Measurable (fun y ↦ |w₁ (x - y)| * |g₁ y| ^ (2 : ℝ)) :=
      ((hw₁_meas.comp (measurable_const.sub measurable_id)).norm).mul
        (hg₁_meas.norm.pow_const 2)
    have hsq_int : Integrable (fun y ↦ |w₁ (x - y)| * |g₁ y| ^ (2 : ℝ)) ν := by
      refine ⟨hsq_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun y ↦ ‖|w₁ (x - y)| * |g₁ y| ^ (2 : ℝ)‖ₑ) =
          fun y ↦ ENNReal.ofReal (|w₁ (x - y)| * |g₁ y| ^ (2 : ℝ)) :=
        funext fun y ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
      rw [heq]; exact lt_top_iff_ne_top.mpr hx_fin
    have hmp_x := measurePreserving_torus_sub_left x
    have hw_x_int : Integrable (fun y ↦ |w₁ (x - y)|) ν :=
      (hmp_x.integrable_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hw₁_int.abs
    have hw_x_eq : ∫ y, |w₁ (x - y)| ∂ν = W₁ :=
      hmp_x.integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding (fun u ↦ |w₁ u|)
    let u₁ : UnitAddTorus (Fin 2) → ℝ := fun y ↦ Real.sqrt |w₁ (x - y)|
    let u₂ : UnitAddTorus (Fin 2) → ℝ := fun y ↦ Real.sqrt |w₁ (x - y)| * |g₁ y|
    have hu₁_sq : ∀ y, (u₁ y) ^ 2 = |w₁ (x - y)| := fun y ↦ Real.sq_sqrt (abs_nonneg _)
    have hu₂_sq : ∀ y, (u₂ y) ^ 2 = |w₁ (x - y)| * |g₁ y| ^ (2 : ℝ) := fun y ↦ by
      dsimp [u₂]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), Real.rpow_two]
    have hu₁_meas : Measurable u₁ :=
      Real.continuous_sqrt.measurable.comp
        ((hw₁_meas.comp (measurable_const.sub measurable_id)).norm)
    have hu₂_meas : Measurable u₂ := hu₁_meas.mul hg₁_meas.norm
    have hu₁_lp : MemLp u₁ 2 ν :=
      (memLp_two_iff_integrable_sq hu₁_meas.aestronglyMeasurable).mpr
        (by simp_rw [hu₁_sq]; exact hw_x_int)
    have hu₂_lp : MemLp u₂ 2 ν :=
      (memLp_two_iff_integrable_sq hu₂_meas.aestronglyMeasurable).mpr
        (by simp_rw [hu₂_sq]; exact hsq_int)
    have hcs_raw := abs_real_inner_le_norm (hu₁_lp.toLp u₁) (hu₂_lp.toLp u₂)
    have hinner_eq : ⟪hu₁_lp.toLp u₁, hu₂_lp.toLp u₂⟫_ℝ = ∫ y, |w₁ (x - y)| * |g₁ y| ∂ν := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu₁_lp.coeFn_toLp, hu₂_lp.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, RCLike.inner_apply, conj_trivial]
      dsimp [u₁, u₂]
      calc (Real.sqrt |w₁ (x - y)| * |g₁ y|) * Real.sqrt |w₁ (x - y)|
          = (Real.sqrt |w₁ (x - y)| * Real.sqrt |w₁ (x - y)|) * |g₁ y| := by ring
        _ = |w₁ (x - y)| * |g₁ y| := by rw [Real.mul_self_sqrt (abs_nonneg _)]
    have hnorm₁_sq : ‖hu₁_lp.toLp u₁‖ ^ 2 = W₁ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def,
        integral_congr_ae (hu₁_lp.coeFn_toLp.mono fun y hy ↦ by
          rw [hy, RCLike.inner_apply, conj_trivial, ← sq, hu₁_sq]), hw_x_eq]
    have hnorm₂_sq : ‖hu₂_lp.toLp u₂‖ ^ 2 = ∫ y, |w₁ (x - y)| * |g₁ y| ^ (2 : ℝ) ∂ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def,
        integral_congr_ae (hu₂_lp.coeFn_toLp.mono fun y hy ↦ by
          rw [hy, RCLike.inner_apply, conj_trivial, ← sq, hu₂_sq])]
    rw [hinner_eq, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at hcs_raw
    have habs_conv : |conv₁ x| ≤ ∫ y, |w₁ (x - y)| * |g₁ y| ∂ν :=
      abs_integral_le_integral_abs.trans_eq
        (integral_congr_ae (Eventually.of_forall fun _ ↦ abs_mul _ _))
    rw [Real.rpow_two]
    calc |conv₁ x| ^ 2
        ≤ (∫ y, |w₁ (x - y)| * |g₁ y| ∂ν) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_conv 2
      _ ≤ (‖hu₁_lp.toLp u₁‖ * ‖hu₂_lp.toLp u₂‖) ^ 2 :=
          pow_le_pow_left₀ (integral_nonneg fun _ ↦ by positivity) hcs_raw 2
      _ = ‖hu₁_lp.toLp u₁‖ ^ 2 * ‖hu₂_lp.toLp u₂‖ ^ 2 := mul_pow _ _ 2
      _ = W₁ * ∫ y, |w₁ (x - y)| * |g₁ y| ^ (2 : ℝ) ∂ν := by rw [hnorm₁_sq, hnorm₂_sq]
  have hmaj_int : Integrable
      (fun x ↦ W₁ * ∫ y, |w₁ (x - y)| * |g₁ y| ^ (2 : ℝ) ∂ν) ν :=
    hprod_int.integral_prod_left.const_mul W₁
  have hconv₁_sq_int : Integrable (fun x ↦ |conv₁ x| ^ (2 : ℝ)) ν := by
    refine hmaj_int.mono' (hconv₁_meas.aestronglyMeasurable.norm.pow 2 |>.congr
      (Eventually.of_forall fun x ↦ by simp)) ?_
    filter_upwards [hpt_sq] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hx
  have hconv_lp : MemLp (fun x ↦ ∫ y, w₀ (x - y) * g₀ y ∂ν) 2 ν :=
    ((memLp_two_iff_integrable_sq hconv₁_meas.aestronglyMeasurable).mpr
      (by simpa [Real.rpow_two] using hconv₁_sq_int)).ae_eq hconv_ae.symm
  refine ⟨hconv_lp, ?_⟩
  have hW₁_eq : ∫ x, |w₀ x| ∂ν = W₁ := integral_congr_ae (hw_ae.mono fun _ h ↦ by simp [h])
  have hG₂_eq : ∫ x, |g₀ x| ^ (2 : ℝ) ∂ν = G₂ :=
    integral_congr_ae (hg_ae.mono fun _ h ↦ by simp [h])
  have hg₀_norm_sq : (eLpNorm g₀ 2 ν).toReal ^ (2 : ℝ) = G₂ :=
    (toReal_eLpNorm_two_sq hg₀).trans hG₂_eq
  have hdouble :
      ∫ x, (W₁ * ∫ y, |w₁ (x - y)| * |g₁ y| ^ (2 : ℝ) ∂ν) ∂ν = W₁ * (W₁ * G₂) := by
    rw [integral_const_mul, integral_integral_swap hprod_int]
    congr 1
    have hinner_int : ∀ y : UnitAddTorus (Fin 2),
        (∫ x, |w₁ (x - y)| * |g₁ y| ^ (2 : ℝ) ∂ν) = W₁ * |g₁ y| ^ (2 : ℝ) := fun y ↦ by
      rw [integral_mul_const]
      congr 1
      exact (measurePreserving_sub_right ν y).integral_comp
        (MeasurableEquiv.subRight y).measurableEmbedding (fun u ↦ |w₁ u|)
    simp_rw [hinner_int, integral_const_mul, G₂]
  have hconv_int_sq :
      ∫ x, |∫ y, w₀ (x - y) * g₀ y ∂ν| ^ (2 : ℝ) ∂ν ≤ (W₁ * (eLpNorm g₀ 2 ν).toReal) ^ (2 : ℝ) := by
    have hcongr : ∫ x, |∫ y, w₀ (x - y) * g₀ y ∂ν| ^ (2 : ℝ) ∂ν = ∫ x, |conv₁ x| ^ (2 : ℝ) ∂ν :=
      integral_congr_ae (hconv_ae.mono fun _ h ↦ by dsimp only at h ⊢; rw [h])
    rw [hcongr]
    calc ∫ x, |conv₁ x| ^ (2 : ℝ) ∂ν
        ≤ ∫ x, (W₁ * ∫ y, |w₁ (x - y)| * |g₁ y| ^ (2 : ℝ) ∂ν) ∂ν :=
          integral_mono_ae hconv₁_sq_int hmaj_int hpt_sq
      _ = W₁ * (W₁ * G₂) := hdouble
      _ = (W₁ * (eLpNorm g₀ 2 ν).toReal) ^ (2 : ℝ) := by
          rw [Real.rpow_two, mul_pow, ← hg₀_norm_sq, Real.rpow_two]; ring
  rw [← ENNReal.ofReal_toReal hconv_lp.eLpNorm_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : (eLpNorm (fun x ↦ ∫ y, w₀ (x - y) * g₀ y ∂ν) 2 ν).toReal ^ 2 ≤
      ((∫ x, |w₀ x| ∂ν) * (eLpNorm g₀ 2 ν).toReal) ^ 2 := by
    rw [← Real.rpow_two, toReal_eLpNorm_two_sq hconv_lp, hW₁_eq, ← Real.rpow_two]
    exact hconv_int_sq
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) ENNReal.toReal_nonneg) hsq

private lemma mp_eLpNorm_comp_emb {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α → β} (hmp : MeasurePreserving e μ ν)
    {f : β → ℝ} (hf : AEStronglyMeasurable f ν) :
    eLpNorm (f ∘ e) 2 μ = eLpNorm f 2 ν := by
  have hmap : Measure.map e μ = ν := hmp.map_eq
  rw [← hmap] at hf ⊢
  exact (eLpNorm_map_measure hf hmp.measurable.aemeasurable).symm

private lemma mp_memLp_comp_emb {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α → β} (hmp : MeasurePreserving e μ ν)
    {f : β → ℝ} (hf : MemLp f 2 ν) :
    MemLp (f ∘ e) 2 μ := by
  have hmap : Measure.map e μ = ν := hmp.map_eq
  rw [← hmap] at hf
  exact (memLp_map_measure_iff hf.aestronglyMeasurable hmp.measurable.aemeasurable).mp hf

private lemma torusConv_young_aux {w g : UnitAddTorus.FlatRiemannian 2 → ℝ}
    (hw : Integrable w torusVol2) (hg : MemLp g 2 torusVol2) :
    MemLp (torusConv w g) 2 torusVol2 ∧
      eLpNorm (torusConv w g) 2 torusVol2 ≤
        ENNReal.ofReal ((∫ x, |w x| ∂torusVol2) * (eLpNorm g 2 torusVol2).toReal) := by
  let w₀ : UnitAddTorus (Fin 2) → ℝ := w ∘ flatTorusMeasEquiv.symm
  let g₀ : UnitAddTorus (Fin 2) → ℝ := g ∘ flatTorusMeasEquiv.symm
  have hw₀ : Integrable w₀ (volume : Measure (UnitAddTorus (Fin 2))) :=
    (measurePreserving_flatTorusMeasEquiv_symm.integrable_comp_emb
      flatTorusMeasEquiv.symm.measurableEmbedding).mpr hw
  have hg₀ : MemLp g₀ 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
    mp_memLp_comp_emb measurePreserving_flatTorusMeasEquiv_symm hg
  have hcomp : torusConv w g = (fun z : UnitAddTorus (Fin 2) ↦ ∫ y, w₀ (z - y) * g₀ y) ∘
      flatTorusMeasEquiv := funext fun x ↦ by
    rw [torusConv_def, Function.comp_apply]
    simp_rw [← flatTorusMeasEquiv_apply, ← flatTorusMeasEquiv_symm_apply]
    have h1 := measurePreserving_flatTorusMeasEquiv_symm.integral_comp
      flatTorusMeasEquiv.symm.measurableEmbedding
      (fun y : UnitAddTorus.FlatRiemannian 2 ↦ w (flatTorusMeasEquiv.symm
        (flatTorusMeasEquiv x - flatTorusMeasEquiv y)) * g y)
    simp only [MeasurableEquiv.apply_symm_apply] at h1
    exact h1.symm
  have hy := young_L1_L2_unitAddTorus hw₀ hg₀
  refine ⟨?_, ?_⟩
  · rw [hcomp]; exact mp_memLp_comp_emb measurePreserving_flatTorusMeasEquiv hy.1
  · rw [hcomp, mp_eLpNorm_comp_emb measurePreserving_flatTorusMeasEquiv hy.1.aestronglyMeasurable]
    have hw_eq : (∫ z, |w₀ z| ∂(volume : Measure (UnitAddTorus (Fin 2)))) =
        ∫ x, |w x| ∂torusVol2 :=
      measurePreserving_flatTorusMeasEquiv_symm.integral_comp
        flatTorusMeasEquiv.symm.measurableEmbedding (fun x ↦ |w x|)
    have hg_eq : eLpNorm g₀ 2 (volume : Measure (UnitAddTorus (Fin 2))) = eLpNorm g 2 torusVol2 :=
      mp_eLpNorm_comp_emb measurePreserving_flatTorusMeasEquiv_symm hg.aestronglyMeasurable
    rw [← hw_eq, ← hg_eq]; exact hy.2

/-- **Young's $L^1 * L^2 \to L^2$ convolution inequality on $\mathbb{T}^2$**: if
$w \in L^1(\mathbb{T}^2)$ and $g \in L^2(\mathbb{T}^2)$, then $w \star g \in L^2(\mathbb{T}^2)$
with $\|w \star g\|_{L^2(\mathbb{T}^2)} \le \|w\|_{L^1(\mathbb{T}^2)} \|g\|_{L^2(\mathbb{T}^2)}$.
-/
theorem memLp_two_torusConv {w g : UnitAddTorus.FlatRiemannian 2 → ℝ}
    (hw : Integrable w (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)))
    (hg : MemLp g 2 (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))) :
    MemLp (torusConv w g) 2
      (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus.FlatRiemannian 2)) :=
  (torusConv_young_aux hw hg).1

/-- Seminorm bound $\|w \star g\|_{L^2(\mathbb{T}^2)} \le \|w\|_{L^1(\mathbb{T}^2)}
\|g\|_{L^2(\mathbb{T}^2)}$ for Young's convolution inequality on $\mathbb{T}^2$. -/
theorem eLpNorm_torusConv_two_le {w g : UnitAddTorus.FlatRiemannian 2 → ℝ}
    (hw : Integrable w (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)))
    (hg : MemLp g 2 (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))) :
    eLpNorm (torusConv w g) 2
        (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2)) ≤
      ENNReal.ofReal
        ((∫ x, |w x| ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2))) *
          (eLpNorm g 2 (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (UnitAddTorus.FlatRiemannian 2))).toReal) :=
  (torusConv_young_aux hw hg).2

/-- $L^2(\mathbb{T}^2)$ norm bound for `torusConv`. -/
theorem norm_toLp_torusConv_le {w g : UnitAddTorus.FlatRiemannian 2 → ℝ}
    (hw : Integrable w (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)))
    (hg : MemLp g 2 (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))) :
    ‖(memLp_two_torusConv hw hg).toLp (torusConv w g)‖ ≤
      (∫ x, |w x| ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus.FlatRiemannian 2))) *
        (eLpNorm g 2 (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2))).toReal := by
  rw [Lp.norm_toLp]
  have hnonneg : 0 ≤ (∫ x, |w x| ∂torusVol2) * (eLpNorm g 2 torusVol2).toReal :=
    mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) ENNReal.toReal_nonneg
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNorm_torusConv_two_le hw hg)).trans_eq
    (ENNReal.toReal_ofReal hnonneg)

end TorusConvolution

/-! ### 3. Signed power nonlinearity and weak Choquard–Pekar solutions -/

section SignedPowAndSolutions

/-- Signed power nonlinearity $z \mapsto |z|^{q - 2} z$ for $q > 1$, continuously extended by
$0$ at $z = 0$. -/
noncomputable def signedPow (q z : ℝ) : ℝ :=
  |z| ^ (q - 2) * z

/-- Definitional characterization of `signedPow`. -/
theorem signedPow_def (q z : ℝ) : signedPow q z = |z| ^ (q - 2) * z := by
  rfl

/-- `signedPow` vanishes at $z = 0$. -/
@[simp, grind =] theorem signedPow_zero (q : ℝ) : signedPow q 0 = 0 := by
  simp [signedPow]

/-- Magnitude identity $|(|z|^{q - 2} z)| = |z|^{q - 1}$ for $q > 1$. -/
theorem abs_signedPow {q : ℝ} (hq : 1 < q) (z : ℝ) :
    |signedPow q z| = |z| ^ (q - 1) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Real.zero_rpow (by linarith : q - 1 ≠ 0)]
  · rw [signedPow_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _)]
    have hpos : 0 < |z| := abs_pos.mpr hz
    calc |z| ^ (q - 2) * |z|
        = |z| ^ (q - 2) * |z| ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = |z| ^ ((q - 2) + 1) := (Real.rpow_add hpos _ _).symm
      _ = |z| ^ (q - 1) := by ring_nf

/-- Pairing identity $(|z|^{q - 2} z) z = |z|^q$ for $q > 1$. -/
theorem signedPow_mul_self {q : ℝ} (hq : 1 < q) (z : ℝ) :
    signedPow q z * z = |z| ^ q := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Real.zero_rpow (by linarith : q ≠ 0)]
  · rw [signedPow_def, mul_assoc, ← sq, ← sq_abs z, ← Real.rpow_natCast |z| 2]
    have hpos : 0 < |z| := abs_pos.mpr hz
    calc |z| ^ (q - 2) * |z| ^ ((2 : ℕ) : ℝ)
        = |z| ^ ((q - 2) + 2) := by
            rw [Nat.cast_ofNat]
            exact (Real.rpow_add hpos _ _).symm
      _ = |z| ^ q := by ring_nf

/-- Continuity of $z \mapsto |z|^{q - 2} z$ on $\mathbb{R}$ for every $q > 1$. -/
theorem continuous_signedPow {q : ℝ} (hq : 1 < q) : Continuous (signedPow q) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, signedPow_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [Real.norm_eq_abs, abs_signedPow hq]
    have hq1 : 0 ≤ q - 1 := by linarith
    have hq1_ne : q - 1 ≠ 0 := by linarith
    have hlim : Tendsto (fun x : ℝ ↦ |x| ^ (q - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hq1_ne] using
        ((Real.continuous_rpow_const hq1).comp continuous_abs).tendsto 0
    exact hlim
  · have hcont : ContinuousAt (fun x : ℝ ↦ |x| ^ (q - 2) * x) z :=
      (ContinuousAt.comp
        (Real.continuousAt_rpow_const |z| (q - 2) (Or.inl (abs_ne_zero.mpr hz)))
        continuous_abs.continuousAt).mul continuousAt_id
    exact hcont

/-- Weak solution $u \in \mathscr{E}$ of the singular Choquard–Pekar equation
$(-H_c + a) u = (w \star |u|^p) |u|^{q - 2} u$ on $\mathbb{T}^2$ with $p \ge 1$ and $q > 1$
(Equation `\eqref{EqChoquardPekar}`). -/
def IsWeakChoquardPekarSolution
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    (a w : UnitAddTorus.FlatRiemannian 2 → ℝ) (p q : ℝ) (u : op.Energy) : Prop :=
  1 ≤ p ∧ 1 < q ∧
  (∀ᵐ x ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)),
    Integrable (fun y ↦ w (TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
        (x.ofWithMetric - y.ofWithMetric)) * |op.toL2 u y| ^ p)
      (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus.FlatRiemannian 2))) ∧
  ∀ v : op.Energy,
    Integrable (fun x ↦ a x * op.toL2 u x * op.toL2 v x)
      (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus.FlatRiemannian 2)) ∧
    Integrable (fun x ↦ torusConv w (fun y ↦ |op.toL2 u y| ^ p) x *
        signedPow q (op.toL2 u x) * op.toL2 v x)
      (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus.FlatRiemannian 2)) ∧
    ⟪u, v⟫_ℝ + ∫ x, a x * op.toL2 u x * op.toL2 v x
        ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2)) =
      ∫ x, torusConv w (fun y ↦ |op.toL2 u y| ^ p) x * signedPow q (op.toL2 u x) * op.toL2 v x
        ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2))

/-- Definitional characterization of `IsWeakChoquardPekarSolution`. -/
theorem isWeakChoquardPekarSolution_def
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    (a w : UnitAddTorus.FlatRiemannian 2 → ℝ) (p q : ℝ) (u : op.Energy) :
    IsWeakChoquardPekarSolution op a w p q u =
      (1 ≤ p ∧ 1 < q ∧
      (∀ᵐ x ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2)),
        Integrable (fun y ↦ w (TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
            (x.ofWithMetric - y.ofWithMetric)) * |op.toL2 u y| ^ p)
          (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (UnitAddTorus.FlatRiemannian 2))) ∧
      ∀ v : op.Energy,
        Integrable (fun x ↦ a x * op.toL2 u x * op.toL2 v x)
          (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (UnitAddTorus.FlatRiemannian 2)) ∧
        Integrable (fun x ↦ torusConv w (fun y ↦ |op.toL2 u y| ^ p) x *
            signedPow q (op.toL2 u x) * op.toL2 v x)
          (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (UnitAddTorus.FlatRiemannian 2)) ∧
        ⟪u, v⟫_ℝ + ∫ x, a x * op.toL2 u x * op.toL2 v x
            ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
              (UnitAddTorus.FlatRiemannian 2)) =
          ∫ x, torusConv w (fun y ↦ |op.toL2 u y| ^ p) x * signedPow q (op.toL2 u x) * op.toL2 v x
            ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
              (UnitAddTorus.FlatRiemannian 2))) := by rfl

/-- Characterization of `IsWeakChoquardPekarSolution`. -/
theorem isWeakChoquardPekarSolution_iff
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    (a w : UnitAddTorus.FlatRiemannian 2 → ℝ) (p q : ℝ) (u : op.Energy) :
    IsWeakChoquardPekarSolution op a w p q u ↔
      1 ≤ p ∧ 1 < q ∧
      (∀ᵐ x ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2)),
        Integrable (fun y ↦ w (TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
            (x.ofWithMetric - y.ofWithMetric)) * |op.toL2 u y| ^ p)
          (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (UnitAddTorus.FlatRiemannian 2))) ∧
      ∀ v : op.Energy,
        Integrable (fun x ↦ a x * op.toL2 u x * op.toL2 v x)
          (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (UnitAddTorus.FlatRiemannian 2)) ∧
        Integrable (fun x ↦ torusConv w (fun y ↦ |op.toL2 u y| ^ p) x *
            signedPow q (op.toL2 u x) * op.toL2 v x)
          (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (UnitAddTorus.FlatRiemannian 2)) ∧
        ⟪u, v⟫_ℝ + ∫ x, a x * op.toL2 u x * op.toL2 v x
            ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
              (UnitAddTorus.FlatRiemannian 2)) =
          ∫ x, torusConv w (fun y ↦ |op.toL2 u y| ^ p) x * signedPow q (op.toL2 u x) * op.toL2 v x
            ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
              (UnitAddTorus.FlatRiemannian 2)) := by rfl

/-- Exponent bound $1 \le p$ satisfied by a weak Choquard–Pekar solution. -/
theorem IsWeakChoquardPekarSolution.one_le_p
    {op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)}
    {a w : UnitAddTorus.FlatRiemannian 2 → ℝ} {p q : ℝ} {u : op.Energy}
    (h : IsWeakChoquardPekarSolution op a w p q u) : 1 ≤ p := h.1

/-- Exponent bound $1 < q$ satisfied by a weak Choquard–Pekar solution. -/
theorem IsWeakChoquardPekarSolution.one_lt_q
    {op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)}
    {a w : UnitAddTorus.FlatRiemannian 2 → ℝ} {p q : ℝ} {u : op.Energy}
    (h : IsWeakChoquardPekarSolution op a w p q u) : 1 < q := h.2.1

/-- Weak variational identity satisfied by a Choquard–Pekar solution. -/
theorem IsWeakChoquardPekarSolution.eq
    {op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)}
    {a w : UnitAddTorus.FlatRiemannian 2 → ℝ} {p q : ℝ} {u : op.Energy}
    (h : IsWeakChoquardPekarSolution op a w p q u) (v : op.Energy) :
    ⟪u, v⟫_ℝ + ∫ x, a x * op.toL2 u x * op.toL2 v x
        ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2)) =
      ∫ x, torusConv w (fun y ↦ |op.toL2 u y| ^ p) x * signedPow q (op.toL2 u x) * op.toL2 v x
        ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2)) :=
  (h.2.2.2 v).2.2

/-- Weak solution $u \in \mathscr{E}$ of the generalized Choquard–Pekar equation
$(-H_c + a) u = (w \star f(u)) g(u)$ on $\mathbb{T}^2$ (`main.tex:1264`). -/
def IsWeakChoquardPekarGeneralSolution
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    (a w : UnitAddTorus.FlatRiemannian 2 → ℝ) (f g : ℝ → ℝ) (u : op.Energy) : Prop :=
  (∀ᵐ x ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)),
    Integrable (fun y ↦ w (TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
        (x.ofWithMetric - y.ofWithMetric)) * f (op.toL2 u y))
      (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus.FlatRiemannian 2))) ∧
  ∀ v : op.Energy,
    Integrable (fun x ↦ a x * op.toL2 u x * op.toL2 v x)
      (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus.FlatRiemannian 2)) ∧
    Integrable (fun x ↦ torusConv w (fun y ↦ f (op.toL2 u y)) x * g (op.toL2 u x) * op.toL2 v x)
      (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus.FlatRiemannian 2)) ∧
    ⟪u, v⟫_ℝ + ∫ x, a x * op.toL2 u x * op.toL2 v x
        ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2)) =
      ∫ x, torusConv w (fun y ↦ f (op.toL2 u y)) x * g (op.toL2 u x) * op.toL2 v x
        ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2))

/-- Definitional characterization of `IsWeakChoquardPekarGeneralSolution`. -/
theorem isWeakChoquardPekarGeneralSolution_def
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    (a w : UnitAddTorus.FlatRiemannian 2 → ℝ) (f g : ℝ → ℝ) (u : op.Energy) :
    IsWeakChoquardPekarGeneralSolution op a w f g u =
      ((∀ᵐ x ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2)),
        Integrable (fun y ↦ w (TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
            (x.ofWithMetric - y.ofWithMetric)) * f (op.toL2 u y))
          (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (UnitAddTorus.FlatRiemannian 2))) ∧
      ∀ v : op.Energy,
        Integrable (fun x ↦ a x * op.toL2 u x * op.toL2 v x)
          (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (UnitAddTorus.FlatRiemannian 2)) ∧
        Integrable (fun x ↦ torusConv w (fun y ↦ f (op.toL2 u y)) x * g (op.toL2 u x) *
            op.toL2 v x)
          (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (UnitAddTorus.FlatRiemannian 2)) ∧
        ⟪u, v⟫_ℝ + ∫ x, a x * op.toL2 u x * op.toL2 v x
            ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
              (UnitAddTorus.FlatRiemannian 2)) =
          ∫ x, torusConv w (fun y ↦ f (op.toL2 u y)) x * g (op.toL2 u x) * op.toL2 v x
            ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
              (UnitAddTorus.FlatRiemannian 2))) := by rfl

/-- Characterization of `IsWeakChoquardPekarGeneralSolution`. -/
theorem isWeakChoquardPekarGeneralSolution_iff
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    (a w : UnitAddTorus.FlatRiemannian 2 → ℝ) (f g : ℝ → ℝ) (u : op.Energy) :
    IsWeakChoquardPekarGeneralSolution op a w f g u ↔
      (∀ᵐ x ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2)),
        Integrable (fun y ↦ w (TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
            (x.ofWithMetric - y.ofWithMetric)) * f (op.toL2 u y))
          (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (UnitAddTorus.FlatRiemannian 2))) ∧
      ∀ v : op.Energy,
        Integrable (fun x ↦ a x * op.toL2 u x * op.toL2 v x)
          (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (UnitAddTorus.FlatRiemannian 2)) ∧
        Integrable (fun x ↦ torusConv w (fun y ↦ f (op.toL2 u y)) x * g (op.toL2 u x) *
            op.toL2 v x)
          (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (UnitAddTorus.FlatRiemannian 2)) ∧
        ⟪u, v⟫_ℝ + ∫ x, a x * op.toL2 u x * op.toL2 v x
            ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
              (UnitAddTorus.FlatRiemannian 2)) =
          ∫ x, torusConv w (fun y ↦ f (op.toL2 u y)) x * g (op.toL2 u x) * op.toL2 v x
            ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
              (UnitAddTorus.FlatRiemannian 2)) := by rfl

/-- Weak variational identity satisfied by a generalized Choquard–Pekar solution. -/
theorem IsWeakChoquardPekarGeneralSolution.eq
    {op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)}
    {a w : UnitAddTorus.FlatRiemannian 2 → ℝ} {f g : ℝ → ℝ} {u : op.Energy}
    (h : IsWeakChoquardPekarGeneralSolution op a w f g u) (v : op.Energy) :
    ⟪u, v⟫_ℝ + ∫ x, a x * op.toL2 u x * op.toL2 v x
        ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2)) =
      ∫ x, torusConv w (fun y ↦ f (op.toL2 u y)) x * g (op.toL2 u x) * op.toL2 v x
        ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.FlatRiemannian 2)) :=
  (h.2 v).2.2

/-- Every Choquard–Pekar weak solution is a generalized weak solution with $f(z) = |z|^p$ and
$g(z) = |z|^{q - 2} z$. -/
theorem IsWeakChoquardPekarSolution.toGeneral
    {op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)}
    {a w : UnitAddTorus.FlatRiemannian 2 → ℝ} {p q : ℝ} {u : op.Energy}
    (h : IsWeakChoquardPekarSolution op a w p q u) :
    IsWeakChoquardPekarGeneralSolution op a w (fun z ↦ |z| ^ p) (signedPow q) u :=
  h.2.2

end SignedPowAndSolutions

/-! ### 4. Theorem 16 and the general Choquard–Pekar existence theorem -/

section ChoquardPekarExistence

private lemma holderTriple_ofReal_cp {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a⁻¹ + b⁻¹ = c⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal a) (ENNReal.ofReal b) (ENNReal.ofReal c) where
  inv_add_inv_eq_inv := by
    rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
      ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_add (inv_nonneg.mpr ha.le)
        (inv_nonneg.mpr hb.le), h]

private lemma abs_choquard_trilinear_le {w : UnitAddTorus.FlatRiemannian 2 → ℝ}
    (hw : Integrable w torusVol2) {q : ℝ} (hq : 1 < q)
    {F G V : UnitAddTorus.FlatRiemannian 2 → ℝ}
    (hF : MemLp F 2 torusVol2)
    (hG : MemLp G (ENNReal.ofReal (2 * q / (q - 1))) torusVol2)
    (hV : MemLp V (ENNReal.ofReal (2 * q)) torusVol2) :
    Integrable (fun x ↦ torusConv w F x * G x * V x) torusVol2 ∧
      |∫ x, torusConv w F x * G x * V x ∂torusVol2| ≤
        (∫ x, |w x| ∂torusVol2) * (eLpNorm F 2 torusVol2).toReal *
          (eLpNorm G (ENNReal.ofReal (2 * q / (q - 1))) torusVol2).toReal *
          (eLpNorm V (ENNReal.ofReal (2 * q)) torusVol2).toReal := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq
  let r₂ : ℝ := 2 * q / (q - 1)
  let q₂ : ℝ := 2 * q
  have : ENNReal.HolderTriple (ENNReal.ofReal r₂) (ENNReal.ofReal q₂) 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact holderTriple_ofReal_cp (by positivity) (by positivity) zero_lt_two
      (by dsimp [r₂, q₂]; field_simp [hq_pos.ne', hq_sub.ne']; ring)
  have hGV_smul : (fun x ↦ G x * V x) = G • V := rfl
  have hGV_lp : MemLp (fun x ↦ G x * V x) 2 torusVol2 := by rw [hGV_smul]; exact hG.smul hV
  have hGV_norm : eLpNorm (fun x ↦ G x * V x) 2 torusVol2 ≤
      eLpNorm G (ENNReal.ofReal r₂) torusVol2 * eLpNorm V (ENNReal.ofReal q₂) torusVol2 := by
    rw [hGV_smul]; exact eLpNorm_smul_le_mul_eLpNorm_of_pos zero_lt_two
  have hconv_lp : MemLp (torusConv w F) 2 torusVol2 := memLp_two_torusConv hw hF
  have hconv_norm := eLpNorm_torusConv_two_le hw hF
  have hmul_smul : (fun x ↦ torusConv w F x * (G x * V x)) =
      (torusConv w F) • (fun x ↦ G x * V x) := rfl
  have hprod_lp1 : MemLp (fun x ↦ torusConv w F x * (G x * V x)) 1 torusVol2 := by
    rw [hmul_smul]; exact hconv_lp.smul hGV_lp
  refine ⟨by simpa only [mul_assoc] using memLp_one_iff_integrable.mp hprod_lp1, ?_⟩
  have hprod_norm : eLpNorm (fun x ↦ torusConv w F x * (G x * V x)) 1 torusVol2 ≤
      eLpNorm (torusConv w F) 2 torusVol2 * eLpNorm (fun x ↦ G x * V x) 2 torusVol2 := by
    rw [hmul_smul]; exact eLpNorm_smul_le_mul_eLpNorm_of_pos zero_lt_one
  have hint_norm : ∫ x, |torusConv w F x * (G x * V x)| ∂torusVol2 =
      (eLpNorm (fun x ↦ torusConv w F x * (G x * V x)) 1 torusVol2).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm (memLp_one_iff_integrable.mp hprod_lp1).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (memLp_one_iff_integrable.mp hprod_lp1),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]; rfl
  let W₁ : ℝ := ∫ x, |w x| ∂torusVol2
  have hW₁_nonneg : 0 ≤ W₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hbound_top :
      ENNReal.ofReal (W₁ * (eLpNorm F 2 torusVol2).toReal) *
        (eLpNorm G (ENNReal.ofReal r₂) torusVol2 * eLpNorm V (ENNReal.ofReal q₂) torusVol2) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hG.eLpNorm_ne_top hV.eLpNorm_ne_top)
  calc |∫ x, torusConv w F x * G x * V x ∂torusVol2|
      = |∫ x, torusConv w F x * (G x * V x) ∂torusVol2| := by simp only [mul_assoc]
    _ ≤ ∫ x, |torusConv w F x * (G x * V x)| ∂torusVol2 := abs_integral_le_integral_abs
    _ = (eLpNorm (fun x ↦ torusConv w F x * (G x * V x)) 1 torusVol2).toReal := hint_norm
    _ ≤ (ENNReal.ofReal (W₁ * (eLpNorm F 2 torusVol2).toReal) *
          (eLpNorm G (ENNReal.ofReal r₂) torusVol2 *
            eLpNorm V (ENNReal.ofReal q₂) torusVol2)).toReal :=
        ENNReal.toReal_mono hbound_top (hprod_norm.trans (mul_le_mul' hconv_norm hGV_norm))
    _ = W₁ * (eLpNorm F 2 torusVol2).toReal * (eLpNorm G (ENNReal.ofReal r₂) torusVol2).toReal *
          (eLpNorm V (ENNReal.ofReal q₂) torusVol2).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (mul_nonneg hW₁_nonneg ENNReal.toReal_nonneg)]; ring

private lemma ae_integrable_torusConv_mul {w F : UnitAddTorus.FlatRiemannian 2 → ℝ}
    (hw : Integrable w torusVol2) (hF : MemLp F 2 torusVol2) :
    ∀ᵐ x ∂torusVol2, Integrable (fun y ↦ w (TauCeti.WithMetric.toWithMetric
      (UnitAddTorus.flatMetric 2) (x.ofWithMetric - y.ofWithMetric)) * F y) torusVol2 := by
  have : IsFiniteMeasure torusVol2 :=
    ⟨by
      rw [← Set.preimage_univ (f := flatTorusMeasEquiv),
        measurePreserving_flatTorusMeasEquiv.measure_preimage_emb
          flatTorusMeasEquiv.measurableEmbedding Set.univ]
      exact measure_lt_top (volume : Measure (UnitAddTorus (Fin 2))) _⟩
  have hF_int : Integrable F torusVol2 := hF.integrable one_le_two
  let ν : Measure (UnitAddTorus (Fin 2)) := volume
  let w₁ : UnitAddTorus.FlatRiemannian 2 → ℝ := hw.aestronglyMeasurable.mk w
  let F₁ : UnitAddTorus.FlatRiemannian 2 → ℝ := hF_int.aestronglyMeasurable.mk F
  have hw_ae : w =ᵐ[torusVol2] w₁ := hw.aestronglyMeasurable.ae_eq_mk
  have hF_ae : F =ᵐ[torusVol2] F₁ := hF_int.aestronglyMeasurable.ae_eq_mk
  let w₀ : UnitAddTorus (Fin 2) → ℝ := w₁ ∘ flatTorusMeasEquiv.symm
  let F₀ : UnitAddTorus (Fin 2) → ℝ := F₁ ∘ flatTorusMeasEquiv.symm
  have hw₀_meas : Measurable w₀ :=
    hw.aestronglyMeasurable.measurable_mk.comp flatTorusMeasEquiv.symm.measurable
  have hF₀_meas : Measurable F₀ :=
    hF_int.aestronglyMeasurable.measurable_mk.comp flatTorusMeasEquiv.symm.measurable
  have hw₀_int : Integrable w₀ ν :=
    (measurePreserving_flatTorusMeasEquiv_symm.integrable_comp_emb
      flatTorusMeasEquiv.symm.measurableEmbedding).mpr (hw.congr hw_ae)
  have hF₀_int : Integrable F₀ ν :=
    (measurePreserving_flatTorusMeasEquiv_symm.integrable_comp_emb
      flatTorusMeasEquiv.symm.measurableEmbedding).mpr (hF_int.congr hF_ae)
  have hae_fin := (conv_abs_lintegral_ne_top hw₀_meas hF₀_meas hw₀_int hF₀_int).2
  filter_upwards [measurePreserving_flatTorusMeasEquiv.quasiMeasurePreserving.ae hae_fin] with x hx
  have h1_int : Integrable (fun y ↦ w₀ (flatTorusMeasEquiv x - y) * F₀ y) ν := by
    refine ⟨Measurable.aestronglyMeasurable
      ((hw₀_meas.comp (measurable_const.sub measurable_id)).mul hF₀_meas), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun y ↦ ‖w₀ (flatTorusMeasEquiv x - y) * F₀ y‖ₑ) =
        fun y ↦ ENNReal.ofReal (|w₀ (flatTorusMeasEquiv x - y)| * |F₀ y|) :=
      funext fun y ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_mul]
    rw [heq]; exact lt_top_iff_ne_top.mpr hx
  have h2_int : Integrable (fun y ↦ w₁ (TauCeti.WithMetric.toWithMetric
      (UnitAddTorus.flatMetric 2) (x.ofWithMetric - y.ofWithMetric)) * F₁ y) torusVol2 := by
    refine ((measurePreserving_flatTorusMeasEquiv.integrable_comp_emb
      flatTorusMeasEquiv.measurableEmbedding).mpr h1_int).congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply, w₀, F₀]
    rw [MeasurableEquiv.symm_apply_apply, flatTorusMeasEquiv_apply, flatTorusMeasEquiv_apply,
      flatTorusMeasEquiv_symm_apply]
  have hmp_x : MeasurePreserving (fun y : UnitAddTorus.FlatRiemannian 2 ↦
      TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
        (x.ofWithMetric - y.ofWithMetric)) torusVol2 torusVol2 := by
    have hcomp := measurePreserving_flatTorusMeasEquiv_symm.comp
      ((measurePreserving_torus_sub_left x.ofWithMetric).comp measurePreserving_flatTorusMeasEquiv)
    have hfn : (⇑flatTorusMeasEquiv.symm ∘ (fun z ↦ x.ofWithMetric - z) ∘ ⇑flatTorusMeasEquiv) =
        fun y : UnitAddTorus.FlatRiemannian 2 ↦ TauCeti.WithMetric.toWithMetric
          (UnitAddTorus.flatMetric 2) (x.ofWithMetric - y.ofWithMetric) := by
      ext y; dsimp only [Function.comp_apply]
      rw [flatTorusMeasEquiv_apply, flatTorusMeasEquiv_symm_apply]
    rwa [hfn] at hcomp
  refine h2_int.congr ?_
  filter_upwards [hmp_x.quasiMeasurePreserving.ae hw_ae, hF_ae] with y hwy hFy
  rw [hwy, hFy]

private lemma convexOn_half_norm_sq_add_quadPotential
    {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
    {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
    {S : Type*} [MetricSpace S] [CompactSpace S]
    [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
    [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]
    (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    (ha_L2 : MemLp a 2 (TauCeti.riemannianVolume I S))
    (ha_nonneg : ∀ᵐ x ∂(TauCeti.riemannianVolume I S), 0 ≤ a x) :
    ConvexOn ℝ Set.univ (fun u : op.Energy ↦
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * quadPotential op a u u) := by
  have h2 : (1 : ℝ≥0∞) < 2 := by norm_num
  have h1 : ConvexOn ℝ Set.univ (fun u : op.Energy ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : ‖α • x + β • y‖ ≤ α * ‖x‖ + β * ‖y‖ := (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ])
    have hsq : ‖α • x + β • y‖ ^ 2 ≤ (α * ‖x‖ + β * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : α * ‖x‖ ^ 2 + β * ‖y‖ ^ 2 - (α * ‖x‖ + β * ‖y‖) ^ 2 =
        α * β * (‖x‖ - ‖y‖) ^ 2 := by rw [show α = 1 - β by linarith]; ring
    nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (‖x‖ - ‖y‖))]
  have h2_conv :
      ConvexOn ℝ Set.univ (fun u : op.Energy ↦ (1 / 2 : ℝ) * quadPotential op a u u) := by
    refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
    simp only [smul_eq_mul, quadPotential_def]
    have hint_lhs := integrable_quadPotential_of_memLp op h2 ha_L2 (α • x + β • y) (α • x + β • y)
    have hint_rhs : Integrable (fun z ↦ α * (a z * op.toL2 x z * op.toL2 x z) +
        β * (a z * op.toL2 y z * op.toL2 y z)) (TauCeti.riemannianVolume I S) :=
      ((integrable_quadPotential_of_memLp op h2 ha_L2 x x).const_mul α).add
        ((integrable_quadPotential_of_memLp op h2 ha_L2 y y).const_mul β)
    have hae_le : (fun z ↦ a z * op.toL2 (α • x + β • y) z * op.toL2 (α • x + β • y) z)
        ≤ᵐ[TauCeti.riemannianVolume I S]
        fun z ↦ α * (a z * op.toL2 x z * op.toL2 x z) +
          β * (a z * op.toL2 y z * op.toL2 y z) := by
      filter_upwards [ha_nonneg, op.toL2.map_add (α • x) (β • y) ▸ Lp.coeFn_add _ _,
        op.toL2.map_smul α x ▸ Lp.coeFn_smul α (op.toL2 x),
        op.toL2.map_smul β y ▸ Lp.coeFn_smul β (op.toL2 y)] with z haz hz1 hz2 hz3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz1 hz2 hz3
      rw [hz1, hz2, hz3]
      have hdiff : α * (a z * op.toL2 x z * op.toL2 x z) +
          β * (a z * op.toL2 y z * op.toL2 y z) -
          a z * (α * op.toL2 x z + β * op.toL2 y z) * (α * op.toL2 x z + β * op.toL2 y z) =
          a z * (α * β * (op.toL2 x z - op.toL2 y z) ^ 2) := by
        rw [show α = 1 - β by linarith]; ring
      linarith [mul_nonneg haz (mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (op.toL2 x z -
        op.toL2 y z)))]
    have hint_mono := integral_mono_ae hint_lhs hint_rhs hae_le
    rw [integral_add ((integrable_quadPotential_of_memLp op h2 ha_L2 x x).const_mul α)
      ((integrable_quadPotential_of_memLp op h2 ha_L2 y y).const_mul β),
      integral_const_mul, integral_const_mul] at hint_mono
    linarith
  exact h1.add h2_conv

private lemma memLp_two_f_toL2
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ} (hf_cont : Continuous f)
    {Cf : ℝ} (hf_grow : ∀ z : ℝ, |f z| ≤ Cf * (1 + |z| ^ p)) (u : op.Energy) :
    MemLp (fun x ↦ f (op.toL2 u x)) 2 torusVol2 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq₁_one : (1 : ℝ≥0∞) < ENNReal.ofReal (2 * p) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]; linarith
  have : Fact (1 ≤ ENNReal.ofReal (2 * p)) := ⟨hq₁_one.le⟩
  let f₂ : UnitAddTorus.FlatRiemannian 2 → ℝ → ℝ := fun _ z ↦ f z
  have hm := memLp_nemytskii_of_memLp_general (f := f₂) (s₀ := 2) (hf_cont.comp continuous_snd)
    hp_pos.le (by positivity) zero_lt_two (by ring_nf; exact le_rfl) (fun _ z ↦ hf_grow z)
    (Lp.memLp (op.toLq (ENNReal.ofReal (2 * p)) hq₁_one ENNReal.ofReal_ne_top u))
  rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] at hm
  exact hm.ae_eq ((op.toLq_ae_eq_toL2 (ENNReal.ofReal (2 * p)) hq₁_one ENNReal.ofReal_ne_top u).mono
    fun _ hx ↦ congrArg f hx)

private lemma memLp_r2_g_toL2
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    {q : ℝ} (hq : 1 < q) {g : ℝ → ℝ} (hg_cont : Continuous g)
    {Cg : ℝ} (hg_grow : ∀ z : ℝ, |g z| ≤ Cg * (1 + |z| ^ (q - 1))) (u : op.Energy) :
    MemLp (fun x ↦ g (op.toL2 u x)) (ENNReal.ofReal (2 * q / (q - 1))) torusVol2 := by
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq
  have hq₂_one : (1 : ℝ≥0∞) < ENNReal.ofReal (2 * q) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]; linarith
  have : Fact (1 ≤ ENNReal.ofReal (2 * q)) := ⟨hq₂_one.le⟩
  let g₂ : UnitAddTorus.FlatRiemannian 2 → ℝ → ℝ := fun _ z ↦ g z
  have hm := memLp_nemytskii_of_memLp_general (f := g₂) (s₀ := 2 * q / (q - 1))
    (hg_cont.comp continuous_snd) hq_sub.le (by positivity) (by positivity)
    (by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hq_sub.ne']) (fun _ z ↦ hg_grow z)
    (Lp.memLp (op.toLq (ENNReal.ofReal (2 * q)) hq₂_one ENNReal.ofReal_ne_top u))
  exact hm.ae_eq ((op.toLq_ae_eq_toL2 (ENNReal.ofReal (2 * q)) hq₂_one ENNReal.ofReal_ne_top u).mono
    fun _ hx ↦ congrArg g hx)

private lemma memLp_q2_toL2
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    {q : ℝ} (hq : 1 < q) (v : op.Energy) :
    MemLp (fun x ↦ op.toL2 v x) (ENNReal.ofReal (2 * q)) torusVol2 := by
  have hq₂_one : (1 : ℝ≥0∞) < ENNReal.ofReal (2 * q) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]; linarith
  have : Fact (1 ≤ ENNReal.ofReal (2 * q)) := ⟨hq₂_one.le⟩
  exact (Lp.memLp (op.toLq (ENNReal.ofReal (2 * q)) hq₂_one ENNReal.ofReal_ne_top v)).ae_eq
    (op.toLq_ae_eq_toL2 (ENNReal.ofReal (2 * q)) hq₂_one ENNReal.ofReal_ne_top v)

private noncomputable def choquardLinearForm
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 < q)
    {w : UnitAddTorus.FlatRiemannian 2 → ℝ} (hw : Integrable w torusVol2)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    {Cf Cg : ℝ} (hf_grow : ∀ z : ℝ, |f z| ≤ Cf * (1 + |z| ^ p))
    (hg_grow : ∀ z : ℝ, |g z| ≤ Cg * (1 + |z| ^ (q - 1)))
    (u : op.Energy) : op.Energy →ₗ[ℝ] ℝ where
  toFun v := -∫ x, torusConv w (fun y ↦ f (op.toL2 u y)) x *
    g (op.toL2 u x) * op.toL2 v x ∂torusVol2
  map_add' v₁ v₂ := by
    have hadd : op.toL2 (v₁ + v₂) =ᵐ[torusVol2] fun x ↦ op.toL2 v₁ x + op.toL2 v₂ x := by
      rw [map_add]; exact Lp.coeFn_add _ _
    have hae : (fun x ↦ torusConv w (fun y ↦ f (op.toL2 u y)) x * g (op.toL2 u x) *
        op.toL2 (v₁ + v₂) x) =ᵐ[torusVol2]
        fun x ↦ torusConv w (fun y ↦ f (op.toL2 u y)) x * g (op.toL2 u x) * op.toL2 v₁ x +
          torusConv w (fun y ↦ f (op.toL2 u y)) x * g (op.toL2 u x) * op.toL2 v₂ x :=
      hadd.mono fun x hx ↦ by dsimp only; rw [hx, mul_add]
    have hi1 := (abs_choquard_trilinear_le hw hq (memLp_two_f_toL2 op hp hf_cont hf_grow u)
      (memLp_r2_g_toL2 op hq hg_cont hg_grow u) (memLp_q2_toL2 op hq v₁)).1
    have hi2 := (abs_choquard_trilinear_le hw hq (memLp_two_f_toL2 op hp hf_cont hf_grow u)
      (memLp_r2_g_toL2 op hq hg_cont hg_grow u) (memLp_q2_toL2 op hq v₂)).1
    rw [integral_congr_ae hae, integral_add hi1 hi2]; ring
  map_smul' c v := by
    simp only [RingHom.id_apply, smul_eq_mul]
    have hsmul : op.toL2 (c • v) =ᵐ[torusVol2] fun x ↦ c * op.toL2 v x := by
      rw [map_smul]; exact Lp.coeFn_smul c (op.toL2 v)
    have hae : (fun x ↦ torusConv w (fun y ↦ f (op.toL2 u y)) x * g (op.toL2 u x) *
        op.toL2 (c • v) x) =ᵐ[torusVol2]
        fun x ↦ c * (torusConv w (fun y ↦ f (op.toL2 u y)) x * g (op.toL2 u x) *
          op.toL2 v x) :=
      hsmul.mono fun x hx ↦ by dsimp only; rw [hx]; ring
    rw [integral_congr_ae hae, integral_const_mul]; ring

private noncomputable def choquardOp
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 < q)
    {w : UnitAddTorus.FlatRiemannian 2 → ℝ} (hw : Integrable w torusVol2)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    {Cf Cg : ℝ} (hf_grow : ∀ z : ℝ, |f z| ≤ Cf * (1 + |z| ^ p))
    (hg_grow : ∀ z : ℝ, |g z| ≤ Cg * (1 + |z| ^ (q - 1))) :
    op.Energy → StrongDual ℝ op.Energy := fun u ↦
  have hq₂_one : (1 : ℝ≥0∞) < ENNReal.ofReal (2 * q) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]; linarith
  have : Fact (1 ≤ ENNReal.ofReal (2 * q)) := ⟨hq₂_one.le⟩
  let T₂ := op.toLq (ENNReal.ofReal (2 * q)) hq₂_one ENNReal.ofReal_ne_top
  let W₁ : ℝ := ∫ x, |w x| ∂torusVol2
  (choquardLinearForm op hp hq hw hf_cont hg_cont hf_grow hg_grow u).mkContinuous
    (W₁ * (eLpNorm (fun x ↦ f (op.toL2 u x)) 2 torusVol2).toReal *
      (eLpNorm (fun x ↦ g (op.toL2 u x)) (ENNReal.ofReal (2 * q / (q - 1))) torusVol2).toReal *
      ‖T₂‖)
    fun v ↦ by
      change ‖-∫ x, torusConv w (fun y ↦ f (op.toL2 u y)) x *
        g (op.toL2 u x) * op.toL2 v x ∂torusVol2‖ ≤ _
      rw [Real.norm_eq_abs, abs_neg]
      have habs := (abs_choquard_trilinear_le hw hq (memLp_two_f_toL2 op hp hf_cont hf_grow u)
        (memLp_r2_g_toL2 op hq hg_cont hg_grow u) (memLp_q2_toL2 op hq v)).2
      have hV_norm : (eLpNorm (fun x ↦ op.toL2 v x) (ENNReal.ofReal (2 * q)) torusVol2).toReal =
          ‖T₂ v‖ := by
        rw [Lp.norm_def]; congr 1
        exact eLpNorm_congr_ae
          (op.toLq_ae_eq_toL2 (ENNReal.ofReal (2 * q)) hq₂_one ENNReal.ofReal_ne_top v).symm
      rw [hV_norm] at habs
      have hcoeff_nn : 0 ≤ W₁ * (eLpNorm (fun x ↦ f (op.toL2 u x)) 2 torusVol2).toReal *
          (eLpNorm (fun x ↦ g (op.toL2 u x)) (ENNReal.ofReal (2 * q / (q - 1)))
            torusVol2).toReal :=
        mul_nonneg (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg
      exact habs.trans <| (mul_le_mul_of_nonneg_left (T₂.le_opNorm v) hcoeff_nn).trans_eq (by ring)

private lemma choquardOp_apply
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 < q)
    {w : UnitAddTorus.FlatRiemannian 2 → ℝ} (hw : Integrable w torusVol2)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    {Cf Cg : ℝ} (hf_grow : ∀ z : ℝ, |f z| ≤ Cf * (1 + |z| ^ p))
    (hg_grow : ∀ z : ℝ, |g z| ≤ Cg * (1 + |z| ^ (q - 1)))
    (u v : op.Energy) :
    choquardOp op hp hq hw hf_cont hg_cont hf_grow hg_grow u v =
      -∫ x, torusConv w (fun y ↦ f (op.toL2 u y)) x * g (op.toL2 u x) * op.toL2 v x ∂torusVol2 :=
  rfl

private lemma abs_toReal_eLpNorm_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g₁ g₂ : α → ℝ} (hg₁ : MemLp g₁ p μ) (hg₂ : MemLp g₂ p μ) :
    |(eLpNorm g₁ p μ).toReal - (eLpNorm g₂ p μ).toReal| ≤
      (eLpNorm (fun x ↦ g₁ x - g₂ x) p μ).toReal := by
  have hsub : (fun x ↦ g₁ x - g₂ x) = g₁ - g₂ := rfl
  rw [hsub, abs_sub_le_iff]
  constructor
  · have h1 : eLpNorm g₁ p μ ≤ eLpNorm (g₁ - g₂) p μ + eLpNorm g₂ p μ := by
      simpa [sub_add_cancel] using eLpNorm_add_le (f := g₁ - g₂) (g := g₂) hp
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hg₁.sub hg₂).eLpNorm_ne_top,
      hg₂.eLpNorm_ne_top⟩) h1
    rw [ENNReal.toReal_add (hg₁.sub hg₂).eLpNorm_ne_top hg₂.eLpNorm_ne_top] at h2; linarith
  · have h1 : eLpNorm g₂ p μ ≤ eLpNorm (g₁ - g₂) p μ + eLpNorm g₁ p μ := by
      have h2 : g₂ = g₁ - (g₁ - g₂) := by ext x; simp
      calc eLpNorm g₂ p μ = eLpNorm (g₁ - (g₁ - g₂)) p μ := by rw [← h2]
        _ ≤ eLpNorm g₁ p μ + eLpNorm (g₁ - g₂) p μ := eLpNorm_sub_le (f := g₁) (g := g₁ - g₂) hp
        _ = eLpNorm (g₁ - g₂) p μ + eLpNorm g₁ p μ := add_comm _ _
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hg₁.sub hg₂).eLpNorm_ne_top,
      hg₁.eLpNorm_ne_top⟩) h1
    rw [ENNReal.toReal_add (hg₁.sub hg₂).eLpNorm_ne_top hg₁.eLpNorm_ne_top] at h2; linarith

private lemma choquardOp_diff_bound
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 < q)
    {w : UnitAddTorus.FlatRiemannian 2 → ℝ} (hw : Integrable w torusVol2)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    {Cf Cg : ℝ} (hf_grow : ∀ z : ℝ, |f z| ≤ Cf * (1 + |z| ^ p))
    (hg_grow : ∀ z : ℝ, |g z| ≤ Cg * (1 + |z| ^ (q - 1)))
    (u₁ u₂ v : op.Energy) :
    |choquardOp op hp hq hw hf_cont hg_cont hf_grow hg_grow u₁ v -
        choquardOp op hp hq hw hf_cont hg_cont hf_grow hg_grow u₂ v| ≤
      (∫ x, |w x| ∂torusVol2) *
          (eLpNorm (fun x ↦ f (op.toL2 u₁ x) - f (op.toL2 u₂ x)) 2 torusVol2).toReal *
          (eLpNorm (fun x ↦ g (op.toL2 u₁ x)) (ENNReal.ofReal (2 * q / (q - 1)))
            torusVol2).toReal *
          (eLpNorm (fun x ↦ op.toL2 v x) (ENNReal.ofReal (2 * q)) torusVol2).toReal +
        (∫ x, |w x| ∂torusVol2) *
          (eLpNorm (fun x ↦ f (op.toL2 u₂ x)) 2 torusVol2).toReal *
          (eLpNorm (fun x ↦ g (op.toL2 u₁ x) - g (op.toL2 u₂ x))
            (ENNReal.ofReal (2 * q / (q - 1))) torusVol2).toReal *
          (eLpNorm (fun x ↦ op.toL2 v x) (ENNReal.ofReal (2 * q)) torusVol2).toReal := by
  let F₁ : UnitAddTorus.FlatRiemannian 2 → ℝ := fun x ↦ f (op.toL2 u₁ x)
  let F₂ : UnitAddTorus.FlatRiemannian 2 → ℝ := fun x ↦ f (op.toL2 u₂ x)
  let G₁ : UnitAddTorus.FlatRiemannian 2 → ℝ := fun x ↦ g (op.toL2 u₁ x)
  let G₂ : UnitAddTorus.FlatRiemannian 2 → ℝ := fun x ↦ g (op.toL2 u₂ x)
  let V : UnitAddTorus.FlatRiemannian 2 → ℝ := fun x ↦ op.toL2 v x
  have hF₁ := memLp_two_f_toL2 op hp hf_cont hf_grow u₁
  have hF₂ := memLp_two_f_toL2 op hp hf_cont hf_grow u₂
  have hG₁ := memLp_r2_g_toL2 op hq hg_cont hg_grow u₁
  have hG₂ := memLp_r2_g_toL2 op hq hg_cont hg_grow u₂
  have hV := memLp_q2_toL2 op hq v
  have hconv_sub : ∀ᵐ x ∂torusVol2, torusConv w F₁ x - torusConv w F₂ x =
      torusConv w (fun y ↦ F₁ y - F₂ y) x := by
    filter_upwards [ae_integrable_torusConv_mul hw hF₁,
      ae_integrable_torusConv_mul hw hF₂] with x hint1 hint2
    rw [torusConv_def, torusConv_def, torusConv_def,
      show TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus.FlatRiemannian 2) = torusVol2 from rfl, ← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have htril1 := abs_choquard_trilinear_le hw hq (hF₁.sub hF₂) hG₁ hV
  have htril2 := abs_choquard_trilinear_le hw hq hF₂ (hG₁.sub hG₂) hV
  have htril_a := abs_choquard_trilinear_le hw hq hF₁ hG₁ hV
  have htril_b := abs_choquard_trilinear_le hw hq hF₂ hG₂ hV
  have hae : (fun x ↦ torusConv w (fun y ↦ F₁ y - F₂ y) x * G₁ x * V x +
      torusConv w F₂ x * (G₁ x - G₂ x) * V x) =ᵐ[torusVol2]
      fun x ↦ torusConv w F₁ x * G₁ x * V x - torusConv w F₂ x * G₂ x * V x :=
    hconv_sub.mono fun _ hx ↦ by dsimp only; rw [← hx]; ring
  have hsplit : choquardOp op hp hq hw hf_cont hg_cont hf_grow hg_grow u₁ v -
      choquardOp op hp hq hw hf_cont hg_cont hf_grow hg_grow u₂ v =
      -(∫ x, torusConv w (fun y ↦ F₁ y - F₂ y) x * G₁ x * V x ∂torusVol2 +
        ∫ x, torusConv w F₂ x * (G₁ x - G₂ x) * V x ∂torusVol2) := by
    rw [choquardOp_apply, choquardOp_apply]
    have hdiff := ((integral_sub htril_a.1 htril_b.1).symm.trans
      (integral_congr_ae hae.symm)).trans (integral_add htril1.1 htril2.1)
    linarith
  rw [hsplit, abs_neg]
  exact (abs_add_le _ _).trans (add_le_add htril1.2 htril2.2)

private lemma choquardOp_weak_limits
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 < q)
    {w : UnitAddTorus.FlatRiemannian 2 → ℝ} (hw : Integrable w torusVol2)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    {Cf Cg : ℝ} (hf_grow : ∀ z : ℝ, |f z| ≤ Cf * (1 + |z| ^ p))
    (hg_grow : ∀ z : ℝ, |g z| ≤ Cg * (1 + |z| ^ (q - 1)))
    {u : ℕ → op.Energy} {u₀ : op.Energy}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ op.Energy (u n)) atTop
      (𝓝 (toWeakSpace ℝ op.Energy u₀))) :
    (∀ v : op.Energy, Tendsto
      (fun n ↦ choquardOp op hp hq hw hf_cont hg_cont hf_grow hg_grow (u n) v) atTop
      (𝓝 (choquardOp op hp hq hw hf_cont hg_cont hf_grow hg_grow u₀ v))) ∧
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ f (op.toL2 (u n) x)) 2 torusVol2).toReal) atTop
      (𝓝 (eLpNorm (fun x ↦ f (op.toL2 u₀ x)) 2 torusVol2).toReal) ∧
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ g (op.toL2 (u n) x))
        (ENNReal.ofReal (2 * q / (q - 1))) torusVol2).toReal) atTop
      (𝓝 (eLpNorm (fun x ↦ g (op.toL2 u₀ x))
        (ENNReal.ofReal (2 * q / (q - 1))) torusVol2).toReal) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq
  have hq₁_one : (1 : ℝ≥0∞) < ENNReal.ofReal (2 * p) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]; linarith
  have hq₂_one : (1 : ℝ≥0∞) < ENNReal.ofReal (2 * q) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]; linarith
  have : Fact (1 ≤ ENNReal.ofReal (2 * p)) := ⟨hq₁_one.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (2 * q)) := ⟨hq₂_one.le⟩
  let T₁ := op.toLq (ENNReal.ofReal (2 * p)) hq₁_one ENNReal.ofReal_ne_top
  let T₂ := op.toLq (ENNReal.ofReal (2 * q)) hq₂_one ENNReal.ofReal_ne_top
  let f₂ : UnitAddTorus.FlatRiemannian 2 → ℝ → ℝ := fun _ z ↦ f z
  let g₂ : UnitAddTorus.FlatRiemannian 2 → ℝ → ℝ := fun _ z ↦ g z
  have hf₂_cont : Continuous (Function.uncurry f₂) := hf_cont.comp continuous_snd
  have hg₂_cont : Continuous (Function.uncurry g₂) := hg_cont.comp continuous_snd
  have hF_lp : ∀ u' : op.Energy, MemLp (fun x ↦ f (op.toL2 u' x)) 2 torusVol2 :=
    memLp_two_f_toL2 op hp hf_cont hf_grow
  have hG_lp : ∀ u' : op.Energy,
      MemLp (fun x ↦ g (op.toL2 u' x)) (ENNReal.ofReal (2 * q / (q - 1))) torusVol2 :=
    memLp_r2_g_toL2 op hq hg_cont hg_grow
  let W₁ : ℝ := ∫ x, |w x| ∂torusVol2
  have hΛ_diff_bound := choquardOp_diff_bound op hp hq hw hf_cont hg_cont hf_grow hg_grow
  have hweak_inner := (op.tendsto_toWeakSpace_iff_inner).mp hweak
  have hT₁_lim : Tendsto (fun n ↦ T₁ (u n)) atTop (𝓝 (T₁ u₀)) :=
    op.tendsto_toLq_of_weak_tendsto (ENNReal.ofReal (2 * p)) hq₁_one
      ENNReal.ofReal_ne_top hweak_inner
  have hT₂_lim : Tendsto (fun n ↦ T₂ (u n)) atTop (𝓝 (T₂ u₀)) :=
    op.tendsto_toLq_of_weak_tendsto (ENNReal.ofReal (2 * q)) hq₂_one
      ENNReal.ofReal_ne_top hweak_inner
  have hf_lim : Tendsto
      (fun n ↦ (eLpNorm (fun x ↦ f (op.toL2 (u n) x) - f (op.toL2 u₀ x)) 2 torusVol2).toReal)
      atTop (𝓝 0) := by
    have hraw := tendsto_eLpNorm_nemytskii_sub_general (q₀ := 2 * p) (s₀ := 2) hf₂_cont hp_pos.le
      (by positivity) zero_lt_two (by ring_nf; exact le_rfl) (fun _ z ↦ hf_grow z) hT₁_lim
    have heq : ∀ n,
        (eLpNorm (fun x ↦ f (op.toL2 (u n) x) - f (op.toL2 u₀ x)) 2 torusVol2).toReal =
        (eLpNorm (fun x ↦ f₂ x ((T₁ (u n)) x) - f₂ x ((T₁ u₀) x))
          (ENNReal.ofReal 2) torusVol2).toReal := fun n ↦ by
      rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
      congr 1; refine eLpNorm_congr_ae ?_
      filter_upwards [op.toLq_ae_eq_toL2 _ hq₁_one ENNReal.ofReal_ne_top (u n),
        op.toLq_ae_eq_toL2 _ hq₁_one ENNReal.ofReal_ne_top u₀] with x h1 h2
      exact congrArg₂ (fun a b ↦ f a - f b) h1.symm h2.symm
    simp_rw [heq]; exact hraw
  have hg_lim : Tendsto
      (fun n ↦ (eLpNorm (fun x ↦ g (op.toL2 (u n) x) - g (op.toL2 u₀ x))
        (ENNReal.ofReal (2 * q / (q - 1))) torusVol2).toReal) atTop (𝓝 0) := by
    have hraw := tendsto_eLpNorm_nemytskii_sub_general (q₀ := 2 * q) (s₀ := 2 * q / (q - 1))
      hg₂_cont hq_sub.le (by positivity) (by positivity)
      (by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hq_sub.ne'])
      (fun _ z ↦ hg_grow z) hT₂_lim
    have heq : ∀ n,
        (eLpNorm (fun x ↦ g (op.toL2 (u n) x) - g (op.toL2 u₀ x))
          (ENNReal.ofReal (2 * q / (q - 1))) torusVol2).toReal =
        (eLpNorm (fun x ↦ g₂ x ((T₂ (u n)) x) - g₂ x ((T₂ u₀) x))
          (ENNReal.ofReal (2 * q / (q - 1))) torusVol2).toReal := fun n ↦ by
      congr 1; refine eLpNorm_congr_ae ?_
      filter_upwards [op.toLq_ae_eq_toL2 _ hq₂_one ENNReal.ofReal_ne_top (u n),
        op.toLq_ae_eq_toL2 _ hq₂_one ENNReal.ofReal_ne_top u₀] with x h1 h2
      exact congrArg₂ (fun a b ↦ g a - g b) h1.symm h2.symm
    simp_rw [heq]; exact hraw
  have hr₂_one : 1 ≤ ENNReal.ofReal (2 * q / (q - 1)) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_iff₀ hq_sub]
    linarith
  have hf_bdd : Tendsto
      (fun n ↦ (eLpNorm (fun x ↦ f (op.toL2 (u n) x)) 2 torusVol2).toReal)
      atTop (𝓝 (eLpNorm (fun x ↦ f (op.toL2 u₀ x)) 2 torusVol2).toReal) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (fun n ↦ ?_) hf_lim
    rw [Real.norm_eq_abs]; exact abs_toReal_eLpNorm_sub_le one_le_two (hF_lp (u n)) (hF_lp u₀)
  have hg_bdd : Tendsto
      (fun n ↦ (eLpNorm (fun x ↦ g (op.toL2 (u n) x))
        (ENNReal.ofReal (2 * q / (q - 1))) torusVol2).toReal)
      atTop (𝓝 (eLpNorm (fun x ↦ g (op.toL2 u₀ x))
        (ENNReal.ofReal (2 * q / (q - 1))) torusVol2).toReal) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (fun n ↦ ?_) hg_lim
    rw [Real.norm_eq_abs]; exact abs_toReal_eLpNorm_sub_le hr₂_one (hG_lp (u n)) (hG_lp u₀)
  refine ⟨fun v ↦ ?_, hf_bdd, hg_bdd⟩
  rw [← tendsto_sub_nhds_zero_iff]
  have hb1 : Tendsto (fun n ↦ W₁ *
      (eLpNorm (fun x ↦ f (op.toL2 (u n) x) - f (op.toL2 u₀ x)) 2 torusVol2).toReal *
      (eLpNorm (fun x ↦ g (op.toL2 (u n) x)) (ENNReal.ofReal (2 * q / (q - 1))) torusVol2).toReal *
      (eLpNorm (fun x ↦ op.toL2 v x) (ENNReal.ofReal (2 * q)) torusVol2).toReal) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul hf_lim).mul hg_bdd).mul tendsto_const_nhds
  have hb2 : Tendsto (fun n ↦ W₁ * (eLpNorm (fun x ↦ f (op.toL2 u₀ x)) 2 torusVol2).toReal *
      (eLpNorm (fun x ↦ g (op.toL2 (u n) x) - g (op.toL2 u₀ x))
        (ENNReal.ofReal (2 * q / (q - 1))) torusVol2).toReal *
      (eLpNorm (fun x ↦ op.toL2 v x) (ENNReal.ofReal (2 * q)) torusVol2).toReal) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul tendsto_const_nhds).mul hg_lim).mul tendsto_const_nhds
  have hb_sum := hb1.add hb2; rw [add_zero] at hb_sum
  exact squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact hΛ_diff_bound (u n) u₀ v) hb_sum

private lemma choquardOp_isWeaklyRegularOnBalls
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 < q)
    {w : UnitAddTorus.FlatRiemannian 2 → ℝ} (hw : Integrable w torusVol2)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    {Cf Cg : ℝ} (hf_grow : ∀ z : ℝ, |f z| ≤ Cf * (1 + |z| ^ p))
    (hg_grow : ∀ z : ℝ, |g z| ≤ Cg * (1 + |z| ^ (q - 1))) :
    Optimization.IsWeaklyRegularOnBalls
      (choquardOp op hp hq hw hf_cont hg_cont hf_grow hg_grow) := by
  let Λ := choquardOp op hp hq hw hf_cont hg_cont hf_grow hg_grow
  have hq₂_one : (1 : ℝ≥0∞) < ENNReal.ofReal (2 * q) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]; linarith
  have : Fact (1 ≤ ENNReal.ofReal (2 * q)) := ⟨hq₂_one.le⟩
  have : SeparableSpace op.Energy := op.separableSpace_energy
  let T₂ := op.toLq (ENNReal.ofReal (2 * q)) hq₂_one ENNReal.ofReal_ne_top
  let W₁ : ℝ := ∫ x, |w x| ∂torusVol2
  refine Optimization.IsWeaklyRegularOnBalls.of_seq_separable
    (fun u u₀ hweak v ↦
      (choquardOp_weak_limits op hp hq hw hf_cont hg_cont hf_grow hg_grow hweak).1 v)
    (fun u u₀ hweak ↦ ?_)
  obtain ⟨hpt_conv, hf_bdd, hg_bdd⟩ :=
    choquardOp_weak_limits op hp hq hw hf_cont hg_cont hf_grow hg_grow hweak
  suffices hdiag : Tendsto (fun n ↦ Λ (u n) (u n)) atTop (𝓝 (Λ u₀ u₀)) from
    ((Continuous.tendsto _root_.continuous_coe_real_ereal (Λ u₀ u₀)).comp hdiag).liminf_eq.ge
  rw [← tendsto_sub_nhds_zero_iff]
  simp_rw [show ∀ n, Λ (u n) (u n) - Λ u₀ u₀ = Λ (u n) (u n - u₀) + (Λ (u n) u₀ - Λ u₀ u₀) from
    fun n ↦ by rw [map_sub]; ring]
  have hT₂_lim : Tendsto (fun n ↦ T₂ (u n)) atTop (𝓝 (T₂ u₀)) :=
    op.tendsto_toLq_of_weak_tendsto (ENNReal.ofReal (2 * q)) hq₂_one ENNReal.ofReal_ne_top
      ((op.tendsto_toWeakSpace_iff_inner).mp hweak)
  have hV_sub_lim : Tendsto
      (fun n ↦ (eLpNorm (fun x ↦ op.toL2 (u n - u₀) x) (ENNReal.ofReal (2 * q)) torusVol2).toReal)
      atTop (𝓝 0) := by
    have heq : ∀ n,
        (eLpNorm (fun x ↦ op.toL2 (u n - u₀) x) (ENNReal.ofReal (2 * q)) torusVol2).toReal =
        ‖T₂ (u n) - T₂ u₀‖ := fun n ↦ by
      rw [← map_sub T₂, Lp.norm_def]; congr 1
      exact eLpNorm_congr_ae
        (op.toLq_ae_eq_toL2 (ENNReal.ofReal (2 * q)) hq₂_one ENNReal.ofReal_ne_top (u n - u₀)).symm
    simp_rw [heq]; exact tendsto_iff_norm_sub_tendsto_zero.mp hT₂_lim
  have hdiag_first : Tendsto (fun n ↦ Λ (u n) (u n - u₀)) atTop (𝓝 0) := by
    have hb_diag := (((tendsto_const_nhds (x := W₁)).mul hf_bdd).mul hg_bdd).mul hV_sub_lim
    simp only [mul_zero] at hb_diag
    refine squeeze_zero_norm (fun n ↦ ?_) hb_diag
    dsimp only [Λ]; rw [Real.norm_eq_abs, choquardOp_apply, abs_neg]
    exact (abs_choquard_trilinear_le hw hq (memLp_two_f_toL2 op hp hf_cont hf_grow (u n))
      (memLp_r2_g_toL2 op hq hg_cont hg_grow (u n)) (memLp_q2_toL2 op hq (u n - u₀))).2
  exact by simpa only [add_zero] using
    hdiag_first.add (tendsto_sub_nhds_zero_iff.mpr (hpt_conv u₀))

/-- **Existence of weak solutions to the generalized Choquard–Pekar equation on $\mathbb{T}^2$**
(`main.tex:1262-1266`): for exponents $p \in [1, \infty)$, $q \in (1, \infty)$, a bounded
nonnegative potential $a \in L^\infty(\mathbb{T}^2)$, a nonpositive interaction kernel
$w \in L^1(\mathbb{T}^2)$, and continuous nonlinearities $f, g : \mathbb{R} \to \mathbb{R}$
satisfying $|f(z)| \le C_f (1 + |z|^p)$, $|g(z)| \le C_g (1 + |z|^{q - 1})$, $f(z) \ge 0$, and
$g(z) z \ge 0$, there exists a weak solution $\bar{u} \in \mathscr{E}$ to
$(-H_c + a) \bar{u} = (w \star f(\bar{u})) g(\bar{u})$. -/
theorem thm_choquard_pekar_general
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 < q)
    {a : UnitAddTorus.FlatRiemannian 2 → ℝ}
    (ha_bdd : MemLp a ∞ (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)))
    (ha_nonneg : ∀ᵐ x ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)), 0 ≤ a x)
    {w : UnitAddTorus.FlatRiemannian 2 → ℝ}
    (hw : Integrable w (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)))
    (hw_nonpos : ∀ᵐ x ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)), w x ≤ 0)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    {Cf Cg : ℝ} (hf_grow : ∀ z : ℝ, |f z| ≤ Cf * (1 + |z| ^ p))
    (hg_grow : ∀ z : ℝ, |g z| ≤ Cg * (1 + |z| ^ (q - 1)))
    (hf_nonneg : ∀ z : ℝ, 0 ≤ f z) (hg_sign : ∀ z : ℝ, 0 ≤ g z * z) :
    ∃ u : op.Energy, IsWeakChoquardPekarGeneralSolution op a w f g u := by
  have h2 : (1 : ℝ≥0∞) < 2 := by norm_num
  have ha_L2 : MemLp a 2 (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)) := ha_bdd.mono_exponent (by simp)
  have hw' : Integrable w torusVol2 := hw
  let φ : op.Energy → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * quadPotential op a u u
  have hφ_deriv : ∀ u : op.Energy,
      HasFDerivAt φ (innerSL ℝ u + quadPotentialCLM op h2 ha_L2 u) u := fun u ↦ by
    have hnorm : HasFDerivAt (fun w : op.Energy ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ u) u := by
      have hi : HasFDerivAt (fun w : op.Energy ↦ ⟪w, w⟫_ℝ) (innerSL ℝ u + innerSL ℝ u) u :=
        ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv
          (by ext v; simp [real_inner_comm])
      rw [show (fun w : op.Energy ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) =
        fun w ↦ (1 / 2 : ℝ) * ⟪w, w⟫_ℝ from funext fun w ↦ by rw [real_inner_self_eq_norm_sq]]
      exact (hi.const_mul (1 / 2 : ℝ)).congr_fderiv
        (by ext v; simp only [smul_apply, add_apply, smul_eq_mul]; ring)
    exact hnorm.add (hasFDerivAt_half_quadPotential op h2 ha_L2 u)
  let Λ := choquardOp op hp hq hw' hf_cont hg_cont hf_grow hg_grow
  have hcoerc : Tendsto (fun u : op.Energy ↦ φ u + Λ u u)
      (Bornology.cobounded op.Energy) atTop := by
    have hquad_nn : ∀ u : op.Energy, 0 ≤ quadPotential op a u u := fun u ↦ by
      rw [quadPotential_def]; refine integral_nonneg_of_ae ?_
      filter_upwards [ha_nonneg] with x hax
      rw [mul_assoc]; exact mul_nonneg hax (mul_self_nonneg _)
    have hΛ_nn : ∀ u : op.Energy, 0 ≤ Λ u u := fun u ↦ by
      dsimp only [Λ]; rw [choquardOp_apply, neg_nonneg]; refine integral_nonpos fun x ↦ ?_
      have hc : torusConv w (fun y ↦ f (op.toL2 u y)) x ≤ 0 :=
        torusConv_nonpos hw_nonpos (Eventually.of_forall fun y ↦ hf_nonneg _) x
      rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hc (hg_sign _)
    exact tendsto_atTop_mono (fun u ↦ by dsimp [φ]; linarith [hquad_nn u, hΛ_nn u]) <|
      tendsto_const_nhds.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop)
  obtain ⟨_, _, uBar, _, hsub⟩ := thm_ghoussoub
    (convexOn_half_norm_sq_add_quadPotential op ha_L2 ha_nonneg)
    (continuous_iff_continuousAt.mpr fun u ↦ (hφ_deriv u).continuousAt).lowerSemicontinuous
    (choquardOp_isWeaklyRegularOnBalls op hp hq hw' hf_cont hg_cont hf_grow hg_grow) hcoerc
  refine ⟨uBar, ae_integrable_torusConv_mul hw' (memLp_two_f_toL2 op hp hf_cont hf_grow uBar),
    fun v ↦ ⟨integrable_quadPotential_of_memLp op h2 ha_L2 uBar v,
      (abs_choquard_trilinear_le hw' hq (memLp_two_f_toL2 op hp hf_cont hf_grow uBar)
        (memLp_r2_g_toL2 op hq hg_cont hg_grow uBar) (memLp_q2_toL2 op hq v)).1, ?_⟩⟩
  have h1 := fderiv_eq_of_mem_subdifferential (hφ_deriv uBar) hsub v
  simp only [add_apply, innerSL_apply_apply, neg_apply] at h1
  rw [choquardOp_apply, neg_neg, quadPotentialCLM_apply, quadPotential_def] at h1; exact h1

/-- **Theorem 16 (, `main.tex:1214-1258`)**: for exponents
$p \in [1, \infty)$, $q \in (1, \infty)$, a bounded nonnegative potential
$a \in L^\infty(\mathbb{T}^2)$, and a nonpositive interaction kernel $w \in L^1(\mathbb{T}^2)$, the
singular Choquard–Pekar equation $(-H_c + a) u = (w \star |u|^p) |u|^{q - 2} u$ on
$\mathbb{T}^2$ admits a weak solution $\bar{u} \in \mathscr{E}$. -/
theorem thm_choquard_pekar
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2))
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 < q)
    {a : UnitAddTorus.FlatRiemannian 2 → ℝ}
    (ha_bdd : MemLp a ∞ (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)))
    (ha_nonneg : ∀ᵐ x ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)), 0 ≤ a x)
    {w : UnitAddTorus.FlatRiemannian 2 → ℝ}
    (hw : Integrable w (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)))
    (hw_nonpos : ∀ᵐ x ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)), w x ≤ 0) :
    ∃ u : op.Energy, IsWeakChoquardPekarSolution op a w p q u := by
  obtain ⟨u, hu⟩ := thm_choquard_pekar_general (Cf := 1) (Cg := 1) op hp hq ha_bdd ha_nonneg hw
    hw_nonpos ((Real.continuous_rpow_const (zero_le_one.trans hp)).comp continuous_abs)
    (continuous_signedPow hq)
    (fun z ↦ by
      dsimp only [Function.comp_apply]
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) p), one_mul]
      exact le_add_of_nonneg_left zero_le_one)
    (fun z ↦ by rw [abs_signedPow hq, one_mul]; exact le_add_of_nonneg_left zero_le_one)
    (fun z ↦ Real.rpow_nonneg (abs_nonneg z) p)
    (fun z ↦ by rw [signedPow_mul_self hq]; exact Real.rpow_nonneg (abs_nonneg z) q)
  exact ⟨u, hp, hq, hu⟩

end ChoquardPekarExistence

end Papers.arxiv_2202_09628
