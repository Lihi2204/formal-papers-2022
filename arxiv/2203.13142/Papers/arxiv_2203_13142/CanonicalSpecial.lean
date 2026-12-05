module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13142.Defs
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope

/-!
# Canonical Coordinates, Key Identity, and Special-Point Spectrum

Analytic continuations of `λ` and `λ̄`, finiteness of interior critical sets, discrete and
continuous canonical coordinates with tangent representatives and Legendre-transform identity,
Lemma 3.7 (`keyLemma`), and the spectral decomposition and completeness analysis at the special
point `λ̂₀ = (z, v, u)` under standard Lean axioms (`Stokes2DToda-20220324f.tex`,
`arXiv:2203.13142v1`, §3.1, §3.3, §3.4).
-/

public noncomputable section
namespace Papers.arxiv_2203_13142
open Complex Filter Metric Set TauCeti Topology TopologicalSpace
open scoped Real ENNReal

/-! ### §3.1 Analytic continuations `evalLambda`, `evalBarLambda`, and critical point sets -/

/-- Analytic continuation of `λ` to `{z : ℂ | 1 ≤ ‖z‖}`. -/
def evalLambda (pt : WCoordM0) (z : ℂ) : ℂ :=
  evalSimplePoleDInftyFun ⟨wCoordLambda pt.toWCoordPoint, wCoordLambda_mem_simplePoleDInfty _⟩ z
theorem evalLambda_def (pt : WCoordM0) (z : ℂ) : evalLambda pt z = evalSimplePoleDInftyFun
    ⟨wCoordLambda pt.toWCoordPoint, wCoordLambda_mem_simplePoleDInfty _⟩ z := (rfl)
/-- Analytic continuation of `λ̄` to `closedUnitDisc \ {0}`. -/
def evalBarLambda (pt : WCoordM0) (z : ℂ) : ℂ :=
  evalPoleD0Fun ⟨wCoordBarLambda pt.toWCoordPoint, wCoordBarLambda_mem_poleD0 _⟩ z
theorem evalBarLambda_def (pt : WCoordM0) (z : ℂ) : evalBarLambda pt z =
    evalPoleD0Fun ⟨wCoordBarLambda pt.toWCoordPoint, wCoordBarLambda_mem_poleD0 _⟩ z := (rfl)
theorem analyticOnNhd_evalLambda (pt : WCoordM0) :
    AnalyticOnNhd ℂ (evalLambda pt) {z : ℂ | 1 ≤ ‖z‖} := analyticOnNhd_evalSimplePoleDInftyFun _
theorem analyticOnNhd_evalBarLambda (pt : WCoordM0) :
    AnalyticOnNhd ℂ (evalBarLambda pt) (closedUnitDisc \ {0}) := analyticOnNhd_evalPoleD0Fun _
@[simp] theorem evalLambda_eq_evalCircle (pt : WCoordM0) {z : ℂ} (hz : z ∈ unitCircle) :
    evalLambda pt z = evalCircle (wCoordLambda pt.toWCoordPoint) z :=
  evalSimplePoleDInftyFun_eq_evalCircle _ hz
theorem deriv_evalLambda_eq_evalCircle (pt : WCoordM0) {z : ℂ} (hz : z ∈ unitCircle) :
    deriv (evalLambda pt) z = evalCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) z :=
  deriv_evalSimplePoleDInftyFun_eq_evalCircle _ hz
@[simp] theorem evalBarLambda_eq_evalCircle (pt : WCoordM0) {z : ℂ} (hz : z ∈ unitCircle) :
    evalBarLambda pt z = evalCircle (wCoordBarLambda pt.toWCoordPoint) z :=
  evalPoleD0Fun_eq_evalCircle _ hz
theorem deriv_evalBarLambda_eq_evalCircle (pt : WCoordM0) {z : ℂ} (hz : z ∈ unitCircle) :
    deriv (evalBarLambda pt) z = evalCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint)) z :=
  deriv_evalPoleD0Fun_eq_evalCircle _ hz

private lemma laurentPosPart_analytic_ball (f : HolomorphicCircle) :
    ∃ R : ℝ, 1 < R ∧ AnalyticOnNhd ℂ (laurentPosPart (fun n ↦ laurentCoeff n f) 0) (ball 0 R) := by
  obtain ⟨_, R, _, _, _, _, hR1, _, hser⟩ := exists_annulus_hasLaurentSeries f
  refine ⟨R, hR1, hser.analyticOnNhd_laurentPosPart.mono fun z hz ↦ ?_⟩
  rw [mem_eball, edist_dist, dist_zero_right]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr (mem_ball_zero_iff.mp hz)

private lemma analyticOnNhd_deriv_of {s : Set ℂ} {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ s) :
    AnalyticOnNhd ℂ (deriv φ) s := by
  have ho := isOpen_analyticAt ℂ φ
  have hd : DifferentiableOn ℂ φ {z : ℂ | AnalyticAt ℂ φ z} :=
    fun _ hz ↦ hz.differentiableAt.differentiableWithinAt
  exact ((hd.deriv ho).analyticOnNhd ho).mono hφ

private lemma finite_zeros_closedUnitDisc {F : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hF : AnalyticOnNhd ℂ F (ball 0 R)) (h0 : F 0 ≠ 0) : {w ∈ closedUnitDisc | F w = 0}.Finite := by
  by_contra hinf
  obtain ⟨w₀, hw₀, hacc⟩ := (Set.not_finite.mp hinf).exists_accPt_of_subset_isCompact
    isCompact_closedUnitDisc fun _ hw ↦ hw.1
  exact h0 (hF.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 R).isPreconnected
    (mem_ball_zero_iff.mpr ((mem_closedUnitDisc_iff.mp hw₀).trans_lt hR))
    (frequently_nhdsWithin_iff.mpr <| (accPt_iff_frequently.mp hacc).mono fun _ hw ↦ ⟨hw.2.2, hw.1⟩)
    (mem_ball_self (zero_lt_one.trans hR)))

private lemma exists_hol_deriv_evalLambda (pt : WCoordM0) :
    ∃ (R : ℝ) (F : ℂ → ℂ), 1 < R ∧ AnalyticOnNhd ℂ F (ball 0 R) ∧ F 0 = 1 ∧
      ∀ z : ℂ, z ≠ 0 → z⁻¹ ∈ ball (0 : ℂ) R → deriv (evalLambda pt) z = F z⁻¹ := by
  let f := invCompCircle (wCoordLambda pt.toWCoordPoint)
  obtain ⟨R, hR1, hG⟩ := laurentPosPart_analytic_ball (coordZ * f)
  let G := laurentPosPart (fun n ↦ laurentCoeff n (coordZ * f)) 0
  refine ⟨R, fun w ↦ G w - w * deriv G w, hR1,
    hG.sub (analyticOnNhd_id.mul (analyticOnNhd_deriv_of hG)),
    by simp [G, laurentPosPart_at_center, f, wCoordLambda_def], fun z hz0 hzb ↦ ?_⟩
  have hfun : evalLambda pt = fun ζ ↦ ζ * G ζ⁻¹ := funext fun ζ ↦ by
    rw [evalLambda_def, evalSimplePoleDInftyFun_def, evalPoleD0Fun_def, inv_inv]
  have hprod : HasDerivAt (fun ζ : ℂ ↦ ζ * G ζ⁻¹)
      (1 * G z⁻¹ + z * (deriv G z⁻¹ * -(z ^ 2)⁻¹)) z :=
    (hasDerivAt_id z).mul (HasDerivAt.comp z (hG z⁻¹ hzb).differentiableAt.hasDerivAt
      (hasDerivAt_inv hz0))
  rw [hfun, hprod.deriv]; field_simp [hz0]; ring

private lemma exists_hol_sq_deriv_evalBarLambda (pt : WCoordM0) :
    ∃ (R : ℝ) (F : ℂ → ℂ), 1 < R ∧ AnalyticOnNhd ℂ F (ball 0 R) ∧ F 0 = -Complex.exp pt.u ∧
      ∀ z : ℂ, z ≠ 0 → z ∈ ball (0 : ℂ) R → z ^ 2 * deriv (evalBarLambda pt) z = F z := by
  let f := wCoordBarLambda pt.toWCoordPoint
  obtain ⟨R, hR1, hH⟩ := laurentPosPart_analytic_ball (coordZ * f)
  let H := laurentPosPart (fun n ↦ laurentCoeff n (coordZ * f)) 0
  refine ⟨R, fun z ↦ -H z + z * deriv H z, hR1,
    hH.neg.add (analyticOnNhd_id.mul (analyticOnNhd_deriv_of hH)),
    by simp [H, laurentPosPart_at_center, f], fun z hz0 hzb ↦ ?_⟩
  have hev : evalBarLambda pt = fun ζ ↦ ζ⁻¹ * H ζ := funext fun ζ ↦ by
    rw [evalBarLambda_def, evalPoleD0Fun_def]
  have hprod : HasDerivAt (fun ζ ↦ ζ⁻¹ * H ζ) ((-(z ^ 2)⁻¹) * H z + z⁻¹ * deriv H z) z :=
    (hasDerivAt_inv hz0).mul (hH z hzb).differentiableAt.hasDerivAt
  rw [hev, hprod.deriv]; field_simp [hz0]

theorem tendsto_deriv_evalLambda_cocompact (pt : WCoordM0) :
    Tendsto (deriv (evalLambda pt)) (cocompact ℂ) (𝓝 1) := by
  obtain ⟨R, F, hR1, hF, hF0, heq⟩ := exists_hol_deriv_evalLambda pt
  refine ((hF0 ▸ (hF 0 (mem_ball_self (zero_lt_one.trans hR1))).continuousAt.tendsto).comp
    (Filter.tendsto_inv₀_cobounded.mono_left (Metric.cobounded_eq_cocompact (α := ℂ)).ge)).congr' ?_
  filter_upwards [(isCompact_closedBall (0 : ℂ) 1).compl_mem_cocompact] with z hz
  have hz1 : 1 < ‖z‖ := lt_of_not_ge (by simpa using hz)
  exact (heq z (by rintro rfl; norm_num at hz1)
    (mem_ball_zero_iff.mpr (by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ hz1).trans hR1))).symm

theorem tendsto_sq_mul_deriv_evalBarLambda_zero (pt : WCoordM0) :
    Tendsto (fun z ↦ z ^ 2 * deriv (evalBarLambda pt) z) (𝓝[≠] 0) (𝓝 (-Complex.exp pt.u)) := by
  obtain ⟨R, F, hR1, hF, hF0, heq⟩ := exists_hol_sq_deriv_evalBarLambda pt
  refine ((hF0 ▸ (hF 0 (mem_ball_self (zero_lt_one.trans hR1))).continuousAt.tendsto).mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [inter_mem_nhdsWithin _
    (isOpen_ball.mem_nhds (mem_ball_self (zero_lt_one.trans hR1)))] with z ⟨hz0, hzb⟩
  exact (heq z hz0 hzb).symm

/-- Exterior critical point set `{z | 1 ≤ ‖z‖ ∧ deriv (evalLambda pt) z = 0}` of `λ`. -/
def lambdaCritSet (pt : WCoordM0) : Set ℂ := {z : ℂ | 1 ≤ ‖z‖ ∧ deriv (evalLambda pt) z = 0}
@[simp] theorem mem_lambdaCritSet_iff {pt : WCoordM0} {z : ℂ} :
    z ∈ lambdaCritSet pt ↔ 1 ≤ ‖z‖ ∧ deriv (evalLambda pt) z = 0 := Iff.rfl
/-- Interior critical point set `{z | z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ deriv (evalBarLambda pt) z = 0}` of `λ̄`. -/
def barLambdaCritSet (pt : WCoordM0) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ deriv (evalBarLambda pt) z = 0}
@[simp] theorem mem_barLambdaCritSet_iff {pt : WCoordM0} {z : ℂ} :
    z ∈ barLambdaCritSet pt ↔ z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ deriv (evalBarLambda pt) z = 0 := Iff.rfl

theorem lambdaCritSet_subset_one_lt_norm (pt : WCoordM0) : ∀ z ∈ lambdaCritSet pt, 1 < ‖z‖ := by
  rintro z ⟨hz1, hcrit⟩; refine lt_of_le_of_ne hz1 fun hnorm ↦ ?_
  have hzS : z ∈ unitCircle := mem_unitCircle_iff.mpr hnorm.symm
  have h5 := (condT5_iff.mp (isInM0_iff.mp pt.isInM0).2.2.2.2 z hzS).1
  rw [todaLambda_wCoordToManifold, ← deriv_evalLambda_eq_evalCircle pt hzS] at h5; exact h5 hcrit

theorem barLambdaCritSet_subset_norm_lt_one (pt : WCoordM0) :
    ∀ z ∈ barLambdaCritSet pt, 0 < ‖z‖ ∧ ‖z‖ < 1 := by
  rintro z ⟨hz0, hz1, hcrit⟩; refine ⟨norm_pos_iff.mpr hz0, lt_of_le_of_ne hz1 fun hnorm ↦ ?_⟩
  have hzS : z ∈ unitCircle := mem_unitCircle_iff.mpr hnorm
  have h5 := (condT5_iff.mp (isInM0_iff.mp pt.isInM0).2.2.2.2 z hzS).2
  rw [todaBarLambda_wCoordToManifold, ← deriv_evalBarLambda_eq_evalCircle pt hzS] at h5
  exact h5 hcrit

theorem finite_lambdaCritSet (pt : WCoordM0) : (lambdaCritSet pt).Finite := by
  obtain ⟨R, F, hR1, hF, hF0, heq⟩ := exists_hol_deriv_evalLambda pt
  refine ((finite_zeros_closedUnitDisc hR1 hF
    (by rw [hF0]; exact one_ne_zero)).preimage inv_injective.injOn).subset fun z hz ↦ ?_
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hinv : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz.1
  exact ⟨mem_closedUnitDisc_iff.mpr hinv,
    by rw [← heq z hz0 (mem_ball_zero_iff.mpr (hinv.trans_lt hR1)), hz.2]⟩

theorem finite_barLambdaCritSet (pt : WCoordM0) : (barLambdaCritSet pt).Finite := by
  obtain ⟨R, F, hR1, hF, hF0, heq⟩ := exists_hol_sq_deriv_evalBarLambda pt
  refine (finite_zeros_closedUnitDisc hR1 hF
    (by rw [hF0]; exact neg_ne_zero.mpr (Complex.exp_ne_zero _))).subset fun z hz ↦
      ⟨mem_closedUnitDisc_iff.mpr hz.2.1, ?_⟩
  rw [← heq z hz.1 (mem_ball_zero_iff.mpr (hz.2.1.trans_lt hR1)), hz.2.2, mul_zero]

/-! ### §3.1 Discrete and continuous canonical coordinates and tangent representatives -/

private lemma one_mem_unitCircle : (1 : ℂ) ∈ unitCircle := mem_unitCircle_iff.mpr norm_one
private lemma isPreconnected_polar {I : Set ℝ} (hI : IsPreconnected I) :
    IsPreconnected ((fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) ''
      (I ×ˢ univ)) := (hI.prod isPreconnected_univ).image _ (by fun_prop)

private lemma isPreconnected_exterior : IsPreconnected {z : ℂ | 1 ≤ ‖z‖} := by
  rw [show {z : ℂ | 1 ≤ ‖z‖} =
      (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ici 1 ×ˢ univ) from by
    ext z; refine ⟨fun hz ↦ ⟨(‖z‖, Complex.arg z), ⟨hz, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩,
      fun ⟨⟨r, θ⟩, ⟨hr, _⟩, h⟩ ↦ ?_⟩
    subst h; simpa [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg (zero_le_one.trans hr)] using hr]
  exact isPreconnected_polar isPreconnected_Ici

private lemma isPreconnected_puncturedClosedUnitDisc : IsPreconnected (closedUnitDisc \ {0}) := by
  rw [show closedUnitDisc \ {0} =
      (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioc 0 1 ×ˢ univ) from by
    ext z; refine ⟨fun ⟨hzD, hz0⟩ ↦ ⟨(‖z‖, Complex.arg z),
      ⟨⟨norm_pos_iff.mpr hz0, mem_closedUnitDisc_iff.mp hzD⟩, trivial⟩,
      Complex.norm_mul_exp_arg_mul_I z⟩, fun ⟨⟨r, θ⟩, ⟨⟨hr0, hr1⟩, _⟩, h⟩ ↦ ?_⟩
    subst h; exact ⟨mem_closedUnitDisc_iff.mpr (by
      simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0] using hr1),
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)⟩]
  exact isPreconnected_polar isPreconnected_Ioc

private lemma frequently_unitCircle_nhdsWithin {p : ℂ} (hp : p ∈ unitCircle) :
    ∃ᶠ z in 𝓝[≠] p, z ∈ unitCircle := by
  rw [Filter.frequently_iff]; intro U hU; obtain ⟨V, hVo, hpV, hVU⟩ := mem_nhdsWithin.mp hU
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp
    (((by fun_prop : ContinuousAt (fun t : ℝ ↦ p * Complex.exp (t * Complex.I)) 0).preimage_mem_nhds
      ((show p * Complex.exp ((0 : ℝ) * Complex.I) = p by simp) ▸ hVo.mem_nhds hpV)))
  let t : ℝ := min (δ / 2) (Real.pi / 2)
  have ht0 : 0 < t := lt_min (half_pos hδ) (half_pos Real.pi_pos)
  refine ⟨p * Complex.exp (t * Complex.I), hVU ⟨hb (mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))),
    fun heq ↦ ?_⟩, mem_unitCircle_iff.mpr (by
      rw [norm_mul, mem_unitCircle_iff.mp hp, Complex.norm_exp_ofReal_mul_I, mul_one])⟩
  have him := congrArg Complex.im (mul_left_cancel₀ (ne_zero_of_mem_unitCircle hp)
    (heq.trans (mul_one p).symm))
  rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_I_im,
    Complex.sin_ofReal_re, zero_add, Complex.one_im] at him
  exact (Real.sin_pos_of_pos_of_lt_pi ht0
    ((min_le_right _ _).trans_lt (half_lt_self Real.pi_pos))).ne' him

/-- Discrete canonical coordinate `u(z) = -λ(z)` on `{z | 1 ≤ ‖z‖}`. -/
def critValU (pt : WCoordM0) (z : ℂ) : ℂ := -evalLambda pt z
theorem critValU_def (pt : WCoordM0) : critValU pt = fun z ↦ -evalLambda pt z := (rfl)
@[simp] theorem critValU_apply (pt : WCoordM0) (z : ℂ) : critValU pt z = -evalLambda pt z := (rfl)
/-- Discrete canonical coordinate `ū(z) = λ̄(z)` on `closedUnitDisc \ {0}`. -/
def critValBarU (pt : WCoordM0) (z : ℂ) : ℂ := evalBarLambda pt z
theorem critValBarU_def (pt : WCoordM0) : critValBarU pt = evalBarLambda pt := (rfl)
@[simp] theorem critValBarU_apply (pt : WCoordM0) (z : ℂ) :
    critValBarU pt z = evalBarLambda pt z := (rfl)
/-- Continuous canonical coordinate `u_z = σ(z) w(z) - λ(z)` as a germ in `ℋ(S¹)`. -/
def continuousUCircle (pt : WCoordM0) : HolomorphicCircle :=
  wCoordSigma pt * pt.w - wCoordLambda pt.toWCoordPoint
theorem continuousUCircle_def (pt : WCoordM0) :
    continuousUCircle pt = wCoordSigma pt * pt.w - wCoordLambda pt.toWCoordPoint := (rfl)
theorem derivCircle_continuousUCircle (pt : WCoordM0) :
    derivCircle (continuousUCircle pt) = pt.w * derivCircle (wCoordSigma pt) := by
  rw [continuousUCircle_def, map_sub, derivCircle_mul]
  have hsig : wCoordSigma pt * derivCircle pt.w = derivCircle (wCoordLambda pt.toWCoordPoint) := by
    rw [wCoordSigma_def, todaSigma_def, todaLambda_wCoordToManifold, todaW_wCoordToManifold,
      mul_comm]; exact mul_divCircle_cancel _ (derivW_nonvanishing pt)
  rw [hsig]; ring
/-- Continuous canonical coordinate `u_p = λ_{σ(p)}(p)` for `p ∈ unitCircle`. -/
def continuousU (pt : WCoordM0) (p : ℂ) : ℂ :=
  evalCircle (lambdaSigma pt (evalCircle (wCoordSigma pt) p)) p
theorem continuousU_def (pt : WCoordM0) :
    continuousU pt = fun p ↦ evalCircle (lambdaSigma pt (evalCircle (wCoordSigma pt) p)) p := (rfl)
@[simp] theorem continuousU_apply (pt : WCoordM0) (p : ℂ) :
    continuousU pt p = evalCircle (lambdaSigma pt (evalCircle (wCoordSigma pt) p)) p := (rfl)
theorem continuousU_eq_continuousUCircle (pt : WCoordM0) (p : ℂ) :
    continuousU pt p = evalCircle (continuousUCircle pt) p := by
  have hw := congrArg (fun g ↦ evalCircle g p) (todaW_wCoordToManifold pt.toWCoordPoint)
  rw [todaW_def, todaLambda_wCoordToManifold, todaBarLambda_wCoordToManifold, evalCircle_add] at hw
  rw [continuousU_apply, lambdaSigma_def, continuousUCircle_def, evalCircle_add, evalCircle_smul,
    evalCircle_smul, evalCircle_sub, evalCircle_mul, ← hw]; ring
theorem continuousU_eq_legendre (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle) :
    continuousU pt p = evalCircle (wCoordSigma pt) p * evalCircle pt.w p - evalLambda pt p := by
  rw [continuousU_eq_continuousUCircle pt p, continuousUCircle_def, evalCircle_sub,
    evalCircle_mul, evalLambda_eq_evalCircle pt hp]

/-- Discrete canonical-coordinate differential `du(z) = -dλ(z)` for `1 ≤ ‖z‖`. -/
def duDiscrete (pt : WCoordM0) (z : ℂ) (hz : 1 ≤ ‖z‖) : TodaCotangent := -dLambda pt.u z hz
theorem duDiscrete_def (pt : WCoordM0) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    duDiscrete pt z hz = -dLambda pt.u z hz := (rfl)
@[simp] theorem duDiscrete_apply (pt : WCoordM0) (z : ℂ) (hz : 1 ≤ ‖z‖) (X : TodaWTangent) :
    duDiscrete pt z hz X = -dLambda pt.u z hz X := (rfl)
/-- Discrete canonical-coordinate differential `dū(z) = dλ̄(z)` for `z ≠ 0 ∧ ‖z‖ ≤ 1`. -/
def dBarUDiscrete (pt : WCoordM0) (z : ℂ) (hz : z ≠ 0 ∧ ‖z‖ ≤ 1) : TodaCotangent :=
  dBarLambda pt.u z hz
theorem dBarUDiscrete_def (pt : WCoordM0) (z : ℂ) (hz : z ≠ 0 ∧ ‖z‖ ≤ 1) :
    dBarUDiscrete pt z hz = dBarLambda pt.u z hz := (rfl)
@[simp] theorem dBarUDiscrete_apply (pt : WCoordM0) (z : ℂ) (hz : z ≠ 0 ∧ ‖z‖ ≤ 1)
    (X : TodaWTangent) : dBarUDiscrete pt z hz X = dBarLambda pt.u z hz X := (rfl)
theorem analyticOnNhd_ratDivZSub (z₀ : ℂ) (hz₀ : ‖z₀‖ ≠ 1) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ z₀ / (z - z₀)) unitCircle := fun z hz ↦
  analyticAt_const.div (analyticAt_id.sub analyticAt_const)
    (sub_ne_zero.mpr fun h ↦ hz₀ (by rw [← h, mem_unitCircle_iff.mp hz]))
/-- Rational holomorphic germ `z ↦ z₀ / (z - z₀)` on `unitCircle` for `‖z₀‖ ≠ 1`. -/
def ratDivZSub (z₀ : ℂ) (hz₀ : ‖z₀‖ ≠ 1) : HolomorphicCircle :=
  ofFunCircle (fun z ↦ z₀ / (z - z₀)) (analyticOnNhd_ratDivZSub z₀ hz₀)
theorem ratDivZSub_def (z₀ : ℂ) (hz₀ : ‖z₀‖ ≠ 1) :
    ratDivZSub z₀ hz₀ = ofFunCircle (fun z ↦ z₀ / (z - z₀)) (analyticOnNhd_ratDivZSub z₀ hz₀) :=
  (rfl)
@[simp] theorem evalCircle_ratDivZSub (z₀ : ℂ) (hz₀ : ‖z₀‖ ≠ 1) {z : ℂ} (hz : z ∈ unitCircle) :
    evalCircle (ratDivZSub z₀ hz₀) z = z₀ / (z - z₀) := evalCircle_ofFunCircle _ _ hz
/-- Tangent representative of `du(z₀)` for `1 < ‖z₀‖`. -/
def duDiscreteRep (pt : WCoordM0) (z₀ : ℂ) (hz₀ : 1 < ‖z₀‖) : TodaWTangent :=
  (coordZ * derivCircle pt.w * ratDivZSub z₀ hz₀.ne', Complex.exp pt.u / z₀, 1)
theorem duDiscreteRep_def (pt : WCoordM0) (z₀ : ℂ) (hz₀ : 1 < ‖z₀‖) : duDiscreteRep pt z₀ hz₀ =
    (coordZ * derivCircle pt.w * ratDivZSub z₀ hz₀.ne', Complex.exp pt.u / z₀, 1) := (rfl)
/-- Tangent representative of `dū(z₀)` for `z₀ ≠ 0 ∧ ‖z₀‖ < 1`. -/
def dBarUDiscreteRep (pt : WCoordM0) (z₀ : ℂ) (hz₀ : z₀ ≠ 0 ∧ ‖z₀‖ < 1) : TodaWTangent :=
  (coordZ * derivCircle pt.w * ratDivZSub z₀ hz₀.2.ne, Complex.exp pt.u / z₀, 1)
theorem dBarUDiscreteRep_def (pt : WCoordM0) (z₀ : ℂ) (hz₀ : z₀ ≠ 0 ∧ ‖z₀‖ < 1) :
    dBarUDiscreteRep pt z₀ hz₀ =
      (coordZ * derivCircle pt.w * ratDivZSub z₀ hz₀.2.ne, Complex.exp pt.u / z₀, 1) := (rfl)

private lemma mem_poleD0_alg (c : ℂ) : algebraMap ℂ HolomorphicCircle c ∈ poleD0Submodule :=
  mem_poleD0Submodule_iff.mpr fun k hk ↦ by simp [show k ≠ 0 by omega]
private lemma mem_poleD0_zInv : coordZInv ∈ poleD0Submodule :=
  mem_poleD0Submodule_iff.mpr fun k hk ↦ by simp [show k ≠ -1 by omega]
private lemma mem_poleD0_z : coordZ ∈ poleD0Submodule :=
  mem_poleD0Submodule_iff.mpr fun k hk ↦ by simp [show k ≠ 1 by omega]
private lemma mem_poleD0_projGe (f : HolomorphicCircle) : projGe 1 f ∈ poleD0Submodule :=
  mem_poleD0Submodule_iff.mpr fun k hk ↦ by rw [laurentCoeff_projGe]; simp [show ¬ 1 ≤ k by omega]
private lemma mem_simplePole_projLe (f : HolomorphicCircle) :
    projLe 0 f ∈ simplePoleDInftySubmodule :=
  holomorphicDInftySubmodule_le_simplePoleDInftySubmodule
    (mem_holomorphicDInftySubmodule_iff.mpr fun k hk ↦ by
      rw [laurentCoeff_projLe]; simp [show ¬ k ≤ 0 by omega])
private lemma mem_simplePole_alg (c : ℂ) :
    algebraMap ℂ HolomorphicCircle c ∈ simplePoleDInftySubmodule :=
  holomorphicDInftySubmodule_le_simplePoleDInftySubmodule (Subalgebra.algebraMap_mem _ c)
private lemma mem_simplePole_zInv : coordZInv ∈ simplePoleDInftySubmodule :=
  holomorphicDInftySubmodule_le_simplePoleDInftySubmodule
    (mem_holomorphicDInftySubmodule_iff.mpr fun k hk ↦ by simp [show k ≠ -1 by omega])

private lemma circleInt_ratDivZSub_mul (pt : WCoordM0) (z₀ : ℂ) (hz₀ : ‖z₀‖ ≠ 1)
    (f : HolomorphicCircle) :
    circleInt (divCircle (coordZ * derivCircle pt.w * ratDivZSub z₀ hz₀ * f)
        (coordZ ^ 2 * derivCircle pt.w)) = z₀ * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(0, 1), (w - z₀)⁻¹ * (w ^ (-1 : ℤ) * evalCircle f w)) := by
  have hdiv : divCircle (coordZ * derivCircle pt.w * ratDivZSub z₀ hz₀ * f)
        (coordZ ^ 2 * derivCircle pt.w) = coordZInv * ratDivZSub z₀ hz₀ * f :=
    evalCircle_ext fun z hz ↦ by
      rw [evalCircle_divCircle _ (coordZ_sq_mul_derivW_nonvanishing pt) hz]
      simp only [evalCircle_mul, evalCircle_pow _ _ hz, evalCircle_coordZ hz,
        evalCircle_coordZInv hz, evalCircle_ratDivZSub _ _ hz]
      field_simp [ne_zero_of_mem_unitCircle hz,
        isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz]
  have hint : (∮ w in C(0, 1), w ^ (-(-1 : ℤ) - 1) *
        evalCircle (coordZInv * ratDivZSub z₀ hz₀ * f) w) =
      z₀ * ∮ w in C(0, 1), (w - z₀)⁻¹ * (w ^ (-1 : ℤ) * evalCircle f w) := by
    rw [← circleIntegral.integral_const_mul z₀]
    refine circleIntegral.integral_congr zero_le_one fun w hw ↦ ?_
    have hwS : w ∈ unitCircle := mem_unitCircle_iff.mpr (by simpa using hw)
    simp only [show -(-1 : ℤ) - 1 = 0 by omega, zpow_zero, one_mul, evalCircle_mul,
      evalCircle_coordZInv hwS, evalCircle_ratDivZSub _ _ hwS, zpow_neg_one]; ring
  rw [hdiv, circleInt_eq_laurentCoeff_neg_one, laurentCoeff_def, hint, mul_left_comm]

private lemma evalPoleD0Fun_eqOn_unitCircle (f : poleD0Submodule) {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ (closedUnitDisc \ {0}))
    (heq : ∀ w ∈ unitCircle, evalCircle f.1 w = φ w) :
    EqOn (evalPoleD0Fun f) φ (closedUnitDisc \ {0}) :=
  (analyticOnNhd_evalPoleD0Fun f).eqOn_of_preconnected_of_frequently_eq hφ
    isPreconnected_puncturedClosedUnitDisc
    ⟨unitCircle_subset_closedUnitDisc one_mem_unitCircle, one_ne_zero⟩
    ((frequently_unitCircle_nhdsWithin one_mem_unitCircle).mono fun w hw ↦ by
      rw [evalPoleD0Fun_eq_evalCircle _ hw, heq w hw])

private lemma inv_mem_punctDisc {z : ℂ} (hz : 1 ≤ ‖z‖) : z⁻¹ ∈ closedUnitDisc \ {0} :=
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  ⟨mem_closedUnitDisc_iff.mpr (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz), inv_ne_zero hz0⟩

private lemma evalSimplePoleDInftyFun_projLe (f : HolomorphicCircle) {z₀ : ℂ} (hz₀ : 1 < ‖z₀‖) :
    evalSimplePoleDInftyFun ⟨projLe 0 f, mem_simplePole_projLe f⟩ z₀ =
      ∑' k : ℕ, laurentCoeff (0 - k) f * z₀ ^ (0 - (k : ℤ)) := by
  have hzne : z₀ ≠ 0 := by rintro rfl; norm_num at hz₀
  obtain ⟨_, R, _, _, _, _, hR1, _, hser⟩ :=
    exists_annulus_hasLaurentSeries (coordZ * invCompCircle (projLe 0 f))
  have hsumm := (hser.hasSum_laurentPosPart (by
    rw [mem_eball, edist_dist, dist_zero_right, norm_inv]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr
      ((inv_lt_one_of_one_lt₀ hz₀).trans hR1))).summable
  have hsum : (∑' k : ℕ, (z₀⁻¹ - 0) ^ (k + 1) •
      laurentCoeff ↑(k + 1) (coordZ * invCompCircle (projLe 0 f))) =
      ∑' k : ℕ, z₀⁻¹ * (laurentCoeff (0 - k) f * z₀ ^ (0 - (k : ℤ))) := tsum_congr fun k ↦ by
    rw [laurentCoeff_coordZ_mul, show ((k + 1 : ℕ) : ℤ) - 1 = k by omega,
      laurentCoeff_invCompCircle, laurentCoeff_projLe, ite_eq_left_iff.mpr (by intro h; omega)]
    simp only [sub_zero, smul_eq_mul, zero_sub, zpow_neg, zpow_natCast, inv_pow, pow_succ']; ring
  rw [evalSimplePoleDInftyFun_def, evalPoleD0Fun_def, laurentPosPart_def, inv_inv,
    ← hsumm.sum_add_tsum_nat_add 1, hsum, tsum_mul_left]
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, pow_zero, one_smul,
    laurentCoeff_coordZ_mul, zero_sub, laurentCoeff_invCompCircle, neg_neg, laurentCoeff_projLe,
    show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte, zero_add, ← mul_assoc, mul_inv_cancel₀ hzne, one_mul]

private lemma evalPoleD0Fun_projGe (f : HolomorphicCircle) {z₀ : ℂ} (hz₀ : z₀ ≠ 0 ∧ ‖z₀‖ < 1) :
    evalPoleD0Fun ⟨projGe 1 f, mem_poleD0_projGe f⟩ z₀ =
      z₀ * ∑' k : ℕ, laurentCoeff (1 + k) f * z₀ ^ k := by
  obtain ⟨_, R, _, _, _, _, hR1, _, hser⟩ := exists_annulus_hasLaurentSeries (coordZ * projGe 1 f)
  have hsumm := (hser.hasSum_laurentPosPart (by
    rw [mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr (hz₀.2.trans hR1))).summable
  have hsum : (∑' k : ℕ, (z₀ - 0) ^ (k + 2) • laurentCoeff ↑(k + 2) (coordZ * projGe 1 f)) =
      ∑' k : ℕ, z₀ ^ 2 * (laurentCoeff (1 + k) f * z₀ ^ k) := tsum_congr fun k ↦ by
    rw [laurentCoeff_coordZ_mul, show ((k + 2 : ℕ) : ℤ) - 1 = 1 + k by omega,
      laurentCoeff_projGe, ite_eq_left_iff.mpr (by intro h; omega)]
    simp only [sub_zero, smul_eq_mul]; ring
  rw [evalPoleD0Fun_def, laurentPosPart_def, ← hsumm.sum_add_tsum_nat_add 2, hsum, tsum_mul_left]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
    Nat.cast_one, laurentCoeff_coordZ_mul, zero_sub, sub_self, laurentCoeff_projGe,
    show ¬ (1 : ℤ) ≤ -1 by omega, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte, smul_zero, add_zero,
    zero_add, ← mul_assoc, sq, inv_mul_cancel₀ hz₀.1, one_mul]

theorem metricToCotangent_duDiscreteRep (pt : WCoordM0) {z₀ : ℂ} (hz₀ : 1 < ‖z₀‖) :
    metricToCotangent pt (duDiscreteRep pt z₀ hz₀) = duDiscrete pt z₀ hz₀.le := by
  refine LinearMap.ext fun Y ↦ ?_
  rw [duDiscreteRep_def, metricToCotangent_apply, duDiscrete_apply, dLambda_apply,
    evalHolomorphicDInfty_apply]
  have hcau := projLe_series_eq_cauchyIntegral 0 Y.1 hz₀; rw [zero_add, zpow_one] at hcau
  have hsplit : evalSimplePoleDInfty z₀ hz₀.le ⟨((pairToWTangentEquiv pt.u).symm Y).1.1,
        holomorphicDInftySubmodule_le_simplePoleDInftySubmodule
          ((pairToWTangentEquiv pt.u).symm Y).1.2⟩ =
      evalSimplePoleDInfty z₀ hz₀.le ⟨projLe 0 Y.1, mem_simplePole_projLe Y.1⟩ -
        evalSimplePoleDInfty z₀ hz₀.le ⟨algebraMap ℂ _ Y.2.1, mem_simplePole_alg Y.2.1⟩ -
        (Complex.exp pt.u * Y.2.2) •
          evalSimplePoleDInfty z₀ hz₀.le ⟨coordZInv, mem_simplePole_zInv⟩ := by
    rw [← map_smul, ← map_sub, ← map_sub]; congr 1
    exact Subtype.ext (pairToWTangentEquiv_symm_fst pt.u Y)
  have halg :
      evalSimplePoleDInftyFun ⟨algebraMap ℂ _ Y.2.1, mem_simplePole_alg Y.2.1⟩ z₀ = Y.2.1 := by
    rw [evalSimplePoleDInftyFun_def, show (⟨invCompCircle (algebraMap ℂ _ Y.2.1),
      invCompCircle_mem_poleD0_of_simplePoleDInfty
        ⟨algebraMap ℂ _ Y.2.1, mem_simplePole_alg Y.2.1⟩⟩ : poleD0Submodule) =
      ⟨algebraMap ℂ _ Y.2.1, mem_poleD0_alg Y.2.1⟩ from Subtype.ext (invCompCircle.commutes _)]
    exact evalPoleD0Fun_eqOn_unitCircle _ analyticOnNhd_const
      (fun _ hw ↦ evalCircle_algebraMap _ hw) (inv_mem_punctDisc hz₀.le)
  have hzi : evalSimplePoleDInftyFun ⟨coordZInv, mem_simplePole_zInv⟩ z₀ = z₀⁻¹ := by
    rw [evalSimplePoleDInftyFun_def, show (⟨invCompCircle coordZInv,
      invCompCircle_mem_poleD0_of_simplePoleDInfty ⟨coordZInv, mem_simplePole_zInv⟩⟩ :
      poleD0Submodule) = ⟨coordZ, mem_poleD0_z⟩
      from Subtype.ext (evalCircle_ext fun w hw ↦ by
        rw [evalCircle_invCompCircle _ hw, evalCircle_coordZInv (inv_mem_unitCircle_iff.mpr hw),
          inv_inv, evalCircle_coordZ hw])]
    exact evalPoleD0Fun_eqOn_unitCircle _ analyticOnNhd_id (fun _ hw ↦ evalCircle_coordZ hw)
      (inv_mem_punctDisc hz₀.le)
  simp only [evalSimplePoleDInfty_apply] at hsplit; dsimp only
  rw [circleInt_ratDivZSub_mul, ← neg_neg (z₀ * _), ← hcau, hsplit,
    evalSimplePoleDInftyFun_projLe Y.1 hz₀, halg, hzi, smul_eq_mul]; ring

theorem metricToCotangent_dBarUDiscreteRep (pt : WCoordM0) {z₀ : ℂ} (hz₀ : z₀ ≠ 0 ∧ ‖z₀‖ < 1) :
    metricToCotangent pt (dBarUDiscreteRep pt z₀ hz₀) = dBarUDiscrete pt z₀ ⟨hz₀.1, hz₀.2.le⟩ := by
  refine LinearMap.ext fun Y ↦ ?_
  rw [dBarUDiscreteRep_def, metricToCotangent_apply, dBarUDiscrete_apply, dBarLambda_apply,
    evalPoleD0_apply]
  have hcau := projGe_series_eq_cauchyIntegral 1 Y.1 (mem_ball_zero_iff.mpr hz₀.2)
  rw [zpow_one] at hcau
  have hzD : z₀ ∈ closedUnitDisc \ {0} := ⟨mem_closedUnitDisc_iff.mpr hz₀.2.le, hz₀.1⟩
  have hsplit : evalPoleD0 z₀ ⟨hz₀.1, hz₀.2.le⟩ ((pairToWTangentEquiv pt.u).symm Y).2 =
      evalPoleD0 z₀ ⟨hz₀.1, hz₀.2.le⟩ ⟨projGe 1 Y.1, mem_poleD0_projGe Y.1⟩ +
        evalPoleD0 z₀ ⟨hz₀.1, hz₀.2.le⟩ ⟨algebraMap ℂ _ Y.2.1, mem_poleD0_alg Y.2.1⟩ +
        (Complex.exp pt.u * Y.2.2) •
          evalPoleD0 z₀ ⟨hz₀.1, hz₀.2.le⟩ ⟨coordZInv, mem_poleD0_zInv⟩ := by
    rw [← map_smul, ← map_add, ← map_add]; congr 1
    exact Subtype.ext (pairToWTangentEquiv_symm_snd pt.u Y)
  have halg : evalPoleD0Fun ⟨algebraMap ℂ _ Y.2.1, mem_poleD0_alg Y.2.1⟩ z₀ = Y.2.1 :=
    evalPoleD0Fun_eqOn_unitCircle _ analyticOnNhd_const (fun _ hw ↦ evalCircle_algebraMap _ hw) hzD
  have hzi : evalPoleD0Fun ⟨coordZInv, mem_poleD0_zInv⟩ z₀ = z₀⁻¹ :=
    evalPoleD0Fun_eqOn_unitCircle _ (((DifferentiableOn.inv differentiableOn_id fun _ h ↦ h
      ).analyticOnNhd isOpen_ne).mono fun _ h ↦ h.2) (fun _ hw ↦ evalCircle_coordZInv hw) hzD
  simp only [evalPoleD0_apply] at hsplit; dsimp only
  rw [circleInt_ratDivZSub_mul, ← hcau, hsplit, evalPoleD0Fun_projGe Y.1 hz₀, halg, hzi,
    smul_eq_mul]; ring

/-! ### §3.4 Key Lemma (Lemma 3.7) on `S¹`, `D_∞`, and `D₀` -/

private lemma projGe_one_mul_coordZInv (g : HolomorphicCircle) :
    projGe 1 (g * coordZInv) + algebraMap ℂ HolomorphicCircle (laurentCoeff 1 g) =
      projGe 1 g * coordZInv := laurentCoeff_ext fun k ↦ by
  simp only [map_add, laurentCoeff_projGe, laurentCoeff_algebraMap, mul_comm _ coordZInv,
    laurentCoeff_coordZInv_mul]
  by_cases hk1 : 1 ≤ k
  · simp [hk1, show k ≠ 0 by omega, show 1 ≤ k + 1 by omega]
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [hk1, hk0, show ¬ 1 ≤ k + 1 by omega]

private lemma coordZ_mul_projGe_zero (g : HolomorphicCircle) :
    coordZ * (projGe 1 g + algebraMap ℂ HolomorphicCircle (laurentCoeff 0 g)) =
      projGe 1 (coordZ * g) := laurentCoeff_ext fun k ↦ by
  simp only [laurentCoeff_coordZ_mul, map_add, laurentCoeff_projGe, laurentCoeff_algebraMap]
  by_cases hk1 : 1 ≤ k
  · by_cases hke1 : k = 1
    · subst hke1; simp
    · simp [hk1, show 1 ≤ k - 1 by omega, show k - 1 ≠ 0 by omega]
  · simp [hk1, show ¬ 1 ≤ k - 1 by omega, show k - 1 ≠ 0 by omega]

private lemma projGe_one_commutator (a b : HolomorphicCircle) :
    projGe 1 (projGe 1 a * b + a * projGe 1 b) - projGe 1 a * projGe 1 b = projGe 1 (a * b) := by
  have ha : projGe 1 a = a - projLe 0 a := eq_sub_of_add_eq (by
    have h := projGe_add_projLe_sub_one 1 a; rwa [sub_self] at h)
  have hb : projGe 1 b = b - projLe 0 b := eq_sub_of_add_eq (by
    have h := projGe_add_projLe_sub_one 1 b; rwa [sub_self] at h)
  have hpp : projGe 1 (projGe 1 a * projGe 1 b) = projGe 1 a * projGe 1 b :=
    laurentCoeff_ext fun k ↦ by
      simp only [laurentCoeff_projGe]; split_ifs with hk
      · rfl
      · exact (laurentCoeff_projGe_mul_projGe_eq_zero (by omega) a b).symm
  have h00 : projGe 1 (projLe 0 a * projLe 0 b) = 0 := laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projGe, map_zero]; split_ifs with hk
    · exact laurentCoeff_projLe_mul_projLe_eq_zero (by omega) a b
    · rfl
  rw [← hpp, ← map_sub, show projGe 1 a * b + a * projGe 1 b - projGe 1 a * projGe 1 b =
    a * b - projLe 0 a * projLe 0 b by rw [ha, hb]; ring, map_sub, h00, sub_zero]

private lemma proj_comm_term (f q : HolomorphicCircle) :
    projGe 1 (f * q) - projGe 1 f * q + projLe (-1) (projGe 1 f * q) -
      projGe 0 (projLe 0 f * q) = -algebraMap ℂ HolomorphicCircle (laurentCoeff 0 (f * q)) := by
  have hf : f = projGe 1 f + projLe 0 f :=
    (projGe_add_projLe_sub_one 1 f).symm.trans (by rw [sub_self])
  have hsub : projLe (-1) (projGe 1 f * q) - projGe 1 f * q = -projGe 0 (projGe 1 f * q) := by
    have h := projGe_add_projLe_sub_one 0 (projGe 1 f * q)
    rw [show (0 : ℤ) - 1 = -1 by omega] at h; linear_combination h
  have hd1 := projGe_sub_projGe_add_one 0 (projGe 1 f * q)
  have hd2 := projGe_sub_projGe_add_one 0 (projLe 0 f * q)
  rw [zero_add, coordZPow_zero, ← Algebra.algebraMap_eq_smul_one] at hd1 hd2
  have hsp : projGe 1 (f * q) = projGe 1 (projGe 1 f * q) + projGe 1 (projLe 0 f * q) := by
    conv_lhs => rw [hf, add_mul, map_add]
  have hcf : laurentCoeff 0 (f * q) =
      laurentCoeff 0 (projGe 1 f * q) + laurentCoeff 0 (projLe 0 f * q) := by
    conv_lhs => rw [hf, add_mul, map_add]
  rw [hcf, map_add]; linear_combination hsp + hsub - hd1 - hd2

private def dLS (pt : WCoordM0) (σ : ℂ) (Y : TodaWTangent) : HolomorphicCircle :=
  (σ - 1) • Y.1 + projGe 1 Y.1 + algebraMap ℂ HolomorphicCircle Y.2.1 +
    (Complex.exp pt.u * Y.2.2) • coordZInv
private lemma dLS_add (pt : WCoordM0) (σ : ℂ) (Y Z : TodaWTangent) :
    dLS pt σ (Y + Z) = dLS pt σ Y + dLS pt σ Z := by
  simp only [dLS, Prod.fst_add, Prod.snd_add, smul_add, mul_add, add_smul, map_add]; abel
private lemma dLS_smul (pt : WCoordM0) (σ c : ℂ) (Y : TodaWTangent) :
    dLS pt σ (c • Y) = c • dLS pt σ Y := evalCircle_ext fun z hz ↦ by
  simp [dLS, evalCircle_algebraMap _ hz]; ring

private lemma coordZ_mul_deriv_lambdaSigma (pt : WCoordM0) (σ : ℂ) :
    coordZ * derivCircle (lambdaSigma pt σ) = (σ - 1) • (coordZ * derivCircle pt.w) +
      projGe 1 (coordZ * derivCircle pt.w) - coordZ - Complex.exp pt.u • coordZInv := by
  have hzz : coordZ * coordZInv ^ 2 = coordZInv := by
    rw [sq, ← mul_assoc, coordZ_mul_coordZInv, one_mul]
  rw [lambdaSigma_eq]
  simp only [map_add, map_sub, derivCircle.map_smul, derivCircle_coordZ, derivCircle_algebraMap,
    derivCircle_coordZInv, mul_add, mul_sub, mul_smul_comm, coordZ_mul_derivCircle_projGe,
    mul_one, mul_neg, add_zero, hzz]
  refine evalCircle_ext fun z hz ↦ ?_; simp; ring

private lemma keyLemma_circle_fst (pt : WCoordM0) (σ : ℂ) (q : HolomorphicCircle) :
    let zw' := coordZ * derivCircle pt.w
    dLS pt σ (opU pt (zw' * q, 0, 0)) - lambdaSigma pt σ * dLS pt σ (zw' * q, 0, 0) +
      coordZ * derivCircle (lambdaSigma pt σ) * dLS pt σ (pt.w * q, 0, 0) =
    coordZ * derivCircle (lambdaSigma pt σ) *
      algebraMap ℂ HolomorphicCircle (laurentCoeff 0 ((zw' - pt.w) * q)) := by
  intro zw'
  let A := projGe 1 pt.w - coordZ + algebraMap ℂ HolomorphicCircle pt.v +
    Complex.exp pt.u • coordZInv
  let B := projGe 1 zw' - coordZ - Complex.exp pt.u • coordZInv
  have hsig : lambdaSigma pt σ = (σ - 1) • pt.w + A := evalCircle_ext fun z hz ↦ by
    rw [lambdaSigma_eq]; simp [A, evalCircle_algebraMap _ hz]; ring
  have hdsig : coordZ * derivCircle (lambdaSigma pt σ) = (σ - 1) • zw' + B := by
    rw [coordZ_mul_deriv_lambdaSigma]; simp [B, zw', sub_eq_add_neg, add_assoc]
  have hq : divCircle (zw' * q) zw' = q := by
    rw [mul_comm, divCircle_def, mul_assoc,
      mul_invCircle_cancel (coordZ_mul_derivW_nonvanishing pt), mul_one]
  have hqd : divCircle (zw' * q) (derivCircle pt.w) = coordZ * q := evalCircle_ext fun z hz ↦ by
    rw [evalCircle_divCircle _ (derivW_nonvanishing pt) hz]
    dsimp only [zw']; simp only [evalCircle_mul, evalCircle_coordZ hz]
    field_simp [isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz]
  let P := projGe 1 (zw' * q); let Q := projGe 1 (pt.w * q)
  let c₀ := laurentCoeff 0 ((zw' - pt.w) * q); let c := algebraMap ℂ HolomorphicCircle c₀
  let U := opU pt (zw' * q, 0, 0)
  have hU₁ : U.1 = pt.w * P + A * (zw' * q) - zw' * Q - B * (pt.w * q) + zw' * c := by
    have hpt : projLe (-1) (projGe 1 (pt.w - zw') * q) - projGe 0 (projLe 0 (pt.w - zw') * q) =
        c - (Q - P) + (projGe 1 pt.w - projGe 1 zw') * q := by
      have hc' : -algebraMap ℂ HolomorphicCircle (laurentCoeff 0 ((pt.w - zw') * q)) = c := by
        dsimp [c, c₀]; rw [← map_neg, ← map_neg]; congr 2; ring
      have h1 : projGe 1 ((pt.w - zw') * q) = Q - P := by simp [Q, P, sub_mul]
      have h2 : projGe 1 (pt.w - zw') = projGe 1 pt.w - projGe 1 zw' := map_sub _ _ _
      linear_combination proj_comm_term (pt.w - zw') q + hc' - h1 + congrArg (· * q) h2
    dsimp [U]; rw [opU_eq_explicit]; dsimp only; rw [hq, hqd, hpt]
    refine evalCircle_ext fun z hz ↦ ?_
    simp only [A, B, P, Q, c, zw', evalCircle_add, evalCircle_sub, evalCircle_mul, evalCircle_smul,
      evalCircle_algebraMap _ hz, evalCircle_coordZ hz, evalCircle_coordZInv hz]
    ring
  have hU₂ : U.2.1 = laurentCoeff 1 (Complex.exp pt.u • ((pt.w + zw') * q)) := by
    dsimp [U]; rw [opU_eq_explicit]; dsimp only; rw [hq]; simp [zw']
  have hU₃ : U.2.2 = -c₀ := by
    dsimp [U, c₀]; rw [opU_eq_explicit]; dsimp only; rw [hq]
    rw [show (pt.w - zw') * q = -((zw' - pt.w) * q) by ring, map_neg]; simp
  have hs0 : projGe 1 U.1 + algebraMap ℂ HolomorphicCircle U.2.1 +
      (Complex.exp pt.u * U.2.2) • coordZInv - A * P + B * Q - B * c = 0 := by
    have hU₁e : U.1 = (projGe 1 pt.w * (zw' * q) + pt.w * P) -
        (projGe 1 zw' * (pt.w * q) + zw' * Q) + zw' * c - coordZ * ((zw' - pt.w) * q) +
        pt.v • (zw' * q) + (Complex.exp pt.u • ((pt.w + zw') * q)) * coordZInv := by
      rw [hU₁]; refine evalCircle_ext fun z hz ↦ ?_; simp [A, B, evalCircle_algebraMap _ hz]; ring
    have h3 : projGe 1 (zw' * c) = projGe 1 zw' * c := by
      dsimp [c]; rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul,
        mul_smul_comm, mul_one]
    have h4 : projGe 1 (coordZ * ((zw' - pt.w) * q)) = coordZ * (P - Q + c) := by
      rw [← coordZ_mul_projGe_zero ((zw' - pt.w) * q), show projGe 1 ((zw' - pt.w) * q) = P - Q by
        simp [P, Q, sub_mul]]
    have h5 : projGe 1 (Complex.exp pt.u • ((pt.w + zw') * q) * coordZInv) =
        Complex.exp pt.u • (Q + P) * coordZInv - algebraMap ℂ HolomorphicCircle U.2.1 := by
      rw [hU₂, eq_sub_of_add_eq (projGe_one_mul_coordZInv _), map_smul, add_mul, map_add]
    have hw0 := congrArg (projGe 1) hU₁e
    rw [map_add, map_add, map_sub, map_add, map_sub, h5, map_smul, h4, h3,
      show projGe 1 (projGe 1 pt.w * (zw' * q) + pt.w * P) =
        projGe 1 pt.w * P + projGe 1 (pt.w * (zw' * q)) from by
        have h := projGe_one_commutator pt.w (zw' * q); dsimp only [P]; linear_combination h,
      show projGe 1 (projGe 1 zw' * (pt.w * q) + zw' * Q) =
        projGe 1 zw' * Q + projGe 1 (zw' * (pt.w * q)) from by
        have h := projGe_one_commutator zw' (pt.w * q); dsimp only [Q]; linear_combination h,
      mul_left_comm pt.w zw' q] at hw0
    rw [hw0, hU₃]; refine evalCircle_ext fun z hz ↦ ?_; simp [A, B, c, evalCircle_algebraMap _ hz]
    ring
  have hwrap : dLS pt σ U - lambdaSigma pt σ * dLS pt σ (zw' * q, 0, 0) +
      coordZ * derivCircle (lambdaSigma pt σ) * dLS pt σ (pt.w * q, 0, 0) -
      coordZ * derivCircle (lambdaSigma pt σ) * c =
      (σ - 1) • (U.1 - (pt.w * P + A * (zw' * q) - zw' * Q - B * (pt.w * q) + zw' * c)) +
      (projGe 1 U.1 + algebraMap ℂ HolomorphicCircle U.2.1 +
        (Complex.exp pt.u * U.2.2) • coordZInv - A * P + B * Q - B * c) := by
    dsimp [dLS, U, P, Q]; rw [hdsig, hsig]
    refine evalCircle_ext fun z hz ↦ ?_; simp [evalCircle_algebraMap _ hz]; ring
  exact sub_eq_zero.mp (by rw [hwrap, hs0, hU₁, sub_self, smul_zero, add_zero])

theorem keyLemma_circle (pt : WCoordM0) (σ : ℂ) (X : TodaWTangent) {p : ℂ}
    (hp : p ∈ unitCircle) :
    dLambdaSigma pt.u σ p hp (opU pt X) -
      evalCircle (lambdaSigma pt σ) p * dLambdaSigma pt.u σ p hp X +
      p * evalCircle (derivCircle (lambdaSigma pt σ)) p *
        dLambdaSigma pt.u σ p hp (X.1 * divCircle pt.w (coordZ * derivCircle pt.w), 0, -X.2.2) =
    p * evalCircle (derivCircle (lambdaSigma pt σ)) p *
      (laurentCoeff 0 ((1 - divCircle pt.w (coordZ * derivCircle pt.w)) * X.1) - X.2.1) := by
  let zw' := coordZ * derivCircle pt.w; let q := divCircle X.1 zw'
  have hX1 : X.1 = zw' * q := (mul_divCircle_cancel X.1 (coordZ_mul_derivW_nonvanishing pt)).symm
  have hXsplit : X = (zw' * q, 0, 0) + X.2.1 • (0, 1, 0) + X.2.2 • (0, 0, 1) := by
    ext <;> simp [hX1]
  have hXdiv : (X.1 * divCircle pt.w zw', 0, -X.2.2) =
      (pt.w * q, 0, 0) + (-X.2.2) • ((0 : HolomorphicCircle), (0 : ℂ), (1 : ℂ)) := by
    have hm : X.1 * divCircle pt.w zw' = pt.w * q := evalCircle_ext fun z hz ↦ by
      rw [hX1]; dsimp only [zw']
      simp only [evalCircle_mul, evalCircle_divCircle _ (coordZ_mul_derivW_nonvanishing pt) hz,
        evalCircle_coordZ hz]
      field_simp [ne_zero_of_mem_unitCircle hz,
        isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz]
    ext <;> simp [hm]
  have hcf : (1 - divCircle pt.w zw') * X.1 = (zw' - pt.w) * q := evalCircle_ext fun z hz ↦ by
    rw [hX1]; dsimp only [zw']
    simp only [evalCircle_mul, evalCircle_sub, evalCircle_one hz,
      evalCircle_divCircle _ (coordZ_mul_derivW_nonvanishing pt) hz, evalCircle_coordZ hz]
    field_simp [ne_zero_of_mem_unitCircle hz,
      isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz]
  have hunitV : dLS pt σ (opU pt (0, 1, 0)) - lambdaSigma pt σ * dLS pt σ (0, 1, 0) =
      -(coordZ * derivCircle (lambdaSigma pt σ)) := by
    rw [show opU pt (0, 1, 0) = (pt.w - zw', pt.v, 2) from
      by rw [← todaUnit_def, opU_def, todaMul_todaUnit, eulerField_def],
      show dLS pt σ (0, 1, 0) = 1 from by simp [dLS], mul_one,
      coordZ_mul_deriv_lambdaSigma, lambdaSigma_eq]
    dsimp [dLS]; refine evalCircle_ext fun z hz ↦ ?_; simp [zw', evalCircle_algebraMap _ hz]; ring
  have hunitU : dLS pt σ (opU pt (0, 0, 1)) - lambdaSigma pt σ * dLS pt σ (0, 0, 1) +
      coordZ * derivCircle (lambdaSigma pt σ) * dLS pt σ (0, 0, -1) = 0 := by
    have hop : opU pt (0, 0, 1) = (Complex.exp pt.u • (pt.w + zw') * coordZInv,
        laurentCoeff 1 (Complex.exp pt.u • (pt.w + zw')) - 2 * Complex.exp pt.u, pt.v) := by
      rw [opU_eq_explicit]; dsimp only
      refine Prod.ext (evalCircle_ext fun z hz ↦ ?_) (Prod.ext (by simp [zw']) (by simp))
      simp [zw', zero_divCircle]; ring
    have hpg : projGe 1 (Complex.exp pt.u • (pt.w + zw') * coordZInv) =
        Complex.exp pt.u • projGe 1 (pt.w + zw') * coordZInv -
          algebraMap ℂ HolomorphicCircle (laurentCoeff 1 (Complex.exp pt.u • (pt.w + zw'))) := by
      rw [eq_sub_of_add_eq (projGe_one_mul_coordZInv _), map_smul]
    rw [hop]; dsimp [dLS]; rw [hpg, coordZ_mul_deriv_lambdaSigma, lambdaSigma_eq]
    refine evalCircle_ext fun z hz ↦ ?_
    simp [zw', evalCircle_algebraMap _ hz, evalCircle_coordZ hz, evalCircle_coordZInv hz]
    field_simp [ne_zero_of_mem_unitCircle hz]; ring
  have h1 := keyLemma_circle_fst pt σ q
  have hd01 : dLS pt σ (0, 0, -1) = -dLS pt σ (0, 0, 1) := by simp [dLS]
  have heq : dLS pt σ (opU pt X) - lambdaSigma pt σ * dLS pt σ X +
      coordZ * derivCircle (lambdaSigma pt σ) * dLS pt σ (X.1 * divCircle pt.w zw', 0, -X.2.2) =
      coordZ * derivCircle (lambdaSigma pt σ) *
        algebraMap ℂ HolomorphicCircle
          (laurentCoeff 0 ((1 - divCircle pt.w zw') * X.1) - X.2.1) := by
    rw [hXdiv, hcf]; conv_lhs => rw [hXsplit]
    simp only [map_add, map_smul, dLS_add, dLS_smul, Prod.snd_add, Prod.smul_snd]
    refine evalCircle_ext fun z hz ↦ ?_
    have e1 := congrArg (fun g ↦ evalCircle g z) h1
    have eV := congrArg (fun g ↦ evalCircle g z) hunitV
    have eU := congrArg (fun g ↦ evalCircle g z) hunitU
    simp only [hd01, evalCircle_add, evalCircle_sub, evalCircle_mul, evalCircle_smul,
      evalCircle_neg, evalCircle_zero, evalCircle_algebraMap _ hz] at e1 eV eU ⊢
    dsimp [zw'] at e1 eV eU ⊢
    linear_combination e1 + X.2.1 * eV + X.2.2 * eU
  have hdLS_eq : ∀ Y : TodaWTangent, dLambdaSigma pt.u σ p hp Y = evalCircle (dLS pt σ Y) p :=
    fun Y ↦ by rw [dLambdaSigma_apply]; simp [dLS, evalCircle_algebraMap _ hp,
      evalCircle_coordZInv hp, div_eq_mul_inv]; ring
  simpa only [← hdLS_eq, evalCircle_add, evalCircle_sub, evalCircle_mul, evalCircle_coordZ hp,
    evalCircle_algebraMap _ hp] using congrArg (fun g ↦ evalCircle g p) heq

theorem keyLemma_dLambda (pt : WCoordM0) (X : TodaWTangent) (z : ℂ) (hz : 1 ≤ ‖z‖)
    (hcrit : deriv (evalLambda pt) z = 0) :
    dLambda pt.u z hz (opU pt X) + evalLambda pt z * dLambda pt.u z hz X = 0 := by
  let Z : TodaWTangent := (X.1 * divCircle pt.w (coordZ * derivCircle pt.w), 0, -X.2.2)
  let c₀ : ℂ := laurentCoeff 0 ((1 - divCircle pt.w (coordZ * derivCircle pt.w)) * X.1) - X.2.1
  let e : TodaWTangent → simplePoleDInftySubmodule := fun Y ↦
    ⟨((pairToWTangentEquiv pt.u).symm Y).1.1,
      holomorphicDInftySubmodule_le_simplePoleDInftySubmodule
        ((pairToWTangentEquiv pt.u).symm Y).1.2⟩
  have hz_eq := ((analyticOnNhd_evalSimplePoleDInftyFun (e (opU pt X))).add
      ((analyticOnNhd_evalLambda pt).mul (analyticOnNhd_evalSimplePoleDInftyFun (e X)))
    |>.eqOn_of_preconnected_of_frequently_eq
      ((analyticOnNhd_id.mul (analyticOnNhd_deriv_of (analyticOnNhd_evalLambda pt))).mul
        ((analyticOnNhd_const (v := c₀)).add (analyticOnNhd_evalSimplePoleDInftyFun (e Z))))
      isPreconnected_exterior (by simp : (1 : ℂ) ∈ {ζ : ℂ | 1 ≤ ‖ζ‖})
      ((frequently_unitCircle_nhdsWithin one_mem_unitCircle).mono fun p hp ↦ by
        have hk := keyLemma_circle pt 0 X hp
        have hlam0 : lambdaSigma pt 0 = -wCoordLambda pt.toWCoordPoint := by
          rw [lambdaSigma_def, zero_smul, zero_sub, neg_one_smul, zero_add]
        have hdl : ∀ Y, evalSimplePoleDInftyFun (e Y) p = -dLambdaSigma pt.u 0 p hp Y := fun Y ↦ by
          dsimp [e]; rw [← evalHolomorphicDInfty_apply p (mem_unitCircle_iff.mp hp).ge,
            ← dLambda_apply, dLambda_unitCircle_eq pt.u hp]; rfl
        have hlp : evalLambda pt p = -evalCircle (lambdaSigma pt 0) p := by
          rw [evalLambda_eq_evalCircle pt hp, hlam0, evalCircle_neg, neg_neg]
        have hdp : deriv (evalLambda pt) p = -evalCircle (derivCircle (lambdaSigma pt 0)) p := by
          rw [deriv_evalLambda_eq_evalCircle pt hp, hlam0, map_neg, evalCircle_neg, neg_neg]
        simp only [Pi.add_apply]
        rw [hdl, hdl, hdl, hlp, hdp]; linear_combination -hk)) hz
  simp only [Pi.add_apply, e] at hz_eq
  rw [← evalHolomorphicDInfty_apply z hz, ← dLambda_apply, ← evalHolomorphicDInfty_apply z hz,
    ← dLambda_apply, hcrit, mul_zero, zero_mul] at hz_eq
  exact hz_eq

theorem keyLemma_dBarLambda (pt : WCoordM0) (X : TodaWTangent) (z : ℂ) (hz : z ≠ 0 ∧ ‖z‖ ≤ 1)
    (hcrit : deriv (evalBarLambda pt) z = 0) :
    dBarLambda pt.u z hz (opU pt X) - evalBarLambda pt z * dBarLambda pt.u z hz X = 0 := by
  let Z : TodaWTangent := (X.1 * divCircle pt.w (coordZ * derivCircle pt.w), 0, -X.2.2)
  let c₀ : ℂ := laurentCoeff 0 ((1 - divCircle pt.w (coordZ * derivCircle pt.w)) * X.1) - X.2.1
  let e : TodaWTangent → poleD0Submodule := fun Y ↦ ((pairToWTangentEquiv pt.u).symm Y).2
  have hz_eq := ((analyticOnNhd_evalPoleD0Fun (e (opU pt X))).sub
      ((analyticOnNhd_evalBarLambda pt).mul (analyticOnNhd_evalPoleD0Fun (e X)))
    |>.eqOn_of_preconnected_of_frequently_eq
      ((analyticOnNhd_id.mul (analyticOnNhd_deriv_of (analyticOnNhd_evalBarLambda pt))).mul
        ((analyticOnNhd_const (v := c₀)).sub (analyticOnNhd_evalPoleD0Fun (e Z))))
      isPreconnected_puncturedClosedUnitDisc ⟨mem_closedUnitDisc_iff.mpr (by norm_num), one_ne_zero⟩
      ((frequently_unitCircle_nhdsWithin one_mem_unitCircle).mono fun p hp ↦ by
        have hk := keyLemma_circle pt 1 X hp
        have hlam1 : lambdaSigma pt 1 = wCoordBarLambda pt.toWCoordPoint := by
          rw [lambdaSigma_def, one_smul, sub_self, zero_smul, add_zero]
        have hdb : ∀ Y, evalPoleD0Fun (e Y) p = dLambdaSigma pt.u 1 p hp Y := fun Y ↦ by
          dsimp [e]; rw [← evalPoleD0_apply p ⟨ne_zero_of_mem_unitCircle hp,
            (mem_unitCircle_iff.mp hp).le⟩, ← dBarLambda_apply, dBarLambda_unitCircle_eq pt.u hp]
        have hlp : evalBarLambda pt p = evalCircle (lambdaSigma pt 1) p := by
          rw [evalBarLambda_eq_evalCircle pt hp, hlam1]
        have hdp : deriv (evalBarLambda pt) p = evalCircle (derivCircle (lambdaSigma pt 1)) p := by
          rw [deriv_evalBarLambda_eq_evalCircle pt hp, hlam1]
        simp only [Pi.sub_apply]
        rw [hdb, hdb, hdb, hlp, hdp]; linear_combination hk))
    ⟨mem_closedUnitDisc_iff.mpr hz.2, hz.1⟩
  simp only [Pi.sub_apply, e] at hz_eq
  rw [← evalPoleD0_apply z hz, ← dBarLambda_apply, ← evalPoleD0_apply z hz, ← dBarLambda_apply,
    hcrit, mul_zero, zero_mul] at hz_eq
  exact hz_eq

/-! ### §3.3 Spectrum of `𝒰` and completeness at the special point `λ̂₀ = (z, v, u)` -/

/-- Discrete eigenvalue `u_± = v ± 2 i e^{u/2}` at the special point `λ̂₀ = (z, v, u)`. -/
def specialEigenval (v u s : ℂ) : ℂ := v + s * (2 * Complex.I * Complex.exp (u / 2))
theorem specialEigenval_def (v u s : ℂ) :
    specialEigenval v u s = v + s * (2 * Complex.I * Complex.exp (u / 2)) := (rfl)
@[simp] theorem specialEigenval_apply (v u s : ℂ) :
    specialEigenval v u s = v + s * (2 * Complex.I * Complex.exp (u / 2)) := (rfl)

private lemma one_lt_norm_exp_half {u : ℂ} (hgt : 1 < ‖Complex.exp u‖) :
    1 < ‖Complex.exp (u / 2)‖ := by
  rw [show ‖Complex.exp u‖ = ‖Complex.exp (u / 2)‖ ^ 2 by
    rw [← norm_pow, ← Complex.exp_nat_mul, show (2 : ℕ) * (u / 2) = u by ring]] at hgt
  nlinarith [norm_nonneg (Complex.exp (u / 2))]

theorem analyticOnNhd_specialEigenvec_fst {u s : ℂ} (hgt : 1 < ‖Complex.exp u‖)
    (hs : s = 1 ∨ s = -1) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ s * z * (z + s * Complex.I * Complex.exp (u / 2))⁻¹)
      unitCircle := fun z hz ↦ by
  refine (analyticAt_const.mul analyticAt_id).mul ((analyticAt_id.add analyticAt_const).inv ?_)
  intro heq; dsimp at heq
  have hn : ‖z‖ = ‖s * Complex.I * Complex.exp (u / 2)‖ := by
    rw [eq_neg_of_add_eq_zero_left heq, norm_neg]
  rw [norm_mul, norm_mul, (by rcases hs with rfl | rfl <;> simp : ‖s‖ = 1),
    Complex.norm_I, one_mul, one_mul, mem_unitCircle_iff.mp hz] at hn
  linarith [one_lt_norm_exp_half hgt]

/-- Standard eigenvector `du_± = (± z (z ± i e^{u/2})⁻¹, ∓ 1, i e^{-u/2})` for `|e^u| > 1`. -/
def specialEigenvec (_ u : ℂ) (_ : ‖Complex.exp u‖ ≠ 1) (hgt : 1 < ‖Complex.exp u‖)
    (s : ℂ) (hs : s = 1 ∨ s = -1) : TodaWTangent :=
  (ofFunCircle (fun z ↦ s * z * (z + s * Complex.I * Complex.exp (u / 2))⁻¹)
      (analyticOnNhd_specialEigenvec_fst hgt hs), -s, Complex.I * Complex.exp (-(u / 2)))
theorem specialEigenvec_def (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) (hgt : 1 < ‖Complex.exp u‖)
    (s : ℂ) (hs : s = 1 ∨ s = -1) : specialEigenvec v u hu hgt s hs =
      (ofFunCircle (fun z ↦ s * z * (z + s * Complex.I * Complex.exp (u / 2))⁻¹)
          (analyticOnNhd_specialEigenvec_fst hgt hs), -s, Complex.I * Complex.exp (-(u / 2))) :=
  (rfl)
theorem specialEigenvec_ne_zero (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) (hgt : 1 < ‖Complex.exp u‖)
    (s : ℂ) (hs : s = 1 ∨ s = -1) : specialEigenvec v u hu hgt s hs ≠ 0 := fun heq ↦ by
  have hv := congrArg (fun X : TodaWTangent ↦ X.2.1) heq
  rw [specialEigenvec_def] at hv; rcases hs with rfl | rfl <;> norm_num at hv

private lemma analytic_inv_linear {p : ℂ} (hp : ‖p‖ ≠ 1) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ (z - p)⁻¹) unitCircle := fun z hz ↦
  (analyticAt_id.sub analyticAt_const).inv
    (sub_ne_zero.mpr fun h ↦ by dsimp at h; exact hp (by rw [← h, mem_unitCircle_iff.mp hz]))

private lemma laurentCoeff_inv_linear_gt (c : ℂ) (hc : 1 < ‖c‖) :
    laurentCoeff (-1) (ofFunCircle _ (analytic_inv_linear hc.ne')) = 0 ∧
      laurentCoeff 0 (ofFunCircle _ (analytic_inv_linear hc.ne')) = -c⁻¹ := by
  let F := ofFunCircle (fun z : ℂ ↦ (z - c)⁻¹) (analytic_inv_linear hc.ne')
  have hmem : F ∈ holomorphicD0Subalgebra := by
    have hg : AnalyticOnNhd ℂ (fun z : ℂ ↦ (z - c)⁻¹) closedUnitDisc := fun z hz ↦
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr fun h ↦ by
        dsimp at h; exact hc.not_ge (by rw [← h]; exact mem_closedUnitDisc_iff.mp hz))
    have hcoe : (holomorphicD0AlgEquiv (holomorphicGerms.ofFun _ hg) : HolomorphicCircle) = F := by
      rw [holomorphicD0AlgEquiv_apply_coe, holomorphicGerms.restrict_ofFun]
      simp only [F, ofFunCircle_def]
    rw [← hcoe]; exact (holomorphicD0AlgEquiv _).2
  have hneg : laurentCoeff (-1) F = 0 := (mem_holomorphicD0Subalgebra_iff.mp hmem) (-1) (by omega)
  have hmul : (coordZ - algebraMap ℂ HolomorphicCircle c) * F = 1 := evalCircle_ext fun z hz ↦ by
    have hne : z - c ≠ 0 := sub_ne_zero.mpr fun h ↦ hc.ne (by rw [← h, mem_unitCircle_iff.mp hz])
    simp [F, hz, mul_inv_cancel₀ hne]
  have h0 := congrArg (laurentCoeff 0) hmul
  rw [sub_mul, map_sub, laurentCoeff_coordZ_mul, zero_sub, hneg, zero_sub,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, laurentCoeff_one] at h0
  simp only [↓reduceIte, smul_eq_mul] at h0
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  exact ⟨hneg, mul_left_cancel₀ hc0 (by rw [mul_neg, mul_inv_cancel₀ hc0]; linear_combination -h0)⟩

private lemma laurentCoeff_inv_linear_lt (p : ℂ) (hp : ‖p‖ < 1) :
    laurentCoeff 0 (ofFunCircle _ (analytic_inv_linear hp.ne)) = 0 := by
  let F := ofFunCircle (fun z : ℂ ↦ (z - p)⁻¹) (analytic_inv_linear hp.ne)
  have hinv : invCompCircle F ∈ holomorphicD0Subalgebra := by
    have hg : AnalyticOnNhd ℂ (fun w : ℂ ↦ w * (1 - p * w)⁻¹) closedUnitDisc := fun w hw ↦
      analyticAt_id.mul ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv
        fun h ↦ by
          dsimp at h
          have hnorm : ‖p * w‖ < 1 := by
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg p)
              (mem_closedUnitDisc_iff.mp hw)).trans_lt hp
          rw [← sub_eq_zero.mp h, norm_one] at hnorm; exact lt_irrefl _ hnorm)
    have hcoe : (holomorphicD0AlgEquiv (holomorphicGerms.ofFun _ hg) : HolomorphicCircle) =
        invCompCircle F := by
      rw [holomorphicD0AlgEquiv_apply_coe, holomorphicGerms.restrict_ofFun]
      refine evalCircle_ext fun w hw ↦ ?_
      have hw0 := ne_zero_of_mem_unitCircle hw
      have hne : w⁻¹ - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp.ne (by
        rw [← h, norm_inv, mem_unitCircle_iff.mp hw, inv_one])
      simp only [← ofFunCircle_def, evalCircle_ofFunCircle _ _ hw, evalCircle_invCompCircle _ hw,
        F, evalCircle_ofFunCircle _ _ (inv_mem_unitCircle_iff.mpr hw)]
      rw [show 1 - p * w = w * (w⁻¹ - p) by rw [mul_sub, mul_inv_cancel₀ hw0, mul_comm p w],
        mul_inv, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
    rw [← hcoe]; exact (holomorphicD0AlgEquiv _).2
  have hneg : laurentCoeff (-1) (invCompCircle F) = 0 :=
    (mem_holomorphicD0Subalgebra_iff.mp hinv) (-1) (by omega)
  have hmul : (1 - p • coordZ) * invCompCircle F = coordZ := evalCircle_ext fun w hw ↦ by
    have hw0 := ne_zero_of_mem_unitCircle hw
    have hne : w⁻¹ - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp.ne (by
      rw [← h, norm_inv, mem_unitCircle_iff.mp hw, inv_one])
    simp only [evalCircle_mul, evalCircle_sub, evalCircle_one hw, evalCircle_smul,
      evalCircle_coordZ hw, evalCircle_invCompCircle _ hw, F,
      evalCircle_ofFunCircle _ _ (inv_mem_unitCircle_iff.mpr hw)]
    rw [show 1 - p * w = w * (w⁻¹ - p) by rw [mul_sub, mul_inv_cancel₀ hw0, mul_comm p w],
      mul_assoc, mul_inv_cancel₀ hne, mul_one]
  simpa [sub_mul, hneg] using congrArg (laurentCoeff 0) hmul

theorem opU_specialPoint_specialEigenvec (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (hgt : 1 < ‖Complex.exp u‖) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    opU (specialPoint v u hu) (specialEigenvec v u hu hgt s hs) =
      specialEigenval v u s • specialEigenvec v u hu hgt s hs := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let e := Complex.exp (u / 2)
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have he2 : e ^ 2 = Complex.exp u := by
    dsimp [e]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have he_neg : Complex.exp (-(u / 2)) = e⁻¹ := Complex.exp_neg _
  let c := -(s * Complex.I * e)
  have hc : 1 < ‖c‖ := by
    rw [norm_neg, norm_mul, norm_mul, (by rcases hs with rfl | rfl <;> simp : ‖s‖ = 1),
      Complex.norm_I, one_mul, one_mul]; exact one_lt_norm_exp_half hgt
  have hF : (specialEigenvec v u hu hgt s hs).1 =
      (s • coordZ) * ofFunCircle _ (analytic_inv_linear hc.ne') := evalCircle_ext fun z hz ↦ by
    simp [specialEigenvec_def, c, e, hz, sub_neg_eq_add]; ring
  have h1 : laurentCoeff 1 (specialEigenvec v u hu hgt s hs).1 = -(Complex.I * e⁻¹) := by
    rw [hF, smul_mul_assoc, map_smul, laurentCoeff_coordZ_mul, sub_self,
      (laurentCoeff_inv_linear_gt c hc).2, smul_eq_mul]
    have hci : c * (Complex.I * e⁻¹ * s⁻¹) = 1 := by
      dsimp [c]; calc -(s * Complex.I * e) * (Complex.I * e⁻¹ * s⁻¹)
        _ = -(Complex.I ^ 2) * (s * s⁻¹) * (e * e⁻¹) := by ring
        _ = 1 := by rw [Complex.I_sq, mul_inv_cancel₀ hs0, mul_inv_cancel₀ he0]; ring
    rw [show c⁻¹ = Complex.I * e⁻¹ * s⁻¹ from inv_eq_of_mul_eq_one_right hci]
    calc s * -(Complex.I * e⁻¹ * s⁻¹) = -(Complex.I * e⁻¹) * (s * s⁻¹) := by ring
      _ = -(Complex.I * e⁻¹) := by rw [mul_inv_cancel₀ hs0, mul_one]
  rw [opU_specialPoint]
  refine Prod.ext (evalCircle_ext fun z hz ↦ ?_) (Prod.ext ?_ ?_)
  · have hden : z + s * Complex.I * e ≠ 0 := fun h ↦ hc.ne (by
      have hzc : z = c := by dsimp [c]; linear_combination h
      rw [← hzc, mem_unitCircle_iff.mp hz])
    rw [specialEigenvec_def, specialEigenval_def]
    simp only [Prod.smul_fst, evalCircle_add, evalCircle_mul, evalCircle_smul,
      evalCircle_algebraMap _ hz, evalCircle_coordZInv hz, evalCircle_ofFunCircle _ _ hz]
    change (v + 2 * Complex.exp u * z⁻¹) * (s * z * (z + s * Complex.I * e)⁻¹) +
        2 * Complex.exp u * (Complex.I * Complex.exp (-(u / 2))) =
      (v + s * (2 * Complex.I * e)) * (s * z * (z + s * Complex.I * e)⁻¹)
    have hden' : z + e * s * Complex.I ≠ 0 := by
      have : z + e * s * Complex.I = z + s * Complex.I * e := by ring
      rw [this]; exact hden
    rw [he_neg, ← he2]; field_simp [ne_zero_of_mem_unitCircle hz, hden', he0]
    linear_combination (2 * e ^ 2 * s) * Complex.I_sq - (2 * e * Complex.I * z) * hs2
  · rw [h1, specialEigenvec_def, specialEigenval_def]
    dsimp only [Prod.smul_snd, smul_eq_mul]; rw [← he2]
    change 2 * e ^ 2 * -(Complex.I * e⁻¹) + v * -s = (v + s * (2 * Complex.I * e)) * -s
    field_simp [he0]; linear_combination (2 * e * Complex.I) * hs2
  · rw [specialEigenvec_def, specialEigenval_def]
    dsimp only [Prod.smul_snd, smul_eq_mul]
    change 2 * -s + v * (Complex.I * Complex.exp (-(u / 2))) =
      (v + s * (2 * Complex.I * e)) * (Complex.I * Complex.exp (-(u / 2)))
    rw [he_neg]; field_simp [he0]; linear_combination -(2 * s * e) * Complex.I_sq

private lemma wCoordSigma_specialPoint (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) :
    wCoordSigma (specialPoint v u hu) = 1 + Complex.exp u • coordZInv ^ 2 := by
  have hp0 : projLe 0 coordZ = 0 := laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projLe, laurentCoeff_coordZ, map_zero]
    split_ifs <;> first | omega | rfl
  rw [wCoordSigma_def, todaSigma_def, todaW_wCoordToManifold, specialPoint_w, derivCircle_coordZ,
    divCircle_one, todaLambda_wCoordToManifold, wCoordLambda_def, specialPoint_w, specialPoint_v,
    specialPoint_u, hp0, zero_add, map_sub, map_sub, derivCircle_coordZ, derivCircle_algebraMap,
    sub_zero, derivCircle.map_smul, derivCircle_coordZInv, smul_neg, sub_neg_eq_add]

theorem dCanonicalCoord_specialPoint_apply (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    {p : ℂ} (hp : p ∈ unitCircle) (X : TodaWTangent) :
    dCanonicalCoord (specialPoint v u hu) p hp X =
      (Complex.exp u / p ^ 2) * evalCircle X.1 p + evalCircle (projGe 1 X.1) p +
        X.2.1 + (Complex.exp u / p) * X.2.2 := by
  rw [dCanonicalCoord_apply, wCoordSigma_specialPoint, specialPoint_u, evalCircle_add,
    evalCircle_one hp, evalCircle_smul, evalCircle_pow _ _ hp, evalCircle_coordZInv hp,
    add_sub_cancel_left, inv_pow, ← div_eq_mul_inv]

theorem dCanonicalCoord_specialPoint_ne_zero (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    {p : ℂ} (hp : p ∈ unitCircle) : dCanonicalCoord (specialPoint v u hu) p hp ≠ 0 := fun h ↦ by
  simpa using LinearMap.congr_fun h (0, 1, 0)

theorem dCanonicalCoord_specialPoint_opU (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    {p : ℂ} (hp : p ∈ unitCircle) (X : TodaWTangent) :
    dCanonicalCoord (specialPoint v u hu) p hp (opU (specialPoint v u hu) X) =
      (v + 2 * Complex.exp u / p) * dCanonicalCoord (specialPoint v u hu) p hp X := by
  rw [opU_specialPoint, dCanonicalCoord_specialPoint_apply, dCanonicalCoord_specialPoint_apply]
  have h0 : projGe 1 (algebraMap ℂ HolomorphicCircle (2 * Complex.exp u * X.2.2)) = 0 :=
    laurentCoeff_ext fun k ↦ by
      simp only [laurentCoeff_projGe, laurentCoeff_algebraMap, map_zero]
      split_ifs <;> first | omega | rfl
  have hpg : projGe 1 ((algebraMap ℂ HolomorphicCircle v + (2 * Complex.exp u) • coordZInv) *
        X.1 + algebraMap ℂ HolomorphicCircle (2 * Complex.exp u * X.2.2)) =
      v • projGe 1 X.1 + (2 * Complex.exp u) • (coordZInv * projGe 1 X.1 -
        algebraMap ℂ HolomorphicCircle (laurentCoeff 1 X.1)) := by
    rw [map_add, h0, add_zero, add_mul, map_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, map_smul, smul_mul_assoc, map_smul, mul_comm coordZInv, mul_comm coordZInv,
      eq_sub_of_add_eq (projGe_one_mul_coordZInv X.1)]
  rw [hpg]; simp only [evalCircle_add, evalCircle_mul, evalCircle_smul, evalCircle_sub,
    evalCircle_algebraMap _ hp, evalCircle_coordZInv hp]
  field_simp [ne_zero_of_mem_unitCircle hp]; ring

private lemma div_linear_unitCircle {p : ℂ} (hp : p ∈ unitCircle) (g : HolomorphicCircle)
    (hg : evalCircle g p = 0) : ∃ f : HolomorphicCircle, (p • coordZInv - 1) * f = g := by
  obtain ⟨φ, hφ, rfl⟩ := holomorphicGerms.exists_ofFun_eq g
  have hφp : φ p = 0 := by simpa [← ofFunCircle_def, evalCircle_ofFunCircle _ _ hp] using hg
  refine ⟨-coordZ * ofFunCircle (dslope φ p) (hφ.dslope p), evalCircle_ext fun z hz ↦ ?_⟩
  simp only [evalCircle_mul, evalCircle_sub, evalCircle_smul, evalCircle_coordZInv hz,
    evalCircle_one hz, evalCircle_neg, evalCircle_coordZ hz, ← ofFunCircle_def,
    evalCircle_ofFunCircle _ _ hz]
  by_cases hzp : z = p
  · subst hzp; simp [ne_zero_of_mem_unitCircle hz, hφp]
  · rw [dslope_of_ne _ hzp, slope_def_field, hφp, sub_zero]
    field_simp [ne_zero_of_mem_unitCircle hz, sub_ne_zero.mpr hzp]; ring

private lemma opU_sp_basisU (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) :
    opU (specialPoint v u hu) (0, 0, 1) =
      (2 * Complex.exp u) • ((1 : HolomorphicCircle), (0 : ℂ), (0 : ℂ)) + v • (0, 0, 1) := by
  rw [opU_specialPoint]; ext <;> simp [Algebra.algebraMap_eq_smul_one]
private lemma opU_sp_basisV (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) :
    opU (specialPoint v u hu) (0, 1, 0) =
      v • ((0 : HolomorphicCircle), (1 : ℂ), (0 : ℂ)) + (2 : ℂ) • (0, 0, 1) := by
  rw [opU_specialPoint]; ext <;> simp
private lemma opU_sp_fst (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) (f : HolomorphicCircle) :
    opU (specialPoint v u hu) (f, 0, 0) =
      ((algebraMap ℂ HolomorphicCircle v + (2 * Complex.exp u) • coordZInv) * f, 0, 0) +
        (2 * Complex.exp u * laurentCoeff 1 f) • ((0 : HolomorphicCircle), (1 : ℂ), (0 : ℂ)) := by
  rw [opU_specialPoint]; ext <;> simp

private lemma cotangent_eig_ne_eqs {v u μ : ℂ} (hu : ‖Complex.exp u‖ ≠ 1) (hμv : μ ≠ v)
    {ω : TodaCotangent} (hω : ∀ X, ω (opU (specialPoint v u hu) X) = μ * ω X) :
    let p := 2 * Complex.exp u / (μ - v)
    ω (0, 0, 1) = p * ω (1, 0, 0) ∧ ω (0, 1, 0) = Complex.exp (-u) * p ^ 2 * ω (1, 0, 0) ∧
    ∀ f : HolomorphicCircle, ω ((p • coordZInv - 1) * f, 0, 0) +
      Complex.exp (-u) * p ^ 3 * laurentCoeff 1 f * ω (1, 0, 0) = 0 := by
  intro p; have hρ : μ - v ≠ 0 := sub_ne_zero.mpr hμv
  have hρp : (μ - v) * p = 2 * Complex.exp u := mul_div_cancel₀ _ hρ
  have hωu : ω (0, 0, 1) = p * ω (1, 0, 0) := by
    have h := hω (0, 0, 1); rw [opU_sp_basisU, map_add, map_smul, map_smul, smul_eq_mul] at h
    exact mul_left_cancel₀ hρ (by rw [← mul_assoc, hρp]; linear_combination -h)
  have hωv : ω (0, 1, 0) = Complex.exp (-u) * p ^ 2 * ω (1, 0, 0) := by
    have h := hω (0, 1, 0)
    rw [opU_sp_basisV, map_add, map_smul, map_smul, hωu, smul_eq_mul, smul_eq_mul] at h
    have hm := congrArg (· * p) (show (μ - v) * ω (0, 1, 0) = 2 * (p * ω (1, 0, 0)) by
      linear_combination -h)
    rw [mul_right_comm, hρp] at hm
    have hme : 2 * Complex.exp u * (ω (0, 1, 0) - Complex.exp (-u) * p ^ 2 * ω (1, 0, 0)) = 0 := by
      rw [Complex.exp_neg]; field_simp [Complex.exp_ne_zero u]; linear_combination hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hme).resolve_left
      (mul_ne_zero two_ne_zero (Complex.exp_ne_zero u)))
  refine ⟨hωu, hωv, fun f ↦ ?_⟩
  have h := hω (f, 0, 0); rw [opU_sp_fst, map_add, map_smul, hωv, smul_eq_mul] at h
  have hdiff : ((algebraMap ℂ HolomorphicCircle v + (2 * Complex.exp u) • coordZInv) * f,
        (0 : ℂ), (0 : ℂ)) - μ • (f, 0, 0) = (μ - v) • ((p • coordZInv - 1) * f, 0, 0) := by
    refine Prod.ext (evalCircle_ext fun z hz ↦ ?_) (Prod.ext (by simp) (by simp))
    simp only [Prod.smul_fst, Prod.fst_sub, evalCircle_sub, evalCircle_mul, evalCircle_add,
      evalCircle_algebraMap _ hz, evalCircle_smul, evalCircle_coordZInv hz, evalCircle_one hz]
    rw [show 2 * Complex.exp u = (μ - v) * p from hρp.symm]; ring
  have hd0 := congrArg ω hdiff; rw [map_sub, map_smul, map_smul, smul_eq_mul, ← h] at hd0
  have he : 2 * Complex.exp u * Complex.exp (-u) = 2 := by
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have h1 : (μ - v) * p ^ 3 * Complex.exp (-u) = 2 * p ^ 2 := by
    rw [show (μ - v) * p ^ 3 = ((μ - v) * p) * p ^ 2 by ring, hρp, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero u]
  have hm : (μ - v) * (ω ((p • coordZInv - 1) * f, 0, 0) +
      Complex.exp (-u) * p ^ 3 * laurentCoeff 1 f * ω (1, 0, 0)) = 0 := by
    calc _ = (μ - v) * ω ((p • coordZInv - 1) * f, 0, 0) +
            ((μ - v) * p ^ 3 * Complex.exp (-u)) * laurentCoeff 1 f * ω (1, 0, 0) := by ring
      _ = (μ - v) * ω ((p • coordZInv - 1) * f, 0, 0) +
            (2 * Complex.exp u * Complex.exp (-u)) * p ^ 2 * laurentCoeff 1 f * ω (1, 0, 0) := by
          rw [h1, he]
      _ = 0 := by linear_combination -hd0
  exact (mul_eq_zero.mp hm).resolve_left hρ

theorem dCanonicalCoord_specialPoint_unique (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    {p : ℂ} (hp : p ∈ unitCircle) {ω : TodaCotangent}
    (hω : ∀ X, ω (opU (specialPoint v u hu) X) = (v + 2 * Complex.exp u / p) * ω X) :
    ∃ c : ℂ, ω = c • dCanonicalCoord (specialPoint v u hu) p hp := by
  let c : ℂ := ω (1, 0, 0) * p ^ 2 * Complex.exp (-u)
  refine ⟨c, eq_of_sub_eq_zero (LinearMap.ext fun X ↦ ?_)⟩
  let α : TodaCotangent := ω - c • dCanonicalCoord (specialPoint v u hu) p hp
  have hα : ∀ Y, α (opU (specialPoint v u hu) Y) = (v + 2 * Complex.exp u / p) * α Y := fun Y ↦ by
    dsimp [α]; rw [hω, dCanonicalCoord_specialPoint_opU]; ring
  have hp0 := ne_zero_of_mem_unitCircle hp
  have hdiv0 : 2 * Complex.exp u / p ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero u)) hp0
  have hp_eq : 2 * Complex.exp u / (v + 2 * Complex.exp u / p - v) = p := by
    rw [add_sub_cancel_left]; field_simp [hp0, Complex.exp_ne_zero u]
  obtain ⟨hαu, hαv, hαf⟩ := cotangent_eig_ne_eqs hu (by simp [hdiv0]) hα
  rw [hp_eq] at hαu hαv hαf
  have hα1 : α (1, 0, 0) = 0 := by
    have hp1 : projGe 1 (1 : HolomorphicCircle) = 0 := laurentCoeff_ext fun k ↦ by
      simp only [laurentCoeff_projGe, laurentCoeff_one, map_zero]; split_ifs <;> first | omega | rfl
    dsimp [α, c]; rw [dCanonicalCoord_specialPoint_apply, evalCircle_one hp, hp1, evalCircle_zero,
      Complex.exp_neg]; field_simp [Complex.exp_ne_zero u, hp0]; ring
  simp only [hα1, mul_zero] at hαu hαv hαf
  obtain ⟨f, hf⟩ := div_linear_unitCircle hp
    (X.1 - algebraMap ℂ HolomorphicCircle (evalCircle X.1 p))
    (by simp [evalCircle_algebraMap _ hp])
  have hX : X = ((p • coordZInv - 1) * f, 0, 0) + evalCircle X.1 p • (1, 0, 0) +
      X.2.1 • (0, 1, 0) + X.2.2 • (0, 0, 1) := by
    rw [hf]; ext <;> simp [Algebra.algebraMap_eq_smul_one]
  change α X = 0; rw [hX]; simp only [map_add, map_smul, hα1, hαv, hαu, smul_zero, add_zero]
  simpa using hαf f

private lemma specialPoint_todaMetric_opU_symm (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (X Y : TodaWTangent) :
    todaMetric (specialPoint v u hu) (opU (specialPoint v u hu) X) Y =
      todaMetric (specialPoint v u hu) X (opU (specialPoint v u hu) Y) := by
  have hdiv : ∀ f g : HolomorphicCircle,
      divCircle (f * g) (coordZ ^ 2 * derivCircle (specialPoint v u hu).w) =
        coordZPow (-2) * (f * g) := fun f g ↦ evalCircle_ext fun z hz ↦ by
    rw [evalCircle_divCircle _ (coordZ_sq_mul_derivW_nonvanishing _) hz, specialPoint_w,
      derivCircle_coordZ]
    simp only [evalCircle_mul, evalCircle_pow _ _ hz, evalCircle_coordZ hz, evalCircle_one hz,
      evalCircle_coordZPow _ hz, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    field_simp [ne_zero_of_mem_unitCircle hz]
  have halg : ∀ A B : HolomorphicCircle, ∀ c : ℂ,
      ((algebraMap ℂ HolomorphicCircle v + (2 * Complex.exp u) • coordZInv) * A +
          algebraMap ℂ HolomorphicCircle (2 * Complex.exp u * c)) * B =
        (algebraMap ℂ HolomorphicCircle v + (2 * Complex.exp u) • coordZInv) * (A * B) +
          (2 * Complex.exp u * c) • B := fun A B c ↦ evalCircle_ext fun z hz ↦ by simp [hz]; ring
  rw [todaMetric_apply, todaMetric_apply, opU_specialPoint, opU_specialPoint]; dsimp only
  rw [hdiv, hdiv, circleInt_eq_laurentCoeff_neg_one, circleInt_eq_laurentCoeff_neg_one,
    laurentCoeff_coordZPow_mul, laurentCoeff_coordZPow_mul, halg, mul_comm X.1 _, mul_comm X.1 _,
    halg, mul_comm Y.1 X.1, map_add, map_add, map_smul, map_smul,
    show (-1 - (-2 : ℤ) : ℤ) = 1 by omega]
  simp only [smul_eq_mul]; ring

private lemma spec_of_sq_eq_neg_exp {v u p : ℂ} (hp : 1 < ‖p‖) (hsq : p ^ 2 = -Complex.exp u) :
    1 < ‖Complex.exp u‖ ∧ (v + 2 * Complex.exp u / p = specialEigenval v u 1 ∨
        v + 2 * Complex.exp u / p = specialEigenval v u (-1)) := by
  have hgt : 1 < ‖Complex.exp u‖ := by
    rw [← norm_neg, ← hsq, norm_pow]; exact one_lt_pow₀ hp (by decide)
  have hexp : Complex.exp u = Complex.exp (u / 2) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hI : p ^ 2 = (Complex.I * Complex.exp (u / 2)) ^ 2 := by
    rw [mul_pow, Complex.I_sq, ← hexp, hsq]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hI with rfl | rfl
  · refine ⟨hgt, Or.inr ?_⟩
    rw [specialEigenval_def, hexp]; field_simp [Complex.exp_ne_zero _, Complex.I_ne_zero]
    linear_combination (2 * Complex.exp (u / 2)) * Complex.I_sq
  · refine ⟨hgt, Or.inl ?_⟩
    rw [specialEigenval_def, hexp]; field_simp [Complex.exp_ne_zero _, Complex.I_ne_zero]
    linear_combination -(2 * Complex.exp (u / 2)) * Complex.I_sq

private lemma specialPoint_cotangent_eig_mp {v u μ : ℂ} (hu : ‖Complex.exp u‖ ≠ 1)
    {ω : TodaCotangent} (hω0 : ω ≠ 0) (hω : ∀ X, ω (opU (specialPoint v u hu) X) = μ * ω X) :
    (∃ p ∈ unitCircle, μ = v + 2 * Complex.exp u / p) ∨
      (1 < ‖Complex.exp u‖ ∧ (μ = specialEigenval v u 1 ∨ μ = specialEigenval v u (-1))) := by
  by_cases hμv : μ = v
  · subst hμv; exfalso; apply hω0; refine LinearMap.ext fun X ↦ ?_; rw [LinearMap.zero_apply]
    have h010 := hω (0, 1, 0)
    rw [opU_sp_basisV, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h010
    have hωu : ω (0, 0, 1) = 0 := mul_left_cancel₀ two_ne_zero (by linear_combination h010)
    have h001 := hω (0, 0, 1)
    rw [opU_sp_basisU, map_add, map_smul, map_smul, hωu, smul_zero, add_zero, smul_eq_mul,
      mul_zero] at h001
    have hω1 : ω (1, 0, 0) = 0 :=
      (mul_eq_zero.mp h001).resolve_left (mul_ne_zero two_ne_zero (Complex.exp_ne_zero u))
    have hωv : ω (0, 1, 0) = 0 := by
      have hcz := hω (coordZ, 0, 0); rw [opU_sp_fst] at hcz
      have hsp : ((algebraMap ℂ HolomorphicCircle μ + (2 * Complex.exp u) • coordZInv) * coordZ,
          (0 : ℂ), (0 : ℂ)) = μ • (coordZ, (0 : ℂ), (0 : ℂ)) + (2 * Complex.exp u) • (1, 0, 0) := by
        ext <;> simp [add_mul, Algebra.algebraMap_eq_smul_one]
      rw [hsp, map_add, map_add, map_smul, map_smul, map_smul, hω1, smul_zero, add_zero,
        laurentCoeff_coordZ] at hcz
      simp only [↓reduceIte, mul_one, smul_eq_mul] at hcz
      exact (mul_eq_zero.mp (by linear_combination hcz : 2 * Complex.exp u * ω (0, 1, 0) = 0))
        |>.resolve_left (mul_ne_zero two_ne_zero (Complex.exp_ne_zero u))
    have hωf : ∀ f : HolomorphicCircle, ω (f, 0, 0) = 0 := fun f ↦ by
      have hcf := hω (coordZ * f, 0, 0); rw [opU_sp_fst] at hcf
      have hsp : ((algebraMap ℂ HolomorphicCircle μ + (2 * Complex.exp u) • coordZInv) *
            (coordZ * f), (0 : ℂ), (0 : ℂ)) =
          μ • (coordZ * f, (0 : ℂ), (0 : ℂ)) + (2 * Complex.exp u) • (f, (0 : ℂ), (0 : ℂ)) := by
        ext <;> simp [add_mul, Algebra.algebraMap_eq_smul_one, ← mul_assoc]
      rw [hsp, map_add, map_add, map_smul, map_smul, map_smul, hωv, smul_zero, add_zero,
        smul_eq_mul, smul_eq_mul] at hcf
      exact (mul_eq_zero.mp (by linear_combination hcf : 2 * Complex.exp u * ω (f, 0, 0) = 0))
        |>.resolve_left (mul_ne_zero two_ne_zero (Complex.exp_ne_zero u))
    rw [show X = (X.1, 0, 0) + X.2.1 • (0, 1, 0) + X.2.2 • (0, 0, 1) by ext <;> simp]
    simp only [map_add, map_smul, hωf, hωv, hωu, smul_zero, add_zero]
  · let ρ := μ - v; have hρ : ρ ≠ 0 := sub_ne_zero.mpr hμv
    let p := 2 * Complex.exp u / ρ
    have hp0 : p ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero u)) hρ
    have hμp : μ = v + 2 * Complex.exp u / p := by dsimp [p, ρ]; field_simp [hρ]; ring
    by_cases hp1 : ‖p‖ = 1
    · exact Or.inl ⟨p, mem_unitCircle_iff.mpr hp1, hμp⟩
    · refine Or.inr ?_
      obtain ⟨hωu, hωv, hωf⟩ := cotangent_eig_ne_eqs hu hμv hω
      let invF := -coordZ * ofFunCircle _ (analytic_inv_linear hp1)
      have hinvF : (p • coordZInv - 1) * invF = 1 := evalCircle_ext fun z hz ↦ by
        have hne : z - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp1 (by rw [← h, mem_unitCircle_iff.mp hz])
        simp [invF, hz]; field_simp [ne_zero_of_mem_unitCircle hz, hne]; ring
      have hω1_ne : ω (1, 0, 0) ≠ 0 := fun h0 ↦ by
        apply hω0; refine LinearMap.ext fun X ↦ ?_; rw [LinearMap.zero_apply]
        have hfz : ω (X.1, 0, 0) = 0 := by
          have hf := hωf (invF * X.1)
          rwa [← mul_assoc, hinvF, one_mul, h0, mul_zero, add_zero] at hf
        rw [show X = (X.1, 0, 0) + X.2.1 • (0, 1, 0) + X.2.2 • (0, 0, 1) by ext <;> simp]
        simp only [map_add, map_smul, hfz, hωv, hωu, h0, mul_zero, smul_zero, add_zero]
      have hf1 := hωf invF; rw [hinvF] at hf1
      have h1eq : 1 - Complex.exp (-u) * p ^ 3 * laurentCoeff 0
          (ofFunCircle _ (analytic_inv_linear hp1)) = 0 := by
        apply mul_right_cancel₀ hω1_ne
        have hL : laurentCoeff 1 invF =
            -laurentCoeff 0 (ofFunCircle _ (analytic_inv_linear hp1)) := by simp [invF, neg_mul]
        rw [hL] at hf1; linear_combination hf1
      rcases lt_or_gt_of_ne hp1 with hplt | hpgt
      · rw [laurentCoeff_inv_linear_lt p hplt, mul_zero, sub_zero] at h1eq
        exact absurd h1eq one_ne_zero
      · rw [(laurentCoeff_inv_linear_gt p hpgt).2] at h1eq
        have hsq : p ^ 2 = -Complex.exp u := by
          rw [Complex.exp_neg] at h1eq; field_simp [hp0, Complex.exp_ne_zero u] at h1eq ⊢
          rw [mul_zero] at h1eq; linear_combination h1eq
        rw [hμp]; exact spec_of_sq_eq_neg_exp hpgt hsq

private lemma specialPoint_tangent_eig_mp {v u μ : ℂ} (hu : ‖Complex.exp u‖ ≠ 1)
    {X : TodaWTangent} (hX0 : X ≠ 0) (heq : opU (specialPoint v u hu) X = μ • X) :
    1 < ‖Complex.exp u‖ ∧ (μ = specialEigenval v u 1 ∨ μ = specialEigenval v u (-1)) := by
  let pt := specialPoint v u hu; let ω : TodaCotangent := metricToCotangent pt X
  have hω0 : ω ≠ 0 := fun h ↦ hX0 (metricToCotangent_injective pt (h.trans (map_zero _).symm))
  have hω : ∀ Y, ω (opU pt Y) = μ * ω Y := fun Y ↦ by
    dsimp [ω]; rw [metricToCotangent_def, ← specialPoint_todaMetric_opU_symm, heq, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
  rcases specialPoint_cotangent_eig_mp hu hω0 hω with ⟨p, hp, rfl⟩ | hdisc
  · obtain ⟨c, hc⟩ := dCanonicalCoord_specialPoint_unique v u hu hp hω
    have hc0 : c ≠ 0 := by rintro rfl; simp [hω0] at hc
    exact False.elim (dCanonicalCoord_notMem_representableCotangent pt hp
      (mem_representableCotangent_iff.mpr ⟨c⁻¹ • X, by rw [map_smul,
        show metricToCotangent pt X = ω from rfl, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩))
  · exact hdisc

theorem specialPoint_eigenpair_iff (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1) (μ : ℂ) :
    ((∃ X : TodaWTangent, X ≠ 0 ∧ opU (specialPoint v u hu) X = μ • X) ↔
      1 < ‖Complex.exp u‖ ∧ (μ = specialEigenval v u 1 ∨ μ = specialEigenval v u (-1))) ∧
    ((∃ ω : TodaCotangent, ω ≠ 0 ∧ ∀ X, ω (opU (specialPoint v u hu) X) = μ * ω X) ↔
      (∃ p ∈ unitCircle, μ = v + 2 * Complex.exp u / p) ∨
        (1 < ‖Complex.exp u‖ ∧ (μ = specialEigenval v u 1 ∨ μ = specialEigenval v u (-1)))) := by
  have hex_mpr : 1 < ‖Complex.exp u‖ ∧ (μ = specialEigenval v u 1 ∨ μ = specialEigenval v u (-1)) →
      ∃ X : TodaWTangent, X ≠ 0 ∧ opU (specialPoint v u hu) X = μ • X := by
    rintro ⟨hgt, rfl | rfl⟩
    · exact ⟨_, specialEigenvec_ne_zero v u hu hgt 1 (Or.inl rfl),
        opU_specialPoint_specialEigenvec v u hu hgt 1 (Or.inl rfl)⟩
    · exact ⟨_, specialEigenvec_ne_zero v u hu hgt (-1) (Or.inr rfl),
        opU_specialPoint_specialEigenvec v u hu hgt (-1) (Or.inr rfl)⟩
  refine ⟨⟨fun ⟨_, hX0, heq⟩ ↦ specialPoint_tangent_eig_mp hu hX0 heq, hex_mpr⟩,
    ⟨fun ⟨_, hω0, hω⟩ ↦ specialPoint_cotangent_eig_mp hu hω0 hω, ?_⟩⟩
  rintro (⟨p, hp, rfl⟩ | hdisc)
  · exact ⟨_, dCanonicalCoord_specialPoint_ne_zero v u hu hp,
      dCanonicalCoord_specialPoint_opU v u hu hp⟩
  · obtain ⟨X, hX0, heq⟩ := hex_mpr hdisc
    refine ⟨metricToCotangent (specialPoint v u hu) X, fun h ↦ hX0
      (metricToCotangent_injective _ (h.trans (map_zero _).symm)), fun Y ↦ ?_⟩
    rw [metricToCotangent_def, ← specialPoint_todaMetric_opU_symm, heq, map_smul,
      LinearMap.smul_apply, smul_eq_mul]

/-- Explicit Laurent decomposition of `p ↦ ⟨du_p, X⟩` at the special point `λ̂₀ = (z, v, u)`. -/
theorem dCanonicalCoord_specialPoint_eq_decomp (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (X : TodaWTangent) {p : ℂ} (hp : p ∈ unitCircle) :
    dCanonicalCoord (specialPoint v u hu) p hp X =
      evalCircle (projGe 1 ((1 + Complex.exp u • coordZPow (-2)) * X.1) +
        Complex.exp u • (coordZPow (-2) * projLe 0 X.1) +
        (Complex.exp u * (laurentCoeff 1 X.1 + X.2.2)) • coordZInv +
        algebraMap ℂ HolomorphicCircle (X.2.1 + Complex.exp u * laurentCoeff 2 X.1)) p := by
  have hdec : Complex.exp u • (coordZPow (-2) * X.1) + projGe 1 X.1 =
      projGe 1 ((1 + Complex.exp u • coordZPow (-2)) * X.1) +
        Complex.exp u • (coordZPow (-2) * projLe 0 X.1) +
        (Complex.exp u * laurentCoeff 1 X.1) • coordZInv +
        algebraMap ℂ HolomorphicCircle (Complex.exp u * laurentCoeff 2 X.1) :=
      laurentCoeff_ext fun k ↦ by
    simp only [map_add, map_smul, one_add_mul, smul_mul_assoc, laurentCoeff_projGe,
      laurentCoeff_coordZPow_mul, laurentCoeff_projLe, laurentCoeff_coordZInv,
      laurentCoeff_algebraMap, smul_eq_mul, sub_neg_eq_add]
    rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
    · rcases lt_or_eq_of_le (Int.le_sub_one_iff.mpr hkneg) with hk2 | rfl
      · simp [show ¬ 1 ≤ k by omega, show k + 2 ≤ 0 by omega, show k ≠ -1 by omega,
          show k ≠ 0 by omega]
      · simp
    · simp
    · simp [show 1 ≤ k by omega, show ¬ k + 2 ≤ 0 by omega, show k ≠ -1 by omega,
        show k ≠ 0 by omega]; ring
  have hep := congrArg (fun g ↦ evalCircle g p) hdec; rw [dCanonicalCoord_specialPoint_apply]
  simp only [evalCircle_add, evalCircle_smul, evalCircle_mul, evalCircle_coordZPow _ hp,
    evalCircle_coordZInv hp, evalCircle_algebraMap _ hp,
    show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast] at hep ⊢
  linear_combination hep

/-- Completeness of `{du_p | p ∈ S¹}` at the special point `λ̂₀ = (z, v, u)` for `‖e^u‖ < 1`. -/
theorem dCanonicalCoord_specialPoint_injective (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (hlt : ‖Complex.exp u‖ < 1) {X : TodaWTangent}
    (hX : ∀ p (hp : p ∈ unitCircle), dCanonicalCoord (specialPoint v u hu) p hp X = 0) : X = 0 := by
  let G : HolomorphicCircle := projGe 1 ((1 + Complex.exp u • coordZPow (-2)) * X.1) +
    Complex.exp u • (coordZPow (-2) * projLe 0 X.1) +
    (Complex.exp u * (laurentCoeff 1 X.1 + X.2.2)) • coordZInv +
    algebraMap ℂ HolomorphicCircle (X.2.1 + Complex.exp u * laurentCoeff 2 X.1)
  have hG0 : G = 0 := evalCircle_ext fun p hp ↦ by
    rw [← dCanonicalCoord_specialPoint_eq_decomp v u hu X hp, hX p hp, evalCircle_zero]
  have hle0 : ∀ m : ℤ, m ≤ 0 → laurentCoeff m X.1 = 0 := fun m hm ↦ by
    have hk := congrArg (laurentCoeff (m - 2)) hG0
    simp only [G, map_add, map_smul, map_zero, laurentCoeff_projGe, laurentCoeff_coordZPow_mul,
      laurentCoeff_projLe, laurentCoeff_coordZInv, laurentCoeff_algebraMap, smul_eq_mul,
      show ¬ (1 : ℤ) ≤ m - 2 by omega, show m - 2 - -2 = m by omega, hm, ↓reduceIte,
      show m - 2 ≠ -1 by omega, show m - 2 ≠ 0 by omega, mul_zero, zero_add, add_zero] at hk
    exact (mul_eq_zero.mp hk).resolve_left (Complex.exp_ne_zero u)
  have hrec : ∀ k : ℤ, 1 ≤ k → laurentCoeff k X.1 = (-Complex.exp u) * laurentCoeff (k + 2) X.1 :=
    fun k hk ↦ by
      have hk' := congrArg (laurentCoeff k) hG0
      simp only [G, one_add_mul, smul_mul_assoc, map_add, map_smul, map_zero, laurentCoeff_projGe,
        laurentCoeff_coordZPow_mul, laurentCoeff_projLe, laurentCoeff_coordZInv,
        laurentCoeff_algebraMap, smul_eq_mul, hk, show ¬ k + 2 ≤ 0 by omega,
        show k ≠ -1 by omega, show k ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero,
        sub_neg_eq_add] at hk'
      linear_combination hk'
  have hge1 : ∀ k : ℤ, 1 ≤ k → laurentCoeff k X.1 = 0 := fun k hk ↦ by
    have hiter : ∀ n : ℕ, laurentCoeff k X.1 =
        (-Complex.exp u) ^ n * laurentCoeff (k + 2 * n) X.1 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ih, hrec (k + 2 * n) (by omega), show (k + 2 * (n : ℤ)) + 2 = k + 2 * ↑(n + 1) by
          push_cast; ring, pow_succ']; ring
    obtain ⟨_, R, _, _, _, hr1, hR1, _, hser⟩ := exists_annulus_hasLaurentSeries X.1
    have hsum := hser.summable_norm_mul_pow hr1
      ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr hR1)
    have hten : Tendsto (fun n : ℕ ↦ ‖laurentCoeff (k + 2 * (n : ℤ)) X.1‖) atTop (𝓝 0) :=
      ((by simpa using hsum.tendsto_atTop_zero :
        Tendsto (fun m : ℕ ↦ ‖laurentCoeff (m : ℤ) X.1‖) atTop (𝓝 0)).comp
        (tendsto_atTop_mono (fun n ↦ (Nat.le_add_left n k.toNat).trans
          (Nat.add_le_add_left (Nat.le_mul_of_pos_left n two_pos) k.toNat)) tendsto_id)).congr
        fun n ↦ by dsimp [Function.comp_def]; congr 3; omega
    exact norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hten
      (Eventually.of_forall fun n ↦ by
        rw [hiter n, norm_mul, norm_pow, norm_neg]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hlt.le)))
      (norm_nonneg _))
  have hx1 : X.1 = 0 := laurentCoeff_ext fun k ↦ by
    rw [map_zero]; exact (le_or_gt k 0).elim (hle0 k) (hge1 k)
  have hxu : X.2.2 = 0 := by
    have hm1 := congrArg (laurentCoeff (-1)) hG0
    simp only [G, map_add, map_smul, map_zero, laurentCoeff_coordZInv, laurentCoeff_algebraMap,
      smul_eq_mul, hx1, mul_zero, ↓reduceIte, show (-1 : ℤ) ≠ 0 by decide, zero_add, add_zero,
      mul_one] at hm1
    exact (mul_eq_zero.mp hm1).resolve_left (Complex.exp_ne_zero u)
  have hxv : X.2.1 = 0 := by
    have h0 := congrArg (laurentCoeff 0) hG0
    simp only [G, map_add, map_smul, map_zero, laurentCoeff_coordZInv, laurentCoeff_algebraMap,
      smul_eq_mul, hx1, mul_zero, ↓reduceIte, show (0 : ℤ) ≠ -1 by decide, zero_add, add_zero,
      mul_zero] at h0
    exact h0
  exact Prod.ext hx1 (Prod.ext hxv hxu)

end Papers.arxiv_2203_13142
