module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bailleul, H. Eulry, T. Robert,
   "Variational methods for some singular stochastic elliptic PDEs", arXiv:2202.09628v1,
   https://arxiv.org/abs/2202.09628. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.BallAnnulusBounds
public import Papers.arxiv_2202_09628.Defs

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion

/-!
# Kato Class Potentials and Heat-Kernel / Resolvent Characterizations (`arXiv:2202.09628v1`)

Formalization of Section 2.2 (integrability of Kato potentials, $L^p(\mathcal{S}) \subseteq
\mathrm{Kato}$ for $p > 1$, Lemma 3, Proposition 4, and Proposition 5) of
I. Bailleul, H. Eulry, and T. Robert, *Variational methods for some singular stochastic elliptic
PDEs* (`arXiv:2202.09628v1`).

## Main declarations

- `Papers.arxiv_2202_09628.noAtoms_riemannianVolume_of_ball_bound`,
  `Papers.arxiv_2202_09628.noAtoms_riemannianVolume`: atom-freeness of Riemannian volume on
  positive-dimensional compact Riemannian manifolds.
- `Papers.arxiv_2202_09628.integrable_of_isKatoClass`: every Kato class potential on a compact
  Riemannian manifold with atomless volume is integrable (`L^1(\mathcal{S})`).
- `Papers.arxiv_2202_09628.isKatoClass_of_memLp_of_ball_bound`,
  `Papers.arxiv_2202_09628.isKatoClass_of_memLp`: every $L^p(\mathcal{S})$ potential ($p > 1$) on
  a closed 2D Riemannian manifold belongs to the Kato class.
- `isKatoClass_iff_heatKernelTimeSup_tendsto`: Lemma 3, characterizing Kato potentials via
  short-time heat-kernel integrals.
- `isKatoClass_iff_resolventSupNorm_tendsto`: Proposition 4, characterizing Kato potentials via
  $\|(-H_c + \lambda)^{-1} |a|\|_\infty \to 0$ as $\lambda \to +\infty$.
- `Papers.arxiv_2202_09628.kato_form_bound`,
  `Papers.arxiv_2202_09628.kato_form_bound_of_memLp`: Proposition 5,
  infinitesimal form-boundedness $\int_{\mathcal{S}} |a| u^2 \le \eta \|u\|_{\mathscr{E}}^2 +
  m_\eta \|u\|_{L^2}^2$.

## Source correspondence

- `main.tex` (`arXiv:2202.09628v1`), Section 2.2:
  - Kato class integrability & $L^p$ inclusion (lines 607–612):
    `integrable_of_isKatoClass`, `isKatoClass_of_memLp_of_ball_bound`, `isKatoClass_of_memLp`.
  - Lemma 3 (, lines 623–669): `isKatoClass_iff_heatKernelTimeSup_tendsto`.
  - Proposition 4 (, lines 673–703):
    `isKatoClass_iff_resolventSupNorm_tendsto`.
  - Proposition 5 (, lines 707–743):
    `kato_form_bound`, `kato_form_bound_of_memLp`.

## Formalization notes

None.
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2202_09628

local notation "vol" => TauCeti.riemannianVolume

/-! ### Elementary analytic estimates and 1D exponential-integral bounds -/

section AnalyticHelpers

private theorem tendsto_rpow_nhdsGT_zero' {α : ℝ} (hα : 0 < α) :
    Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun r : ℝ ↦ r ^ α) 0 := (Real.continuous_rpow_const hα.le).continuousAt
  rw [ContinuousAt, Real.zero_rpow hα.ne'] at h; exact h.mono_left nhdsWithin_le_nhds
private theorem rpow_add_le_two_rpow_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  let m : ℝ := max a b; have hm : 0 ≤ m := le_max_of_le_left ha
  have h1 : (a + b) ^ q ≤ (2 : ℝ) ^ q * m ^ q := by
    rw [← Real.mul_rpow zero_le_two hm]
    exact Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hq
  have hm_pow : m ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with hle | hle
    · dsimp only [m]; rw [max_eq_right hle]; linarith [Real.rpow_nonneg ha q]
    · dsimp only [m]; rw [max_eq_left hle]; linarith [Real.rpow_nonneg hb q]
  exact h1.trans (mul_le_mul_of_nonneg_left hm_pow (Real.rpow_nonneg zero_le_two q))
private theorem expIntegral_tail_bound {u : ℝ} (hu : 1 ≤ u) :
    ∫⁻ r in Ioi u, ENNReal.ofReal (r⁻¹ * Real.exp (-r)) ≤ ENNReal.ofReal (Real.exp (-u)) := by
  have hmono : ∫⁻ r in Ioi u, ENNReal.ofReal (r⁻¹ * Real.exp (-r)) ≤
      ∫⁻ r in Ioi u, ENNReal.ofReal (Real.exp (-r)) :=
    setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ (hu.trans hr.le)))
  have hderiv : ∀ x ∈ Ici u, HasDerivAt (fun r : ℝ ↦ -Real.exp (-r)) (Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ ↦ -Real.exp (-r)) (-(Real.exp (-x) * -1)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).neg
    convert h1 using 1; ring
  have htend : Tendsto (fun r : ℝ ↦ -Real.exp (-r)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  have hint_on : IntegrableOn (fun r : ℝ ↦ Real.exp (-r)) (Ioi u) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ ↦ (Real.exp_pos _).le) htend
  have hval : ∫ r in Ioi u, Real.exp (-r) = Real.exp (-u) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_on htend]; ring
  rwa [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ fun r ↦ (Real.exp_pos _).le),
    hval] at hmono
private theorem setLIntegral_Ioc_inv_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∫⁻ r in Ioc u 1, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (-Real.log u) := by
  have hint_inv : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc u 1) volume :=
    ((continuousOn_inv₀ (G₀ := ℝ)).mono fun r (hr : r ∈ Icc u 1) ↦
      (hu0.trans_le hr.1).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hval : ∫ r in Ioc u 1, r⁻¹ = -Real.log u := by
    rw [← intervalIntegral.integral_of_le hu1, integral_inv_of_pos hu0 zero_lt_one,
      Real.log_div one_ne_zero hu0.ne', Real.log_one, zero_sub]
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_inv
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ inv_nonneg.mpr (hu0.trans hr.1).le)]
private theorem expIntegral_upper_bound {u : ℝ} (hu : 0 < u) :
    ∫⁻ r in Ioi u, ENNReal.ofReal (r⁻¹ * Real.exp (-r)) ≤
      ENNReal.ofReal (max 0 (-Real.log u) + 1) := by
  have htail : ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r⁻¹ * Real.exp (-r)) ≤ ENNReal.ofReal 1 :=
    (expIntegral_tail_bound le_rfl).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by norm_num)))
  by_cases hu1 : 1 ≤ u
  · exact (lintegral_mono_set (Ioi_subset_Ioi hu1)).trans
      (htail.trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left 0 (-Real.log u)])))
  · push Not at hu1
    rw [← Ioc_union_Ioi_eq_Ioi hu1.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have hhead : ∫⁻ r in Ioc u 1, ENNReal.ofReal (r⁻¹ * Real.exp (-r)) ≤
        ENNReal.ofReal (-Real.log u) := by
      rw [← setLIntegral_Ioc_inv_eq hu hu1.le]
      refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (inv_nonneg.mpr (hu.trans hr.1).le)
          (Real.exp_le_one_iff.mpr (by linarith [hu.trans hr.1])))
    have hlog_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.le hu1.le)
    rw [max_eq_right hlog_nn, ENNReal.ofReal_add hlog_nn zero_le_one]; exact add_le_add hhead htail
private theorem expIntegral_lower_bound {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ENNReal.ofReal (Real.exp (-1) * (-Real.log u)) ≤
      ∫⁻ r in Ioi u, ENNReal.ofReal (r⁻¹ * Real.exp (-r)) := by
  calc ENNReal.ofReal (Real.exp (-1) * (-Real.log u))
      = ENNReal.ofReal (Real.exp (-1)) * ∫⁻ r in Ioc u 1, ENNReal.ofReal r⁻¹ := by
        rw [setLIntegral_Ioc_inv_eq hu0 hu1, ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ = ∫⁻ r in Ioc u 1, ENNReal.ofReal (Real.exp (-1) * r⁻¹) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    _ ≤ ∫⁻ r in Ioc u 1, ENNReal.ofReal (r⁻¹ * Real.exp (-r)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hr.2]))
          (inv_nonneg.mpr (hu0.trans hr.1).le)
    _ ≤ ∫⁻ r in Ioi u, ENNReal.ofReal (r⁻¹ * Real.exp (-r)) :=
        lintegral_mono_set Ioc_subset_Ioi_self
private theorem lintegral_Ioo_inv_exp_div_eq {A T : ℝ} (hA : 0 < A) (hT : 0 < T) :
    ∫⁻ s in Ioo 0 T, ENNReal.ofReal (s⁻¹ * Real.exp (-A / s)) =
      ∫⁻ r in Ioi (A / T), ENNReal.ofReal (r⁻¹ * Real.exp (-r)) := by
  let φ : ℝ → ℝ := fun s ↦ A / s
  have hderiv : ∀ s ∈ Ioo 0 T, HasDerivWithinAt φ (-A / s ^ 2) (Ioo 0 T) s := fun s hs ↦ by
    convert ((hasDerivAt_inv hs.1.ne').const_mul A).hasDerivWithinAt using 1
    · funext x; exact (div_eq_mul_inv A x).symm
    · ring
  have hinj : InjOn φ (Ioo 0 T) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    dsimp only [φ] at heq; field_simp [hs₁.1.ne', hs₂.1.ne'] at heq; exact heq.symm
  have himg : φ '' Ioo 0 T = Ioi (A / T) := by
    ext r; refine ⟨?_, fun hr ↦ ?_⟩
    · rintro ⟨s, hs, rfl⟩; exact div_lt_div_of_pos_left hA hs.1 hs.2
    · have hr_pos : 0 < r := (div_pos hA hT).trans hr
      refine ⟨A / r, ⟨div_pos hA hr_pos, ?_⟩, ?_⟩
      · rwa [div_lt_iff₀ hr_pos, mul_comm, ← div_lt_iff₀ hT]
      · dsimp only [φ]; field_simp [hr_pos.ne']
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s (hs : s ∈ Ioo 0 T) ↦ ?_
  have habs : |-A / s ^ 2| = A / s ^ 2 := by
    rw [show -A / s ^ 2 = -(A / s ^ 2) by ring, abs_neg,
      abs_of_pos (div_pos hA (sq_pos_of_pos hs.1))]
  rw [habs, ← ENNReal.ofReal_mul (div_nonneg hA.le (sq_nonneg s))]
  congr 1; dsimp only [φ]; have hs_ne := hs.1.ne'; have hA_ne := hA.ne'
  rw [inv_div, show -(A / s) = -A / s by ring, ← mul_assoc]; congr 1; field_simp [hs_ne, hA_ne]
private theorem tendsto_rpow_mul_abs_log_rpow_zero {α q : ℝ} (hα : 0 < α) (hq : 0 ≤ q) :
    Tendsto (fun r : ℝ ↦ r ^ α * |Real.log r| ^ q) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simpa using tendsto_rpow_nhdsGT_zero' hα
  · have hlog_top : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (α / q)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (div_pos hα hq_pos)).tendsto_div_nhds_zero
    have h1 : Tendsto (fun r : ℝ ↦ |Real.log (r⁻¹) / (r⁻¹) ^ (α / q)|) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero] using (hlog_top.comp tendsto_inv_nhdsGT_zero).abs
    have hcomp : Tendsto (fun r : ℝ ↦ |Real.log (r⁻¹) / (r⁻¹) ^ (α / q)| ^ q) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hq_pos.ne'] using
        (Real.continuous_rpow_const hq).continuousAt.tendsto.comp h1
    refine hcomp.congr' ?_; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hr_pos : 0 < r := hr.1
    have hden_pos : 0 < (r⁻¹) ^ (α / q) := Real.rpow_pos_of_pos (inv_pos.mpr hr_pos) _
    rw [abs_div, Real.log_inv, abs_neg, abs_of_pos hden_pos,
      Real.div_rpow (abs_nonneg _) hden_pos.le, ← Real.rpow_mul (inv_nonneg.mpr hr_pos.le),
      div_mul_cancel₀ _ hq_pos.ne', Real.inv_rpow hr_pos.le, div_inv_eq_mul, mul_comm]
private theorem summable_add_one_rpow_mul_quarter (qr : ℝ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ qr * (1 / 4 : ℝ) ^ k) := by
  obtain ⟨m, hm⟩ := exists_nat_gt qr
  have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ m * (1 / 4 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ)) m (by norm_num)
  have hshift : Summable (fun k : ℕ ↦ (4 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ m * (1 / 4 : ℝ) ^ (k + 1))) :=
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ m * (1 / 4 : ℝ) ^ n) 1).mpr hbase).mul_left 4
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hshift
  have hpow : ((k : ℝ) + 1) ^ qr ≤ ((k : ℝ) + 1) ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hm.le
  rw [Real.rpow_natCast] at hpow
  have heq : (4 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ m * (1 / 4 : ℝ) ^ (k + 1)) =
      ((k : ℝ) + 1) ^ m * (1 / 4 : ℝ) ^ k := by push_cast; ring
  rw [heq]; exact mul_le_mul_of_nonneg_right hpow (by positivity)

end AnalyticHelpers

/-! ### Atom-freeness of Riemannian volume, Kato integrability, and $L^p \subseteq \mathrm{Kato}$ -/

section KatoBasic

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

/-- Any polynomial ball-volume upper bound $\mu(B(x, r)) \le C r^\alpha$ ($\alpha > 0$) forces
$\mu$ to have no atoms. -/
theorem noAtoms_riemannianVolume_of_ball_bound {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {C α : ℝ} (hα : 0 < α)
    (hball : ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ α)) :
    NullSingletonClass μ := by
  refine ⟨fun x ↦ le_antisymm ?_ bot_le⟩
  have hle : ∀ n : ℕ, μ {x} ≤ ENNReal.ofReal (C * ((1 : ℝ) / ((n : ℝ) + 1)) ^ α) := fun n ↦ by
    have hr : 0 < (1 : ℝ) / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    exact (measure_mono (singleton_subset_iff.mpr (mem_ball_self hr))).trans (hball x _ hr)
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C * ((1 : ℝ) / ((n : ℝ) + 1)) ^ α))
      atTop (𝓝 0) := by
    have hrp : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) ^ α) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hα.ne'] using
        (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hrp.const_mul C)
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hle)

/-- **Kato potentials are integrable** (`main.tex:611`): on a compact Riemannian manifold with
atomless volume, every potential $a$ in the Kato class belongs to $L^1(\mathcal{S})$. -/
theorem integrable_of_isKatoClass [NullSingletonClass (TauCeti.riemannianVolume I S)] {a : S → ℝ}
    (ha : IsKatoClass I a) :
    Integrable a (vol I S) := by
  rcases (isKatoClass_iff I a).mp ha with ⟨ha_meas, ha_lim⟩
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (⨆ x : S, ∫⁻ y in ball x r,
        ENNReal.ofReal (|Real.log (dist x y)| * |a y|) ∂(vol I S)) < 1 :=
    ha_lim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨r, ⟨hr_lt1, hr_ioo⟩⟩ := (hev.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hr_sup : ∀ x : S, ∫⁻ y in ball x r,
      ENNReal.ofReal (|Real.log (dist x y)| * |a y|) ∂(vol I S) ≤ 1 := fun x ↦
    (le_iSup (fun z : S ↦ ∫⁻ y in ball z r,
      ENNReal.ofReal (|Real.log (dist z y)| * |a y|) ∂(vol I S)) x).trans hr_lt1.le
  obtain ⟨t, _, ht_cover⟩ := isCompact_univ.elim_nhds_subcover (fun x : S ↦ ball x r)
    fun x _ ↦ ball_mem_nhds x hr_ioo.1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hball_int : ∀ x : S, ∫⁻ y in ball x r, ENNReal.ofReal |a y| ∂(vol I S) ≤
        ENNReal.ofReal ((Real.log 2)⁻¹) := fun x ↦ by
    have hae : ∀ᵐ y ∂(vol I S).restrict (ball x r), ENNReal.ofReal |a y| ≤
          ENNReal.ofReal ((Real.log 2)⁻¹) * ENNReal.ofReal (|Real.log (dist x y)| * |a y|) := by
      have hne : ∀ᵐ y ∂(vol I S), y ≠ x := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hne,
        ae_restrict_mem isOpen_ball.measurableSet] with y hy hball
      have hd_pos : 0 < dist x y := dist_pos.mpr hy.symm
      have hd_half : dist x y < 1 / 2 := (mem_ball'.mp hball).trans hr_ioo.2
      have hlog_le : Real.log 2 ≤ |Real.log (dist x y)| := by
        have hlt_inv : (2 : ℝ) < (dist x y)⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hd_pos]; linarith
        have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hlt_inv.le
        rw [Real.log_inv] at h1; exact h1.trans (neg_le_abs _)
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hlog2.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hlog2.le)) (abs_nonneg (a y))
      rw [inv_mul_cancel₀ hlog2.ne', one_mul, mul_assoc] at hmul; exact hmul
    refine ((lintegral_mono_ae hae).trans
      (le_of_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))).trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hr_sup x) bot_le
  refine ⟨ha_meas, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hcover : ∫⁻ y, ENNReal.ofReal ‖a y‖ ∂(vol I S) ≤
      ∑ x ∈ t, ∫⁻ y in ball x r, ENNReal.ofReal |a y| ∂(vol I S) := by
    have hbi : ∫⁻ y in (⋃ x ∈ t, ball x r), ENNReal.ofReal |a y| ∂(vol I S) ≤
        ∑ x ∈ t, ∫⁻ y in ball x r, ENNReal.ofReal |a y| ∂(vol I S) :=
      TauCeti.lintegral_biUnion_finset_le t (fun x ↦ ball x r) _
    have hnorm : (fun y ↦ ENNReal.ofReal ‖a y‖) = (fun y ↦ ENNReal.ofReal |a y|) :=
      funext fun y ↦ by simp only [Real.norm_eq_abs]
    rw [hnorm, ← setLIntegral_univ]; exact (lintegral_mono_set ht_cover).trans hbi
  refine lt_of_le_of_lt (hcover.trans (Finset.sum_le_sum fun x _ ↦ hball_int x)) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top t.card) ENNReal.ofReal_lt_top
private theorem lintegral_log_rpow_ball_le [NullSingletonClass (vol I S)]
    {C qr : ℝ} (hC : 0 < C) (hqr_pos : 0 < qr)
    (hball : ∀ (x : S) (r : ℝ), 0 < r → vol I S (ball x r) ≤ ENNReal.ofReal (C * r ^ 2))
    (x : S) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫⁻ y in ball x r, ENNReal.ofReal (|Real.log (dist x y)| ^ qr) ∂(vol I S) ≤
    ENNReal.ofReal ((2 : ℝ) ^ qr * C * r ^ 2 *
      ((∑' k : ℕ, (1 / 4 : ℝ) ^ k) * |Real.log r| ^ qr +
        (Real.log 2) ^ qr * ∑' k : ℕ, ((k : ℝ) + 1) ^ qr * (1 / 4 : ℝ) ^ k)) := by
  let A : ℕ → Set S := fun k ↦
    {y : S | r * (1 / 2 : ℝ) ^ (k + 1) ≤ dist x y ∧ dist x y < r * (1 / 2 : ℝ) ^ k}
  have hcover : ball x r ⊆ {x} ∪ ⋃ k : ℕ, A k := by
    intro y hy
    by_cases hyx : y = x
    · exact Or.inl (mem_singleton_iff.mpr hyx)
    · right; rw [mem_iUnion]
      have hd_pos : 0 < dist x y := dist_pos.mpr (Ne.symm hyx)
      have hd_lt : dist x y < r := by simpa [dist_comm] using mem_ball.mp hy
      have htend0 : Tendsto (fun k : ℕ ↦ r * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul r
      have hex : ∃ k : ℕ, r * (1 / 2 : ℝ) ^ (k + 1) ≤ dist x y :=
        (((htend0.comp (tendsto_add_atTop_nat 1)).eventually
          (gt_mem_nhds hd_pos)).exists).imp fun k hk ↦ hk.le
      classical
      refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
      cases hzero : Nat.find hex with
      | zero => simpa using hd_lt
      | succ j => exact lt_of_not_ge (Nat.find_min hex (hzero ▸ Nat.lt_succ_self j))
  have hann : ∀ k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (|Real.log (dist x y)| ^ qr) ∂(vol I S) ≤
      ENNReal.ofReal ((2 : ℝ) ^ qr * C * r ^ 2 * (|Real.log r| ^ qr * (1 / 4 : ℝ) ^ k +
          (Real.log 2) ^ qr * (((k : ℝ) + 1) ^ qr * (1 / 4 : ℝ) ^ k))) := fun k ↦ by
    have hA_meas : MeasurableSet (A k) :=
      (measurableSet_le measurable_const (measurable_const.dist measurable_id)).inter
        (measurableSet_lt (measurable_const.dist measurable_id) measurable_const)
    have hpt : ∀ y ∈ A k, ENNReal.ofReal (|Real.log (dist x y)| ^ qr) ≤ ENNReal.ofReal
        ((2 : ℝ) ^ qr * (|Real.log r| ^ qr + ((k : ℝ) + 1) ^ qr * (Real.log 2) ^ qr)) := by
      intro y hy; refine ENNReal.ofReal_le_ofReal ?_
      have hlo_pos : 0 < r * (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have hd_pos : 0 < dist x y := hlo_pos.trans_le hy.1
      have hd_lt1 : dist x y < 1 := hy.2.trans_le ((mul_le_of_le_one_right hr0.le
          (pow_le_one₀ (by positivity) (by norm_num))).trans hr1.le)
      have hlog_bound : |Real.log (dist x y)| ≤ |Real.log r| + ((k : ℝ) + 1) * Real.log 2 := by
        have hle_log := Real.log_le_log hlo_pos hy.1
        rw [Real.log_mul hr0.ne' (by positivity), Real.log_pow, one_div, Real.log_inv] at hle_log
        push_cast at hle_log
        rw [abs_of_neg (Real.log_neg hd_pos hd_lt1), abs_of_neg (Real.log_neg hr0 hr1)]; linarith
      have hk1_nn : 0 ≤ ((k : ℝ) + 1) := by positivity
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      have hadd := rpow_add_le_two_rpow_mul (a := |Real.log r|)
        (abs_nonneg _) (mul_nonneg hk1_nn hlog2_nn) hqr_pos.le
      rw [Real.mul_rpow hk1_nn hlog2_nn] at hadd
      exact (Real.rpow_le_rpow (abs_nonneg _) hlog_bound hqr_pos.le).trans hadd
    have hvol : vol I S (A k) ≤ ENNReal.ofReal (C * r ^ 2 * (1 / 4 : ℝ) ^ k) := by
      refine (measure_mono fun y hy ↦ by rw [mem_ball, dist_comm]; exact hy.2).trans
        ((hball x _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [mul_pow, ← mul_assoc, show ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k by
        rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num]
    refine ((setLIntegral_mono' hA_meas hpt).trans (le_of_eq (setLIntegral_const _ _))).trans ?_
    refine (mul_le_mul_of_nonneg_left hvol bot_le).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hsum_rhs : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ qr * C * r ^ 2 *
      (|Real.log r| ^ qr * (1 / 4 : ℝ) ^ k +
        (Real.log 2) ^ qr * (((k : ℝ) + 1) ^ qr * (1 / 4 : ℝ) ^ k)))) =
      ENNReal.ofReal ((2 : ℝ) ^ qr * C * r ^ 2 *
        ((∑' k : ℕ, (1 / 4 : ℝ) ^ k) * |Real.log r| ^ qr +
          (Real.log 2) ^ qr * ∑' k : ℕ, ((k : ℝ) + 1) ^ qr * (1 / 4 : ℝ) ^ k)) := by
    have hs0 : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    have hs1 : Summable (fun k : ℕ ↦ |Real.log r| ^ qr * (1 / 4 : ℝ) ^ k) := hs0.mul_left _
    have hs20 : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ qr * (1 / 4) ^ k) :=
      summable_add_one_rpow_mul_quarter qr
    have hs2 : Summable (fun k : ℕ ↦
        (Real.log 2) ^ qr * (((k : ℝ) + 1) ^ qr * (1 / 4) ^ k)) := hs20.mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      ((hs1.add hs2).mul_left ((2 : ℝ) ^ qr * C * r ^ 2))]
    congr 1; rw [Summable.tsum_mul_left ((2 : ℝ) ^ qr * C * r ^ 2) (hs1.add hs2), hs1.tsum_add hs2,
      Summable.tsum_mul_left (|Real.log r| ^ qr) hs0,
      Summable.tsum_mul_left ((Real.log 2) ^ qr) hs20]; ring
  calc ∫⁻ y in ball x r, ENNReal.ofReal (|Real.log (dist x y)| ^ qr) ∂(vol I S)
      ≤ ∫⁻ y in ({x} ∪ ⋃ k : ℕ, A k), ENNReal.ofReal (|Real.log (dist x y)| ^ qr)
          ∂(vol I S) := lintegral_mono_set hcover
    _ ≤ ∫⁻ y in ({x} : Set S), ENNReal.ofReal (|Real.log (dist x y)| ^ qr) ∂(vol I S) +
        ∫⁻ y in (⋃ k : ℕ, A k), ENNReal.ofReal (|Real.log (dist x y)| ^ qr)
          ∂(vol I S) := lintegral_union_le _ _ _
    _ ≤ ∑' k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (|Real.log (dist x y)| ^ qr) ∂(vol I S) := by
        rw [Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure, zero_add]
        exact lintegral_iUnion_le A _
    _ ≤ _ := (tsum_le_tsum hann).trans hsum_rhs.le
private theorem lintegral_log_mul_ball_le [NullSingletonClass (vol I S)]
    {C qr : ℝ} {p₀ : ℝ≥0∞} (hp₀_gt1 : 1 < p₀) (hp₀_le_2 : p₀ ≤ 2)
    (hqr : qr = Real.conjExponent p₀.toReal) (hC : 0 < C)
    (hball : ∀ (x : S) (r : ℝ), 0 < r → vol I S (ball x r) ≤ ENNReal.ofReal (C * r ^ 2))
    {a : S → ℝ} (ha₀ : MemLp a p₀ (vol I S))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (⨆ x : S, ∫⁻ y in ball x r, ENNReal.ofReal (|Real.log (dist x y)| * |a y|) ∂(vol I S)) ≤
    ENNReal.ofReal ((2 : ℝ) ^ qr * C * r ^ 2 *
      ((∑' k : ℕ, (1 / 4 : ℝ) ^ k) * |Real.log r| ^ qr +
        (Real.log 2) ^ qr * ∑' k : ℕ, ((k : ℝ) + 1) ^ qr * (1 / 4 : ℝ) ^ k)) ^ (1 / qr) *
      eLpNorm a p₀ (vol I S) := by
  have hp₀_ne_top : p₀ ≠ ⊤ := (lt_of_le_of_lt hp₀_le_2 (by simp)).ne
  have hp₀_ne_zero : p₀ ≠ 0 := (zero_lt_one.trans hp₀_gt1).ne'
  have hpr : 1 < p₀.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₀_ne_top).mpr hp₀_gt1
  have hpq : p₀.toReal.HolderConjugate qr := hqr ▸ Real.HolderConjugate.conjExponent hpr
  have hqr_pos : 0 < qr := hpq.symm.pos
  refine iSup_le fun x ↦ ?_
  have hmeas_log : AEMeasurable (fun y : S ↦ ENNReal.ofReal |Real.log (dist x y)|)
      ((vol I S).restrict (ball x r)) := (continuous_abs.measurable.comp
    (Real.measurable_log.comp (measurable_const.dist measurable_id))).ennreal_ofReal.aemeasurable
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ((vol I S).restrict (ball x r)) hpq.symm
    hmeas_log ha₀.aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal.restrict
  have hfactor1 : (∫⁻ y in ball x r,
      (ENNReal.ofReal |Real.log (dist x y)|) ^ qr ∂(vol I S)) ^ (1 / qr) ≤
      ENNReal.ofReal ((2 : ℝ) ^ qr * C * r ^ 2 *
        ((∑' k : ℕ, (1 / 4 : ℝ) ^ k) * |Real.log r| ^ qr +
          (Real.log 2) ^ qr * ∑' k : ℕ, ((k : ℝ) + 1) ^ qr * (1 / 4 : ℝ) ^ k)) ^ (1 / qr) := by
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqr_pos.le]
    exact lintegral_log_rpow_ball_le hC hqr_pos hball x hr0 hr1
  have hfactor2 : (∫⁻ y in ball x r,
      (ENNReal.ofReal |a y|) ^ p₀.toReal ∂(vol I S)) ^ (1 / p₀.toReal) ≤
      eLpNorm a p₀ (vol I S) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀_ne_zero hp₀_ne_top ha₀.aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    simp_rw [← Real.eNorm_eq_ofReal_abs]; exact setLIntegral_le_lintegral _ _
  simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]; exact hhold.trans (mul_le_mul' hfactor1 hfactor2)

/-- **$L^p \subseteq \mathrm{Kato}$ under quadratic geodesic ball volume bound**: if
$\mu(B(x, r)) \le C r^2$ for all $x \in \mathcal{S}$ and $r > 0$, then every
$a \in L^p(\mathcal{S})$ with $p > 1$ belongs to the Kato class. -/
theorem isKatoClass_of_memLp_of_ball_bound {C : ℝ} (hC : 0 < C)
    (hball : ∀ (x : S) (r : ℝ), 0 < r →
      TauCeti.riemannianVolume I S (ball x r) ≤ ENNReal.ofReal (C * r ^ 2))
    {p : ℝ≥0∞} (hp : 1 < p) {a : S → ℝ} (ha : MemLp a p (TauCeti.riemannianVolume I S)) :
    IsKatoClass I a := by
  have hnoAtoms : NullSingletonClass (vol I S) :=
    noAtoms_riemannianVolume_of_ball_bound (by norm_num : (0 : ℝ) < 2) fun x r hr ↦ by
      simpa [Real.rpow_two] using hball x r hr
  rw [isKatoClass_iff]; refine ⟨ha.aestronglyMeasurable, ?_⟩
  let p₀ : ℝ≥0∞ := min p 2
  have hp₀_gt1 : 1 < p₀ := lt_min hp (by norm_num)
  have hp₀_le_2 : p₀ ≤ 2 := min_le_right p 2
  have hp₀_ne_top : p₀ ≠ ⊤ := (lt_of_le_of_lt hp₀_le_2 (by simp)).ne
  have ha₀ : MemLp a p₀ (vol I S) := ha.mono_exponent (min_le_left p 2)
  have hpr : 1 < p₀.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₀_ne_top).mpr hp₀_gt1
  let qr : ℝ := Real.conjExponent p₀.toReal
  have hqr_pos : 0 < qr := (Real.HolderConjugate.conjExponent hpr).symm.pos
  let S₁ : ℝ := ∑' k : ℕ, (1 / 4 : ℝ) ^ k
  let S₂ : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ qr * (1 / 4 : ℝ) ^ k
  let f_inner : ℝ → ℝ := fun r ↦
    (2 : ℝ) ^ qr * C * r ^ 2 * (S₁ * |Real.log r| ^ qr + (Real.log 2) ^ qr * S₂)
  let Maj : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (f_inner r) ^ (1 / qr) * eLpNorm a p₀ (vol I S)
  have hsup_le : ∀ᶠ r in 𝓝[>] (0 : ℝ), (⨆ x : S, ∫⁻ y in ball x r,
        ENNReal.ofReal (|Real.log (dist x y)| * |a y|) ∂(vol I S)) ≤ Maj r := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    exact lintegral_log_mul_ball_le hp₀_gt1 hp₀_le_2 rfl hC hball ha₀ hr.1 hr.2
  have hMaj_tendsto : Tendsto Maj (𝓝[>] 0) (𝓝 0) := by
    have hinner : Tendsto f_inner (𝓝[>] 0) (𝓝 0) := by
      have ht1 := tendsto_rpow_mul_abs_log_rpow_zero (by norm_num : (0 : ℝ) < 2) hqr_pos.le
      have ht2 : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.rpow_two] using tendsto_rpow_nhdsGT_zero' (by norm_num : (0 : ℝ) < 2)
      have hcomb : Tendsto (fun r : ℝ ↦ ((2 : ℝ) ^ qr * C * S₁) * (r ^ (2 : ℝ) *
        |Real.log r| ^ qr) + ((2 : ℝ) ^ qr * C * (Real.log 2) ^ qr * S₂) * r ^ 2)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (ht1.const_mul ((2 : ℝ) ^ qr * C * S₁)).add
          (ht2.const_mul ((2 : ℝ) ^ qr * C * (Real.log 2) ^ qr * S₂))
      refine hcomb.congr' ?_; filter_upwards [self_mem_nhdsWithin] with r _
      dsimp only [f_inner]; rw [Real.rpow_two]; ring
    have hofReal : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (f_inner r)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinner
    have hrpow : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (f_inner r) ^ (1 / qr)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hqr_pos)] using
        (ENNReal.continuous_rpow_const (y := 1 / qr)).continuousAt.tendsto.comp hofReal
    simpa only [Maj, zero_mul] using ENNReal.Tendsto.mul_const hrpow (Or.inr ha₀.eLpNorm_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMaj_tendsto
    (Filter.Eventually.of_forall fun _ ↦ bot_le) hsup_le

end KatoBasic

/-! ### Heat-kernel characterization (Lemma 3), resolvent characterization (Proposition 4), and
form-boundedness (Proposition 5) -/

section HeatKernelAndResolvent

private theorem aestronglyMeasurable_abs {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {a : S → ℝ} (ha : AEStronglyMeasurable a μ) : AEStronglyMeasurable (fun x ↦ |a x|) μ := by
  simpa only [Real.norm_eq_abs] using ha.norm
private theorem aemeasurable_abs_of_aestronglyMeasurable {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {a : S → ℝ} (ha : AEStronglyMeasurable a μ) :
    AEMeasurable (fun x ↦ |a x|) μ := by
  simpa only [Real.norm_eq_abs] using ha.norm.aemeasurable
private theorem lintegral_set_lintegral_swap_left {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (s : Set α)
    (f : α → β → ℝ≥0∞) (hf : AEMeasurable (Function.uncurry f) (μ.prod ν)) :
    (∫⁻ x in s, ∫⁻ y, f x y ∂ν ∂μ) = ∫⁻ y, ∫⁻ x in s, f x y ∂μ ∂ν := by
  have hprod : (μ.restrict s).prod ν = (μ.prod ν).restrict (s ×ˢ univ) := by
    conv_lhs => rw [← Measure.restrict_univ (μ := ν)]
    exact Measure.prod_restrict s univ
  exact lintegral_lintegral_swap (hprod ▸ hf.restrict)
private theorem lintegral_lintegral_set_swap_right {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (t : Set β)
    (f : α → β → ℝ≥0∞) (hf : AEMeasurable (Function.uncurry f) (μ.prod ν)) :
    (∫⁻ x, ∫⁻ y in t, f x y ∂ν ∂μ) = ∫⁻ y in t, ∫⁻ x, f x y ∂μ ∂ν := by
  have hprod : μ.prod (ν.restrict t) = (μ.prod ν).restrict (univ ×ˢ t) := by
    conv_lhs => rw [← Measure.restrict_univ (μ := μ)]
    exact Measure.prod_restrict univ t
  exact lintegral_lintegral_swap (hprod ▸ hf.restrict)

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

private theorem aemeasurable_heatKernel_mul (op : EllipticHeatKernelOperator I S) (x : S)
    {u : S → ℝ} (hu : AEMeasurable u (vol I S)) :
    AEMeasurable (fun p : ℝ × S ↦ ENNReal.ofReal (op.heatKernel p.1 x p.2 * |u p.2|))
      ((volume : Measure ℝ).prod (vol I S)) := ((op.heatKernel_measurable.comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable.mul
      hu.norm.comp_snd).ennreal_ofReal

private theorem swap_time_space_Ioo (op : EllipticHeatKernelOperator I S) (x : S) (T : ℝ)
    {a : S → ℝ} (ha : AEMeasurable a (vol I S)) :
    (∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ y, ENNReal.ofReal (op.heatKernel s x y * |a y|) ∂(vol I S)) =
    ∫⁻ y, (∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y)) *
      ENNReal.ofReal |a y| ∂(vol I S) := by
  rw [lintegral_set_lintegral_swap_left volume (vol I S) (Ioo 0 T)
    (fun s y ↦ ENNReal.ofReal (op.heatKernel s x y * |a y|)) (aemeasurable_heatKernel_mul op x ha)]
  refine lintegral_congr fun y ↦ ?_
  have heq : ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y * |a y|) =
      ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y) * ENNReal.ofReal |a y| :=
    setLIntegral_congr_fun measurableSet_Ioo
      fun s (hs : s ∈ Ioo 0 T) ↦ ENNReal.ofReal_mul (op.heatKernel_pos hs.1 x y).le
  have hmeas_s : AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (op.heatKernel s x y))
      ((volume : Measure ℝ).restrict (Ioo 0 T)) := (op.heatKernel_measurable.comp
      ((measurable_id.prodMk measurable_const).prodMk measurable_const)).ennreal_ofReal.aemeasurable
  rw [heq, lintegral_mul_const'' _ hmeas_s]

private theorem lintegral_time_heatKernel_le (op : EllipticHeatKernelOperator I S)
    {T : ℝ} (hT_pos : 0 < T) (hT_lt1 : T < 1) {x y : S} (hyx : y ≠ x) :
    ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y) ≤ ENNReal.ofReal op.gaussConst₁ *
        ∫⁻ r in Ioi (dist x y ^ 2 / (op.gaussConst₂ * T)),
          ENNReal.ofReal (r⁻¹ * Real.exp (-r)) := by
  have ha1_pos := op.gaussConst₁_pos; have ha2_pos := op.gaussConst₂_pos
  have hu_pos : 0 < dist x y ^ 2 / (op.gaussConst₂ * T) :=
    div_pos (sq_pos_of_pos (dist_pos.mpr hyx.symm)) (mul_pos ha2_pos hT_pos)
  calc ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y) ≤ ∫⁻ s in Ioo (0 : ℝ) T,
          ENNReal.ofReal (op.gaussConst₁ *
            (s⁻¹ * Real.exp (-(dist x y ^ 2 / (op.gaussConst₂ * T) * T) / s))) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
        have hup := op.heatKernel_upper hs.1 (hs.2.le.trans hT_lt1.le) x y
        have heq : (op.gaussConst₁ / s) * Real.exp (-dist x y ^ 2 / (op.gaussConst₂ * s)) =
            op.gaussConst₁ *
              (s⁻¹ * Real.exp (-(dist x y ^ 2 / (op.gaussConst₂ * T) * T) / s)) := by
          have hs_ne := hs.1.ne'; have hT_ne := hT_pos.ne'; have ha2_ne := ha2_pos.ne'
          rw [div_eq_mul_inv op.gaussConst₁ s, mul_assoc]
          congr 2; field_simp [hs_ne, hT_ne, ha2_ne]
        rwa [heq] at hup
    _ = ENNReal.ofReal op.gaussConst₁ * ∫⁻ s in Ioo (0 : ℝ) T,
            ENNReal.ofReal (s⁻¹ * Real.exp (-(dist x y ^ 2 / (op.gaussConst₂ * T) * T) / s)) := by
        rw [setLIntegral_congr_fun measurableSet_Ioo (fun _ _ ↦ ENNReal.ofReal_mul ha1_pos.le),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal op.gaussConst₁ * ∫⁻ r in Ioi (dist x y ^ 2 / (op.gaussConst₂ * T)),
            ENNReal.ofReal (r⁻¹ * Real.exp (-r)) := by
        rw [lintegral_Ioo_inv_exp_div_eq (mul_pos hu_pos hT_pos) hT_pos,
          mul_div_cancel_right₀ _ hT_pos.ne']

private theorem lintegral_time_heatKernel_ge (op : EllipticHeatKernelOperator I S)
    {T : ℝ} (hT_pos : 0 < T) (hT_lt1 : T < 1) (hT_lt_a2 : T < op.gaussConst₂)
    {x y : S} (hyx : y ≠ x) (hyB : dist x y < T / op.gaussConst₂) :
    ENNReal.ofReal |Real.log (dist x y)| ≤ ENNReal.ofReal (op.gaussConst₁ * Real.exp 1) *
        ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y) := by
  have ha1_pos := op.gaussConst₁_pos; have ha2_pos := op.gaussConst₂_pos
  have hd_pos : 0 < dist x y := dist_pos.mpr hyx.symm
  have hd_lt1 : dist x y < 1 := hyB.trans ((div_lt_one ha2_pos).mpr hT_lt_a2)
  let uy : ℝ := op.gaussConst₂ * dist x y ^ 2 / T
  have huy_pos : 0 < uy := div_pos (mul_pos ha2_pos (sq_pos_of_pos hd_pos)) hT_pos
  have huy_lt_d : uy < dist x y := by
    dsimp only [uy]; rw [div_lt_iff₀ hT_pos, sq, ← mul_assoc, mul_comm (dist x y) T]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀' ha2_pos).mp hyB) hd_pos
  have hlog_le : |Real.log (dist x y)| ≤ -Real.log uy := by
    have hlog_mono := Real.log_le_log huy_pos huy_lt_d.le
    rw [abs_of_neg (Real.log_neg hd_pos hd_lt1)]; linarith
  have hsub := lintegral_Ioo_inv_exp_div_eq (mul_pos huy_pos hT_pos) hT_pos
  rw [mul_div_cancel_right₀ uy hT_pos.ne'] at hsub
  have htime_lo : ENNReal.ofReal (Real.exp (-1) * (-Real.log uy)) ≤
      ENNReal.ofReal op.gaussConst₁ *
        ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y) := by
    calc ENNReal.ofReal (Real.exp (-1) * (-Real.log uy))
        ≤ ∫⁻ r in Ioi uy, ENNReal.ofReal (r⁻¹ * Real.exp (-r)) :=
          expIntegral_lower_bound huy_pos (huy_lt_d.trans hd_lt1).le
      _ = ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (s⁻¹ * Real.exp (-(uy * T) / s)) := hsub.symm
      _ ≤ ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.gaussConst₁ * op.heatKernel s x y) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
          have hmul := mul_le_mul_of_nonneg_left
            (op.heatKernel_lower hs.1 (hs.2.le.trans hT_lt1.le) x y) ha1_pos.le
          have heq : op.gaussConst₁ *
              ((1 / (op.gaussConst₁ * s)) * Real.exp (-op.gaussConst₂ * dist x y ^ 2 / s)) =
              s⁻¹ * Real.exp (-(uy * T) / s) := by
            dsimp only [uy]
            rw [div_mul_cancel₀ _ hT_pos.ne', neg_mul, one_div, mul_inv, ← mul_assoc,
              ← mul_assoc, mul_inv_cancel₀ ha1_pos.ne', one_mul]
          rwa [heq] at hmul
      _ = ENNReal.ofReal op.gaussConst₁ *
            ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y) := by
          rw [setLIntegral_congr_fun measurableSet_Ioo (fun _ _ ↦ ENNReal.ofReal_mul ha1_pos.le),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal |Real.log (dist x y)|
      ≤ ENNReal.ofReal (-Real.log uy) := ENNReal.ofReal_le_ofReal hlog_le
    _ = ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-1) * (-Real.log uy)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal op.gaussConst₁ *
            ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y)) :=
        mul_le_mul_of_nonneg_left htime_lo bot_le
    _ = ENNReal.ofReal (op.gaussConst₁ * Real.exp 1) *
          ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp 1)]

/-- **Lemma 3**: on a closed Riemannian manifold with atomless volume, an
integrable function $a \in L^1(\mathcal{S})$ belongs to the Kato class if and only if
$$\sup_{x \in \mathcal{S}} \int_0^T \int_{\mathcal{S}} p_s(x, y) |a(y)|\,\mathrm{d}y\,\mathrm{d}s
  \underset{T \to 0^+}{\longrightarrow} 0.$$ -/
theorem isKatoClass_iff_heatKernelTimeSup_tendsto
    [NullSingletonClass (TauCeti.riemannianVolume I S)]
    (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    (ha_int : Integrable a (TauCeti.riemannianVolume I S)) :
    IsKatoClass I a ↔ Tendsto (heatKernelTimeSup op a) (𝓝[>] 0) (𝓝 0) := by
  have ha_meas : AEStronglyMeasurable a (vol I S) := ha_int.1
  have ha_aem : AEMeasurable a (vol I S) := ha_meas.aemeasurable
  have ha_norm_fin : (∫⁻ y, ENNReal.ofReal |a y| ∂(vol I S)) ≠ ⊤ := by
    simpa only [hasFiniteIntegral_iff_norm, Real.eNorm_eq_ofReal_abs] using ha_int.2.ne
  let A_int : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal |a y| ∂(vol I S)
  let K_fun : ℝ → ℝ≥0∞ := fun r ↦ ⨆ x : S,
    ∫⁻ y in ball x r, ENNReal.ofReal (|Real.log (dist x y)| * |a y|) ∂(vol I S)
  have ha1_pos := op.gaussConst₁_pos; have ha2_pos := op.gaussConst₂_pos
  constructor
  · intro ha_kato
    have hK_tend : Tendsto K_fun (𝓝[>] 0) (𝓝 0) := ((isKatoClass_iff I a).mp ha_kato).2
    let C_log : ℝ := max 0 (Real.log op.gaussConst₂) + 1
    let T₀ : ℝ := min 1 (min (op.gaussConst₂ ^ (-2 : ℝ)) (Real.exp (-4 * C_log)))
    have hT₀_pos : 0 < T₀ :=
      lt_min zero_lt_one (lt_min (Real.rpow_pos_of_pos ha2_pos _) (Real.exp_pos _))
    let M_upper : ℝ → ℝ≥0∞ := fun T ↦ ENNReal.ofReal op.gaussConst₁ *
      (ENNReal.ofReal 3 * K_fun (T ^ (1 / 4 : ℝ)) +
        ENNReal.ofReal (Real.exp (-((T ^ (-1 / 2 : ℝ)) / op.gaussConst₂))) * A_int)
    have hbound_ev : ∀ᶠ T in 𝓝[>] (0 : ℝ), heatKernelTimeSup op a T ≤ M_upper T := by
      filter_upwards [Ioo_mem_nhdsGT hT₀_pos] with T hT
      have hT_pos : 0 < T := hT.1
      have hT_lt1 : T < 1 := hT.2.trans_le (min_le_left _ _)
      have hT_lt_a2 : T < op.gaussConst₂ ^ (-2 : ℝ) :=
        hT.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hT_lt_exp : T < Real.exp (-4 * C_log) :=
        hT.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hT_q_pos : 0 < T ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hT_pos _
      have hT_q_lt1 : T ^ (1 / 4 : ℝ) < 1 := Real.rpow_lt_one hT_pos.le hT_lt1 (by norm_num)
      have hT_half_gt : 1 ≤ (T ^ (-1 / 2 : ℝ)) / op.gaussConst₂ := by
        rw [one_le_div ha2_pos, show op.gaussConst₂ = (op.gaussConst₂ ^ (-2 : ℝ)) ^ (-1 / 2 : ℝ) by
          rw [← Real.rpow_mul ha2_pos.le]; norm_num]
        exact Real.rpow_le_rpow_of_nonpos hT_pos hT_lt_a2.le (by norm_num)
      have hC_log_q : C_log ≤ -Real.log (T ^ (1 / 4 : ℝ)) := by
        have hlogT := (Real.log_lt_iff_lt_exp hT_pos).mpr hT_lt_exp
        rw [Real.log_rpow hT_pos]; linarith
      rw [heatKernelTimeSup_def]; refine iSup_le fun x ↦ ?_; rw [swap_time_space_Ioo op x T ha_aem]
      let B₁ : Set S := ball x (T ^ (1 / 4 : ℝ))
      have hB₁_meas : MeasurableSet B₁ := isOpen_ball.measurableSet
      have hne_x : ∀ᵐ y ∂(vol I S), y ≠ x := by rw [ae_iff]; simp
      have hB₁_bound : (∫⁻ y in B₁,
          (∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y)) * ENNReal.ofReal |a y|
            ∂(vol I S)) ≤
          ENNReal.ofReal op.gaussConst₁ * (ENNReal.ofReal 3 * K_fun (T ^ (1 / 4 : ℝ))) := by
        have hae₁ : ∀ᵐ y ∂(vol I S).restrict B₁,
            (∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y)) * ENNReal.ofReal |a y| ≤
              ENNReal.ofReal op.gaussConst₁ *
                (ENNReal.ofReal 3 * ENNReal.ofReal (|Real.log (dist x y)| * |a y|)) := by
          filter_upwards [ae_restrict_of_ae hne_x, ae_restrict_mem hB₁_meas] with y hyx hyB
          have hd_pos : 0 < dist x y := dist_pos.mpr hyx.symm
          have hd_lt_q : dist x y < T ^ (1 / 4 : ℝ) := mem_ball'.mp hyB
          have hd_lt1 : dist x y < 1 := hd_lt_q.trans hT_q_lt1
          have hC_le_logd : C_log ≤ |Real.log (dist x y)| := by
            have := Real.log_le_log hd_pos hd_lt_q.le
            rw [abs_of_neg (Real.log_neg hd_pos hd_lt1)]; linarith
          have hlog_u : -Real.log (dist x y ^ 2 / (op.gaussConst₂ * T)) ≤
              2 * |Real.log (dist x y)| + Real.log op.gaussConst₂ := by
            have hu_eq : Real.log (dist x y ^ 2 / (op.gaussConst₂ * T)) =
                2 * Real.log (dist x y) - Real.log op.gaussConst₂ - Real.log T := by
              rw [Real.log_div (sq_pos_of_pos hd_pos).ne' (mul_pos ha2_pos hT_pos).ne',
                Real.log_pow, Real.log_mul ha2_pos.ne' hT_pos.ne']; push_cast; ring
            have hlogT_neg := Real.log_neg hT_pos hT_lt1
            rw [abs_of_neg (Real.log_neg hd_pos hd_lt1)]; linarith
          have hmax_le : max 0 (-Real.log (dist x y ^ 2 / (op.gaussConst₂ * T))) + 1 ≤
              3 * |Real.log (dist x y)| := by
            have h1 : (1 : ℝ) ≤ C_log := by
              dsimp only [C_log]; linarith [le_max_left 0 (Real.log op.gaussConst₂)]
            have h2 : -Real.log (dist x y ^ 2 / (op.gaussConst₂ * T)) ≤
                3 * |Real.log (dist x y)| - 1 := by
              dsimp only [C_log] at hC_le_logd; linarith [le_max_right 0 (Real.log op.gaussConst₂)]
            linarith [max_le (by linarith : (0 : ℝ) ≤ 3 * |Real.log (dist x y)| - 1) h2]
          have hE1 : ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y) ≤
              ENNReal.ofReal op.gaussConst₁ * ENNReal.ofReal (3 * |Real.log (dist x y)|) :=
            (lintegral_time_heatKernel_le op hT_pos hT_lt1 hyx).trans (mul_le_mul_of_nonneg_left
              ((expIntegral_upper_bound (by positivity)).trans
                (ENNReal.ofReal_le_ofReal hmax_le)) bot_le)
          refine (mul_le_mul_of_nonneg_right hE1 bot_le).trans (le_of_eq ?_)
          have h1 : (ENNReal.ofReal op.gaussConst₁ * ENNReal.ofReal (3 * |Real.log (dist x y)|)) *
              ENNReal.ofReal |a y| =
              ENNReal.ofReal (op.gaussConst₁ * (3 * |Real.log (dist x y)|) * |a y|) := by
            rw [← ENNReal.ofReal_mul ha1_pos.le, ← ENNReal.ofReal_mul (by positivity)]
          have h2 : ENNReal.ofReal op.gaussConst₁ *
              (ENNReal.ofReal 3 * ENNReal.ofReal (|Real.log (dist x y)| * |a y|)) =
              ENNReal.ofReal (op.gaussConst₁ * (3 * (|Real.log (dist x y)| * |a y|))) := by
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul ha1_pos.le]
          rw [h1, h2]; congr 1; ring
        refine (lintegral_mono_ae hae₁).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (le_iSup (fun z : S ↦ ∫⁻ y in ball z (T ^ (1 / 4 : ℝ)),
            ENNReal.ofReal (|Real.log (dist z y)| * |a y|) ∂(vol I S)) x) bot_le) bot_le
      have hB₂_bound : (∫⁻ y in B₁ᶜ,
          (∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y)) * ENNReal.ofReal |a y|
            ∂(vol I S)) ≤
          ENNReal.ofReal op.gaussConst₁ *
            (ENNReal.ofReal (Real.exp (-((T ^ (-1 / 2 : ℝ)) / op.gaussConst₂))) * A_int) := by
        have hae₂ : ∀ᵐ y ∂(vol I S).restrict B₁ᶜ,
            (∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y)) * ENNReal.ofReal |a y| ≤
              ENNReal.ofReal op.gaussConst₁ *
                (ENNReal.ofReal (Real.exp (-((T ^ (-1 / 2 : ℝ)) / op.gaussConst₂))) *
                  ENNReal.ofReal |a y|) := by
          filter_upwards [ae_restrict_of_ae hne_x, ae_restrict_mem hB₁_meas.compl] with y hyx hyB
          have hd_ge : T ^ (1 / 4 : ℝ) ≤ dist x y := by
            rw [mem_compl_iff, mem_ball'] at hyB; exact le_of_not_gt hyB
          have hu_ge : (T ^ (-1 / 2 : ℝ)) / op.gaussConst₂ ≤
              dist x y ^ 2 / (op.gaussConst₂ * T) := by
            have hd_sq : T ^ (1 / 2 : ℝ) ≤ dist x y ^ 2 := by
              have h1 := pow_le_pow_left₀ hT_q_pos.le hd_ge 2
              rwa [show (T ^ (1 / 4 : ℝ)) ^ 2 = T ^ (1 / 2 : ℝ) by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num] at h1
            have hdiv_T : T ^ (1 / 2 : ℝ) / T = T ^ (-1 / 2 : ℝ) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hT_pos]; norm_num
            rw [mul_comm op.gaussConst₂ T, ← div_div, ← hdiv_T]
            exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hd_sq hT_pos.le) ha2_pos.le
          have hE1 := (lintegral_time_heatKernel_le op hT_pos hT_lt1 hyx).trans
            (mul_le_mul_of_nonneg_left ((expIntegral_tail_bound (hT_half_gt.trans hu_ge)).trans
                (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hu_ge)))) bot_le)
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hE1 bot_le
        refine (lintegral_mono_ae hae₂).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le) bot_le
      rw [← lintegral_add_compl _ hB₁_meas]
      exact (add_le_add hB₁_bound hB₂_bound).trans
        (le_of_eq (by dsimp only [M_upper]; rw [← mul_add]))
    have hM_tend : Tendsto M_upper (𝓝[>] 0) (𝓝 0) := by
      have hq_tend : Tendsto (fun T : ℝ ↦ T ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_nhdsGT_zero' (by norm_num),
          by filter_upwards [self_mem_nhdsWithin] with T hT; exact Real.rpow_pos_of_pos hT _⟩
      have hK_comp : Tendsto (fun T : ℝ ↦ ENNReal.ofReal 3 * K_fun (T ^ (1 / 4 : ℝ)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          ENNReal.Tendsto.const_mul (hK_tend.comp hq_tend) (Or.inr ENNReal.ofReal_ne_top)
      have hexp_tend : Tendsto
          (fun T : ℝ ↦ ENNReal.ofReal (Real.exp (-((T ^ (-1 / 2 : ℝ)) / op.gaussConst₂))))
          (𝓝[>] 0) (𝓝 0) := by
        have h3 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (Tendsto.atTop_div_const ha2_pos
            (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1 / 2 : ℝ) < 0))))
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp h3
      have hterm2 := ENNReal.Tendsto.mul_const hexp_tend (Or.inr ha_norm_fin)
      rw [zero_mul] at hterm2
      simpa only [M_upper, mul_zero, add_zero] using
        ENNReal.Tendsto.const_mul (hK_comp.add hterm2) (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM_tend
      (Filter.Eventually.of_forall fun _ ↦ bot_le) hbound_ev
  · intro hHK
    rw [isKatoClass_iff]; refine ⟨ha_meas, ?_⟩
    have hcomp_bound : ∀ᶠ T in 𝓝[>] (0 : ℝ), K_fun (T / op.gaussConst₂) ≤
          ENNReal.ofReal (op.gaussConst₁ * Real.exp 1) * heatKernelTimeSup op a T := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one ha2_pos)] with T hT
      have hT_pos : 0 < T := hT.1
      have hT_lt1 : T < 1 := hT.2.trans_le (min_le_left _ _)
      have hT_lt_a2 : T < op.gaussConst₂ := hT.2.trans_le (min_le_right _ _)
      refine iSup_le fun x ↦ ?_; rw [heatKernelTimeSup_def]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_iSup (fun z : S ↦ ∫⁻ s in Ioo (0 : ℝ) T,
          ∫⁻ y, ENNReal.ofReal (op.heatKernel s z y * |a y|) ∂(vol I S)) x) bot_le)
      rw [swap_time_space_Ioo op x T ha_aem]
      have hne_x : ∀ᵐ y ∂(vol I S), y ≠ x := by rw [ae_iff]; simp
      have hae_low : ∀ᵐ y ∂(vol I S).restrict (ball x (T / op.gaussConst₂)),
          ENNReal.ofReal (|Real.log (dist x y)| * |a y|) ≤
            ENNReal.ofReal (op.gaussConst₁ * Real.exp 1) *
              ((∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (op.heatKernel s x y)) *
                ENNReal.ofReal |a y|) := by
        filter_upwards [ae_restrict_of_ae hne_x,
          ae_restrict_mem isOpen_ball.measurableSet] with y hyx hyB
        rw [ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (lintegral_time_heatKernel_ge op hT_pos hT_lt1 hT_lt_a2 hyx (mem_ball'.mp hyB)) bot_le
      refine (lintegral_mono_ae hae_low).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
    have hK_div : Tendsto (fun T : ℝ ↦ K_fun (T / op.gaussConst₂)) (𝓝[>] 0) (𝓝 0) := by
      have hrhs_tend := ENNReal.Tendsto.const_mul
        (a := ENNReal.ofReal (op.gaussConst₁ * Real.exp 1)) hHK (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at hrhs_tend
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
        (Filter.Eventually.of_forall fun _ ↦ bot_le) hcomp_bound
    have hmul_tend : Tendsto (fun r : ℝ ↦ op.gaussConst₂ * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun r : ℝ ↦ op.gaussConst₂ * r) (𝓝 0) (𝓝 (op.gaussConst₂ * 0)) :=
          tendsto_id.const_mul op.gaussConst₂
        rw [mul_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr; exact mul_pos ha2_pos hr
    refine (hK_div.comp hmul_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    dsimp only [Function.comp_def]; rw [mul_div_cancel_left₀ r ha2_pos.ne']

private theorem setLIntegral_Ioi_eq_tsum (f : ℝ → ℝ≥0∞) {T : ℝ} (hT : 0 < T) :
    (∫⁻ t in Ioi (0 : ℝ), f t) = ∑' n : ℕ, ∫⁻ s in Ioo (0 : ℝ) T, f ((n : ℝ) * T + s) := by
  have hsub_eq : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T) := by
    refine Subset.antisymm (fun t ht ↦ ?_) (iUnion_subset fun n t ht ↦
      (mul_nonneg (Nat.cast_nonneg n) hT.le).trans_lt ht.1)
    rw [mem_iUnion]; obtain ⟨n, hn⟩ := exists_nat_gt (t / T); classical
    have hex : ∃ k : ℕ, t ≤ ((k + 1 : ℕ) : ℝ) * T :=
      ⟨n, by have := (div_lt_iff₀ hT).mp hn; push_cast; linarith⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases hzero : Nat.find hex with
    | zero => simpa using ht
    | succ j => exact lt_of_not_ge (Nat.find_min hex (hzero ▸ Nat.lt_succ_self j))
  have hdisj : Pairwise fun i j : ℕ ↦ Disjoint (Ioc ((i : ℝ) * T) (((i + 1 : ℕ) : ℝ) * T))
        (Ioc ((j : ℝ) * T) (((j + 1 : ℕ) : ℝ) * T)) := by
    intro i j hij; wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Set.disjoint_left]; intro t hti htj
    have hi1 : ((i + 1 : ℕ) : ℝ) * T ≤ (j : ℝ) * T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hT.le
    linarith [hti.2, htj.1]
  rw [hsub_eq, lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj]; refine tsum_congr fun n ↦ ?_
  have hshift_eq : ∫⁻ t in Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T), f t =
      ∫⁻ s in Ioc (0 : ℝ) T, f ((n : ℝ) * T + s) := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← (measurePreserving_add_left volume ((n : ℝ) * T)).lintegral_comp_emb
        (measurableEmbedding_addLeft ((n : ℝ) * T))]
    refine lintegral_congr fun s ↦ ?_
    have hiff : ((n : ℝ) * T < (n : ℝ) * T + s ∧ (n : ℝ) * T + s ≤ (n : ℝ) * T + T) ↔
        (0 < s ∧ s ≤ T) := ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    simp only [Set.indicator_apply, mem_Ioc, Nat.cast_add, Nat.cast_one, add_mul, one_mul, hiff]
  rw [hshift_eq, ← Ioo_union_right hT, lintegral_union (measurableSet_singleton T) (by simp),
    Measure.restrict_eq_zero.mpr (Real.volume_singleton), lintegral_zero_measure, add_zero]

private theorem resolventSupNorm_le_of_heatKernelTimeSup (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} (ha : AEMeasurable a (vol I S))
    {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 < T) :
    resolventSupNorm op lam a ≤
      (ENNReal.ofReal (1 - Real.exp (-(lam + op.decayRate) * T)))⁻¹ * heatKernelTimeSup op a T := by
  have hq_nn : 0 ≤ Real.exp (-(lam + op.decayRate) * T) := (Real.exp_pos _).le
  rw [resolventSupNorm_def]; refine iSup_le fun z ↦ ?_; rw [resolventApplyNonneg_def]
  rw [setLIntegral_Ioi_eq_tsum _ hT]
  have hterm : ∀ n : ℕ,
      (∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-lam * ((n : ℝ) * T + s))) *
        ∫⁻ y, ENNReal.ofReal (op.heatKernel ((n : ℝ) * T + s) z y * |a y|) ∂(vol I S)) ≤
      ENNReal.ofReal (Real.exp (-(lam + op.decayRate) * T)) ^ n * heatKernelTimeSup op a T := by
    intro n; cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, heatKernelTimeSup_def]
      refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ mul_le_of_le_one_left bot_le
        (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])))).trans
        (le_iSup (fun x : S ↦ ∫⁻ s in Ioo (0 : ℝ) T,
          ∫⁻ y, ENNReal.ofReal (op.heatKernel s x y * |a y|) ∂(vol I S)) z)
    | succ m =>
      let t₀ : ℝ := ((m + 1 : ℕ) : ℝ) * T
      have ht₀_pos : 0 < t₀ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hT
      have hhk_cont : Continuous (fun x : S ↦ op.heatKernel t₀ z x) := by
        convert op.heatKernel_continuous_left ht₀_pos z using 2 with x
        exact op.heatKernel_symm ht₀_pos z x
      have hhk_lint : ∫⁻ x, ENNReal.ofReal (op.heatKernel t₀ z x) ∂(vol I S) ≤
          ENNReal.ofReal (Real.exp (-t₀ * op.decayRate)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (hhk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (ae_of_all _ fun x ↦ (op.heatKernel_pos ht₀_pos z x).le)]
        exact ENNReal.ofReal_le_ofReal (op.heatKernel_integral_le ht₀_pos z)
      have hinner_eq : ∀ s ∈ Ioo (0 : ℝ) T,
          (∫⁻ y, ENNReal.ofReal (op.heatKernel (t₀ + s) z y * |a y|) ∂(vol I S)) =
          ∫⁻ x, ENNReal.ofReal (op.heatKernel t₀ z x) *
            (∫⁻ y, ENNReal.ofReal (op.heatKernel s x y * |a y|) ∂(vol I S)) ∂(vol I S) := by
        intro s hs
        have hmeas_prod : AEMeasurable (fun p : S × S ↦ ENNReal.ofReal (op.heatKernel t₀ z p.1) *
              ENNReal.ofReal (op.heatKernel s p.1 p.2 * |a p.2|)) ((vol I S).prod (vol I S)) :=
          ((ENNReal.measurable_ofReal.comp
            (hhk_cont.measurable.comp measurable_fst)).aemeasurable).mul
            (((op.heatKernel_measurable.comp
              ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable.mul
              ha.norm.comp_snd).ennreal_ofReal)
        calc ∫⁻ y, ENNReal.ofReal (op.heatKernel (t₀ + s) z y * |a y|) ∂(vol I S)
            = ∫⁻ y, ENNReal.ofReal (op.heatKernel (t₀ + s) z y) * ENNReal.ofReal |a y| ∂(vol I S) :=
              lintegral_congr fun y ↦
                ENNReal.ofReal_mul (op.heatKernel_pos (add_pos ht₀_pos hs.1) z y).le
          _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (op.heatKernel t₀ z x) *
                  ENNReal.ofReal (op.heatKernel s x y * |a y|) ∂(vol I S) ∂(vol I S) := by
              refine lintegral_congr fun y ↦ ?_
              have hsemi : ENNReal.ofReal (op.heatKernel (t₀ + s) z y) =
                  ∫⁻ x, ENNReal.ofReal (op.heatKernel t₀ z x * op.heatKernel s x y) ∂(vol I S) := by
                rw [op.heatKernel_semigroup ht₀_pos hs.1 z y]
                exact ofReal_integral_eq_lintegral_ofReal
                  ((hhk_cont.mul
                    (op.heatKernel_continuous_left hs.1 y)).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  (ae_of_all _ fun x ↦ mul_nonneg (op.heatKernel_pos ht₀_pos z x).le
                    (op.heatKernel_pos hs.1 x y).le)
              have hmy : AEMeasurable
                  (fun x : S ↦ ENNReal.ofReal (op.heatKernel t₀ z x * op.heatKernel s x y))
                  (vol I S) := (hhk_cont.measurable.mul
                    (op.heatKernel_continuous_left hs.1 y).measurable).ennreal_ofReal.aemeasurable
              rw [hsemi, ← lintegral_mul_const'' _ hmy]
              refine lintegral_congr fun x ↦ ?_
              rw [ENNReal.ofReal_mul (op.heatKernel_pos ht₀_pos z x).le,
                ENNReal.ofReal_mul (op.heatKernel_pos hs.1 x y).le, mul_assoc]
          _ = ∫⁻ x, ENNReal.ofReal (op.heatKernel t₀ z x) *
                  (∫⁻ y, ENNReal.ofReal (op.heatKernel s x y * |a y|) ∂(vol I S)) ∂(vol I S) := by
              rw [← lintegral_lintegral_swap hmeas_prod]
              refine lintegral_congr fun x ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have hmp : AEMeasurable (fun p : ℝ × S ↦ ENNReal.ofReal (op.heatKernel t₀ z p.2) *
            ∫⁻ y, ENNReal.ofReal (op.heatKernel p.1 p.2 y * |a y|) ∂(vol I S))
          ((volume : Measure ℝ).prod (vol I S)) :=
        ((ENNReal.measurable_ofReal.comp
          (hhk_cont.measurable.comp measurable_snd)).aemeasurable).mul
          (((op.heatKernel_measurable.aemeasurable.mul
            ha.norm.comp_snd).ennreal_ofReal).lintegral_prod_right')
      have hmeas_hk : AEMeasurable (fun x : S ↦ ENNReal.ofReal (op.heatKernel t₀ z x)) (vol I S) :=
        (ENNReal.measurable_ofReal.comp hhk_cont.measurable).aemeasurable
      have hpow_eq : ENNReal.ofReal (Real.exp (-lam * t₀)) *
          ENNReal.ofReal (Real.exp (-t₀ * op.decayRate)) =
          ENNReal.ofReal (Real.exp (-(lam + op.decayRate) * T)) ^ (m + 1) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          ← ENNReal.ofReal_pow hq_nn, ← Real.exp_nat_mul]
        congr 2; dsimp only [t₀]; ring
      calc (∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-lam * (t₀ + s))) *
              ∫⁻ y, ENNReal.ofReal (op.heatKernel (t₀ + s) z y * |a y|) ∂(vol I S))
          ≤ ENNReal.ofReal (Real.exp (-lam * t₀)) *
              ∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ x, ENNReal.ofReal (op.heatKernel t₀ z x) *
                (∫⁻ y, ENNReal.ofReal (op.heatKernel s x y * |a y|) ∂(vol I S)) ∂(vol I S) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
            rw [hinner_eq s hs, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hs.1]))) bot_le
        _ = ENNReal.ofReal (Real.exp (-lam * t₀)) *
              ∫⁻ x, ENNReal.ofReal (op.heatKernel t₀ z x) *
                (∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ y, ENNReal.ofReal (op.heatKernel s x y * |a y|)
                  ∂(vol I S)) ∂(vol I S) := by
            rw [lintegral_set_lintegral_swap_left volume (vol I S) (Ioo 0 T)
              (f := fun s x ↦ ENNReal.ofReal (op.heatKernel t₀ z x) *
                ∫⁻ y, ENNReal.ofReal (op.heatKernel s x y * |a y|) ∂(vol I S)) hmp]
            congr 1; exact lintegral_congr fun x ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Real.exp (-lam * t₀)) *
              (ENNReal.ofReal (Real.exp (-t₀ * op.decayRate)) * heatKernelTimeSup op a T) := by
            refine mul_le_mul_of_nonneg_left ?_ bot_le
            calc (∫⁻ x, ENNReal.ofReal (op.heatKernel t₀ z x) *
                    (∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ y, ENNReal.ofReal (op.heatKernel s x y * |a y|)
                      ∂(vol I S)) ∂(vol I S))
                ≤ ∫⁻ x, ENNReal.ofReal (op.heatKernel t₀ z x) * heatKernelTimeSup op a T
                    ∂(vol I S) := by
                  refine lintegral_mono fun x ↦ mul_le_mul_of_nonneg_left ?_ bot_le
                  rw [heatKernelTimeSup_def]
                  exact le_iSup (fun w : S ↦ ∫⁻ s in Ioo (0 : ℝ) T,
                    ∫⁻ y, ENNReal.ofReal (op.heatKernel s w y * |a y|) ∂(vol I S)) x
              _ ≤ ENNReal.ofReal (Real.exp (-t₀ * op.decayRate)) * heatKernelTimeSup op a T := by
                  rw [lintegral_mul_const'' _ hmeas_hk]
                  exact mul_le_mul_of_nonneg_right hhk_lint bot_le
        _ = ENNReal.ofReal (Real.exp (-(lam + op.decayRate) * T)) ^ (m + 1) *
              heatKernelTimeSup op a T := by rw [← mul_assoc, hpow_eq]
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.ofReal_sub 1 hq_nn,
    ENNReal.ofReal_one]

private theorem heatKernelTimeSup_le_resolventSupNorm (op : EllipticHeatKernelOperator I S)
    (a : S → ℝ) {lam T : ℝ} (hlam : 0 ≤ lam) :
    ENNReal.ofReal (Real.exp (-lam * T)) * heatKernelTimeSup op a T ≤
      resolventSupNorm op lam a := by
  rw [heatKernelTimeSup_def, resolventSupNorm_def, ENNReal.mul_iSup]
  refine iSup_le fun z ↦ (le_trans ?_ (le_iSup (resolventApplyNonneg op lam a) z))
  rw [resolventApplyNonneg_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_).trans
    (lintegral_mono_set Ioo_subset_Ioi_self)
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hs.2]))) bot_le

/-- **Proposition 4**: on a closed Riemannian manifold with atomless
volume, an integrable function $a \in L^1(\mathcal{S})$ belongs to the Kato class if and only if
$$\|(-H_c + \lambda)^{-1} |a|\|_\infty \underset{\lambda \to +\infty}{\longrightarrow} 0.$$ -/
theorem isKatoClass_iff_resolventSupNorm_tendsto [NullSingletonClass (TauCeti.riemannianVolume I S)]
    (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    (ha_int : Integrable a (TauCeti.riemannianVolume I S)) :
    IsKatoClass I a ↔ Tendsto (fun lam ↦ resolventSupNorm op lam a) atTop (𝓝 0) := by
  rw [isKatoClass_iff_heatKernelTimeSup_tendsto op ha_int]
  have heps : 0 < op.decayRate := op.decayRate_pos
  let T_of : ℝ → ℝ := fun lam ↦ (lam + op.decayRate)⁻¹
  have hT_tend : Tendsto T_of atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam; exact inv_pos.mpr (by linarith)
  constructor
  · intro hHK
    let c₀ : ℝ≥0∞ := (ENNReal.ofReal (1 - Real.exp (-1)))⁻¹
    have hc₀_ne : c₀ ≠ ⊤ := ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))).ne'
    have hupper : ∀ᶠ lam in atTop,
        resolventSupNorm op lam a ≤ c₀ * heatKernelTimeSup op a (T_of lam) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hT_pos : 0 < T_of lam := inv_pos.mpr (by linarith)
      have hle := resolventSupNorm_le_of_heatKernelTimeSup op ha_int.1.aemeasurable
        (lam := lam) (T := T_of lam) hlam.le hT_pos
      dsimp only [c₀, T_of] at hle ⊢
      have hprod : -(lam + op.decayRate) * (lam + op.decayRate)⁻¹ = -1 := by
        field_simp [(show lam + op.decayRate ≠ 0 by linarith)]
      rwa [hprod] at hle
    have hmaj := ENNReal.Tendsto.const_mul (hHK.comp hT_tend) (Or.inr hc₀_ne); rw [mul_zero] at hmaj
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Filter.Eventually.of_forall fun _ ↦ bot_le) hupper
  · intro hRes
    let lam_of : ℝ → ℝ := fun T ↦ T⁻¹ - op.decayRate
    have hlam_tend : Tendsto lam_of (𝓝[>] 0) atTop :=
      Tendsto.atTop_add tendsto_inv_nhdsGT_zero tendsto_const_nhds
    let c₁ : ℝ≥0∞ := (ENNReal.ofReal (Real.exp (-1)))⁻¹
    have hc₁_ne : c₁ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hupper : ∀ᶠ T in 𝓝[>] (0 : ℝ),
        heatKernelTimeSup op a T ≤ c₁ * resolventSupNorm op (lam_of T) a := by
      filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr heps)] with T hT
      have hT_pos : 0 < T := hT.1
      have hlam_pos : 0 < lam_of T := by
        dsimp only [lam_of]; have h1 := (lt_inv_comm₀ hT_pos heps).mp hT.2; linarith
      have hexp_ge : ENNReal.ofReal (Real.exp (-1)) ≤
          ENNReal.ofReal (Real.exp (-lam_of T * T)) := by
        have hprod : -lam_of T * T = op.decayRate * T - 1 := by
          dsimp only [lam_of]; field_simp [hT_pos.ne']; ring
        rw [hprod]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
      have hmul := (mul_le_mul_of_nonneg_right hexp_ge bot_le).trans
        (heatKernelTimeSup_le_resolventSupNorm op a (T := T) hlam_pos.le)
      calc heatKernelTimeSup op a T
          = c₁ * (ENNReal.ofReal (Real.exp (-1)) * heatKernelTimeSup op a T) := by
            dsimp only [c₁]; rw [← mul_assoc, ENNReal.inv_mul_cancel
              (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top, one_mul]
        _ ≤ c₁ * resolventSupNorm op (lam_of T) a := mul_le_mul_of_nonneg_left hmul bot_le
    have hmaj := ENNReal.Tendsto.const_mul (hRes.comp hlam_tend) (Or.inr hc₁_ne)
    rw [mul_zero] at hmaj
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Filter.Eventually.of_forall fun _ ↦ bot_le) hupper

private noncomputable def energyResolventForm (op : EllipticHeatKernelOperator I S) (lam : ℝ)
    (v₁ v₂ : op.Energy) : ℝ :=
  @inner ℝ op.Energy op.instInnerProductSpace.toInner v₁ v₂ + lam * ⟪op.toL2 v₁, op.toL2 v₂⟫_ℝ

private theorem energyResolventForm_diag (op : EllipticHeatKernelOperator I S) (lam : ℝ)
    (v : op.Energy) : energyResolventForm op lam v v = ‖v‖ ^ 2 + lam * ‖op.toL2 v‖ ^ 2 := by
  dsimp only [energyResolventForm]; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private theorem energyResolventForm_cauchy_schwarz (op : EllipticHeatKernelOperator I S)
    {lam : ℝ} (hlam : 0 ≤ lam) (v₁ v₂ : op.Energy) :
    energyResolventForm op lam v₁ v₂ ^ 2 ≤
      energyResolventForm op lam v₁ v₁ * energyResolventForm op lam v₂ v₂ := by
  have hnn : ∀ v : op.Energy, 0 ≤ energyResolventForm op lam v v := fun v ↦ by
    rw [energyResolventForm_diag]; positivity
  have hlin : ∀ (t : ℝ) (w₁ w₂ : op.Energy),
      energyResolventForm op lam (w₁ + t • w₂) (w₁ + t • w₂) =
        energyResolventForm op lam w₁ w₁ + 2 * t * energyResolventForm op lam w₁ w₂ +
          t ^ 2 * energyResolventForm op lam w₂ w₂ := fun t w₁ w₂ ↦ by
    dsimp only [energyResolventForm]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    rw [real_inner_comm w₂ w₁, real_inner_comm (op.toL2 w₂) (op.toL2 w₁)]; ring
  by_cases h22 : energyResolventForm op lam v₂ v₂ = 0
  · by_contra hne; push Not at hne
    have h12 : energyResolventForm op lam v₁ v₂ ≠ 0 := fun h0 ↦ by simp [h0, h22] at hne
    let t₀ : ℝ := -energyResolventForm op lam v₁ v₁ / (2 * energyResolventForm op lam v₁ v₂)
    have hq1 := hnn (v₁ + (t₀ - 1) • v₂); have hq2 := hnn (v₁ + (t₀ + 1) • v₂)
    rw [hlin, h22] at hq1 hq2
    have hc1 : energyResolventForm op lam v₁ v₁ + 2 * (t₀ - 1) * energyResolventForm op lam v₁ v₂ +
        (t₀ - 1) ^ 2 * 0 = -2 * energyResolventForm op lam v₁ v₂ := by
      dsimp only [t₀]; field_simp [h12]; ring
    have hc2 : energyResolventForm op lam v₁ v₁ + 2 * (t₀ + 1) * energyResolventForm op lam v₁ v₂ +
        (t₀ + 1) ^ 2 * 0 = 2 * energyResolventForm op lam v₁ v₂ := by
      dsimp only [t₀]; field_simp [h12]; ring
    rw [hc1] at hq1; rw [hc2] at hq2; exact h12 (by linarith)
  · have h22_pos : 0 < energyResolventForm op lam v₂ v₂ := lt_of_le_of_ne (hnn v₂) (Ne.symm h22)
    let t₁ : ℝ := -energyResolventForm op lam v₁ v₂ / energyResolventForm op lam v₂ v₂
    have hq := hnn (v₁ + t₁ • v₂); rw [hlin] at hq
    have hmul := mul_le_mul_of_nonneg_right hq h22_pos.le
    have halg : (energyResolventForm op lam v₁ v₁ + 2 * t₁ * energyResolventForm op lam v₁ v₂ +
        t₁ ^ 2 * energyResolventForm op lam v₂ v₂) * energyResolventForm op lam v₂ v₂ =
        energyResolventForm op lam v₁ v₁ * energyResolventForm op lam v₂ v₂ -
          energyResolventForm op lam v₁ v₂ ^ 2 := by dsimp only [t₁]; field_simp [h22]; ring
    linarith

private noncomputable def truncAbs {X : Type*} (a : X → ℝ) (n : ℕ) (x : X) : ℝ := min |a x| (n : ℝ)

private theorem truncAbs_nonneg {X : Type*} (a : X → ℝ) (n : ℕ) (x : X) : 0 ≤ truncAbs a n x :=
  le_min (abs_nonneg _) (Nat.cast_nonneg n)

private theorem truncAbs_le_abs {X : Type*} (a : X → ℝ) (n : ℕ) (x : X) : truncAbs a n x ≤ |a x| :=
  min_le_left _ _

private theorem truncAbs_le_nat {X : Type*} (a : X → ℝ) (n : ℕ) (x : X) :
    truncAbs a n x ≤ (n : ℝ) :=
  min_le_right _ _

private theorem aestronglyMeasurable_truncAbs {a : S → ℝ}
    (ha : AEStronglyMeasurable a (vol I S)) (n : ℕ) :
    AEStronglyMeasurable (truncAbs a n) (vol I S) :=
  (aestronglyMeasurable_abs ha).inf aestronglyMeasurable_const

private theorem lintegral_heatKernel_amgm (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} (ha_meas : AEStronglyMeasurable a (vol I S))
    (u₂ : Lp ℝ 2 (vol I S)) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (op.heatKernel t x y) *
      (ENNReal.ofReal (truncAbs a n x * |u₂ x|) * ENNReal.ofReal (truncAbs a n y * |u₂ y|))
      ∂(vol I S) ∂(vol I S)) ≤
    ∫⁻ z, (∫⁻ y, ENNReal.ofReal (op.heatKernel t z y * |a y|) ∂(vol I S)) *
      ENNReal.ofReal (truncAbs a n z * (u₂ z) ^ 2) ∂(vol I S) := by
  have ha_tr_m := aestronglyMeasurable_truncAbs ha_meas n
  have ha_abs_aem := aemeasurable_abs_of_aestronglyMeasurable ha_meas
  have hpt_amgm : ∀ x y : S, ENNReal.ofReal (op.heatKernel t x y) *
        (ENNReal.ofReal (truncAbs a n x * |u₂ x|) * ENNReal.ofReal (truncAbs a n y * |u₂ y|)) ≤
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (op.heatKernel t y x * |a y|) *
          ENNReal.ofReal (truncAbs a n x * (u₂ x) ^ 2)) +
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (op.heatKernel t x y * |a x|) *
          ENNReal.ofReal (truncAbs a n y * (u₂ y) ^ 2)) := by
    intro x y
    have hhk_nn := (op.heatKernel_pos ht x y).le
    have hax_nn := truncAbs_nonneg a n x; have hay_nn := truncAbs_nonneg a n y
    rw [← ENNReal.ofReal_mul (mul_nonneg hax_nn (abs_nonneg _)), ← ENNReal.ofReal_mul hhk_nn,
      ← ENNReal.ofReal_mul (mul_nonneg (op.heatKernel_pos ht y x).le (abs_nonneg _)),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg hhk_nn (abs_nonneg _)),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (op.heatKernel_pos ht y x).le
          (abs_nonneg _)) (mul_nonneg hax_nn (sq_nonneg _))))
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hhk_nn (abs_nonneg _))
          (mul_nonneg hay_nn (sq_nonneg _))))]
    refine ENNReal.ofReal_le_ofReal ?_; rw [op.heatKernel_symm ht y x]
    have hprod_le : 2 * (|u₂ x| * |u₂ y|) ≤ (u₂ x) ^ 2 + (u₂ y) ^ 2 := by
      have : (|u₂ x| - |u₂ y|) ^ 2 = (u₂ x) ^ 2 + (u₂ y) ^ 2 - 2 * (|u₂ x| * |u₂ y|) := by
        rw [sub_sq, sq_abs, sq_abs]; ring
      linarith [sq_nonneg (|u₂ x| - |u₂ y|)]
    have h1 := mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hax_nn hay_nn)
    have h2 := mul_le_mul_of_nonneg_right (truncAbs_le_abs a n y)
      (mul_nonneg hax_nn (sq_nonneg (u₂ x)))
    have h3 := mul_le_mul_of_nonneg_right (truncAbs_le_abs a n x)
      (mul_nonneg hay_nn (sq_nonneg (u₂ y)))
    have hmain : truncAbs a n x * |u₂ x| * (truncAbs a n y * |u₂ y|) ≤
        (1 / 2) * (|a y| * (truncAbs a n x * (u₂ x) ^ 2)) +
        (1 / 2) * (|a x| * (truncAbs a n y * (u₂ y) ^ 2)) := by linarith
    calc op.heatKernel t x y * (truncAbs a n x * |u₂ x| * (truncAbs a n y * |u₂ y|))
        ≤ op.heatKernel t x y * ((1 / 2) * (|a y| * (truncAbs a n x * (u₂ x) ^ 2)) +
            (1 / 2) * (|a x| * (truncAbs a n y * (u₂ y) ^ 2))) :=
          mul_le_mul_of_nonneg_left hmain hhk_nn
      _ = 1 / 2 * (op.heatKernel t x y * |a y| * (truncAbs a n x * (u₂ x) ^ 2)) +
          1 / 2 * (op.heatKernel t x y * |a x| * (truncAbs a n y * (u₂ y) ^ 2)) := by ring
  have hmeas_termB : AEMeasurable (fun p : S × S ↦ ENNReal.ofReal (1 / 2) *
        (ENNReal.ofReal (op.heatKernel t p.1 p.2 * |a p.1|) *
          ENNReal.ofReal (truncAbs a n p.2 * (u₂ p.2) ^ 2))) ((vol I S).prod (vol I S)) :=
    ((((op.heatKernel_measurable.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable.mul
      ha_abs_aem.comp_fst).ennreal_ofReal).mul
      ((ha_tr_m.mul ((Lp.aestronglyMeasurable u₂).pow 2)).aemeasurable.comp_snd
        ).ennreal_ofReal).const_mul _
  have hmy_inner : ∀ x : S, AEMeasurable
      (fun y : S ↦ ENNReal.ofReal (op.heatKernel t y x * |a y|)) (vol I S) := fun x ↦
    ((op.heatKernel_measurable.comp
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)).aemeasurable.mul
      ha_abs_aem).ennreal_ofReal
  calc (∫⁻ x, ∫⁻ y, ENNReal.ofReal (op.heatKernel t x y) *
          (ENNReal.ofReal (truncAbs a n x * |u₂ x|) * ENNReal.ofReal (truncAbs a n y * |u₂ y|))
          ∂(vol I S) ∂(vol I S))
      ≤ ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (op.heatKernel t y x * |a y|) *
              ENNReal.ofReal (truncAbs a n x * (u₂ x) ^ 2)) +
          ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (op.heatKernel t x y * |a x|) *
              ENNReal.ofReal (truncAbs a n y * (u₂ y) ^ 2))) ∂(vol I S) ∂(vol I S) :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt_amgm x y
    _ = (∫⁻ x, ∫⁻ y, ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (op.heatKernel t y x * |a y|) *
              ENNReal.ofReal (truncAbs a n x * (u₂ x) ^ 2)) ∂(vol I S) ∂(vol I S)) +
        (∫⁻ x, ∫⁻ y, ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (op.heatKernel t x y * |a x|) *
              ENNReal.ofReal (truncAbs a n y * (u₂ y) ^ 2)) ∂(vol I S) ∂(vol I S)) := by
        rw [← lintegral_add_right' _ hmeas_termB.lintegral_prod_right']
        refine lintegral_congr fun x ↦ lintegral_add_right' _ ?_
        exact (((op.heatKernel_measurable.comp
          ((measurable_const.prodMk measurable_const).prodMk measurable_id)).aemeasurable.mul
          aemeasurable_const).ennreal_ofReal.mul
          (ha_tr_m.mul ((Lp.aestronglyMeasurable u₂).pow 2)
            ).aemeasurable.ennreal_ofReal).const_mul _
    _ = (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)) *
          ∫⁻ z, (∫⁻ y, ENNReal.ofReal (op.heatKernel t z y * |a y|) ∂(vol I S)) *
            ENNReal.ofReal (truncAbs a n z * (u₂ z) ^ 2) ∂(vol I S) := by
        have hpull : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal (op.heatKernel t y x * |a y|) *
              ENNReal.ofReal (truncAbs a n x * (u₂ x) ^ 2)) ∂(vol I S) ∂(vol I S)) =
            ENNReal.ofReal (1 / 2) * ∫⁻ x, (∫⁻ y, ENNReal.ofReal (op.heatKernel t x y * |a y|)
              ∂(vol I S)) * ENNReal.ofReal (truncAbs a n x * (u₂ x) ^ 2) ∂(vol I S) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; refine lintegral_congr fun x ↦ ?_
          rw [lintegral_mul_const'' _ (hmy_inner x)]
          congr 1; exact lintegral_congr fun y ↦ by rw [op.heatKernel_symm ht y x]
        rw [lintegral_lintegral_swap
          (f := fun x y ↦ ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal (op.heatKernel t x y * |a x|) *
              ENNReal.ofReal (truncAbs a n y * (u₂ y) ^ 2))) hmeas_termB,
          ← two_mul, hpull, ← mul_assoc, two_mul]
    _ = ∫⁻ z, (∫⁻ y, ENNReal.ofReal (op.heatKernel t z y * |a y|) ∂(vol I S)) *
          ENNReal.ofReal (truncAbs a n z * (u₂ z) ^ 2) ∂(vol I S) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul]

/-- **Proposition 5**: every Kato potential $a$ on a closed
Riemannian manifold with atomless volume is infinitesimally form-bounded with respect to $-H_c$:
for every $\eta > 0$ there exists $m_\eta > 0$ such that for all $u \in \mathscr{E}$,
$$\int_{\mathcal{S}} |a(x)| u(x)^2\,\mathrm{d}x \le
  \eta \|u\|_{\mathscr{E}}^2 + m_\eta \|u\|_{L^2}^2.$$ -/
theorem kato_form_bound [NullSingletonClass (TauCeti.riemannianVolume I S)]
    (op : EllipticHeatKernelOperator I S) {a : S → ℝ} (ha : IsKatoClass I a)
    {η : ℝ} (hη : 0 < η) :
    ∃ m > 0, ∀ u : op.Energy,
      Integrable (fun x ↦ |a x| * (op.toL2 u x) ^ 2) (TauCeti.riemannianVolume I S) ∧
        ∫ x, |a x| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) ≤
          η * ‖u‖ ^ 2 + m * ‖op.toL2 u‖ ^ 2 := by
  have ha_int : Integrable a (vol I S) := integrable_of_isKatoClass ha
  have ha_abs_aem := aemeasurable_abs_of_aestronglyMeasurable ha_int.1
  have hev : ∀ᶠ lam in atTop, resolventSupNorm op lam a < ENNReal.ofReal η :=
    ((isKatoClass_iff_resolventSupNorm_tendsto op ha_int).mp ha).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨lam, hlam_pos, hres_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and hev).exists
  have hres_le : resolventSupNorm op lam a ≤ ENNReal.ofReal η := hres_lt.le
  refine ⟨η * lam, mul_pos hη hlam_pos, fun u ↦ ?_⟩
  let u₂ : Lp ℝ 2 (vol I S) := op.toL2 u
  have hu₂_sq : Integrable (fun x ↦ (u₂ x) ^ 2) (vol I S) := (Lp.memLp u₂).integrable_sq
  have hint_tr : ∀ n : ℕ, Integrable (fun x ↦ truncAbs a n x * (u₂ x) ^ 2) (vol I S) := fun n ↦
    (hu₂_sq.const_mul (n : ℝ)).mono'
      ((aestronglyMeasurable_truncAbs ha_int.1 n).mul ((Lp.aestronglyMeasurable u₂).pow 2))
      (ae_of_all _ fun x ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_sq, abs_of_nonneg (truncAbs_nonneg a n x)]
        exact mul_le_mul_of_nonneg_right (truncAbs_le_nat a n x) (sq_nonneg (u₂ x)))
  have ha_trunc_bound : ∀ n : ℕ, ∫ x, truncAbs a n x * (u₂ x) ^ 2 ∂(vol I S) ≤
        η * ‖u‖ ^ 2 + (η * lam) * ‖u₂‖ ^ 2 := by
    intro n
    have ha_tr_m := aestronglyMeasurable_truncAbs ha_int.1 n
    have hmem_fn : MemLp (fun x ↦ truncAbs a n x * u₂ x) 2 (vol I S) :=
      ((Lp.memLp u₂).norm.const_mul (n : ℝ)).mono' (ha_tr_m.mul (Lp.aestronglyMeasurable u₂))
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (truncAbs_nonneg a n x)]
          exact mul_le_mul_of_nonneg_right (truncAbs_le_nat a n x) (abs_nonneg _))
    have hmem_fn_pos : MemLp (fun x ↦ truncAbs a n x * |u₂ x|) 2 (vol I S) :=
      ((Lp.memLp u₂).norm.const_mul (n : ℝ)).mono'
        (ha_tr_m.mul (Lp.aestronglyMeasurable u₂).norm)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_abs,
            abs_of_nonneg (truncAbs_nonneg a n x)]
          exact mul_le_mul_of_nonneg_right (truncAbs_le_nat a n x) (abs_nonneg _))
    let Fn : Lp ℝ 2 (vol I S) := hmem_fn.toLp _; let Fn_pos : Lp ℝ 2 (vol I S) := hmem_fn_pos.toLp _
    let wn : op.Energy := op.resolvent lam hlam_pos.le Fn
    let wn_pos : op.Energy := op.resolvent lam hlam_pos.le Fn_pos
    have hwn_abs_le : ∀ᵐ x ∂(vol I S), |(op.toL2 wn : S → ℝ) x| ≤ (op.toL2 wn_pos : S → ℝ) x := by
      have hdiff1 : ∀ᵐ x ∂(vol I S), 0 ≤ (Fn_pos - Fn : Lp ℝ 2 _) x := by
        filter_upwards [Lp.coeFn_sub Fn_pos Fn, hmem_fn.coeFn_toLp, hmem_fn_pos.coeFn_toLp] with
          x hsub h1 h2
        rw [hsub, Pi.sub_apply, h2, h1, ← mul_sub]
        exact mul_nonneg (truncAbs_nonneg a n x) (sub_nonneg.mpr (le_abs_self _))
      have hdiff2 : ∀ᵐ x ∂(vol I S), 0 ≤ (Fn_pos + Fn : Lp ℝ 2 _) x := by
        filter_upwards [Lp.coeFn_add Fn_pos Fn, hmem_fn.coeFn_toLp, hmem_fn_pos.coeFn_toLp] with
          x hadd h1 h2
        rw [hadd, Pi.add_apply, h2, h1, ← mul_add]
        exact mul_nonneg (truncAbs_nonneg a n x) (by linarith [neg_le_abs (u₂ x)])
      filter_upwards [op.resolvent_nonneg_ae lam hlam_pos.le (Fn_pos - Fn) hdiff1,
        op.resolvent_nonneg_ae lam hlam_pos.le (Fn_pos + Fn) hdiff2,
        Lp.coeFn_sub (op.toL2 wn_pos) (op.toL2 wn),
        Lp.coeFn_add (op.toL2 wn_pos) (op.toL2 wn)] with x h1 h2 hsub hadd
      have hlin1 : op.toL2 (op.resolvent lam hlam_pos.le (Fn_pos - Fn)) =
          op.toL2 wn_pos - op.toL2 wn := by dsimp only [wn, wn_pos]; rw [map_sub, map_sub]
      have hlin2 : op.toL2 (op.resolvent lam hlam_pos.le (Fn_pos + Fn)) =
          op.toL2 wn_pos + op.toL2 wn := by dsimp only [wn, wn_pos]; rw [map_add, map_add]
      rw [hlin1, hsub, Pi.sub_apply] at h1; rw [hlin2, hadd, Pi.add_apply] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hB_wn : ∀ v : op.Energy, energyResolventForm op lam wn v =
        ∫ x, (op.toL2 v : S → ℝ) x * (truncAbs a n x * u₂ x) ∂(vol I S) := fun v ↦ by
      dsimp only [energyResolventForm, wn]
      rw [op.resolvent_inner_eq lam hlam_pos.le Fn v, L2.inner_def]
      refine integral_congr_ae ?_; filter_upwards [hmem_fn.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]
    have hB_wn_u : energyResolventForm op lam wn u =
        ∫ x, truncAbs a n x * (u₂ x) ^ 2 ∂(vol I S) := by
      rw [hB_wn u]; exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [u₂]; ring)
    have hB_wn_le_pos : energyResolventForm op lam wn wn ≤
        ∫ x, (op.toL2 wn_pos : S → ℝ) x * (truncAbs a n x * |u₂ x|) ∂(vol I S) := by
      rw [hB_wn wn]
      refine integral_mono_ae ((Lp.memLp (op.toL2 wn)).integrable_mul hmem_fn)
        ((Lp.memLp (op.toL2 wn_pos)).integrable_mul hmem_fn_pos) ?_
      filter_upwards [hwn_abs_le] with x hx
      calc (op.toL2 wn : S → ℝ) x * (truncAbs a n x * u₂ x)
          ≤ |(op.toL2 wn : S → ℝ) x * (truncAbs a n x * u₂ x)| := le_abs_self _
        _ = |(op.toL2 wn : S → ℝ) x| * (truncAbs a n x * |u₂ x|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (truncAbs_nonneg a n x)]
        _ ≤ (op.toL2 wn_pos : S → ℝ) x * (truncAbs a n x * |u₂ x|) :=
            mul_le_mul_of_nonneg_right hx (mul_nonneg (truncAbs_nonneg a n x) (abs_nonneg _))
    have hpos_nonneg : ∀ᵐ x ∂(vol I S), 0 ≤ Fn_pos x := by
      filter_upwards [hmem_fn_pos.coeFn_toLp] with x hx
      rw [hx]; exact mul_nonneg (truncAbs_nonneg a n x) (abs_nonneg _)
    have hwn_pos_nonneg := op.resolvent_nonneg_ae lam hlam_pos.le Fn_pos hpos_nonneg
    have hmp1 : AEMeasurable (fun p : S × ℝ ↦ (ENNReal.ofReal (Real.exp (-lam * p.2)) *
          ∫⁻ y, ENNReal.ofReal (op.heatKernel p.2 p.1 y) *
            ENNReal.ofReal (truncAbs a n y * |u₂ y|) ∂(vol I S)) *
          ENNReal.ofReal (truncAbs a n p.1 * |u₂ p.1|)) ((vol I S).prod volume) := by
      have h1 : Measurable (fun p : S × ℝ ↦ ENNReal.ofReal (Real.exp (-lam * p.2))) :=
        ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_const.mul measurable_snd))
      have hhk3 : Measurable (fun q : (S × ℝ) × S ↦ op.heatKernel q.1.2 q.1.1 q.2) :=
        op.heatKernel_measurable.comp (((measurable_snd.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
      have h2 : AEMeasurable (fun p : S × ℝ ↦ ∫⁻ y, ENNReal.ofReal (op.heatKernel p.2 p.1 y) *
            ENNReal.ofReal (truncAbs a n y * |u₂ y|) ∂(vol I S)) ((vol I S).prod volume) :=
        ((hhk3.aemeasurable.ennreal_ofReal).mul
          ((hmem_fn_pos.aestronglyMeasurable.aemeasurable).comp_snd).ennreal_ofReal
          ).lintegral_prod_right'
      exact (h1.aemeasurable.mul h2).mul
        (hmem_fn_pos.aestronglyMeasurable.aemeasurable.ennreal_ofReal).comp_fst
    have hmp2 : AEMeasurable (fun p : ℝ × S ↦ (ENNReal.ofReal (Real.exp (-lam * p.1)) *
          ∫⁻ y, ENNReal.ofReal (op.heatKernel p.1 p.2 y * |a y|) ∂(vol I S)) *
          ENNReal.ofReal (truncAbs a n p.2 * (u₂ p.2) ^ 2))
        ((volume : Measure ℝ).prod (vol I S)) := (((ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul measurable_fst))).aemeasurable).mul
        (((op.heatKernel_measurable.aemeasurable.mul
          ha_abs_aem.comp_snd).ennreal_ofReal).lintegral_prod_right')).mul
        ((ha_tr_m.mul ((Lp.aestronglyMeasurable u₂).pow 2)).aemeasurable.ennreal_ofReal).comp_snd
    have hquad_enn : ENNReal.ofReal
        (∫ x, (op.toL2 wn_pos : S → ℝ) x * (truncAbs a n x * |u₂ x|) ∂(vol I S)) ≤
        ENNReal.ofReal η * ENNReal.ofReal (∫ x, truncAbs a n x * (u₂ x) ^ 2 ∂(vol I S)) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (f := fun x ↦ (op.toL2 wn_pos : S → ℝ) x * (truncAbs a n x * |u₂ x|))
        ((Lp.memLp (op.toL2 wn_pos)).integrable_mul hmem_fn_pos)
        (by filter_upwards [hwn_pos_nonneg] with x hx
            exact mul_nonneg hx (mul_nonneg (truncAbs_nonneg a n x) (abs_nonneg _)))]
      calc (∫⁻ x, ENNReal.ofReal ((op.toL2 wn_pos : S → ℝ) x * (truncAbs a n x * |u₂ x|))
              ∂(vol I S))
          = ∫⁻ x, ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal (Real.exp (-lam * t)) *
                ∫⁻ y, ENNReal.ofReal (op.heatKernel t x y) *
                  ENNReal.ofReal (truncAbs a n y * |u₂ y|) ∂(vol I S)) *
              ENNReal.ofReal (truncAbs a n x * |u₂ x|) ∂volume ∂(vol I S) := by
            refine lintegral_congr_ae ?_
            filter_upwards [op.resolvent_ae_eq_lintegral lam hlam_pos.le Fn_pos hpos_nonneg,
              hwn_pos_nonneg] with x hrep hnn
            rw [ENNReal.ofReal_mul hnn, hrep, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
            refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
            congr 1; congr 1; refine lintegral_congr_ae ?_
            filter_upwards [hmem_fn_pos.coeFn_toLp] with y hy; rw [hy]
        _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) *
              (∫⁻ x, ∫⁻ y, ENNReal.ofReal (op.heatKernel t x y) *
                (ENNReal.ofReal (truncAbs a n x * |u₂ x|) *
                  ENNReal.ofReal (truncAbs a n y * |u₂ y|))
                ∂(vol I S) ∂(vol I S)) ∂volume := by
            rw [lintegral_lintegral_set_swap_right (vol I S) volume (Ioi 0) _ hmp1]
            refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_congr fun x ↦ ?_
            rw [mul_assoc]; refine congr_arg (ENNReal.ofReal (Real.exp (-lam * t)) * ·) ?_
            rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_congr fun y ↦ by ring
        _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) *
              (∫⁻ z, (∫⁻ y, ENNReal.ofReal (op.heatKernel t z y * |a y|) ∂(vol I S)) *
                ENNReal.ofReal (truncAbs a n z * (u₂ z) ^ 2) ∂(vol I S)) ∂volume :=
            setLIntegral_mono' measurableSet_Ioi fun t ht ↦
              mul_le_mul_of_nonneg_left (lintegral_heatKernel_amgm op ha_int.1 u₂ n ht) bot_le
        _ = ∫⁻ z, resolventApplyNonneg op lam a z *
              ENNReal.ofReal (truncAbs a n z * (u₂ z) ^ 2) ∂(vol I S) := by
            have hrw : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) *
                (∫⁻ z, (∫⁻ y, ENNReal.ofReal (op.heatKernel t z y * |a y|) ∂(vol I S)) *
                  ENNReal.ofReal (truncAbs a n z * (u₂ z) ^ 2) ∂(vol I S)) ∂volume) =
                ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, (ENNReal.ofReal (Real.exp (-lam * t)) *
                  ∫⁻ y, ENNReal.ofReal (op.heatKernel t z y * |a y|) ∂(vol I S)) *
                  ENNReal.ofReal (truncAbs a n z * (u₂ z) ^ 2) ∂(vol I S) ∂volume :=
              setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
                rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                exact lintegral_congr fun z ↦ by ring
            rw [hrw, lintegral_set_lintegral_swap_left volume (vol I S) (Ioi 0) _ hmp2]
            refine lintegral_congr fun z ↦ ?_
            have hmt : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-lam * t)) *
                  ∫⁻ y, ENNReal.ofReal (op.heatKernel t z y * |a y|) ∂(vol I S)) volume :=
              ((ENNReal.measurable_ofReal.comp
                (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aemeasurable).mul
                ((aemeasurable_heatKernel_mul op z ha_int.1.aemeasurable).lintegral_prod_right')
            rw [lintegral_mul_const'' _ hmt.restrict, ← resolventApplyNonneg_def]
        _ ≤ ENNReal.ofReal η * ENNReal.ofReal (∫ x, truncAbs a n x * (u₂ x) ^ 2 ∂(vol I S)) := by
            refine (lintegral_mono fun z ↦ mul_le_mul_of_nonneg_right
              ((le_iSup (resolventApplyNonneg op lam a) z).trans
                ((resolventSupNorm_def op lam a).symm ▸ hres_le)) bot_le).trans ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine mul_le_mul_of_nonneg_left (le_of_eq ?_) bot_le
            exact (ofReal_integral_eq_lintegral_ofReal (hint_tr n)
              (ae_of_all _ fun x ↦ mul_nonneg (truncAbs_nonneg a n x) (sq_nonneg _))).symm
    have htr_nn : 0 ≤ ∫ x, truncAbs a n x * (u₂ x) ^ 2 ∂(vol I S) :=
      integral_nonneg fun x ↦ mul_nonneg (truncAbs_nonneg a n x) (sq_nonneg _)
    rw [← ENNReal.ofReal_mul hη.le] at hquad_enn
    have hB_wn_wn_le := hB_wn_le_pos.trans
      ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hη.le htr_nn)).mp hquad_enn)
    rcases eq_or_lt_of_le htr_nn with hzero | hpos; · rw [← hzero]; positivity
    · have hcs := energyResolventForm_cauchy_schwarz op hlam_pos.le wn u; rw [hB_wn_u] at hcs
      have hsq_le := hcs.trans
        (mul_le_mul_of_nonneg_right hB_wn_wn_le (by rw [energyResolventForm_diag]; positivity))
      have hdiv : ∫ x, truncAbs a n x * (u₂ x) ^ 2 ∂(vol I S) ≤
          η * energyResolventForm op lam u u := by nlinarith
      rw [energyResolventForm_diag] at hdiv; linarith
  have hsup_eq : ∀ x : S, ENNReal.ofReal (|a x| * (u₂ x) ^ 2) =
      ⨆ n : ℕ, ENNReal.ofReal (truncAbs a n x * (u₂ x) ^ 2) := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt |a x|
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (truncAbs_le_abs a n x) (sq_nonneg _)))
    refine le_trans ?_ (le_iSup (fun n : ℕ ↦ ENNReal.ofReal (truncAbs a n x * (u₂ x) ^ 2)) N)
    dsimp only [truncAbs]; rw [min_eq_left hN.le]
  have hmeas_seq : ∀ n : ℕ,
      AEMeasurable (fun x ↦ ENNReal.ofReal (truncAbs a n x * (u₂ x) ^ 2)) (vol I S) := fun n ↦
    ((aestronglyMeasurable_truncAbs ha_int.1 n).mul
      ((Lp.aestronglyMeasurable u₂).pow 2)).aemeasurable.ennreal_ofReal
  have hmono_seq : ∀ᵐ x ∂(vol I S),
      Monotone (fun n : ℕ ↦ ENNReal.ofReal (truncAbs a n x * (u₂ x) ^ 2)) :=
    ae_of_all _ fun x m n hmn ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hmn)) (sq_nonneg _))
  have hn_nn : ∀ n x, 0 ≤ truncAbs a n x * (u₂ x) ^ 2 :=
    fun n x ↦ mul_nonneg (truncAbs_nonneg a n x) (sq_nonneg _)
  have hlim_lint : (∫⁻ x, ENNReal.ofReal (|a x| * (u₂ x) ^ 2) ∂(vol I S)) ≤
      ENNReal.ofReal (η * ‖u‖ ^ 2 + (η * lam) * ‖u₂‖ ^ 2) := by
    simp_rw [hsup_eq]; rw [lintegral_iSup' hmeas_seq hmono_seq]
    exact iSup_le fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_tr n) (ae_of_all _ (hn_nn n))]
      exact ENNReal.ofReal_le_ofReal (ha_trunc_bound n)
  have ha_nn : ∀ x, 0 ≤ |a x| * (u₂ x) ^ 2 := fun x ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hint_full : Integrable (fun x ↦ |a x| * (u₂ x) ^ 2) (vol I S) :=
    ⟨(aestronglyMeasurable_abs ha_int.1).mul ((Lp.aestronglyMeasurable u₂).pow 2), by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ ha_nn)]
      exact lt_of_le_of_lt hlim_lint ENNReal.ofReal_lt_top⟩
  refine ⟨hint_full, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_full (ae_of_all _ ha_nn)] at hlim_lint
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlim_lint

end HeatKernelAndResolvent
section ClosedRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IB : ModelWithCorners ℝ E H} [IB.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold IB ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ E (fun x : M ↦ TangentSpace IB x)]
  [IsRiemannianManifold IB M]
/-- Atom-freeness of `TauCeti.riemannianVolume` on compact boundaryless manifolds ($\dim \ge 1$). -/
theorem noAtoms_riemannianVolume (hdim : 1 ≤ Module.finrank ℝ E) :
    NullSingletonClass (TauCeti.riemannianVolume IB M) := by
  obtain ⟨C, _, hball⟩ := TauCeti.Manifold.riemannianVolume_ball_le_mul_pow (I := IB) (M := M) hdim
  refine noAtoms_riemannianVolume_of_ball_bound (C := C)
    (by exact_mod_cast hdim : (0 : ℝ) < Module.finrank ℝ E) fun x r hr ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), Real.rpow_natCast]
  exact ENNReal.ofReal_le_ofReal (hball x r hr)
/-- **$L^p(\mathcal{S}) \subseteq \mathrm{Kato}$ on closed Riemannian surfaces**
(`main.tex:611`). -/
theorem isKatoClass_of_memLp (hdim : Module.finrank ℝ E = 2)
    {p : ℝ≥0∞} (hp : 1 < p) {a : M → ℝ} (ha : MemLp a p (TauCeti.riemannianVolume IB M)) :
    IsKatoClass IB a := by
  obtain ⟨C, hC, hball⟩ := TauCeti.Manifold.riemannianVolume_ball_le_mul_pow (I := IB) (M := M)
    (by omega : 1 ≤ Module.finrank ℝ E)
  refine isKatoClass_of_memLp_of_ball_bound hC (fun x r hr ↦ ?_) hp ha
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hb := hball x r hr; rw [hdim] at hb; exact ENNReal.ofReal_le_ofReal hb
/-- **Proposition 5 for $L^p$ potentials ($p > 1$)** on surfaces. -/
theorem kato_form_bound_of_memLp (hdim : Module.finrank ℝ E = 2)
    (op : EllipticHeatKernelOperator IB M) {p : ℝ≥0∞} (hp : 1 < p)
    {a : M → ℝ} (ha : MemLp a p (TauCeti.riemannianVolume IB M))
    {η : ℝ} (hη : 0 < η) :
    ∃ m > 0, ∀ u : op.Energy,
      Integrable (fun x ↦ |a x| * (op.toL2 u x) ^ 2) (TauCeti.riemannianVolume IB M) ∧
        ∫ x, |a x| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume IB M) ≤
          η * ‖u‖ ^ 2 + m * ‖op.toL2 u‖ ^ 2 := by
  have := noAtoms_riemannianVolume (IB := IB) (M := M) (by omega : 1 ≤ Module.finrank ℝ E)
  exact kato_form_bound op (isKatoClass_of_memLp hdim hp ha) hη
end ClosedRiemannian
end Papers.arxiv_2202_09628
