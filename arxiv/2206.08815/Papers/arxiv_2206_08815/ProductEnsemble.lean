module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.FiniteN
public import Papers.arxiv_2206_08815.LaplaceEngine
public import Papers.arxiv_2206_08815.MeijerG
public import Papers.arxiv_2206_08815.SpecialAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Product of Ginibre Matrices: Moments, Origin Scaling, and Small-$\mathcal{T}$ Asymptotics
Formalizes under standard Lean axioms (`ABEv2.tex` Sec. 1.3, 4.2, Prop. A.2) `productPotential`,
$m = 1$ reduction, `productLimProfile`, finite-$N$ moments, Prop. 1.5, and small-$\mathcal{T}$. -/

public section
noncomputable section
namespace Papers.arxiv_2206_08815

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

/-! ### 1. Product ensemble potential, `m = 1` Ginibre reduction, and limiting profile -/

/-- Extended-real radial potential of the product of $m$ Ginibre matrices (`\eqref{Q products}`). -/
def productPotential (β : ℝ) (m N : ℕ) (r : ℝ) : EReal := if r = 0 then 0 else
  Real.toEReal (-(1 / (N : ℝ)) * Real.log (productMeijerWeight m ((β * (N : ℝ) / 2) ^ m * r ^ 2)))
theorem productPotential_def (β : ℝ) (m N : ℕ) (r : ℝ) : productPotential β m N r = if r = 0 then 0
    else Real.toEReal (-(1 / (N : ℝ)) *
      Real.log (productMeijerWeight m ((β * (N : ℝ) / 2) ^ m * r ^ 2))) := by rfl

/-- At `m = 1`, `productPotential β 1 N` reduces to `ginibrePotential β` (`\eqref{MeijG 1001}`). -/
theorem productPotential_one_eq_ginibre {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) :
    productPotential β 1 N = ginibrePotential β := by
  ext r; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; by_cases hr : r = 0
  · subst hr; simp [productPotential_def, ginibrePotential_def, ginibreRadialProfile_def]
  · rw [productPotential_def, ite_eq_right hr, ginibrePotential_def, ginibreRadialProfile_def,
      productMeijerWeight_one (mul_pos (by positivity) (sq_pos_of_ne_zero hr)), pow_one,
      Real.log_exp]; congr 1; field_simp [hN_pos.ne']

/-- At `m = 1`, `productPotential β 1` satisfies `IsSuitablePotential` for `β > 0`. -/
theorem isSuitablePotential_product_one {β : ℝ} (hβ : 0 < β) :
    IsSuitablePotential β (productPotential β 1) (ginibreRadialProfile β) := by
  obtain ⟨R, f, hR, hm, hc, ht, hg, hi, hc2, hl, hlN, h01, hu⟩ :=
    (isSuitablePotential_iff _ _ _).mp (isSuitablePotential_ginibre hβ)
  have he N (hN : 1 ≤ N) := productPotential_one_eq_ginibre hβ hN
  exact (isSuitablePotential_iff _ _ _).mpr ⟨R, f, hR, fun N hN ↦ he N hN ▸ hm N hN,
    fun N hN r hr ↦ he N hN ▸ hc N hN r hr, fun N hN r hr hge ↦ he N hN ▸ ht N hN r hr hge, hg,
    fun N hN ↦ (hi N hN).congr_fun (fun _ _ ↦ by dsimp only; rw [he N hN]) measurableSet_Ioo,
    hc2, hl, hlN, h01, hu⟩

/-- Limiting macroscopic radial profile $g^{(m)}(r) = \frac{\beta m}{2} r^{2/m}$. -/
def productLimProfile (β : ℝ) (m : ℕ) (r : ℝ) : ℝ := β * (m : ℝ) / 2 * r ^ (2 / (m : ℝ))
theorem productLimProfile_def (β : ℝ) (m : ℕ) (r : ℝ) :
    productLimProfile β m r = β * (m : ℝ) / 2 * r ^ (2 / (m : ℝ)) := by rfl

private lemma deriv_productLimProfile {β : ℝ} {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    deriv (productLimProfile β m) r = β * r ^ (2 / (m : ℝ) - 1) :=
  ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul (β * (m : ℝ) / 2)).congr_deriv
    (by have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [this]) |>.deriv
private lemma radialLaplacian_productLimProfile_eq {β : ℝ} {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : 0 < r) : radialLaplacian (productLimProfile β m) r = β / (2 * (m : ℝ)) *
      r ^ (2 / (m : ℝ) - 2) := by
  have hd2 := ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul β).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ ↦ deriv_productLimProfile hm)
  rw [radialLaplacian_def, hd2.deriv, deriv_productLimProfile hm hr, mul_div_assoc,
    ← Real.rpow_sub_one hr.ne' _, show 2 / (m : ℝ) - 1 - 1 = 2 / (m : ℝ) - 2 by ring]
  field_simp [(Nat.cast_pos.mpr hm).ne']; ring

/-- Macroscopic radial Laplacian identity (`\eqref{products macro density}`) for $\beta \ne 0$. -/
theorem radialLaplacian_productLimProfile {β : ℝ} (hβ : β ≠ 0) {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : 0 < r) : 2 / β * radialLaplacian (productLimProfile β m) r =
      (1 / (m : ℝ)) * r ^ (2 / (m : ℝ) - 2) := by
  rw [radialLaplacian_productLimProfile_eq hm hr]; field_simp [hβ]

/-- `productLimProfile β m` satisfies `IsSuitablePotential` for `β > 0` and `m ≥ 1`. -/
theorem isSuitablePotential_productLim {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 1 ≤ m) :
    IsSuitablePotential β (fun _ r ↦ (productLimProfile β m r : EReal))
      (productLimProfile β m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcont : Continuous (productLimProfile β m) :=
    continuous_const.mul (Real.continuous_rpow_const (by positivity))
  refine IsSuitablePotential.of_stationary ⊤ (EReal.coe_lt_top 1)
    (measurable_coe_real_ereal.comp hcont.measurable) (fun _ _ _ ↦ rfl)
    (fun r _ hge ↦ absurd hge (not_le.mpr (EReal.coe_lt_top r))) ?_ (fun N _ ↦ ?_) ?_
    (fun r hr _ ↦ by rw [radialLaplacian_productLimProfile_eq hm hr]; positivity) ?_
    (by rw [deriv_productLimProfile hm zero_lt_one, Real.one_rpow, mul_one])
  · intro _; have hinv : Tendsto (fun r : ℝ ↦ r ^ (2 / (m : ℝ)) / Real.log r) atTop atTop :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (isLittleO_log_rpow_atTop
        (by positivity : 0 < 2 / (m : ℝ))).tendsto_div_nhds_zero ((eventually_gt_atTop 1).mono
          fun r hr ↦ div_pos (Real.log_pos hr) (Real.rpow_pos_of_pos (zero_lt_one.trans hr)
            _))).inv_tendsto_nhdsGT_zero.congr fun _ ↦ by simp only [Pi.inv_apply, inv_div]
    exact (hinv.const_mul_atTop (by positivity : 0 < β * (m : ℝ) / 2)).congr fun r ↦ by
      dsimp only [productLimProfile]; ring
  · have hc_rad : Continuous fun r : ℝ ↦ r * Real.exp (-(N : ℝ) * productLimProfile β m r) :=
      continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul hcont))
    exact (hc_rad.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun r _ ↦ by
      rw [radialWeight_coe (g := fun r ↦ (productLimProfile β m r : EReal)) rfl]) measurableSet_Ioo
  · rw [show {r : ℝ | 0 < r ∧ (r : EReal) < ⊤} = Ioi 0 from Set.ext fun _ ↦ by simp]
    exact contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun _ hr ↦ hr.ne')
  · have ht : Tendsto (fun r : ℝ ↦ β * r ^ (2 / (m : ℝ))) (𝓝[>] 0) (𝓝 (β * (0 : ℝ) ^
        (2 / (m : ℝ)))) := tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul
      (Real.continuous_rpow_const (by positivity))).continuousAt.tendsto
    rw [Real.zero_rpow (by positivity), mul_zero] at ht
    exact ht.congr' (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ by
      dsimp only; rw [deriv_productLimProfile hm hr, mul_left_comm, mul_comm r,
        ← Real.rpow_add_one hr.ne', sub_add_cancel])

/-- Bulk number-variance limit for `productLimProfile` ($\beta = 2$, $m \ge 1$, $a \in (0, 1)$). -/
theorem tendsto_productLim_complexNumberVariance_bulk {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) : Tendsto (fun N : ℕ ↦ 2 / Real.sqrt ((N : ℝ) *
      ((1 / (m : ℝ)) * a ^ (2 / (m : ℝ) - 2))) * complexNumberVariance N
      (fun r ↦ (productLimProfile 2 m r : EReal)) a) atTop (𝓝 (2 * a / Real.sqrt Real.pi)) :=
  let hs := isSuitablePotential_productLim two_pos hm
  (tendsto_momentVarianceSum_bulk (d := 1) le_rfl (by simpa using hs) ha).congr'
    ((eventually_ge_atTop 1).mono fun N hN ↦ by simp only [complexNumberVariance_eq_sum
      (hs.hasFiniteMoments hN N) a, ← momentVarianceSum_one, radialLaplacian_productLimProfile_eq
        hm ha.1, show (2 : ℝ) / (2 * m) = 1 / m by ring, Nat.cast_one, mul_one])

/-- Edge number-variance limit for `productLimProfile` ($\beta = 2$, $m \ge 1$). -/
theorem tendsto_productLim_complexNumberVariance_edge {m : ℕ} (hm : 1 ≤ m) (S : ℝ) :
    Tendsto (fun N : ℕ ↦ 2 / Real.sqrt ((N : ℝ) * (1 / (m : ℝ))) * complexNumberVariance N
      (fun r ↦ (productLimProfile 2 m r : EReal)) (1 - S / Real.sqrt (2 * (1 / (m : ℝ)) * N)))
      atTop (𝓝 (2 / Real.sqrt Real.pi * edgeScalingFun S)) :=
  let hs := isSuitablePotential_productLim two_pos hm
  (tendsto_momentVarianceSum_edge (d := 1) le_rfl (by simpa using hs) S).congr'
    ((eventually_ge_atTop 1).mono fun N hN ↦ by simp only [complexNumberVariance_eq_sum
      (hs.hasFiniteMoments hN N) _, ← momentVarianceSum_one, radialLaplacian_productLimProfile_eq
        hm zero_lt_one, Real.one_rpow, mul_one, show (2 : ℝ) / (2 * m) = 1 / m by ring,
      Nat.cast_one])

/-- Bulk number-variance limit for `productLimProfile` ($\beta = 4$, $m \ge 1$, $a \in (0, 1)$). -/
theorem tendsto_productLim_symplecticNumberVariance_bulk {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) : Tendsto (fun N : ℕ ↦ 4 / Real.sqrt ((N : ℝ) *
      ((2 / (m : ℝ)) * a ^ (2 / (m : ℝ) - 2))) * symplecticNumberVariance N
      (fun r ↦ (productLimProfile 4 m r : EReal)) a) atTop (𝓝 (2 * a / Real.sqrt Real.pi)) :=
  let hs := isSuitablePotential_productLim (β := 4) (by norm_num) hm
  (tendsto_momentVarianceSum_bulk (d := 2) (by omega) (by norm_num; exact hs) ha).congr'
    ((eventually_ge_atTop 1).mono fun N hN ↦ by
      dsimp only; rw [symplecticNumberVariance_eq_sum (hs.hasFiniteMoments hN (2 * N)) a,
        ← momentVarianceSum_two, radialLaplacian_productLimProfile_eq hm ha.1,
        show (4 : ℝ) / (2 * m) = 2 / m by ring]; norm_num)

/-- Edge number-variance limit for `productLimProfile` ($\beta = 4$, $m \ge 1$). -/
theorem tendsto_productLim_symplecticNumberVariance_edge {m : ℕ} (hm : 1 ≤ m) (S : ℝ) :
    Tendsto (fun N : ℕ ↦ 4 / Real.sqrt ((N : ℝ) * (2 / (m : ℝ))) * symplecticNumberVariance N
      (fun r ↦ (productLimProfile 4 m r : EReal)) (1 - S / Real.sqrt (4 / (m : ℝ) * N)))
      atTop (𝓝 (2 / Real.sqrt Real.pi * edgeScalingFun S)) :=
  let hs := isSuitablePotential_productLim (β := 4) (by norm_num) hm
  (tendsto_momentVarianceSum_edge (d := 2) (by omega) (by norm_num; exact hs) S).congr'
    ((eventually_ge_atTop 1).mono fun N hN ↦ by
      dsimp only; rw [symplecticNumberVariance_eq_sum (hs.hasFiniteMoments hN (2 * N)) _,
        ← momentVarianceSum_two, radialLaplacian_productLimProfile_eq hm zero_lt_one, Real.one_rpow,
        mul_one, show (4 : ℝ) / (2 * m) = 2 / m by ring, show 2 * (2 / (m : ℝ)) * N = 4 / m * N
          by ring]; norm_num)

/-! ### 2. Exact finite-$N$ moments, truncated moments, and counts -/

private lemma prod_scale_pos {β : ℝ} (hβ : 0 < β) (m : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    0 < (β * (N : ℝ) / 2) ^ m := by have : (0 : ℝ) < N := Nat.cast_pos.mpr hN; positivity
private lemma measurable_productPotential {β : ℝ} (hβ : 0 < β) {m N : ℕ} (hm : 1 ≤ m)
    (hN : 1 ≤ N) : Measurable (productPotential β m N) := by
  have hmap : MapsTo (fun r : ℝ ↦ (β * (N : ℝ) / 2) ^ m * r ^ 2) {r | r ≠ 0} (Ioi 0) :=
    fun _ hr ↦ mul_pos (prod_scale_pos hβ m hN) (sq_pos_of_ne_zero hr)
  exact measurable_of_measurable_on_compl_singleton 0 (continuousOn_iff_continuous_domRestrict.mp
    ((continuous_coe_real_ereal.continuousOn.comp (continuousOn_const.mul
      (((continuousOn_productMeijerWeight m hm).comp (Continuous.continuousOn (by fun_prop))
        hmap).log fun _ hr ↦ (productMeijerWeight_pos m hm (hmap hr)).ne'))
      (mapsTo_univ _ _)).congr fun _ hr ↦ by
      rw [productPotential_def, ite_eq_right hr]; rfl)).measurable
private lemma radialWeight_product {β : ℝ} (hβ : 0 < β) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {r : ℝ} (hr : r ≠ 0) : radialWeight N (productPotential β m N) r =
      productMeijerWeight m ((β * (N : ℝ) / 2) ^ m * r ^ 2) := by
  rw [radialWeight_coe (by rw [productPotential_def, ite_eq_right hr]), ← mul_assoc, neg_mul_neg,
    mul_one_div_cancel (Nat.cast_pos.mpr hN).ne', one_mul, Real.exp_log (productMeijerWeight_pos
      m hm (mul_pos (prod_scale_pos hβ m hN) (sq_pos_of_ne_zero hr)))]
private lemma product_subst_setup {c : ℝ} (hc : 0 < c) (m j : ℕ) {S : Set ℝ} (hS : S ⊆ Ioi 0) :
    (∀ r ∈ S, HasDerivWithinAt (fun x : ℝ ↦ c * x ^ 2) (2 * c * r) S r) ∧ InjOn (fun x : ℝ ↦
      c * x ^ 2) S ∧ EqOn (fun r : ℝ ↦ |2 * c * r| • ((c * r ^ 2) ^ j * productMeijerWeight m
        (c * r ^ 2))) (fun r : ℝ ↦ (2 * c ^ (j + 1)) * (r ^ (2 * j + 1) * productMeijerWeight m
          (c * r ^ 2))) S :=
  ⟨fun r _ ↦ ((hasDerivAt_pow 2 r).const_mul c).hasDerivWithinAt.congr_deriv (by ring),
    fun _ hr₁ _ hr₂ h ↦ (sq_eq_sq₀ (hS hr₁).le (hS hr₂).le).mp (mul_left_cancel₀ hc.ne' h),
    fun r hr ↦ by dsimp only; rw [smul_eq_mul, abs_of_pos (mul_pos (by positivity) (hS hr)),
      mul_pow, ← pow_mul]; ring⟩
private lemma product_subst_img_Ioi {c : ℝ} (hc : 0 < c) :
    (fun r : ℝ ↦ c * r ^ 2) '' Ioi 0 = Ioi 0 := Set.ext fun u ↦ ⟨fun ⟨_, hr, h⟩ ↦ h ▸ mul_pos hc
  (sq_pos_of_ne_zero hr.ne'), fun hu ↦ ⟨Real.sqrt (u / c), Real.sqrt_pos.mpr (div_pos hu hc), by
    dsimp only; rw [Real.sq_sqrt (div_pos hu hc).le, mul_div_cancel₀ _ hc.ne']⟩⟩
private lemma product_subst_img_Ioo {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 0 < a) :
    (fun r : ℝ ↦ c * r ^ 2) '' Ioo 0 a = Ioo 0 (c * a ^ 2) := Set.ext fun u ↦ ⟨fun ⟨_, ⟨h0, ha'⟩,
      h⟩ ↦ h ▸ ⟨mul_pos hc (sq_pos_of_ne_zero h0.ne'), mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ha'
        h0.le two_ne_zero) hc⟩, fun ⟨hu0, huca⟩ ↦ ⟨Real.sqrt (u / c), ⟨Real.sqrt_pos.mpr (div_pos
      hu0 hc), (Real.sqrt_lt_sqrt (div_pos hu0 hc).le ((div_lt_iff₀' hc).mpr huca)).trans_eq
      (Real.sqrt_sq ha.le)⟩, by
    dsimp only; rw [Real.sq_sqrt (div_pos hu0 hc).le, mul_div_cancel₀ _ hc.ne']⟩⟩
private lemma integral_product_subst {β : ℝ} (hβ : 0 < β) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (j : ℕ) {S : Set ℝ} (hS_meas : MeasurableSet S) (hS : S ⊆ Ioi 0) :
    (∫ r in S, r ^ (2 * j + 1) * radialWeight N (productPotential β m N) r) = 1 / (2 *
      ((β * (N : ℝ) / 2) ^ m) ^ (j + 1)) * ∫ u in (fun r ↦ (β * (N : ℝ) / 2) ^ m * r ^ 2) '' S,
        u ^ j * productMeijerWeight m u := by
  have hc := prod_scale_pos hβ m hN; obtain ⟨hd, hinj, hcongr⟩ := product_subst_setup hc m j hS
  rw [integral_image_eq_integral_abs_deriv_smul hS_meas hd hinj, setIntegral_congr_fun hS_meas
    hcongr, integral_const_mul, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
  exact setIntegral_congr_fun hS_meas fun r hr ↦ by rw [radialWeight_product hβ hm hN (hS hr).ne']

/-- Exact full planar moment (`\eqref{Norm products}`). -/
theorem planarMoment_product {β : ℝ} (hβ : 0 < β) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (j : ℕ) :
    planarMoment N (productPotential β m N) j = ((j.factorial : ℝ) / (β * (N : ℝ) / 2) ^
      (j + 1)) ^ m := by
  have hc := prod_scale_pos hβ m hN
  rw [planarMoment_eq_radial, integral_product_subst hβ hm hN j measurableSet_Ioi Subset.rfl,
    product_subst_img_Ioi hc, integral_Ioi_pow_mul_productMeijerWeight m j hm,
    div_pow (j.factorial : ℝ) _ m, ← pow_mul, mul_comm m (j + 1), pow_mul]
  field_simp [(pow_pos hc (j + 1)).ne']

/-- The product-ensemble potential `productPotential β m N` has finite positive radial moments. -/
theorem hasFiniteMoments_product {β : ℝ} (hβ : 0 < β) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (M : ℕ) : HasFiniteMoments N M (productPotential β m N) := by
  have hc := prod_scale_pos hβ m hN; rw [hasFiniteMoments_iff]
  refine ⟨measurable_productPotential hβ hm hN, fun j _ ↦ ?_⟩
  obtain ⟨hd, hinj, hcongr⟩ := product_subst_setup hc m j Subset.rfl
  refine ⟨IntegrableOn.congr_fun (((integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hd hinj (fun u : ℝ ↦ u ^ j * productMeijerWeight m u)).mp
      ((product_subst_img_Ioi hc).symm ▸ (integrableOn_Ioi_rpow_mul_productMeijerWeight m hm
        (by linarith [Nat.cast_nonneg (α := ℝ) j])).congr_fun (fun x _ ↦ congrArg (· *
          productMeijerWeight m x) (Real.rpow_natCast x j)) measurableSet_Ioi) |>.congr_fun
      hcongr measurableSet_Ioi).const_mul (2 * ((β * (N : ℝ) / 2) ^ m) ^ (j + 1))⁻¹)
    (fun r hr ↦ by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul,
      radialWeight_product hβ hm hN hr.ne']) measurableSet_Ioi, ?_⟩
  rw [integral_product_subst hβ hm hN j measurableSet_Ioi Subset.rfl, product_subst_img_Ioi hc,
    integral_Ioi_pow_mul_productMeijerWeight m j hm]; positivity

/-- Lower truncated moment ratio (`\eqref{hj1Prod}`) for $a > 0$. -/
theorem lowerTruncMoment_div_planarMoment_product {β : ℝ} (hβ : 0 < β) {m N : ℕ} (hm : 1 ≤ m)
    (hN : 1 ≤ N) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    lowerTruncMoment N (productPotential β m N) j a / planarMoment N (productPotential β m N) j =
      productMeijerLower m (j + 1) ((β * (N : ℝ) / 2) ^ m * a ^ 2) / (j.factorial : ℝ) ^ m := by
  have hc := prod_scale_pos hβ m hN
  rw [lowerTruncMoment_eq_radial N (productPotential β m N) j a, integral_product_subst hβ hm
    hN j measurableSet_Ioo Ioo_subset_Ioi_self, product_subst_img_Ioo hc ha,
    integral_Ioo_pow_mul_productMeijerWeight m j hm (mul_pos hc (sq_pos_of_ne_zero ha.ne')),
    planarMoment_product hβ hm hN j, div_pow (j.factorial : ℝ) _ m, ← pow_mul, mul_comm m (j + 1),
    pow_mul]; field_simp [(pow_pos hc (j + 1)).ne', (by positivity : (j.factorial : ℝ) ^ m ≠ 0)]

/-- Upper truncated moment ratio (`\eqref{hj2Prod}`) for $a > 0$. -/
theorem upperTruncMoment_div_planarMoment_product {β : ℝ} (hβ : 0 < β) {m N : ℕ} (hm : 1 ≤ m)
    (hN : 1 ≤ N) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    upperTruncMoment N (productPotential β m N) j a / planarMoment N (productPotential β m N) j =
      productMeijerUpper m (j + 1) ((β * (N : ℝ) / 2) ^ m * a ^ 2) / (j.factorial : ℝ) ^ m := by
  have hm1 := hasFiniteMoments_product hβ hm hN (j + 1)
  have hpm := planarMoment_eq_lowerTruncMoment_add_upperTruncMoment ha.le
    (((hasFiniteMoments_iff N (j + 1) _).mp hm1).2 j (Nat.lt_succ_self j)).1
  have hM := productMeijerLower_add_productMeijerUpper m (j + 1) hm (Nat.succ_pos j)
    (mul_pos (prod_scale_pos hβ m hN) (sq_pos_of_ne_zero ha.ne'))
  rw [Nat.add_sub_cancel] at hM; rw [eq_sub_of_add_eq' hpm.symm, sub_div, div_self
    (hm1.planarMoment_pos (by omega)).ne', lowerTruncMoment_div_planarMoment_product hβ hm hN j ha,
    eq_sub_of_add_eq' hM, sub_div, div_self (by positivity)]

private lemma prod_var_summand {β : ℝ} (hβ : 0 < β) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (j : ℕ) {a : ℝ} (ha : 0 < a) : lowerTruncMoment N (productPotential β m N) j a *
      upperTruncMoment N (productPotential β m N) j a / planarMoment N (productPotential β m N) j ^
        2 = productMeijerLower m (j + 1) ((β * (N : ℝ) / 2) ^ m * a ^ 2) * productMeijerUpper m
          (j + 1) ((β * (N : ℝ) / 2) ^ m * a ^ 2) / (j.factorial : ℝ) ^ (2 * m) := by
  rw [sq, ← div_mul_div_comm, lowerTruncMoment_div_planarMoment_product hβ hm hN j ha,
    upperTruncMoment_div_planarMoment_product hβ hm hN j ha, div_mul_div_comm, ← pow_add, ← two_mul]

/-- Exact finite-$N$ complex ($\beta = 2$) expected disc count for `productPotential`. -/
theorem complexExpectedCount_product {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    complexExpectedCount N (productPotential 2 m N) a = ∑ j ∈ Finset.range N,
      productMeijerLower m (j + 1) ((N : ℝ) ^ m * a ^ 2) / (j.factorial : ℝ) ^ m :=
  (complexExpectedCount_eq_sum (hasFiniteMoments_product two_pos hm hN N) a).trans
    (Finset.sum_congr rfl fun j _ ↦ (lowerTruncMoment_div_planarMoment_product two_pos hm hN j
      ha).trans (by rw [show (2 : ℝ) * (N : ℝ) / 2 = N by ring]))

/-- Exact finite-$N$ complex ($\beta = 2$) number variance for `productPotential`. -/
theorem complexNumberVariance_product {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    complexNumberVariance N (productPotential 2 m N) a = ∑ j ∈ Finset.range N,
      productMeijerLower m (j + 1) ((N : ℝ) ^ m * a ^ 2) * productMeijerUpper m (j + 1)
        ((N : ℝ) ^ m * a ^ 2) / (j.factorial : ℝ) ^ (2 * m) :=
  (complexNumberVariance_eq_sum (hasFiniteMoments_product two_pos hm hN N) a).trans
    (Finset.sum_congr rfl fun j _ ↦ (prod_var_summand two_pos hm hN j ha).trans
      (by rw [show (2 : ℝ) * (N : ℝ) / 2 = N by ring]))

/-- Exact finite-$N$ symplectic ($\beta = 4$) expected disc count for `productPotential`. -/
theorem symplecticExpectedCount_product {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    symplecticExpectedCount N (productPotential 4 m N) a = ∑ j ∈ Finset.range N,
      productMeijerLower m (2 * (j + 1)) ((2 * (N : ℝ)) ^ m * a ^ 2) /
        ((2 * j + 1).factorial : ℝ) ^ m :=
  (symplecticExpectedCount_eq_sum (hasFiniteMoments_product (by norm_num) hm hN (2 * N)) a).trans
    (Finset.sum_congr rfl fun j _ ↦ (lowerTruncMoment_div_planarMoment_product (β := 4)
      (by norm_num) hm hN (2 * j + 1) ha).trans (by rw [show (4 : ℝ) * (N : ℝ) / 2 = 2 * N by ring,
        show 2 * j + 1 + 1 = 2 * (j + 1) by omega]))

/-- Exact finite-$N$ symplectic ($\beta = 4$) number variance for `productPotential`. -/
theorem symplecticNumberVariance_product {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    symplecticNumberVariance N (productPotential 4 m N) a = ∑ j ∈ Finset.range N,
      productMeijerLower m (2 * (j + 1)) ((2 * (N : ℝ)) ^ m * a ^ 2) * productMeijerUpper m
        (2 * (j + 1)) ((2 * (N : ℝ)) ^ m * a ^ 2) / ((2 * j + 1).factorial : ℝ) ^ (2 * m) :=
  (symplecticNumberVariance_eq_sum (hasFiniteMoments_product (by norm_num) hm hN (2 * N)) a).trans
    (Finset.sum_congr rfl fun j _ ↦ (prod_var_summand (β := 4) (by norm_num) hm hN (2 * j + 1)
      ha).trans (by rw [show (4 : ℝ) * (N : ℝ) / 2 = 2 * N by ring,
      show 2 * j + 1 + 1 = 2 * (j + 1) by omega]))

/-! ### 3. Proposition 1.5 and $m = 1$ reduction -/

private lemma le_mul_succ_sub_one {d : ℕ} (hd : 1 ≤ d) (j : ℕ) : j ≤ d * (j + 1) - 1 := by
  have := Nat.le_mul_of_pos_left (j + 1) hd; omega
private lemma symp_idx (j : ℕ) : 2 * (j + 1) - 1 = 2 * j + 1 := by omega

/-- Summability of the limiting expected-count series at symmetry index $d \ge 1$. -/
theorem summable_productLower_div_factorial_pow {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) {x : ℝ}
    (hx : 0 < x) : Summable fun j : ℕ ↦
      productMeijerLower m (d * (j + 1)) x / (((d * (j + 1) - 1).factorial : ℝ) ^ m) := by
  obtain ⟨C, _, hbd⟩ := productMeijerLower_le_const_mul_rpow m hm
  refine .of_nonneg_of_le (fun j ↦ div_nonneg (productMeijerLower_nonneg m _ hm
    (Nat.mul_pos hd j.succ_pos) hx) (by positivity)) (fun j ↦ (div_le_div₀ (by positivity)
      (hbd _ (Nat.mul_pos hd j.succ_pos) x hx) (by positivity) ((Nat.cast_le.mpr (Nat.factorial_le
        (le_mul_succ_sub_one hd j))).trans (le_self_pow₀ (Nat.one_le_cast.mpr
          (Nat.factorial_pos _)) (by omega)))).trans_eq (by
    rw [show (((d * (j + 1) : ℕ) : ℝ) - 1 / 2) = -(1 / 2 : ℝ) + ((d * (j + 1) : ℕ) : ℝ) by ring,
      Real.rpow_add hx, Real.rpow_natCast, pow_mul, pow_succ' (x ^ d) j]; ring))
    ((Real.summable_pow_div_factorial (x ^ d)).mul_left (C * x ^ (-(1 / 2 : ℝ)) * x ^ d))

/-- Summability of the limiting number-variance series at symmetry index $d \ge 1$. -/
theorem summable_productLower_mul_productUpper {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) {x : ℝ}
    (hx : 0 < x) : Summable fun j : ℕ ↦ productMeijerLower m (d * (j + 1)) x *
      productMeijerUpper m (d * (j + 1)) x / (((d * (j + 1) - 1).factorial : ℝ) ^ (2 * m)) := by
  refine .of_nonneg_of_le (fun j ↦ div_nonneg (mul_nonneg (productMeijerLower_nonneg m _ hm
    (Nat.mul_pos hd j.succ_pos) hx) (productMeijerUpper_nonneg m _ hm (Nat.mul_pos hd j.succ_pos)
      hx)) (by positivity)) (fun j ↦ ?_) (summable_productLower_div_factorial_pow hm hd hx)
  have hdj := Nat.mul_pos hd j.succ_pos; rw [two_mul m, pow_add, ← div_mul_div_comm]
  exact mul_le_of_le_one_right (div_nonneg (productMeijerLower_nonneg m _ hm hdj hx)
    (by positivity)) ((div_le_one (by positivity)).mpr (by
      linarith [productMeijerLower_add_productMeijerUpper m _ hm hdj hx,
        productMeijerLower_nonneg m _ hm hdj hx]))

private def productMicroExpected (d m : ℕ) (T : ℝ) : ℝ := ∑' j : ℕ,
  productMeijerLower m (d * (j + 1)) ((d : ℝ) ^ m * T ^ 2) / (((d * (j + 1) - 1).factorial : ℝ) ^ m)
private def productMicroVariance (d m : ℕ) (T : ℝ) : ℝ := ∑' j : ℕ, productMeijerLower m
  (d * (j + 1)) ((d : ℝ) ^ m * T ^ 2) * productMeijerUpper m (d * (j + 1)) ((d : ℝ) ^ m * T ^ 2) /
    (((d * (j + 1) - 1).factorial : ℝ) ^ (2 * m))

/-- Microscopic limiting expected count $E^{(2)}(\mathcal{T})$ (`\eqref{EN product bulk micro}`). -/
def productComplexExpectedLimit (m : ℕ) (T : ℝ) : ℝ :=
  ∑' j : ℕ, productMeijerLower m (j + 1) (T ^ 2) / (j.factorial : ℝ) ^ m
theorem productComplexExpectedLimit_def (m : ℕ) (T : ℝ) : productComplexExpectedLimit m T =
    ∑' j : ℕ, productMeijerLower m (j + 1) (T ^ 2) / (j.factorial : ℝ) ^ m := by rfl

/-- Microscopic limiting variance $V^{(2)}(\mathcal{T})$ (`\eqref{VN product bulk micro}`). -/
def productComplexVarianceLimit (m : ℕ) (T : ℝ) : ℝ := ∑' j : ℕ, productMeijerLower m (j + 1)
  (T ^ 2) * productMeijerUpper m (j + 1) (T ^ 2) / (j.factorial : ℝ) ^ (2 * m)
theorem productComplexVarianceLimit_def (m : ℕ) (T : ℝ) : productComplexVarianceLimit m T = ∑' j :
    ℕ, productMeijerLower m (j + 1) (T ^ 2) * productMeijerUpper m (j + 1) (T ^ 2) /
      (j.factorial : ℝ) ^ (2 * m) := by rfl

/-- Microscopic limiting expected count $E^{(4)}(\mathcal{T})$ (`\eqref{EN product bulk micro}`). -/
def productSymplecticExpectedLimit (m : ℕ) (T : ℝ) : ℝ :=
  ∑' j : ℕ, productMeijerLower m (2 * (j + 1)) (2 ^ m * T ^ 2) / ((2 * j + 1).factorial : ℝ) ^ m
theorem productSymplecticExpectedLimit_def (m : ℕ) (T : ℝ) : productSymplecticExpectedLimit m T =
    ∑' j : ℕ, productMeijerLower m (2 * (j + 1)) (2 ^ m * T ^ 2) / ((2 * j + 1).factorial : ℝ) ^
      m := by rfl

/-- Microscopic limiting variance $V^{(4)}(\mathcal{T})$ (`\eqref{VN product bulk micro}`). -/
def productSymplecticVarianceLimit (m : ℕ) (T : ℝ) : ℝ := ∑' j : ℕ, productMeijerLower m (2 *
  (j + 1)) (2 ^ m * T ^ 2) * productMeijerUpper m (2 * (j + 1)) (2 ^ m * T ^ 2) /
    ((2 * j + 1).factorial : ℝ) ^ (2 * m)
theorem productSymplecticVarianceLimit_def (m : ℕ) (T : ℝ) : productSymplecticVarianceLimit m T =
    ∑' j : ℕ, productMeijerLower m (2 * (j + 1)) (2 ^ m * T ^ 2) * productMeijerUpper m (2 *
      (j + 1)) (2 ^ m * T ^ 2) / ((2 * j + 1).factorial : ℝ) ^ (2 * m) := by rfl

private lemma productComplexExpectedLimit_eq (m : ℕ) (T : ℝ) : productComplexExpectedLimit m T =
    productMicroExpected 1 m T := by simp [productComplexExpectedLimit_def, productMicroExpected]
private lemma productComplexVarianceLimit_eq (m : ℕ) (T : ℝ) : productComplexVarianceLimit m T =
    productMicroVariance 1 m T := by simp [productComplexVarianceLimit_def, productMicroVariance]
private lemma productSymplecticExpectedLimit_eq (m : ℕ) (T : ℝ) :
    productSymplecticExpectedLimit m T = productMicroExpected 2 m T :=
  (productSymplecticExpectedLimit_def m T).trans (tsum_congr fun j ↦ by norm_num [symp_idx j])
private lemma productSymplecticVarianceLimit_eq (m : ℕ) (T : ℝ) :
    productSymplecticVarianceLimit m T = productMicroVariance 2 m T :=
  (productSymplecticVarianceLimit_def m T).trans (tsum_congr fun j ↦ by norm_num [symp_idx j])
private lemma micro_scale_cancel {d : ℝ} {m N : ℕ} (hN : 1 ≤ N) (T : ℝ) :
    (d * (N : ℝ)) ^ m * (T / (N : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = d ^ m * T ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [mul_pow, div_pow, ← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hN_pos.le,
    show (m : ℝ) / 2 * (2 : ℕ) = m by push_cast; ring, Real.rpow_natCast]
  field_simp [(pow_pos hN_pos m).ne']
private lemma micro_rad_pos {m N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T) :
    0 < T / (N : ℝ) ^ ((m : ℝ) / 2) := div_pos hT (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
private lemma tendsto_micro_expected {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, productMeijerLower m (d * (j + 1))
      ((d : ℝ) ^ m * T ^ 2) / (((d * (j + 1) - 1).factorial : ℝ) ^ m)) atTop
      (𝓝 (productMicroExpected d m T)) := (summable_productLower_div_factorial_pow hm hd
  (mul_pos (pow_pos (Nat.cast_pos.mpr hd) m) (sq_pos_of_pos hT))).hasSum.tendsto_sum_nat
private lemma tendsto_micro_variance {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, productMeijerLower m (d * (j + 1))
      ((d : ℝ) ^ m * T ^ 2) * productMeijerUpper m (d * (j + 1)) ((d : ℝ) ^ m * T ^ 2) /
        (((d * (j + 1) - 1).factorial : ℝ) ^ (2 * m))) atTop (𝓝 (productMicroVariance d m T)) :=
  (summable_productLower_mul_productUpper hm hd (mul_pos (pow_pos (Nat.cast_pos.mpr hd) m)
    (sq_pos_of_pos hT))).hasSum.tendsto_sum_nat

/-- Proposition 1.5 (Complex expected count, `\eqref{EN product bulk micro}` at $\beta = 2$). -/
theorem tendsto_product_complexExpectedCount_micro {m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun N : ℕ ↦ complexExpectedCount N (productPotential 2 m N)
      (T / (N : ℝ) ^ ((m : ℝ) / 2))) atTop (𝓝 (productComplexExpectedLimit m T)) :=
  productComplexExpectedLimit_eq m T ▸ (tendsto_micro_expected le_rfl hm hT).congr'
    ((eventually_ge_atTop 1).mono fun N hN ↦ by
      have hc := micro_scale_cancel (d := 1) (m := m) hN T; simp only [one_mul, one_pow] at hc
      dsimp only; rw [complexExpectedCount_product hm hN (micro_rad_pos hN hT), hc]; simp)

/-- Proposition 1.5 (Complex number variance, `\eqref{VN product bulk micro}` at $\beta = 2$). -/
theorem tendsto_product_complexNumberVariance_micro {m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun N : ℕ ↦ complexNumberVariance N (productPotential 2 m N)
      (T / (N : ℝ) ^ ((m : ℝ) / 2))) atTop (𝓝 (productComplexVarianceLimit m T)) :=
  productComplexVarianceLimit_eq m T ▸ (tendsto_micro_variance le_rfl hm hT).congr'
    ((eventually_ge_atTop 1).mono fun N hN ↦ by
      have hc := micro_scale_cancel (d := 1) (m := m) hN T; simp only [one_mul, one_pow] at hc
      dsimp only; rw [complexNumberVariance_product hm hN (micro_rad_pos hN hT), hc]; simp)

/-- Proposition 1.5 (Symplectic expected count, `\eqref{EN product bulk micro}` at $\beta = 4$). -/
theorem tendsto_product_symplecticExpectedCount_micro {m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun N : ℕ ↦ symplecticExpectedCount N (productPotential 4 m N)
      (T / (N : ℝ) ^ ((m : ℝ) / 2))) atTop (𝓝 (productSymplecticExpectedLimit m T)) :=
  productSymplecticExpectedLimit_eq m T ▸ (tendsto_micro_expected (by omega) hm hT).congr'
    ((eventually_ge_atTop 1).mono fun N hN ↦ by
      dsimp only; rw [symplecticExpectedCount_product hm hN (micro_rad_pos hN hT),
        micro_scale_cancel (d := 2) hN T]; simp [symp_idx])

/-- Proposition 1.5 (Symplectic number variance, `\eqref{VN product bulk micro}` at $\beta = 4$). -/
theorem tendsto_product_symplecticNumberVariance_micro {m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun N : ℕ ↦ symplecticNumberVariance N (productPotential 4 m N)
      (T / (N : ℝ) ^ ((m : ℝ) / 2))) atTop (𝓝 (productSymplecticVarianceLimit m T)) :=
  productSymplecticVarianceLimit_eq m T ▸ (tendsto_micro_variance (by omega) hm hT).congr'
    ((eventually_ge_atTop 1).mono fun N hN ↦ by
      dsimp only; rw [symplecticNumberVariance_product hm hN (micro_rad_pos hN hT),
        micro_scale_cancel (d := 2) hN T]; simp [symp_idx])

/-- Single-factor reduction `\eqref{Meijer G PQ}` for `productMeijerLower`. -/
theorem productMeijerLower_one_div_factorial {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 < x) :
    productMeijerLower 1 j x / ((j - 1).factorial : ℝ) = TauCeti.regularizedGamma j x := by
  rw [productMeijerLower_one_eq_regularizedGamma j hj hx, mul_div_cancel_left₀ _ (by positivity)]

/-- Single-factor reduction `\eqref{Meijer G PQ}` for `productMeijerUpper`. -/
theorem productMeijerUpper_one_div_factorial {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 < x) :
    productMeijerUpper 1 j x / ((j - 1).factorial : ℝ) = Real.regularizedUpperGamma j x := by
  rw [productMeijerUpper_one_eq_regularizedUpperGamma j hj hx,
    mul_div_cancel_left₀ _ (by positivity)]

/-- At $m = 1$, `productComplexExpectedLimit 1 T = T ^ 2` for $T > 0$ (`\eqref{Meijer G PQ}`). -/
theorem productComplexExpectedLimit_one {T : ℝ} (hT : 0 < T) :
    productComplexExpectedLimit 1 T = T ^ 2 :=
  (productComplexExpectedLimit_def 1 T).trans ((tsum_congr fun j ↦ by
    simpa using productMeijerLower_one_div_factorial (j := j + 1) (by omega)
      (sq_pos_of_pos hT)).trans (tsum_regularizedGamma_add_one (sq_nonneg T)))

/-- At $m = 1$, `productComplexVarianceLimit 1 T` equals the Ginibre variance series. -/
theorem productComplexVarianceLimit_one {T : ℝ} (hT : 0 < T) :
    productComplexVarianceLimit 1 T = ∑' j : ℕ, TauCeti.regularizedGamma ((j + 1 : ℕ) : ℝ)
      (T ^ 2) * Real.regularizedUpperGamma ((j + 1 : ℕ) : ℝ) (T ^ 2) :=
  (productComplexVarianceLimit_def 1 T).trans (tsum_congr fun j ↦ by
    rw [mul_one, pow_two (j.factorial : ℝ), ← div_mul_div_comm]; simpa using congrArg₂ (· * ·)
      (productMeijerLower_one_div_factorial (j := j + 1) (by omega) (sq_pos_of_pos hT))
      (productMeijerUpper_one_div_factorial (j := j + 1) (by omega) (sq_pos_of_pos hT)))

/-- At $m = 1$, `productSymplecticExpectedLimit 1 T` equals $T^2 - \frac{1}{4}(1 - e^{-4T^2})$. -/
theorem productSymplecticExpectedLimit_one {T : ℝ} (hT : 0 < T) :
    productSymplecticExpectedLimit 1 T = T ^ 2 - (1 - Real.exp (-4 * T ^ 2)) / 4 :=
  (productSymplecticExpectedLimit_def 1 T).trans ((tsum_congr fun j ↦ by
    simpa [pow_one, symp_idx j, show 2 * (j + 1) = 2 * j + 2 by omega] using
      productMeijerLower_one_div_factorial (j := 2 * (j + 1)) (by omega) (by positivity)).trans
    (tsum_regularizedGamma_two_mul_add_two (sq_nonneg T)))

/-- At $m = 1$, `productSymplecticVarianceLimit 1 T` equals the symplectic Ginibre series. -/
theorem productSymplecticVarianceLimit_one {T : ℝ} (hT : 0 < T) :
    productSymplecticVarianceLimit 1 T = ∑' j : ℕ, TauCeti.regularizedGamma ((2 * j + 2 : ℕ) : ℝ)
      (2 * T ^ 2) * Real.regularizedUpperGamma ((2 * j + 2 : ℕ) : ℝ) (2 * T ^ 2) :=
  (productSymplecticVarianceLimit_def 1 T).trans (tsum_congr fun j ↦ by rw [mul_one, pow_two
    ((2 * j + 1).factorial : ℝ), ← div_mul_div_comm, ← symp_idx j,
    productMeijerLower_one_div_factorial (j := 2 * (j + 1)) (by omega) (by positivity),
    productMeijerUpper_one_div_factorial (j := 2 * (j + 1)) (by omega) (by positivity), pow_one,
    show 2 * (j + 1) = 2 * j + 2 by omega])

/-! ### 4. Small-$\mathcal{T}$ asymptotics (`\eqref{EVproductsmallT}`) and $m = 0$ residue tie-in -/

private def leadC (d m : ℕ) : ℝ := ((-1 : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
  (2 : ℝ) ^ (m - 1) * ((d : ℝ) ^ (m * d - 1) / ((d - 1).factorial : ℝ) ^ m)
private lemma leadC_ne_zero {d m : ℕ} (hd : 1 ≤ d) : leadC d m ≠ 0 :=
  mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity))
    (by positivity)) (div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))) (by positivity))
private def leadF (d m : ℕ) (T : ℝ) : ℝ := leadC d m * (Real.log T) ^ (m - 1) * T ^ (2 * d)
private lemma isLittleO_mul_zero {f g h : ℝ → ℝ} {l : Filter ℝ} (ht : Tendsto h l (𝓝 0))
    (heq : ∀ᶠ T in l, h T * g T = f T) : f =o[l] g :=
  (((Asymptotics.isLittleO_one_iff ℝ).mpr ht).mul_isBigO (Asymptotics.isBigO_refl g l)).congr'
    heq (Eventually.of_forall fun _ ↦ one_mul _)
private lemma pow_mul_inv_sub_one {x : ℝ} (hx : x ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    x ^ k * x⁻¹ = x ^ (k - 1) := by nth_rw 1 [← Nat.sub_add_cancel hk]; simp [pow_succ, hx]
private lemma tendsto_scaled_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ ↦ c * T ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
    simpa using (((continuous_pow 2).const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ (hT : 0 < _) ↦ mul_pos hc (sq_pos_of_pos hT))
private lemma tendsto_log_pow {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Tendsto (fun T : ℝ ↦ (Real.log T) ^ k * T ^ (2 * d)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto (fun T : ℝ ↦ Real.log (T⁻¹) ^ k / T⁻¹) (𝓝[>] 0) (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
      tendsto_inv_nhdsGT_zero).congr fun _ ↦ by simp
  refine squeeze_zero_norm' ?_ (by simpa using hc.norm)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with T ⟨hT0, hT1⟩
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (pow_pos hT0 (2 * d)), abs_of_pos hT0]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hT0.le hT1.le (by omega)).trans_eq
    (pow_one T)) (pow_nonneg (abs_nonneg _) k)
private lemma tail_isLittleO {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    (fun T : ℝ ↦ ∑' k : ℕ, productMeijerLower m (d * (k + 2)) ((d : ℝ) ^ m * T ^ 2) /
      (((d * (k + 2) - 1).factorial : ℝ) ^ m)) =o[𝓝[>] 0] leadF d m := by
  obtain ⟨C, hC, hbd⟩ := productMeijerLower_le_const_mul_rpow m hm
  have hcd : 0 < (d : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hd) m
  have hexp1 : Summable fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ := by
    simpa using Real.summable_pow_div_factorial 1
  refine (Asymptotics.isBigO_iff.mpr ⟨C * (∑' k : ℕ, (k.factorial : ℝ)⁻¹) *
      ((d : ℝ) ^ m) ^ ((2 * d : ℝ) - 1 / 2), ?_⟩).trans_isLittleO
    (g := fun T : ℝ ↦ T ^ (4 * d - 1)) (isLittleO_mul_zero (h := fun T ↦
      (leadC d m)⁻¹ * ((Real.log T)⁻¹ ^ (m - 1) * T ^ (2 * d - 1))) (by
        simpa [zero_pow (by omega : 2 * d - 1 ≠ 0)] using (((tendsto_inv_atBot_zero.comp
          Real.tendsto_log_nhdsGT_zero).pow (m - 1)).mul (((continuous_pow (2 * d - 1)).tendsto
            0).mono_left nhdsWithin_le_nhds)).const_mul (leadC d m)⁻¹) (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with T ⟨hT0, hT1⟩
        dsimp only [leadF]; rw [show 4 * d - 1 = (2 * d - 1) + 2 * d by omega, pow_add T, inv_pow]
        field_simp [leadC_ne_zero hd, (Real.log_neg hT0 hT1).ne]))
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (by positivity : 0 < 1 / (d : ℝ) ^ m))] with T
    ⟨hT0, hTT₀⟩; have hx_pos := mul_pos hcd (sq_pos_of_pos hT0)
  have hx_le1 : (d : ℝ) ^ m * T ^ 2 ≤ 1 := by
    nlinarith [hTT₀.trans_le (min_le_left _ _), (mul_le_mul_of_nonneg_left
      (hTT₀.trans_le (min_le_right _ _)).le hcd.le).trans_eq (mul_one_div_cancel hcd.ne')]
  rw [Real.norm_of_nonneg (tsum_nonneg fun k ↦ div_nonneg (productMeijerLower_nonneg m _ hm
    (Nat.mul_pos hd (by omega)) hx_pos) (by positivity)), Real.norm_of_nonneg (pow_nonneg hT0.le _)]
  refine ((((summable_nat_add_iff 1).mpr (summable_productLower_div_factorial_pow hm hd
      hx_pos)).congr fun _ ↦ rfl).tsum_le_tsum (fun k ↦ (div_le_div₀ (by positivity) ((hbd
    (d * (k + 2)) (Nat.mul_pos hd (by omega)) _ hx_pos).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 (sub_le_sub_right (by push_cast; nlinarith :
        (2 * d : ℝ) ≤ ((d * (k + 2) : ℕ) : ℝ)) _)) hC.le)) (by positivity) ((Nat.cast_le.mpr
    (Nat.factorial_le (Nat.le_of_succ_le (le_mul_succ_sub_one hd (k + 1))))).trans
    (le_self_pow₀ (Nat.one_le_cast.mpr (Nat.factorial_pos _)) (by omega)))).trans_eq
    (div_eq_mul_inv _ _)) (hexp1.mul_left _)).trans_eq ?_
  rw [tsum_mul_left, Real.mul_rpow hcd.le (sq_nonneg T), ← Real.rpow_natCast T 2,
    ← Real.rpow_mul hT0.le, show (2 : ℕ) * ((2 * d : ℝ) - 1 / 2) = ((4 * d - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_natCast]; ring
private lemma lead_equiv {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) : (fun T : ℝ ↦
    productMeijerLower m d ((d : ℝ) ^ m * T ^ 2) / (((d - 1).factorial : ℝ) ^ m)) ~[𝓝[>] 0]
      leadF d m := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcd : 0 < (d : ℝ) ^ m := pow_pos hd_pos m
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hcomp := ((productMeijerLower_sub_leading_isBigO_one d hd).comp_tendsto
      (tendsto_scaled_sq hcd)).const_mul_left ((((d - 1).factorial : ℝ) ^ 1)⁻¹)
    refine ((hcomp.trans_isLittleO (isLittleO_mul_zero (h := fun T ↦ ((d : ℝ) ^ (d + 1) /
        leadC d 1) * T ^ 2) (by simpa using ((Continuous.const_mul (continuous_pow 2) ((d : ℝ) ^
        (d + 1) / leadC d 1)).tendsto 0).mono_left nhdsWithin_le_nhds) (Eventually.of_forall fun T ↦
      by
        dsimp only [leadF, Function.comp_apply]; rw [Nat.sub_self, pow_zero, mul_one, pow_one,
          mul_pow, ← pow_mul, show 2 * (d + 1) = 2 + 2 * d by omega, pow_add T 2]
        field_simp [leadC_ne_zero (m := 1) hd]))).congr' (eventually_mem_nhdsWithin.mono fun T _ ↦
      by
        simp only [Function.comp_apply, Pi.sub_apply, leadF, leadC, Nat.sub_self, pow_zero,
          Nat.factorial_zero, Nat.cast_one, one_mul, mul_one, pow_one, div_eq_mul_inv, inv_one]
        rw [mul_pow, ← pow_mul, ← pow_mul_inv_sub_one hd_pos.ne' hd]; ring)
      EventuallyEq.rfl).isEquivalent
  · have hcomp := ((productMeijerLower_sub_leading_isBigO_ge_two m d hm2 hd).comp_tendsto
      (tendsto_scaled_sq hcd)).const_mul_left ((((d - 1).factorial : ℝ) ^ m)⁻¹)
    let a : ℝ := (m : ℝ) * Real.log (d : ℝ) / 2
    have hlog_inv : Tendsto (fun T : ℝ ↦ (Real.log T)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
    have hfac_tend : Tendsto (fun T : ℝ ↦ 1 + a * (Real.log T)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_inv.const_mul a)
    have hlog_eq : ∀ T ∈ Ioo (0 : ℝ) 1, Real.log ((d : ℝ) ^ m * T ^ 2) =
        2 * (1 + a * (Real.log T)⁻¹) * Real.log T := fun T ⟨hT0, hT1⟩ ↦ by
      rw [Real.log_mul hcd.ne' (pow_ne_zero 2 hT0.ne'), Real.log_pow, Real.log_pow]
      dsimp [a]; field_simp [(Real.log_neg hT0 hT1).ne]; ring
    have hrem1 := hcomp.trans_isLittleO (k := leadF d m) (isLittleO_mul_zero (h := fun T ↦
      ((2 : ℝ) ^ (m - 2) * (d : ℝ) ^ (m * d) / leadC d m) * (1 + a * (Real.log T)⁻¹) ^ (m - 2) *
        (Real.log T)⁻¹) (by simpa using (((hfac_tend.pow (m - 2)).const_mul _).mul hlog_inv)) (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with T ⟨hT0, hT1⟩
      dsimp only [leadF, Function.comp_apply]; rw [hlog_eq T ⟨hT0, hT1⟩, mul_pow, mul_pow, mul_pow
        ((d : ℝ) ^ m), ← pow_mul, ← pow_mul T 2 d, show m - 1 = (m - 2) + 1 by omega, pow_succ]
      field_simp [leadC_ne_zero hd, (Real.log_neg hT0 hT1).ne]))
    have hrem2 : (fun T : ℝ ↦ (((d - 1).factorial : ℝ) ^ m)⁻¹ * ((-1 : ℝ) ^ (m - 1) / ((d : ℝ) *
        ((m - 1).factorial : ℝ)) * (Real.log ((d : ℝ) ^ m * T ^ 2)) ^ (m - 1) * ((d : ℝ) ^ m *
        T ^ 2) ^ d) - leadF d m T) =o[𝓝[>] 0] leadF d m := isLittleO_mul_zero
      (h := fun T ↦ (1 + a * (Real.log T)⁻¹) ^ (m - 1) - 1)
      (by simpa using (hfac_tend.pow (m - 1)).sub_const 1) (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with T ⟨hT0, hT1⟩
        rw [hlog_eq T ⟨hT0, hT1⟩, mul_pow, mul_pow, mul_pow ((d : ℝ) ^ m), ← pow_mul]
        dsimp only [leadF, leadC]; simp only [div_eq_mul_inv, mul_inv]
        rw [← pow_mul_inv_sub_one hd_pos.ne' (by have := Nat.mul_le_mul hm hd; omega)]; ring)
    exact ((hrem1.add hrem2).congr_left fun T ↦ by
      dsimp only [Function.comp_apply, Pi.sub_apply, div_eq_mul_inv]; ring).isEquivalent
private lemma microE_equiv {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    productMicroExpected d m ~[𝓝[>] 0] leadF d m :=
  ((lead_equiv hd hm).add_isLittleO (tail_isLittleO hd hm)).congr_left
    (eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) ↦ by
      simpa [productMicroExpected, mul_one] using (summable_productLower_div_factorial_pow hm hd
        (mul_pos (pow_pos (Nat.cast_pos.mpr hd) m) (sq_pos_of_pos hT))).tsum_eq_zero_add.symm)
private lemma microV_equiv {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    productMicroVariance d m ~[𝓝[>] 0] leadF d m := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let p (T : ℝ) (j : ℕ) : ℝ := productMeijerLower m (d * (j + 1)) ((d : ℝ) ^ m * T ^ 2) /
    (((d * (j + 1) - 1).factorial : ℝ) ^ m)
  have hp_bd (T : ℝ) (hT : 0 < T) (j : ℕ) : 0 ≤ p T j ∧ p T j ≤ 1 := by
    have hx := mul_pos (pow_pos hd_pos m) (sq_pos_of_pos hT); have hdj := Nat.mul_pos hd j.succ_pos
    exact ⟨div_nonneg (productMeijerLower_nonneg m _ hm hdj hx) (by positivity), (div_le_one
      (by positivity)).mpr (by linarith [productMeijerLower_add_productMeijerUpper m _ hm hdj hx,
        productMeijerUpper_nonneg m _ hm hdj hx])⟩
  have hdiff : ∀ᶠ T : ℝ in 𝓝[>] 0, productMicroExpected d m T - productMicroVariance d m T =
      p T 0 ^ 2 + ∑' k : ℕ, p T (k + 1) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    have hx := mul_pos (pow_pos hd_pos m) (sq_pos_of_pos hT)
    have hsE := summable_productLower_div_factorial_pow hm hd hx
    have hs2 : Summable fun j : ℕ ↦ p T j ^ 2 :=
      .of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ by nlinarith [hp_bd T hT j]) hsE
    rw [productMicroExpected, productMicroVariance, ← hsE.tsum_sub
      (summable_productLower_mul_productUpper hm hd hx), tsum_congr fun j ↦ ?_,
      hs2.tsum_eq_zero_add]; dsimp only [p]; rw [two_mul m, pow_add]
    field_simp [(by positivity : ((d * (j + 1) - 1).factorial : ℝ) ^ m ≠ 0)]
    rw [← productMeijerLower_add_productMeijerUpper m _ hm (Nat.mul_pos hd j.succ_pos) hx]; ring
  have h0_sq : (fun T : ℝ ↦ p T 0 ^ 2) =o[𝓝[>] 0] leadF d m :=
    ((lead_equiv hd hm).isBigO.mul_isLittleO ((lead_equiv hd hm).isBigO.trans_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).mpr ((mul_zero (leadC d m) ▸ ((tendsto_log_pow hd
        (m - 1)).const_mul (leadC d m))).congr fun _ ↦ (mul_assoc _ _ _).symm)))).congr'
      (Eventually.of_forall fun T ↦ by dsimp only [p]; rw [zero_add, mul_one, ← pow_two])
      (Eventually.of_forall fun _ ↦ mul_one _)
  have htail_sq : (fun T : ℝ ↦ ∑' k : ℕ, p T (k + 1) ^ 2) =o[𝓝[>] 0] leadF d m :=
    ((Asymptotics.isBigO_iff (g := fun T : ℝ ↦ ∑' k : ℕ, p T (k + 1))).mpr ⟨1,
      eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) ↦ by
        have hs1 := (summable_nat_add_iff 1).mpr (summable_productLower_div_factorial_pow hm hd
          (mul_pos (pow_pos hd_pos m) (sq_pos_of_pos hT)))
        have hsq k : p T (k + 1) ^ 2 ≤ p T (k + 1) := by nlinarith [hp_bd T hT (k + 1)]
        rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _), one_mul,
          Real.norm_of_nonneg (tsum_nonneg fun k ↦ (hp_bd T hT (k + 1)).1)]
        exact (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hsq hs1).tsum_le_tsum hsq hs1⟩
      ).trans_isLittleO ((tail_isLittleO hd hm).congr_left fun _ ↦ rfl)
  exact ((microE_equiv hd hm).sub_isLittleO ((h0_sq.add htail_sq).congr'
    (hdiff.mono fun _ h ↦ h.symm) EventuallyEq.rfl)).congr_left
    (Eventually.of_forall fun _ ↦ by simp)

/-- Small-$\mathcal{T}$ asymptotic (`\eqref{EVproductsmallT}`) for $E^{(2)}(\mathcal{T})$. -/
theorem isEquivalent_product_complexExpected_nhdsGT_zero {m : ℕ} (hm : 1 ≤ m) :
    productComplexExpectedLimit m ~[𝓝[>] 0] fun T : ℝ ↦ ((-1 : ℝ) ^ (m - 1) /
      ((m - 1).factorial : ℝ)) * (2 : ℝ) ^ (m - 1) * (Real.log T) ^ (m - 1) * T ^ 2 :=
  ((microE_equiv le_rfl hm).congr_left (Eventually.of_forall fun T ↦
    (productComplexExpectedLimit_eq m T).symm)).congr_right (Eventually.of_forall fun _ ↦ by
      simp [leadF, leadC])

/-- Small-$\mathcal{T}$ asymptotic (`\eqref{EVproductsmallT}`) for $V^{(2)}(\mathcal{T})$. -/
theorem isEquivalent_product_complexVariance_nhdsGT_zero {m : ℕ} (hm : 1 ≤ m) :
    productComplexVarianceLimit m ~[𝓝[>] 0] fun T : ℝ ↦ ((-1 : ℝ) ^ (m - 1) /
      ((m - 1).factorial : ℝ)) * (2 : ℝ) ^ (m - 1) * (Real.log T) ^ (m - 1) * T ^ 2 :=
  ((microV_equiv le_rfl hm).congr_left (Eventually.of_forall fun T ↦
    (productComplexVarianceLimit_eq m T).symm)).congr_right (Eventually.of_forall fun _ ↦ by
      simp [leadF, leadC])

/-- Small-$\mathcal{T}$ asymptotic (`\eqref{EVproductsmallT}`) for $E^{(4)}(\mathcal{T})$. -/
theorem isEquivalent_product_symplecticExpected_nhdsGT_zero {m : ℕ} (hm : 1 ≤ m) :
    productSymplecticExpectedLimit m ~[𝓝[>] 0] fun T : ℝ ↦ ((-1 : ℝ) ^ (m - 1) /
      ((m - 1).factorial : ℝ)) * (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (2 * m - 1) *
      (Real.log T) ^ (m - 1) * T ^ 4 :=
  ((microE_equiv (d := 2) (by omega) hm).congr_left (Eventually.of_forall fun T ↦
    (productSymplecticExpectedLimit_eq m T).symm)).congr_right (Eventually.of_forall fun _ ↦ by
      dsimp [leadF, leadC]; rw [mul_comm m 2]; norm_num)

/-- Small-$\mathcal{T}$ asymptotic (`\eqref{EVproductsmallT}`) for $V^{(4)}(\mathcal{T})$. -/
theorem isEquivalent_product_symplecticVariance_nhdsGT_zero {m : ℕ} (hm : 1 ≤ m) :
    productSymplecticVarianceLimit m ~[𝓝[>] 0] fun T : ℝ ↦ ((-1 : ℝ) ^ (m - 1) /
      ((m - 1).factorial : ℝ)) * (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (2 * m - 1) *
      (Real.log T) ^ (m - 1) * T ^ 4 :=
  ((microV_equiv (d := 2) (by omega) hm).congr_left (Eventually.of_forall fun T ↦
    (productSymplecticVarianceLimit_eq m T).symm)).congr_right (Eventually.of_forall fun _ ↦ by
      dsimp [leadF, leadC]; rw [mul_comm m 2]; norm_num)

/-- Erratum 3 (`ABEv2.tex`, Prop. A.2, line 2019): at $m = 0$, the integrand of
$G^{0,1}_{1,1}(1; 0 \mid z)$ has residue $1$ at $s = 0$ and zero residue at every $w \ne 0$. -/
theorem erratum_meijerG_zero_pole_residue {z : ℂ} (hz : z ≠ 0) (j : ℕ) :
    TauCeti.Contour.residue (meijerGIntegrand 0 1 1 1 (fun _ ↦ 1) (productLowerParams 0 j) z) 0 =
        1 ∧ (∀ w : ℂ, w ≠ 0 → TauCeti.Contour.residue
          (meijerGIntegrand 0 1 1 1 (fun _ ↦ 1) (productLowerParams 0 j) z) w = 0) := by
  simp only [show productLowerParams 0 j = fun _ ↦ 0 from funext fun _ ↦ by
    rw [productLowerParams_def, ite_eq_right (Nat.not_lt_zero _)],
    residue_meijerGIntegrand_zero_one_one_one hz]; exact ⟨by simp, fun _ hw ↦ ite_eq_right hw⟩

/-- At $m = 1$, the small-$\mathcal{T}$ asymptotic `\eqref{EVproductsmallT}` for
$E^{(2)}(\mathcal{T})$ reduces to $E^{(2)}(\mathcal{T}) \sim \mathcal{T}^2$, agreeing with
`\eqref{EVMLsmallT}` at $(b, c) = (1, 0)$ (`ABEv2.tex`, line 652). -/
theorem isEquivalent_product_complexExpected_one_nhdsGT_zero :
    productComplexExpectedLimit 1 ~[𝓝[>] 0] fun T : ℝ ↦ T ^ 2 :=
  (isEquivalent_product_complexExpected_nhdsGT_zero le_rfl).congr_right
    (Eventually.of_forall fun T ↦ by simp)

/-- At $m = 1$, the small-$\mathcal{T}$ asymptotic `\eqref{EVproductsmallT}` for
$V^{(2)}(\mathcal{T})$ reduces to $V^{(2)}(\mathcal{T}) \sim \mathcal{T}^2$, agreeing with
`\eqref{EVMLsmallT}` at $(b, c) = (1, 0)$ (`ABEv2.tex`, line 652). -/
theorem isEquivalent_product_complexVariance_one_nhdsGT_zero :
    productComplexVarianceLimit 1 ~[𝓝[>] 0] fun T : ℝ ↦ T ^ 2 :=
  (isEquivalent_product_complexVariance_nhdsGT_zero le_rfl).congr_right
    (Eventually.of_forall fun T ↦ by simp)

/-- At $m = 1$, the small-$\mathcal{T}$ asymptotic `\eqref{EVproductsmallT}` for
$E^{(4)}(\mathcal{T})$ reduces to $E^{(4)}(\mathcal{T}) \sim 2 \mathcal{T}^4$, agreeing with
`\eqref{EVMLsmallT}` at $(b, c) = (1, 0)$ (`ABEv2.tex`, line 652). -/
theorem isEquivalent_product_symplecticExpected_one_nhdsGT_zero :
    productSymplecticExpectedLimit 1 ~[𝓝[>] 0] fun T : ℝ ↦ 2 * T ^ 4 :=
  (isEquivalent_product_symplecticExpected_nhdsGT_zero le_rfl).congr_right
    (Eventually.of_forall fun T ↦ by simp)

/-- At $m = 1$, the small-$\mathcal{T}$ asymptotic `\eqref{EVproductsmallT}` for
$V^{(4)}(\mathcal{T})$ reduces to $V^{(4)}(\mathcal{T}) \sim 2 \mathcal{T}^4$, agreeing with
`\eqref{EVMLsmallT}` at $(b, c) = (1, 0)$ (`ABEv2.tex`, line 652). -/
theorem isEquivalent_product_symplecticVariance_one_nhdsGT_zero :
    productSymplecticVarianceLimit 1 ~[𝓝[>] 0] fun T : ℝ ↦ 2 * T ^ 4 :=
  (isEquivalent_product_symplecticVariance_nhdsGT_zero le_rfl).congr_right
    (Eventually.of_forall fun T ↦ by simp)

/-- Exact algebraic agreement between the $m = 1$ leading coefficient of `\eqref{EVproductsmallT}`
and the $(b, c) = (1, 0)$ coefficient of `\eqref{EVMLsmallT}` for $\beta \in \{2, 4\}$
(`ABEv2.tex`, line 652). -/
theorem productSmallT_one_eq_mittagLeffler_rhs {β : ℝ} (hβ : β = 2 ∨ β = 4) (T : ℝ) :
    ((β / (2 * 1)) ^ ((β + 2 * 0) / (2 * 1)) /
        Real.Gamma ((β + 2 * 0) / (2 * 1) + 1) * T ^ (β + 2 * 0)) =
      if β = 2 then T ^ 2 else 2 * T ^ 4 := by
  rcases hβ with rfl | rfl
  · norm_num [Real.Gamma_two]
  · have hG3 : Real.Gamma (3 : ℝ) = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hT4 : T ^ (4 : ℝ) = T ^ (4 : ℕ) := Real.rpow_natCast T 4
    norm_num [hG3, hT4]

end Papers.arxiv_2206_08815
