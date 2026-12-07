module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Chaouchi, M. Kostić, D. Velinov,
   "Metrical almost periodicity: Levitan and Bebutov concepts", arXiv:2209.13576,
   https://arxiv.org/abs/2209.13576. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Wave.EuclideanWave
public import Papers.arxiv_2209_13576.Defs
public import TauCeti.Analysis.PDE.Wave.DAlembert

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2209_13576.MultiDimLevitan
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Wave Equation Applications of Metrical Levitan and Bebutov Periodicity

Formalization of Subsection 3.3 of B. Chaouchi, M. Kostić, and D. Velinov (`arXiv:2209.13576v1`),
covering the classical Cauchy problem and preservation of Levitan `N`-almost periodicity and
uniform Poisson (`c`-)stability for the wave equation in `ℝ³`, `ℝ²`, and `ℝ`.

## Main declarations

- `waveKirchhoff3D`, `waveKirchhoff3D_eq_expanded`, `waveKirchhoff3D_solves_waveEq`,
  `waveKirchhoff3D_isLevitanNAlmostPeriodic`, `waveKirchhoff3D_isUniformlyPoissonStable`.
- `integrableOn_inv_sqrt_one_sub_norm_sq_ball`, `integral_inv_sqrt_one_sub_norm_sq_ball`,
  `wavePoisson2D`, `wavePoisson2DNormalized`, `wavePoisson2D_eq_two_pi_mul_normalized`,
  `wavePoisson2DNormalized_time_zero`, `wavePoisson2D_isLevitanNAlmostPeriodic`,
  `wavePoisson2D_isUniformlyPoissonStable`, `wavePoisson2DNormalized_isLevitanNAlmostPeriodic`,
  `wavePoisson2DNormalized_isUniformlyPoissonStable`.
- `waveDAlembert1D`, `waveDAlembert1D_eq`, `waveDAlembert1D_solves_waveEq`,
  `waveDAlembert1D_isUniformlyPoissonCStable`, `waveDAlembert1D_isUniformlyPoissonCStable_univ`.

## Source correspondence

- `main.tex` lines 814–860 (Subsection 3.3).
-/

public section

namespace Papers.arxiv_2209_13576

open Filter MeasureTheory Metric Set Topology
open scoped Laplacian

/-! ### Subsection 3.3: Wave Equation in `ℝ³`, `ℝ²`, and `ℝ` -/

section WaveEquations

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma hasDerivAt_const_mul_id (a s : ℝ) : HasDerivAt (fun r : ℝ ↦ a * r) a s := by
  simpa using (hasDerivAt_id s).const_mul a

private lemma abs_clm_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {σ : E} (hσ : ‖σ‖ ≤ 1) : |L σ| ≤ ‖L‖ :=
  (Real.norm_eq_abs _ ▸ L.le_opNorm σ).trans (mul_le_of_le_one_right (norm_nonneg L) hσ)

private lemma abs_comb3_sub_le {c₁ c₂ c₃ a₁ a₂ b₁ b₂ d₁ d₂ B₁ B₂ B₃ : ℝ}
    (ha : |a₁ - a₂| ≤ B₁) (hb : |b₁ - b₂| ≤ B₂) (hd : |d₁ - d₂| ≤ B₃) :
    |(c₁ * a₁ + c₂ * b₁ + c₃ * d₁) - (c₁ * a₂ + c₂ * b₂ + c₃ * d₂)| ≤
      |c₁| * B₁ + |c₂| * B₂ + |c₃| * B₃ := by
  rw [show (c₁ * a₁ + c₂ * b₁ + c₃ * d₁) - (c₁ * a₂ + c₂ * b₂ + c₃ * d₂) =
    c₁ * (a₁ - a₂) + c₂ * (b₁ - b₂) + c₃ * (d₁ - d₂) by ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (by simp only [abs_mul]; gcongr)

private lemma isLevitanNAlmostPeriodic_of_shift_bound {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {F : EuclideanSpace ℝ (Fin n) → Y} {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Continuous U)
    (hF_ap : IsLevitanNAlmostPeriodic F) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 < C)
    (hsh : ∀ N ≥ 0, ∀ δ ≥ 0, ∀ τ : EuclideanSpace ℝ (Fin n),
      (∀ w ∈ closedBall 0 (N + R), ‖F (w + τ) - F w‖ ≤ δ) →
      ∀ x ∈ closedBall 0 N, |U (x + τ) - U x| ≤ C * δ) :
    IsLevitanNAlmostPeriodic U := by
  rcases isLevitanNAlmostPeriodicType1_iff.mp (isLevitanNAlmostPeriodic_iff_type1.mp hF_ap) with
    ⟨_, freqs, hfreqs⟩
  refine isLevitanNAlmostPeriodic_iff_type1.mpr (isLevitanNAlmostPeriodicType1_iff.mpr
    ⟨hU, freqs, fun N hN ε hε ↦ ?_⟩)
  rcases hfreqs (N + R) (add_pos_of_pos_of_nonneg hN hR) (ε / C) (div_pos hε hC) with
    ⟨k, hk, δ, hδ, hτ⟩
  exact ⟨k, hk, δ, hδ, fun τ hm ↦ mem_almostPeriodSet_iff.mpr fun x hx ↦
    (hsh N hN.le (ε / C) (div_pos hε hC).le τ (fun w hw ↦ mem_almostPeriodSet_iff.mp (hτ τ hm)
      w (mem_closedBall_zero_iff.mp hw)) x (mem_closedBall_zero_iff.mpr hx)).trans_eq
      (mul_div_cancel₀ ε hC.ne')⟩

private lemma isUniformlyPoissonStable_of_shift_bound {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {F : EuclideanSpace ℝ (Fin n) → Y} {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Continuous U)
    (hF_ps : IsUniformlyPoissonStable F) {R C : ℝ} (hC : 0 < C)
    (hsh : ∀ N ≥ 0, ∀ δ ≥ 0, ∀ τ : EuclideanSpace ℝ (Fin n),
      (∀ w ∈ closedBall 0 (N + R), ‖F (w + τ) - F w‖ ≤ δ) →
      ∀ x ∈ closedBall 0 N, |U (x + τ) - U x| ≤ C * δ) :
    IsUniformlyPoissonStable U := by
  rcases isUniformlyPoissonStable_iff.mp hF_ps with ⟨_, τ, hnorm, hconv⟩
  refine isUniformlyPoissonStable_iff.mpr ⟨hU, τ, hnorm, fun K hcK ε hε ↦ ?_⟩
  rcases hcK.isBounded.subset_closedBall 0 with ⟨M₀, hM₀⟩
  rcases hconv (closedBall 0 (max M₀ 0 + R)) (isCompact_closedBall 0 (max M₀ 0 + R)) (ε / C)
    (div_pos hε hC) with ⟨k₀, hk₀⟩
  exact ⟨k₀, fun k hk x hx ↦ (hsh (max M₀ 0) (le_max_right _ _) (ε / C) (div_pos hε hC).le (τ k)
    (hk₀ k hk) x (closedBall_subset_closedBall (le_max_left _ _) (hM₀ hx))).trans_eq
    (mul_div_cancel₀ ε hC.ne')⟩

/-! #### 1. Three-dimensional Kirchhoff formula -/

/-- Three-dimensional Kirchhoff wave operator with wave speed `d`:
`u(t, x) = kirchhoffWaveOp g (d⁻¹ • h) 0 (d * t) x` (`main.tex:824-829`). -/
noncomputable def waveKirchhoff3D (d : ℝ) (g h : EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  TauCeti.kirchhoffWaveOp g (d⁻¹ • h) 0 (d * t) x

/-- Function-level definitional formula for `waveKirchhoff3D`. -/
theorem waveKirchhoff3D_def (d : ℝ) (g h : EuclideanSpace ℝ (Fin 3) → ℝ) :
    waveKirchhoff3D d g h = fun t x ↦ TauCeti.kirchhoffWaveOp g (d⁻¹ • h) 0 (d * t) x := by rfl

/-- Pointwise evaluation formula for `waveKirchhoff3D`. -/
@[simp] theorem waveKirchhoff3D_apply (d : ℝ) (g h : EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    waveKirchhoff3D d g h t x = TauCeti.kirchhoffWaveOp g (d⁻¹ • h) 0 (d * t) x := by rfl

/-- Expanded spherical-means representation of `waveKirchhoff3D` (`main.tex:826-828`). -/
theorem waveKirchhoff3D_eq_expanded {d : ℝ} (hd : d ≠ 0) {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ 1 g) (h : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    waveKirchhoff3D d g h t x = TauCeti.sphericalMean g (d * t) x +
      (d * t) * TauCeti.radialDerivSphericalMean g (d * t) x +
      t * TauCeti.sphericalMean h (d * t) x := by
  rw [waveKirchhoff3D_apply, TauCeti.kirchhoffWaveOp_eq_expanded hg,
    TauCeti.kirchhoffWaveOpExpanded_def, sub_zero, smul_eq_mul, smul_eq_mul,
    TauCeti.sphericalMean_smul, smul_eq_mul]
  congr 1; field_simp [hd]

/-- Classical Cauchy-problem theorem for `waveKirchhoff3D`: for `d ≠ 0`, `g ∈ C³`, `h ∈ C²`,
`u(t, x) = waveKirchhoff3D d g h t x` is `C²` on `ℝ × ℝ³`, satisfies `u(0, x) = g(x)`,
`∂_t u(0, x) = h(x)`, and `∂_t^2 u = d^2 Δ_x u` (`main.tex:818-830`). -/
theorem waveKirchhoff3D_solves_waveEq {d : ℝ} (hd : d ≠ 0)
    {g h : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ waveKirchhoff3D d g h p.1 p.2) ∧
      (∀ x, waveKirchhoff3D d g h 0 x = g x) ∧
      (∀ x, deriv (fun s ↦ waveKirchhoff3D d g h s x) 0 = h x) ∧
      ∀ t x, deriv (deriv (fun s ↦ waveKirchhoff3D d g h s x)) t =
        d ^ 2 * Δ (fun y ↦ waveKirchhoff3D d g h t y) x := by
  have hK2 : ContDiff ℝ 2 (fun p : ℝ × E3 ↦ TauCeti.kirchhoffWaveOp g (d⁻¹ • h) 0 p.1 p.2) :=
    TauCeti.contDiff_kirchhoffWaveOp (k := (2 : ℕ∞)) hg (hh.const_smul d⁻¹) 0
  refine ⟨hK2.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd), fun x ↦ ?_,
    fun x ↦ ?_, fun t x ↦ ?_⟩
  · rw [waveKirchhoff3D_apply, mul_zero]
    exact TauCeti.kirchhoffWaveOp_self (hg.of_le (by norm_num)) (d⁻¹ • h) 0 x
  · have htime : ContDiff ℝ 1 (fun r : ℝ ↦ TauCeti.kirchhoffWaveOp g (d⁻¹ • h) 0 r x) :=
      (hK2.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
    have hdiff0 : HasDerivAt (fun r ↦ TauCeti.kirchhoffWaveOp g (d⁻¹ • h) 0 r x)
        (deriv (fun r ↦ TauCeti.kirchhoffWaveOp g (d⁻¹ • h) 0 r x) 0) (d * 0) := by
      simpa only [mul_zero] using (htime.differentiable one_ne_zero 0).hasDerivAt
    rw [show (fun s ↦ waveKirchhoff3D d g h s x) =
        (fun r ↦ TauCeti.kirchhoffWaveOp g (d⁻¹ • h) 0 r x) ∘ (fun s ↦ d * s) from rfl,
      (hdiff0.comp 0 (hasDerivAt_const_mul_id d 0)).deriv, TauCeti.deriv_kirchhoffWaveOp_self
      (f := g) (g := d⁻¹ • h) (hg.of_le (by norm_num)) ((hh.const_smul d⁻¹).of_le one_le_two) 0 x]
    change (d⁻¹ * h x) * d = h x; field_simp [hd]
  · have htime2 : ContDiff ℝ 2 (fun r : ℝ ↦ TauCeti.kirchhoffWaveOp g (d⁻¹ • h) 0 r x) :=
      hK2.comp (contDiff_id.prodMk contDiff_const)
    have hd1 (s : ℝ) : deriv (fun r ↦ waveKirchhoff3D d g h r x) s =
        d * deriv (fun r ↦ TauCeti.kirchhoffWaveOp g (d⁻¹ • h) 0 r x) (d * s) :=
      (((htime2.of_le one_le_two).differentiable one_ne_zero (d * s)).hasDerivAt.comp s
        (hasDerivAt_const_mul_id d s)).deriv.trans (mul_comm _ d)
    have hcomp2 : HasDerivAt
        (fun s ↦ d * deriv (fun r ↦ TauCeti.kirchhoffWaveOp g (d⁻¹ • h) 0 r x) (d * s))
        (d * (deriv (deriv (fun r ↦ TauCeti.kirchhoffWaveOp g (d⁻¹ • h) 0 r x)) (d * t) * d)) t :=
      ((htime2.deriv'.differentiable one_ne_zero (d * t)).hasDerivAt.comp t
        (hasDerivAt_const_mul_id d t)).const_mul d
    have hwave : deriv (deriv (fun r ↦ TauCeti.kirchhoffWaveOp g (d⁻¹ • h) 0 r x)) (d * t) =
        Δ (fun y ↦ TauCeti.kirchhoffWaveOp g (d⁻¹ • h) 0 (d * t) y) x := sub_eq_zero.mp
      (TauCeti.kirchhoffWaveOp_waveEq (by rw [finrank_euclideanSpace_fin]) hg
        (hh.const_smul d⁻¹) 0 (d * t) x)
    rw [funext hd1, hcomp2.deriv, hwave]; simp_rw [← waveKirchhoff3D_apply]; ring

private lemma abs_average_toSphere_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {φ : sphere (0 : E) 1 → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hφ : ∀ θ, |φ θ| ≤ δ) :
    |⨍ θ : sphere (0 : E) 1, φ θ ∂(volume : Measure E).toSphere| ≤ δ := by
  let μ := (volume : Measure E).toSphere
  have hpos : 0 < μ.real univ := ENNReal.toReal_pos
    (mt Measure.measure_univ_eq_zero.mp (volume : Measure E).toSphere_ne_zero) (measure_ne_top _ _)
  rw [average_eq, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_)
    (inv_pos.mpr hpos).le).trans_eq (inv_mul_cancel_left₀ hpos.ne' δ)
  by_cases hint : Integrable (fun θ ↦ |φ θ|) μ
  · exact (integral_mono hint (integrable_const δ) hφ).trans_eq (by simp [smul_eq_mul])
  · rw [integral_undef hint]; exact mul_nonneg ENNReal.toReal_nonneg hδ

private lemma mem_closedBall_add_smul_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {r N : ℝ} (hx : x ∈ closedBall 0 N) (θ : sphere (0 : E) 1) :
    x + r • (θ : E) ∈ closedBall 0 (N + |r|) := by
  rw [mem_closedBall_zero_iff]
  exact (norm_add_le x (r • (θ : E))).trans (by
    rw [norm_smul, norm_eq_of_mem_sphere θ, Real.norm_eq_abs, mul_one]
    exact add_le_add (mem_closedBall_zero_iff.mp hx) le_rfl)

private lemma sphericalMean_shift_le (φ : E3 → ℝ) (hφ : Continuous φ) (r : ℝ) {N δ : ℝ}
    (hδ : 0 ≤ δ) (τ : E3) (hτ : ∀ w ∈ closedBall 0 (N + |r|), |φ (w + τ) - φ w| ≤ δ)
    {x : E3} (hx : x ∈ closedBall 0 N) :
    |TauCeti.sphericalMean φ r (x + τ) - TauCeti.sphericalMean φ r x| ≤ δ := by
  have hi (y : E3) : Integrable (fun θ : sphere (0 : E3) 1 ↦ φ (y + r • (θ : E3)))
      (volume : Measure E3).toSphere :=
    (hφ.comp ((continuous_subtype_val.const_smul r).const_add y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [add_comm x τ, ← TauCeti.sphericalMean_comp_add_left φ τ r x, ← TauCeti.sphericalMean_sub
    (by simpa only [add_assoc] using hi (τ + x)) (hi x), TauCeti.sphericalMean_def]
  exact abs_average_toSphere_le hδ fun θ ↦ by
    rw [Pi.sub_apply, add_comm τ _]; exact hτ _ (mem_closedBall_add_smul_sphere hx θ)

private lemma waveKirchhoff3D_shift_bound_all {d : ℝ} {g h : E3 → ℝ} (hg : ContDiff ℝ 1 g)
    (hh : Continuous h) (t₀ : ℝ) {N δ : ℝ} (hδ : 0 ≤ δ) (τ : E3)
    (hτ : ∀ w ∈ closedBall 0 (N + |d * t₀|),
      ‖(g (w + τ), fderiv ℝ g (w + τ), h (w + τ)) - (g w, fderiv ℝ g w, h w)‖ ≤ δ)
    {x : E3} (hx : x ∈ closedBall 0 N) :
    |waveKirchhoff3D d g h t₀ (x + τ) - waveKirchhoff3D d g h t₀ x| ≤
      (1 + |d * t₀| + |t₀|) * δ := by
  by_cases hd : d = 0
  · subst hd; simp only [waveKirchhoff3D_apply, zero_mul,
      TauCeti.kirchhoffWaveOp_self hg _ 0 (x + τ), TauCeti.kirchhoffWaveOp_self hg _ 0 x]
    exact ((le_max_left _ _).trans (hτ x (closedBall_subset_closedBall (by simp) hx))).trans
      (le_mul_of_one_le_left hδ (by simp [abs_nonneg]))
  · let r := d * t₀
    have hbg := sphericalMean_shift_le g hg.continuous r hδ τ
      (fun w hw ↦ (le_max_left _ _).trans (hτ w hw)) hx
    have hbh := sphericalMean_shift_le h hh r hδ τ
      (fun w hw ↦ ((le_max_right _ _).trans (le_max_right _ _)).trans (hτ w hw)) hx
    let hcval : Continuous (fun θ : sphere (0 : E3) 1 ↦ (θ : E3)) := continuous_subtype_val
    have hi_dg (y : E3) : Integrable (fun θ : sphere (0 : E3) 1 ↦
        fderiv ℝ g (y + r • (θ : E3)) (θ : E3)) (volume : Measure E3).toSphere :=
      (((hg.continuous_fderiv one_ne_zero).comp ((hcval.const_smul r).const_add y)).clm_apply
        hcval).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hbdg : |TauCeti.radialDerivSphericalMean g r (x + τ) -
        TauCeti.radialDerivSphericalMean g r x| ≤ δ := by
      rw [TauCeti.radialDerivSphericalMean_def, TauCeti.radialDerivSphericalMean_def,
        ← average_sub (by simpa only [add_right_comm x τ] using hi_dg (x + τ)) (hi_dg x)]
      refine abs_average_toSphere_le hδ fun θ ↦ ?_
      rw [Pi.sub_apply, add_right_comm x τ (r • (θ : E3)), ← sub_apply]
      exact (abs_clm_apply_le _ (norm_eq_of_mem_sphere θ).le).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans
          (hτ _ (mem_closedBall_add_smul_sphere hx θ)))
    rw [waveKirchhoff3D_eq_expanded hd hg h t₀ (x + τ), waveKirchhoff3D_eq_expanded hd hg h t₀ x]
    have hle := abs_comb3_sub_le (c₁ := 1) (c₂ := r) (c₃ := t₀) hbg hbdg hbh
    simp only [one_mul, abs_one] at hle; exact hle.trans_eq (by ring)

private lemma waveKirchhoff3D_continuous {d : ℝ} {g h : E3 → ℝ} (hg : ContDiff ℝ 1 g)
    (hh : Continuous h) (t₀ : ℝ) : Continuous (fun x ↦ waveKirchhoff3D d g h t₀ x) :=
  (TauCeti.contDiff_kirchhoffWaveOp (k := 0) hg (contDiff_zero.mpr (hh.const_smul d⁻¹))
    0).continuous.comp (continuous_const.prodMk continuous_id)

/-- For fixed `d ≠ 0`, `t₀ : ℝ`, and `g ∈ C¹(ℝ³)`, `x ↦ waveKirchhoff3D d g h t₀ x` is Levitan
`N`-almost periodic whenever `(g, Df, h)` is Levitan `N`-almost periodic (`main.tex:830-832`). -/
theorem waveKirchhoff3D_isLevitanNAlmostPeriodic {d : ℝ} (_hd : d ≠ 0)
    {g h : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ 1 g) (t₀ : ℝ)
    (hgh_ap : IsLevitanNAlmostPeriodic (fun x ↦ (g x, fderiv ℝ g x, h x))) :
    IsLevitanNAlmostPeriodic (fun x ↦ waveKirchhoff3D d g h t₀ x) :=
  have hh := (isLevitanNAlmostPeriodicType1_iff.mp
    (isLevitanNAlmostPeriodic_iff_type1.mp hgh_ap)).1.snd.snd
  isLevitanNAlmostPeriodic_of_shift_bound (waveKirchhoff3D_continuous hg hh t₀) hgh_ap
    (abs_nonneg (d * t₀)) (by positivity) fun _ _ _ hδ τ hτ _ hx ↦
    waveKirchhoff3D_shift_bound_all hg hh t₀ hδ τ hτ hx

/-- For fixed `d ≠ 0`, `t₀ : ℝ`, and `g ∈ C¹(ℝ³)`, `x ↦ waveKirchhoff3D d g h t₀ x` is uniformly
Poisson stable whenever `(g, Df, h)` is uniformly Poisson stable (`main.tex:830-832`). -/
theorem waveKirchhoff3D_isUniformlyPoissonStable {d : ℝ} (_hd : d ≠ 0)
    {g h : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ 1 g) (t₀ : ℝ)
    (hgh_ps : IsUniformlyPoissonStable (fun x ↦ (g x, fderiv ℝ g x, h x))) :
    IsUniformlyPoissonStable (fun x ↦ waveKirchhoff3D d g h t₀ x) :=
  have hh := (isUniformlyPoissonStable_iff.mp hgh_ps).1.snd.snd
  isUniformlyPoissonStable_of_shift_bound (waveKirchhoff3D_continuous hg hh t₀) hgh_ps
    (R := |d * t₀|) (by positivity) fun _ _ _ hδ τ hτ _ hx ↦
    waveKirchhoff3D_shift_bound_all hg hh t₀ hδ τ hτ hx

/-! #### 2. Two-dimensional Poisson formula -/

private lemma toSphere_real_univ_fin_two :
    (volume : Measure E2).toSphere.real univ = 2 * Real.pi := by
  have h := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (E := E2) (μ := volume) (R := 1)
  have hint : ∫ s in Ioo (0 : ℝ) 1, s ^ (Module.finrank ℝ E2 - 1) = 1 / 2 := by
    rw [finrank_euclideanSpace_fin, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]; simp [integral_id]
  have hvol : (volume : Measure E2).real (Metric.ball 0 1) = Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_nonneg]
  rw [hint, hvol] at h; linarith

private lemma integrableOn_and_integral_Ioo_div_sqrt :
    IntegrableOn (fun s : ℝ ↦ s / Real.sqrt (1 - s ^ 2)) (Ioo 0 1) volume ∧
      ∫ s in Ioo (0 : ℝ) 1, s / Real.sqrt (1 - s ^ 2) = 1 := by
  let f : ℝ → ℝ := fun s ↦ s / Real.sqrt (1 - s ^ 2)
  let b : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hb_mem (k : ℕ) : b k ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) k])), sub_lt_self _ (by positivity)⟩
  have hb_tend : Tendsto b atTop (𝓝 1) := by
    simpa [b] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
      Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0))
  have hφ : AECover (volume.restrict (Ioo (0 : ℝ) 1)) atTop (fun k ↦ Icc 0 (b k)) :=
    aecover_Ioo_of_Icc tendsto_const_nhds hb_tend
  have hf_cont (k) : ContinuousOn f (Icc 0 (b k)) :=
    continuousOn_id.div (continuous_const.sub (continuous_pow 2)).sqrt.continuousOn fun s hs ↦
      Real.sqrt_ne_zero'.mpr (by nlinarith [hs.1, hs.2.trans_lt (hb_mem k).2])
  have hfi : ∀ k, IntegrableOn f (Icc 0 (b k)) (volume.restrict (Ioo 0 1)) := fun k ↦
    (hf_cont k).integrableOn_Icc.restrict
  have hnng : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioo 0 1)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ div_nonneg hs.1.le (Real.sqrt_nonneg _)
  have hint_eq (k) : ∫ s in Icc 0 (b k), f s ∂(volume.restrict (Ioo 0 1)) =
      1 - Real.sqrt (1 - (b k) ^ 2) := by
    rw [Measure.restrict_restrict measurableSet_Icc, show Icc 0 (b k) ∩ Ioo (0 : ℝ) 1 = Ioc 0 (b k)
      from by ext s; exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩,
        fun h ↦ ⟨⟨h.1.le, h.2⟩, h.1, h.2.trans_lt (hb_mem k).2⟩⟩,
      ← intervalIntegral.integral_of_le (hb_mem k).1.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -Real.sqrt (1 - t ^ 2))
        (fun s hs ↦ by
          rw [uIcc_of_le (hb_mem k).1.le] at hs
          have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2.trans_lt (hb_mem k).2]
          refine (((hasDerivAt_pow 2 s).const_sub (1 : ℝ)).sqrt hpos.ne').neg.congr_deriv ?_
          dsimp [f]; ring) ((hf_cont k).intervalIntegrable_of_Icc (hb_mem k).1.le)]
    simp; ring
  have htend_val : Tendsto (fun k ↦ ∫ s in Icc 0 (b k), f s ∂(volume.restrict (Ioo 0 1)))
      atTop (𝓝 1) := by
    simp_rw [hint_eq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)).continuousAt.tendsto.comp
        hb_tend)
  exact ⟨hφ.integrable_of_integral_tendsto_of_nonneg_ae 1 hfi hnng htend_val,
    hφ.integral_eq_of_tendsto_of_nonneg_ae 1 hnng hfi htend_val⟩

/-- Integrability of `(1 - ‖σ‖^2)^{-1/2}` on `B_1(0) ⊆ ℝ^2` (`main.tex:842-843`). -/
theorem integrableOn_inv_sqrt_one_sub_norm_sq_ball :
    IntegrableOn (fun σ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖σ‖ ^ 2))⁻¹)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume := by
  let rad : ℝ → ℝ := fun r ↦ (Real.sqrt (1 - r ^ 2))⁻¹
  have hint_rad : IntegrableOn (fun y : ℝ ↦ y ^ (Module.finrank ℝ E2 - 1) • rad y) (Ioo 0 1) := by
    rw [finrank_euclideanSpace_fin]
    simpa [rad, smul_eq_mul, div_eq_mul_inv] using integrableOn_and_integral_Ioo_div_sqrt.1
  rw [show (fun σ : E2 ↦ (Real.sqrt (1 - ‖σ‖ ^ 2))⁻¹) = fun σ ↦ rad ‖σ - 0‖ by ext σ; simp [rad]]
  exact TauCeti.integrableOn_fun_norm_sub_addHaar.mpr hint_rad

/-- Exact value `∫_{B_1(0)} (1 - ‖σ‖^2)^{-1/2} dσ = 2π` on `ℝ^2` via
`TauCeti.setIntegral_ball_zero_eq_integral_Ioo`. -/
theorem integral_inv_sqrt_one_sub_norm_sq_ball :
    ∫ σ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (Real.sqrt (1 - ‖σ‖ ^ 2))⁻¹ =
      2 * Real.pi := by
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo integrableOn_inv_sqrt_one_sub_norm_sq_ball,
    finrank_euclideanSpace_fin]
  have hcongr : ∀ s ∈ Ioo (0 : ℝ) 1, s ^ (2 - 1) • ∫ θ : Metric.sphere (0 : E2) 1,
      (Real.sqrt (1 - ‖s • (θ : E2)‖ ^ 2))⁻¹ ∂volume.toSphere =
      (2 * Real.pi) * (s / Real.sqrt (1 - s ^ 2)) := fun s hs ↦ by
    have hnorm (θ : Metric.sphere (0 : E2) 1) : ‖s • (θ : E2)‖ = s := by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
    simp_rw [hnorm, integral_const, smul_eq_mul, toSphere_real_univ_fin_two, div_eq_mul_inv]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    integrableOn_and_integral_Ioo_div_sqrt.2, mul_one]

private noncomputable def poissonCombo (c₁ c₂ c₃ r : ℝ) (g h : E2 → ℝ) (x : E2) : ℝ :=
  c₁ * (∫ σ in Metric.ball 0 1, g (x + r • σ) / Real.sqrt (1 - ‖σ‖ ^ 2)) +
    c₂ * (∫ σ in Metric.ball 0 1, fderiv ℝ g (x + r • σ) σ / Real.sqrt (1 - ‖σ‖ ^ 2)) +
    c₃ * (∫ σ in Metric.ball 0 1, h (x + r • σ) / Real.sqrt (1 - ‖σ‖ ^ 2))

/-- Two-dimensional Poisson formula literally as written in `main.tex:842-843`. -/
noncomputable def wavePoisson2D (d : ℝ) (g h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  poissonCombo d (d ^ 2 * t) (d * t) (d * t) g h x

/-- Function-level definitional formula for `wavePoisson2D`. -/
theorem wavePoisson2D_def (d : ℝ) (g h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    wavePoisson2D d g h = fun t x ↦
      d * (∫ σ in Metric.ball 0 1, g (x + (d * t) • σ) / Real.sqrt (1 - ‖σ‖ ^ 2)) +
      d ^ 2 * t * (∫ σ in Metric.ball 0 1,
        fderiv ℝ g (x + (d * t) • σ) σ / Real.sqrt (1 - ‖σ‖ ^ 2)) +
      d * t * (∫ σ in Metric.ball 0 1, h (x + (d * t) • σ) / Real.sqrt (1 - ‖σ‖ ^ 2)) := by rfl

/-- Pointwise evaluation formula for `wavePoisson2D`. -/
@[simp] theorem wavePoisson2D_apply (d : ℝ) (g h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D d g h t x =
      d * (∫ σ in Metric.ball 0 1, g (x + (d * t) • σ) / Real.sqrt (1 - ‖σ‖ ^ 2)) +
      d ^ 2 * t * (∫ σ in Metric.ball 0 1,
        fderiv ℝ g (x + (d * t) • σ) σ / Real.sqrt (1 - ‖σ‖ ^ 2)) +
      d * t * (∫ σ in Metric.ball 0 1, h (x + (d * t) • σ) / Real.sqrt (1 - ‖σ‖ ^ 2)) := by rfl

/-- Normalized 2D Poisson formula with exact `(2πd)⁻¹` prefactor restoring the Cauchy initial
condition `u(0, x) = g(x)`. -/
noncomputable def wavePoisson2DNormalized (d : ℝ) (g h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  poissonCombo (2 * Real.pi)⁻¹ ((d * t) / (2 * Real.pi)) (t / (2 * Real.pi)) (d * t) g h x

/-- Function-level definitional formula for `wavePoisson2DNormalized`. -/
theorem wavePoisson2DNormalized_def (d : ℝ) (g h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    wavePoisson2DNormalized d g h = fun t x ↦
      (2 * Real.pi)⁻¹ * (∫ σ in Metric.ball 0 1, g (x + (d * t) • σ) / Real.sqrt (1 - ‖σ‖ ^ 2)) +
      (d * t) / (2 * Real.pi) * (∫ σ in Metric.ball 0 1,
        fderiv ℝ g (x + (d * t) • σ) σ / Real.sqrt (1 - ‖σ‖ ^ 2)) +
      t / (2 * Real.pi) * (∫ σ in Metric.ball 0 1,
        h (x + (d * t) • σ) / Real.sqrt (1 - ‖σ‖ ^ 2)) := by rfl

/-- Pointwise evaluation formula for `wavePoisson2DNormalized`. -/
@[simp] theorem wavePoisson2DNormalized_apply (d : ℝ) (g h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2DNormalized d g h t x =
      (2 * Real.pi)⁻¹ * (∫ σ in Metric.ball 0 1, g (x + (d * t) • σ) / Real.sqrt (1 - ‖σ‖ ^ 2)) +
      (d * t) / (2 * Real.pi) * (∫ σ in Metric.ball 0 1,
        fderiv ℝ g (x + (d * t) • σ) σ / Real.sqrt (1 - ‖σ‖ ^ 2)) +
      t / (2 * Real.pi) * (∫ σ in Metric.ball 0 1,
        h (x + (d * t) • σ) / Real.sqrt (1 - ‖σ‖ ^ 2)) := by rfl

/-- Exact scaling relation between `wavePoisson2D` and `wavePoisson2DNormalized`. -/
theorem wavePoisson2D_eq_two_pi_mul_normalized (d : ℝ) (g h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D d g h t x = 2 * Real.pi * d * wavePoisson2DNormalized d g h t x := by
  rw [wavePoisson2D_apply, wavePoisson2DNormalized_apply]; field_simp [Real.pi_ne_zero]

/-- Initial value at `t = 0`: `wavePoisson2DNormalized d g h 0 x = g x`. -/
theorem wavePoisson2DNormalized_time_zero (d : ℝ) (g h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2DNormalized d g h 0 x = g x := by
  simp only [wavePoisson2DNormalized_apply, mul_zero, zero_mul, add_zero, zero_smul,
    div_eq_mul_inv, integral_const_mul, integral_inv_sqrt_one_sub_norm_sq_ball]
  field_simp [Real.pi_ne_zero]

private lemma ball_div_sqrt_bound {Y : Type*} [NormedAddCommGroup Y] {F : E2 → Y}
    {Φ : Y → E2 → ℝ} (hΦ_le : ∀ y σ, ‖σ‖ < 1 → |Φ y σ| ≤ ‖y‖) {x₀ : E2} {R M : ℝ}
    (hM : ∀ y ∈ closedBall x₀ R, ‖F y‖ ≤ M) {x : E2} {r : ℝ} (hx : ‖x - x₀‖ + |r| ≤ R)
    {σ : E2} (hσ : σ ∈ Metric.ball 0 1) :
    ‖Φ (F (x + r • σ)) σ / Real.sqrt (1 - ‖σ‖ ^ 2)‖ ≤ M * (Real.sqrt (1 - ‖σ‖ ^ 2))⁻¹ := by
  have hxσ : x + r • σ ∈ closedBall x₀ R := mem_closedBall_iff_norm.mpr <| by
    rw [add_sub_right_comm]; exact (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs]; nlinarith [mem_ball_zero_iff.mp hσ, abs_nonneg r])
  rw [div_eq_mul_inv, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_right ((hΦ_le _ _ (mem_ball_zero_iff.mp hσ)).trans (hM _ hxσ))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

private lemma integrableOn_ball_div_sqrt {Y : Type*} [NormedAddCommGroup Y] (F : E2 → Y)
    (hF : Continuous F) (Φ : Y → E2 → ℝ) (hΦ : Continuous (Function.uncurry Φ))
    (hΦ_le : ∀ y σ, ‖σ‖ < 1 → |Φ y σ| ≤ ‖y‖) (r : ℝ) (x : E2) :
    IntegrableOn (fun σ : E2 ↦ Φ (F (x + r • σ)) σ / Real.sqrt (1 - ‖σ‖ ^ 2))
      (Metric.ball 0 1) volume := by
  have hcomp := hΦ.comp ((hF.comp ((continuous_const (y := x)).add
    ((continuous_const (y := r)).smul continuous_id))).prodMk continuous_id)
  have hsqrt : Continuous (fun σ : E2 ↦ Real.sqrt (1 - ‖σ‖ ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))
  rcases (isCompact_closedBall x (|r| + 1)).exists_bound_of_continuousOn hF.continuousOn with
    ⟨M₀, hM⟩
  refine (integrableOn_inv_sqrt_one_sub_norm_sq_ball.const_mul (max M₀ 0)).mono'
    (hcomp.measurable.div hsqrt.measurable).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with σ hσ
  exact ball_div_sqrt_bound (M := max M₀ 0) hΦ_le (fun y hy ↦ (hM y hy).trans (le_max_left _ _))
    (by simp) hσ

private lemma continuous_ball_div_sqrt {Y : Type*} [NormedAddCommGroup Y] (F : E2 → Y)
    (hF : Continuous F) (Φ : Y → E2 → ℝ) (hΦ : Continuous (Function.uncurry Φ))
    (hΦ_le : ∀ y σ, ‖σ‖ < 1 → |Φ y σ| ≤ ‖y‖) (r : ℝ) :
    Continuous (fun x : E2 ↦
      ∫ σ in Metric.ball 0 1, Φ (F (x + r • σ)) σ / Real.sqrt (1 - ‖σ‖ ^ 2)) := by
  rw [continuous_iff_continuousAt]; intro x₀
  rcases (isCompact_closedBall x₀ (1 + |r|)).exists_bound_of_continuousOn hF.continuousOn with
    ⟨M₀, hM⟩
  refine ContinuousOn.continuousAt (s := closedBall x₀ 1) (continuousOn_of_dominated
    (bound := fun σ ↦ max M₀ 0 * (Real.sqrt (1 - ‖σ‖ ^ 2))⁻¹)
    (fun x _ ↦ (integrableOn_ball_div_sqrt F hF Φ hΦ hΦ_le r x).aestronglyMeasurable)
    (fun x hx ↦ ?_) (integrableOn_inv_sqrt_one_sub_norm_sq_ball.integrable.const_mul _)
    (Eventually.of_forall fun σ ↦ (hΦ.comp ((hF.comp (continuous_id.add
      (continuous_const (y := r • σ)))).prodMk continuous_const) |>.div_const _).continuousOn))
    (closedBall_mem_nhds x₀ zero_lt_one)
  filter_upwards [ae_restrict_mem measurableSet_ball] with σ hσ
  exact ball_div_sqrt_bound (M := max M₀ 0) hΦ_le (fun y hy ↦ (hM y hy).trans (le_max_left _ _))
    (add_le_add (mem_closedBall_iff_norm.mp hx) le_rfl) hσ

private lemma poissonCombo_ball_diff {Φ₁ Φ₂ : E2 → ℝ} {δ : ℝ}
    (hi₁ : IntegrableOn (fun σ ↦ Φ₁ σ / Real.sqrt (1 - ‖σ‖ ^ 2)) (Metric.ball 0 1) volume)
    (hi₂ : IntegrableOn (fun σ ↦ Φ₂ σ / Real.sqrt (1 - ‖σ‖ ^ 2)) (Metric.ball 0 1) volume)
    (hΦ : ∀ σ ∈ Metric.ball (0 : E2) 1, |Φ₁ σ - Φ₂ σ| ≤ δ) :
    |(∫ σ in Metric.ball 0 1, Φ₁ σ / Real.sqrt (1 - ‖σ‖ ^ 2)) -
      (∫ σ in Metric.ball 0 1, Φ₂ σ / Real.sqrt (1 - ‖σ‖ ^ 2))| ≤ 2 * Real.pi * δ := by
  rw [← integral_sub hi₁ hi₂]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hi₁.sub hi₂).abs
    (integrableOn_inv_sqrt_one_sub_norm_sq_ball.const_mul δ) ?_).trans_eq
    (by rw [integral_const_mul, integral_inv_sqrt_one_sub_norm_sq_ball, mul_comm]))
  filter_upwards [ae_restrict_mem measurableSet_ball] with σ hσ
  rw [Pi.sub_apply, ← sub_div, div_eq_mul_inv, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hΦ σ hσ) (inv_nonneg.mpr (Real.sqrt_nonneg _))

private lemma poissonCombo_continuous {g h : E2 → ℝ} (hg_cont : Continuous g)
    (hdg_cont : Continuous (fderiv ℝ g)) (hh_cont : Continuous h) (c₁ c₂ c₃ r : ℝ) :
    Continuous (poissonCombo c₁ c₂ c₃ r g h) := by
  let cs (F : E2 → ℝ) (hF : Continuous F) :=
    continuous_ball_div_sqrt F hF (fun a _ ↦ a) continuous_fst (fun _ _ _ ↦ le_rfl) r
  exact ((cs g hg_cont |>.const_mul c₁).fun_add (continuous_ball_div_sqrt (fderiv ℝ g) hdg_cont
    (fun L σ ↦ L σ) isBoundedBilinearMap_apply.continuous (fun L _ hσ ↦ abs_clm_apply_le L hσ.le)
    r |>.const_mul c₂)).fun_add (cs h hh_cont |>.const_mul c₃)

private lemma poissonCombo_shift_bound {g h : E2 → ℝ} (hg_cont : Continuous g)
    (hdg_cont : Continuous (fderiv ℝ g)) (hh_cont : Continuous h) (c₁ c₂ c₃ r : ℝ)
    {N δ : ℝ} (τ : E2) (hτ : ∀ w ∈ closedBall 0 (N + |r|),
      ‖(g (w + τ), fderiv ℝ g (w + τ), h (w + τ)) - (g w, fderiv ℝ g w, h w)‖ ≤ δ)
    {x : E2} (hx : x ∈ closedBall 0 N) :
    |poissonCombo c₁ c₂ c₃ r g h (x + τ) - poissonCombo c₁ c₂ c₃ r g h x| ≤
      (|c₁| + |c₂| + |c₃|) * (2 * Real.pi * δ) := by
  have hint_g := integrableOn_ball_div_sqrt g hg_cont (fun a _ ↦ a) continuous_fst
    (fun _ _ _ ↦ le_rfl) r
  have hint_h := integrableOn_ball_div_sqrt h hh_cont (fun a _ ↦ a) continuous_fst
    (fun _ _ _ ↦ le_rfl) r
  have hint_dg := integrableOn_ball_div_sqrt (fderiv ℝ g) hdg_cont (fun L σ ↦ L σ)
    isBoundedBilinearMap_apply.continuous (fun L _ hσ ↦ abs_clm_apply_le L hσ.le) r
  have hmem (σ : E2) (hσ : σ ∈ Metric.ball 0 1) : x + r • σ ∈ closedBall 0 (N + |r|) :=
    mem_closedBall_zero_iff.mpr <| (norm_add_le x (r • σ)).trans (by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [mem_closedBall_zero_iff.mp hx, mem_ball_zero_iff.mp hσ, abs_nonneg r])
  have hg_diff := poissonCombo_ball_diff (hint_g (x + τ)) (hint_g x) fun σ hσ ↦ by
    rw [add_right_comm x τ (r • σ)]; exact (le_max_left _ _).trans (hτ _ (hmem σ hσ))
  have hh_diff := poissonCombo_ball_diff (hint_h (x + τ)) (hint_h x) fun σ hσ ↦ by
    rw [add_right_comm x τ (r • σ)]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (hτ _ (hmem σ hσ))
  have hdg_diff := poissonCombo_ball_diff (hint_dg (x + τ)) (hint_dg x) fun σ hσ ↦ by
    rw [add_right_comm x τ (r • σ), ← sub_apply]
    exact (abs_clm_apply_le _ (mem_ball_zero_iff.mp hσ).le).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (hτ _ (hmem σ hσ)))
  exact (abs_comb3_sub_le hg_diff hdg_diff hh_diff).trans_eq (by ring)

private lemma poissonCombo_isLevitanNAlmostPeriodic {g h : E2 → ℝ} (c₁ c₂ c₃ r : ℝ)
    (hgh_ap : IsLevitanNAlmostPeriodic (fun x ↦ (g x, fderiv ℝ g x, h x))) :
    IsLevitanNAlmostPeriodic (poissonCombo c₁ c₂ c₃ r g h) :=
  have hc := (isLevitanNAlmostPeriodicType1_iff.mp (isLevitanNAlmostPeriodic_iff_type1.mp hgh_ap)).1
  isLevitanNAlmostPeriodic_of_shift_bound (poissonCombo_continuous hc.fst hc.snd.fst hc.snd.snd
    c₁ c₂ c₃ r) hgh_ap (abs_nonneg r)
    (by positivity : 0 < (|c₁| + |c₂| + |c₃|) * (2 * Real.pi) + 1) fun _ _ _ hδ τ hτ _ hx ↦
    (poissonCombo_shift_bound hc.fst hc.snd.fst hc.snd.snd c₁ c₂ c₃ r τ hτ hx).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hδ)

private lemma poissonCombo_isUniformlyPoissonStable {g h : E2 → ℝ} (c₁ c₂ c₃ r : ℝ)
    (hgh_ps : IsUniformlyPoissonStable (fun x ↦ (g x, fderiv ℝ g x, h x))) :
    IsUniformlyPoissonStable (poissonCombo c₁ c₂ c₃ r g h) :=
  have hc := (isUniformlyPoissonStable_iff.mp hgh_ps).1
  isUniformlyPoissonStable_of_shift_bound (poissonCombo_continuous hc.fst hc.snd.fst hc.snd.snd
    c₁ c₂ c₃ r) hgh_ps (R := |r|)
    (by positivity : 0 < (|c₁| + |c₂| + |c₃|) * (2 * Real.pi) + 1) fun _ _ _ hδ τ hτ _ hx ↦
    (poissonCombo_shift_bound hc.fst hc.snd.fst hc.snd.snd c₁ c₂ c₃ r τ hτ hx).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hδ)

/-- For fixed `t₀ : ℝ` and `g ∈ C¹(ℝ²)`, `x ↦ wavePoisson2D d g h t₀ x` is Levitan `N`-almost
periodic whenever `(g, Df, h)` is Levitan `N`-almost periodic (`main.tex:845-846`). -/
theorem wavePoisson2D_isLevitanNAlmostPeriodic (d : ℝ) {g h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (_hg : ContDiff ℝ 1 g) (t₀ : ℝ)
    (hgh_ap : IsLevitanNAlmostPeriodic (fun x ↦ (g x, fderiv ℝ g x, h x))) :
    IsLevitanNAlmostPeriodic (fun x ↦ wavePoisson2D d g h t₀ x) :=
  poissonCombo_isLevitanNAlmostPeriodic d (d ^ 2 * t₀) (d * t₀) (d * t₀) hgh_ap

/-- For fixed `t₀ : ℝ` and `g ∈ C¹(ℝ²)`, `x ↦ wavePoisson2D d g h t₀ x` is uniformly Poisson
stable whenever `(g, Df, h)` is uniformly Poisson stable (`main.tex:845-846`). -/
theorem wavePoisson2D_isUniformlyPoissonStable (d : ℝ) {g h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (_hg : ContDiff ℝ 1 g) (t₀ : ℝ)
    (hgh_ps : IsUniformlyPoissonStable (fun x ↦ (g x, fderiv ℝ g x, h x))) :
    IsUniformlyPoissonStable (fun x ↦ wavePoisson2D d g h t₀ x) :=
  poissonCombo_isUniformlyPoissonStable d (d ^ 2 * t₀) (d * t₀) (d * t₀) hgh_ps

/-- For fixed `t₀ : ℝ` and `g ∈ C¹(ℝ²)`, `x ↦ wavePoisson2DNormalized d g h t₀ x` is Levitan
`N`-almost periodic whenever `(g, Df, h)` is Levitan `N`-almost periodic. -/
theorem wavePoisson2DNormalized_isLevitanNAlmostPeriodic (d : ℝ)
    {g h : EuclideanSpace ℝ (Fin 2) → ℝ} (_hg : ContDiff ℝ 1 g) (t₀ : ℝ)
    (hgh_ap : IsLevitanNAlmostPeriodic (fun x ↦ (g x, fderiv ℝ g x, h x))) :
    IsLevitanNAlmostPeriodic (fun x ↦ wavePoisson2DNormalized d g h t₀ x) :=
  poissonCombo_isLevitanNAlmostPeriodic (2 * Real.pi)⁻¹ ((d * t₀) / (2 * Real.pi))
    (t₀ / (2 * Real.pi)) (d * t₀) hgh_ap

/-- For fixed `t₀ : ℝ` and `g ∈ C¹(ℝ²)`, `x ↦ wavePoisson2DNormalized d g h t₀ x` is uniformly
Poisson stable whenever `(g, Df, h)` is uniformly Poisson stable. -/
theorem wavePoisson2DNormalized_isUniformlyPoissonStable (d : ℝ)
    {g h : EuclideanSpace ℝ (Fin 2) → ℝ} (_hg : ContDiff ℝ 1 g) (t₀ : ℝ)
    (hgh_ps : IsUniformlyPoissonStable (fun x ↦ (g x, fderiv ℝ g x, h x))) :
    IsUniformlyPoissonStable (fun x ↦ wavePoisson2DNormalized d g h t₀ x) :=
  poissonCombo_isUniformlyPoissonStable (2 * Real.pi)⁻¹ ((d * t₀) / (2 * Real.pi))
    (t₀ / (2 * Real.pi)) (d * t₀) hgh_ps

/-! #### 3. One-dimensional d'Alembert formula -/

/-- One-dimensional d'Alembert wave solution on `ℝ²` (`main.tex:852-854`), extended to all
`(x, t) = (p 0, p 1) ∈ ℝ²`. -/
noncomputable def waveDAlembert1D (a : ℝ) (f g : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  TauCeti.PDE.dAlembert f (a⁻¹ • g) (a * p 1) (p 0)

/-- Function-level definitional formula for `waveDAlembert1D`. -/
theorem waveDAlembert1D_def (a : ℝ) (f g : ℝ → ℂ) :
    waveDAlembert1D a f g = fun p ↦ TauCeti.PDE.dAlembert f (a⁻¹ • g) (a * p 1) (p 0) := by rfl

/-- Pointwise evaluation formula for `waveDAlembert1D`. -/
@[simp] theorem waveDAlembert1D_apply (a : ℝ) (f g : ℝ → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    waveDAlembert1D a f g p = TauCeti.PDE.dAlembert f (a⁻¹ • g) (a * p 1) (p 0) := by rfl

/-- Explicit d'Alembert formula matching `main.tex:853`. -/
theorem waveDAlembert1D_eq (a : ℝ) (f g : ℝ → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    waveDAlembert1D a f g p =
      (2 : ℂ)⁻¹ * (f (p 0 - a * p 1) + f (p 0 + a * p 1)) +
        (2 * (a : ℂ))⁻¹ * ∫ s in p 0 - a * p 1..p 0 + a * p 1, g s := by
  rw [waveDAlembert1D_apply, TauCeti.PDE.dAlembert_def]
  simp only [Pi.smul_apply, Complex.real_smul, intervalIntegral.integral_const_mul]
  push_cast; ring_nf

/-- Classical Cauchy-problem theorem for `waveDAlembert1D`: for `a ≠ 0`, `f ∈ C²(ℝ, ℂ)`,
`g ∈ C¹(ℝ, ℂ)`, `u = waveDAlembert1D a f g` is `C²` on `ℝ²`, satisfies `u(x, 0) = f(x)`,
`∂_t u(x, 0) = g(x)`, and `∂_t^2 u = a^2 ∂_x^2 u` (`main.tex:848-854`). -/
theorem waveDAlembert1D_solves_waveEq {a : ℝ} (ha : a ≠ 0) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 2 (waveDAlembert1D a f g) ∧
      (∀ x : ℝ, waveDAlembert1D a f g (WithLp.toLp 2 ![x, 0]) = f x) ∧
      (∀ x : ℝ, deriv (fun t : ℝ ↦ waveDAlembert1D a f g (WithLp.toLp 2 ![x, t])) 0 = g x) ∧
      ∀ x t : ℝ,
        deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ waveDAlembert1D a f g (WithLp.toLp 2 ![x, r])) s)
            t =
          (a : ℂ) ^ 2 *
            deriv (deriv (fun y : ℝ ↦ waveDAlembert1D a f g (WithLp.toLp 2 ![y, t]))) x := by
  have hC2 := TauCeti.PDE.contDiff_dAlembert hf (hg.const_smul a⁻¹)
  refine ⟨hC2.comp ((contDiff_const.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff).prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff), fun x ↦ ?_, fun x ↦ ?_,
    fun x t ↦ ?_⟩
  · change TauCeti.PDE.dAlembert f (a⁻¹ • g) (a * 0) x = f x
    rw [mul_zero, TauCeti.PDE.dAlembert_time_zero]
  · have hdiff : HasDerivAt (fun r ↦ TauCeti.PDE.dAlembert f (a⁻¹ • g) r x)
        ((2 : ℝ)⁻¹ • (deriv f (x + 0) + (a⁻¹ • g) (x + 0)) -
          (2 : ℝ)⁻¹ • (deriv f (x - 0) - (a⁻¹ • g) (x - 0))) (a * 0) := by
      simpa only [mul_zero] using TauCeti.PDE.hasDerivAt_dAlembert_time
        (hf.differentiable (by norm_num)) (hg.continuous.const_smul a⁻¹) 0 x
    rw [show (fun t : ℝ ↦ waveDAlembert1D a f g (WithLp.toLp 2 ![x, t])) =
        (fun r ↦ TauCeti.PDE.dAlembert f (a⁻¹ • g) r x) ∘ (fun t ↦ a * t) from rfl,
      (hdiff.scomp 0 (hasDerivAt_const_mul_id a 0)).deriv]
    simp only [add_zero, sub_zero, Pi.smul_apply, Complex.real_smul]
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha; push_cast; field_simp [ha']; ring
  · have htime2 : ContDiff ℝ 2 (fun r : ℝ ↦ TauCeti.PDE.dAlembert f (a⁻¹ • g) r x) :=
      hC2.comp (contDiff_id.prodMk contDiff_const)
    have hd1 (s : ℝ) : deriv (fun r ↦ waveDAlembert1D a f g (WithLp.toLp 2 ![x, r])) s =
        a • deriv (fun r ↦ TauCeti.PDE.dAlembert f (a⁻¹ • g) r x) (a * s) :=
      (HasDerivAt.scomp (g₁ := fun r ↦ TauCeti.PDE.dAlembert f (a⁻¹ • g) r x) s
        ((htime2.of_le one_le_two).differentiable one_ne_zero (a * s)).hasDerivAt
        (hasDerivAt_const_mul_id a s)).deriv
    have hcomp2 : HasDerivAt
        (fun s : ℝ ↦ a • deriv (fun r ↦ TauCeti.PDE.dAlembert f (a⁻¹ • g) r x) (a * s))
        (a • (a • deriv (deriv (fun r ↦ TauCeti.PDE.dAlembert f (a⁻¹ • g) r x)) (a * t))) t :=
      ((htime2.deriv'.differentiable one_ne_zero (a * t)).hasDerivAt.scomp t
        (hasDerivAt_const_mul_id a t)).const_smul a
    have hwave : deriv (deriv (fun r ↦ TauCeti.PDE.dAlembert f (a⁻¹ • g) r x)) (a * t) =
        deriv (deriv (TauCeti.PDE.dAlembert f (a⁻¹ • g) (a * t))) x :=
      TauCeti.PDE.deriv_deriv_dAlembert hf (hg.const_smul a⁻¹) (a * t) x
    rw [funext hd1]; dsimp only
    rw [hcomp2.deriv, hwave, show (fun y : ℝ ↦ waveDAlembert1D a f g (WithLp.toLp 2 ![y, t])) =
      TauCeti.PDE.dAlembert f (a⁻¹ • g) (a * t) from rfl, Complex.real_smul, Complex.real_smul]
    ring

private lemma norm_half_add_inv_le {a ε C : ℝ} {u v : ℂ} (hu : ‖u‖ ≤ ε / C) (hv : ‖v‖ ≤ ε / C) :
    ‖(2 : ℂ)⁻¹ * (u + (a : ℂ)⁻¹ * v)‖ ≤ 2⁻¹ * (ε / C + |a|⁻¹ * (ε / C)) := by
  have h : ‖u + (a : ℂ)⁻¹ * v‖ ≤ ε / C + |a|⁻¹ * (ε / C) := (norm_add_le _ _).trans
    (add_le_add hu (by rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]; gcongr))
  simpa only [norm_mul, norm_inv, Complex.norm_ofNat] using mul_le_mul_of_nonneg_left h (by simp)

/-- Uniform Poisson `c`-stability of `waveDAlembert1D a f g` with spatial shifts in `Λ' × {0}`
for `a ≠ 0` (`main.tex:855-857`). -/
theorem waveDAlembert1D_isUniformlyPoissonCStable {a : ℝ} (_ha : a ≠ 0)
    {Λ' : Set (EuclideanSpace ℝ (Fin 1))} {c : ℂ} {f g : ℝ → ℂ} (hg : Continuous g)
    (hfg : IsUniformlyPoissonCStable Λ' c
      (fun s : EuclideanSpace ℝ (Fin 1) ↦ (f (s 0), ∫ r in (0 : ℝ)..(s 0), g r))) :
    IsUniformlyPoissonCStable
      {τ : EuclideanSpace ℝ (Fin 2) | (WithLp.toLp 2 fun _ : Fin 1 ↦ τ 0) ∈ Λ' ∧ τ 1 = 0}
      c (waveDAlembert1D a f g) := by
  let G : ℝ → ℂ := fun z ↦ ∫ r in (0 : ℝ)..z, g r
  rcases isUniformlyPoissonCStable_iff_exists_seq.mp hfg with ⟨hfg_cont, s, hs_mem, hs_norm, hconv⟩
  have hemb : Continuous (fun z : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ z) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  have hu_eq (p : E2) : waveDAlembert1D a f g p =
      (2 : ℂ)⁻¹ * (f (p 0 + a * p 1) + (a : ℂ)⁻¹ * G (p 0 + a * p 1)) +
        (2 : ℂ)⁻¹ * (f (p 0 - a * p 1) - (a : ℂ)⁻¹ * G (p 0 - a * p 1)) := by
    rw [waveDAlembert1D_apply, TauCeti.PDE.dAlembert_eq_add (hg.const_smul a⁻¹)]
    simp only [Pi.smul_apply, Complex.real_smul, intervalIntegral.integral_const_mul, G]
    push_cast; ring_nf
  have hu_cont : Continuous (waveDAlembert1D a f g) := by
    rw [funext hu_eq]
    have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hp : Continuous (fun p : E2 ↦ p 0 + a * p 1) := h0.add (continuous_const.mul h1)
    have hm : Continuous (fun p : E2 ↦ p 0 - a * p 1) := h0.sub (continuous_const.mul h1)
    have hf' := hfg_cont.fst.comp hemb; have hG' := hfg_cont.snd.comp hemb
    exact (continuous_const.mul ((hf'.comp hp).add (continuous_const.mul (hG'.comp hp)))).add
      (continuous_const.mul ((hf'.comp hm).sub (continuous_const.mul (hG'.comp hm))))
  let τ : ℕ → E2 := fun k ↦ WithLp.toLp 2 ![s k 0, 0]
  have hτ_norm : Tendsto (fun k ↦ ‖τ k‖) atTop atTop := by
    have heq (k) : ‖τ k‖ = ‖s k‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [τ, Real.norm_eq_abs, sq])
    simpa only [heq] using hs_norm
  refine isUniformlyPoissonCStable_iff_exists_seq.mpr ⟨hu_cont, τ, fun k ↦
    ⟨by convert hs_mem k using 1; ext j; rw [Subsingleton.elim j 0]; rfl, rfl⟩,
    hτ_norm, fun K hcK ε hε ↦ ?_⟩
  rcases hcK.isBounded.subset_closedBall 0 with ⟨M₀, hM₀⟩
  let M := max M₀ 0; let C := 1 + |a|⁻¹; have hC : 0 < C := by positivity
  rcases hconv (closedBall 0 (M + |a| * M + 1)) (isCompact_closedBall _ _)
    (ε / C) (div_pos hε hC) with ⟨k₀, hk₀⟩
  refine ⟨k₀, fun k hk p hp ↦ ?_⟩
  have hpn : ‖p‖ ≤ M := (mem_closedBall_zero_iff.mp (hM₀ hp)).trans (le_max_left _ _)
  have hp0 : |p 0| ≤ M := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p 0).trans hpn
  have hp1 : |p 1| ≤ M := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p 1).trans hpn
  have hstep (z : ℝ) (hz : |z| ≤ M + |a| * M + 1) :
      ‖f (z + s k 0) - c * f z‖ ≤ ε / C ∧ ‖G (z + s k 0) - c * G z‖ ≤ ε / C := by
    have hbk := hk₀ k hk (WithLp.toLp 2 fun _ : Fin 1 ↦ z) (by
      rw [mem_closedBall_zero_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
      simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hz)
    simp only [show ((WithLp.toLp 2 fun _ : Fin 1 ↦ z) + s k) 0 = z + s k 0 from rfl,
      Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk] at hbk
    exact ⟨(le_max_left _ _).trans hbk, (le_max_right _ _).trans hbk⟩
  rcases hstep (p 0 + a * p 1) ((abs_add_le _ _).trans
    (by rw [abs_mul]; nlinarith [abs_nonneg a])) with ⟨hf_p, hG_p⟩
  rcases hstep (p 0 - a * p 1) ((abs_sub _ _).trans
    (by rw [abs_mul]; nlinarith [abs_nonneg a])) with ⟨hf_m, hG_m⟩
  let zp := p 0 + a * p 1; let zm := p 0 - a * p 1
  rw [hu_eq (p + τ k), hu_eq p,
    show (p + τ k) 0 + a * (p + τ k) 1 = zp + s k 0 by simp [τ, zp]; ring,
    show (p + τ k) 0 - a * (p + τ k) 1 = zm + s k 0 by simp [τ, zm]; ring,
    show ((2 : ℂ)⁻¹ * (f (zp + s k 0) + (a : ℂ)⁻¹ * G (zp + s k 0)) +
      (2 : ℂ)⁻¹ * (f (zm + s k 0) - (a : ℂ)⁻¹ * G (zm + s k 0))) -
      c • ((2 : ℂ)⁻¹ * (f zp + (a : ℂ)⁻¹ * G zp) + (2 : ℂ)⁻¹ * (f zm - (a : ℂ)⁻¹ * G zm)) =
      (2 : ℂ)⁻¹ * ((f (zp + s k 0) - c * f zp) + (a : ℂ)⁻¹ * (G (zp + s k 0) - c * G zp)) +
      (2 : ℂ)⁻¹ * ((f (zm + s k 0) - c * f zm) + (a : ℂ)⁻¹ * (-(G (zm + s k 0) - c * G zm)))
      by simp only [smul_eq_mul, zp, zm]; ring]
  exact ((norm_add_le _ _).trans (add_le_add (norm_half_add_inv_le hf_p hG_p)
    (norm_half_add_inv_le hf_m (by rwa [norm_neg])))).trans_eq
    (by dsimp [C]; field_simp [show 1 + |a|⁻¹ ≠ 0 by positivity]; norm_num)

/-- Global uniform Poisson `c`-stability of `waveDAlembert1D a f g` on `ℝ²` for `a ≠ 0`
(`main.tex:855-857`). -/
theorem waveDAlembert1D_isUniformlyPoissonCStable_univ {a : ℝ} (ha : a ≠ 0) {c : ℂ}
    {f g : ℝ → ℂ} (hg : Continuous g) (hfg : IsUniformlyPoissonCStable univ c
      (fun s : EuclideanSpace ℝ (Fin 1) ↦ (f (s 0), ∫ r in (0 : ℝ)..(s 0), g r))) :
    IsUniformlyPoissonCStable univ c (waveDAlembert1D a f g) := by
  rcases isUniformlyPoissonCStable_iff_exists_seq.mp
    (waveDAlembert1D_isUniformlyPoissonCStable (a := a) ha hg hfg) with ⟨hcont, τ, _, hnorm, hconv⟩
  exact isUniformlyPoissonCStable_iff_exists_seq.mpr ⟨hcont, τ, fun _ ↦ mem_univ _, hnorm, hconv⟩

end WaveEquations

end Papers.arxiv_2209_13576
