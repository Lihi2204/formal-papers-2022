module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Rong, "The dynamic behavior of
   conjugate multipliers on some reflexive Banach spaces of analytic functions",
   arXiv:2209.12187, https://arxiv.org/abs/2209.12187. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_12187.Preliminaries
import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Hypercyclic, Mixing, and Chaotic Conjugate Multipliers on Analytic Function Spaces

This module characterizes the hypercyclic, topologically mixing, and Devaney-chaotic conjugate
multiplication operators `M_φ^*` on the continuous dual `StrongDual ℂ X` of a nontrivial
reflexive Banach space `X` of analytic functions over an open connected domain `Ω ⊆ ℂ` with
continuous point evaluations and bounded analytic multipliers, under standard Lean axioms.

## Main declarations

- **Uniqueness and adjoint point-evaluation eigenvalue identity** (`main.tex:433-442`):
  - `Papers.arxiv_2209_12187.eq_of_forall_apply_eq_mul`
  - `Papers.arxiv_2209_12187.eq_analyticMulCLM_of_forall_apply_eq_mul`
  - `Papers.arxiv_2209_12187.precomp_pointEvalCLM_of_forall_apply_eq_mul`
  - `Papers.arxiv_2209_12187.precomp_analyticMulCLM_pointEvalCLM`
  - `Papers.arxiv_2209_12187.pointEvalCLM_comp_analyticMulCLM`
- **Dynamical characterization of conjugate multipliers**
  (Theorem 1.1, `main.tex:338-348, 431-469`):
  - `Papers.arxiv_2209_12187.tfae_precomp_analyticMulCLM`
  - `Papers.arxiv_2209_12187.isHypercyclic_precomp_analyticMulCLM_iff`
  - `Papers.arxiv_2209_12187.isTopologicallyMixing_precomp_analyticMulCLM_iff`
  - `Papers.arxiv_2209_12187.isDevaneyChaotic_precomp_analyticMulCLM_iff`
  - `Papers.arxiv_2209_12187.tfae_precomp_of_forall_apply_eq_mul`
  - `Papers.arxiv_2209_12187.isHypercyclic_precomp_of_forall_apply_eq_mul_iff`
  - `Papers.arxiv_2209_12187.isTopologicallyMixing_precomp_of_forall_apply_eq_mul_iff`
  - `Papers.arxiv_2209_12187.isDevaneyChaotic_precomp_of_forall_apply_eq_mul_iff`
-/

public section

namespace Papers.arxiv_2209_12187

open Filter Metric Set Topology

/-! ### Uniqueness and Adjoint Point-Evaluation Eigenvalue Identity -/

section UniquenessAndAdjoint

variable {X : Type*} {Ω : Set ℂ} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
  [FunLike X ℂ ℂ] [IsAnalyticFunctionSpace X Ω]

/-- On an analytic function space `X` over `Ω ⊆ ℂ`, any two continuous `ℂ`-linear operators
`M₁ M₂ : X →L[ℂ] X` acting as pointwise multiplication by the same symbol `ψ` on `Ω` are equal. -/
theorem eq_of_forall_apply_eq_mul {ψ : ℂ → ℂ} {M₁ M₂ : X →L[ℂ] X}
    (h₁ : ∀ f : X, ∀ z ∈ Ω, M₁ f z = ψ z * f z)
    (h₂ : ∀ f : X, ∀ z ∈ Ω, M₂ f z = ψ z * f z) :
    M₁ = M₂ :=
  ContinuousLinearMap.ext fun f ↦
    IsAnalyticFunctionSpace.ext_on fun z hz ↦ (h₁ f z hz).trans (h₂ f z hz).symm

/-- On an analytic function space `X` over `Ω ⊆ ℂ`, any continuous `ℂ`-linear operator
`M : X →L[ℂ] X` acting as pointwise multiplication by `ψ` on `Ω` coincides with
`analyticMulCLM hmul hψ_diff hψ_bdd`. -/
theorem eq_analyticMulCLM_of_forall_apply_eq_mul
    (hmul : ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω → BddAbove ((fun z ↦ ‖ψ z‖) '' Ω) →
      ∃ M : X →L[ℂ] X, (∀ f : X, ∀ z ∈ Ω, M f z = ψ z * f z) ∧
        ‖M‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Ω))
    {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ Ω)
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Ω))
    {M : X →L[ℂ] X} (hM : ∀ f : X, ∀ z ∈ Ω, M f z = ψ z * f z) :
    M = analyticMulCLM hmul hψ_diff hψ_bdd :=
  eq_of_forall_apply_eq_mul hM fun f _ hz ↦ analyticMulCLM_apply hmul hψ_diff hψ_bdd f hz

/-- For any continuous `ℂ`-linear operator `M : X →L[ℂ] X` acting as pointwise multiplication by
`ψ` on `Ω`, its Banach-space conjugate `ContinuousLinearMap.precomp ℂ M` acts on each continuous
point-evaluation functional `pointEvalCLM hz hc` with eigenvalue `ψ z`. -/
theorem precomp_pointEvalCLM_of_forall_apply_eq_mul {ψ : ℂ → ℂ} {M : X →L[ℂ] X}
    (hM : ∀ f : X, ∀ z ∈ Ω, M f z = ψ z * f z) {z : ℂ} (hz : z ∈ Ω)
    (hc : Continuous (fun f : X ↦ f z)) :
    (ContinuousLinearMap.precomp ℂ M : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
      (pointEvalCLM hz hc) = ψ z • pointEvalCLM hz hc := by
  ext f
  simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, pointEvalCLM_apply,
    smul_apply, smul_eq_mul, hM f z hz]

/-- Precomposing the continuous point-evaluation functional `pointEvalCLM hz hc` with the canonical
multiplication operator `analyticMulCLM hmul hψ_diff hψ_bdd` scales `pointEvalCLM hz hc` by the
scalar `ψ z`. -/
theorem precomp_analyticMulCLM_pointEvalCLM
    (hmul : ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω → BddAbove ((fun z ↦ ‖ψ z‖) '' Ω) →
      ∃ M : X →L[ℂ] X, (∀ f : X, ∀ z ∈ Ω, M f z = ψ z * f z) ∧
        ‖M‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Ω))
    {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ Ω)
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Ω)) {z : ℂ} (hz : z ∈ Ω)
    (hc : Continuous (fun f : X ↦ f z)) :
    (ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hψ_diff hψ_bdd) :
      StrongDual ℂ X →L[ℂ] StrongDual ℂ X) (pointEvalCLM hz hc) =
      ψ z • pointEvalCLM hz hc :=
  precomp_pointEvalCLM_of_forall_apply_eq_mul
    (fun f _ hw ↦ analyticMulCLM_apply hmul hψ_diff hψ_bdd f hw) hz hc

/-- Composing the continuous point-evaluation functional `pointEvalCLM hz hc` with the canonical
multiplication operator `analyticMulCLM hmul hψ_diff hψ_bdd` scales `pointEvalCLM hz hc` by the
scalar `ψ z`. -/
theorem pointEvalCLM_comp_analyticMulCLM
    (hmul : ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω → BddAbove ((fun z ↦ ‖ψ z‖) '' Ω) →
      ∃ M : X →L[ℂ] X, (∀ f : X, ∀ z ∈ Ω, M f z = ψ z * f z) ∧
        ‖M‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Ω))
    {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ Ω)
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Ω)) {z : ℂ} (hz : z ∈ Ω)
    (hc : Continuous (fun f : X ↦ f z)) :
    (pointEvalCLM hz hc).comp (analyticMulCLM hmul hψ_diff hψ_bdd) =
      ψ z • pointEvalCLM hz hc :=
  precomp_analyticMulCLM_pointEvalCLM hmul hψ_diff hψ_bdd hz hc

end UniquenessAndAdjoint

/-! ### Open-Mapping, Accumulation-Point, and Contractivity Helpers -/

section Helpers

private lemma isOpen_image_of_nonconst {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω)
    (hφ_nonconst : ¬ ∃ c : ℂ, ∀ z ∈ Ω, φ z = c) {s : Set ℂ} (hs_sub : s ⊆ Ω)
    (hs_open : IsOpen s) : IsOpen (φ '' s) :=
  ((hφ_diff.analyticOnNhd hΩ_open).is_constant_or_isOpen hΩ_conn.isPreconnected).resolve_left
    hφ_nonconst s hs_sub hs_open

private lemma accPt_norm_mem_of_inter_sphere {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω)
    (hφ_nonconst : ¬ ∃ c : ℂ, ∀ z ∈ Ω, φ z = c)
    (hinter : (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty) {U : Set ℝ} (hU_open : IsOpen U)
    (hrad : ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧ |t - 1| < δ ∧ t ∈ U) :
    ∃ w₀ ∈ Ω, AccPt w₀ (Filter.principal {z ∈ Ω | ‖φ z‖ ∈ U}) := by
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀_sph⟩ := hinter
  have hz₀_norm : ‖φ z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hz₀_sph
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_image_of_nonconst hΩ_open hΩ_conn hφ_diff hφ_nonconst Subset.rfl hΩ_open)
    (φ z₀) ⟨z₀, hz₀, rfl⟩
  obtain ⟨t, ht_pos, ht_dist, ht_U⟩ := hrad δ hδ_pos
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hδ_sub (show (t : ℂ) * φ z₀ ∈ Metric.ball (φ z₀) δ from by
    have hsub : (t : ℂ) * φ z₀ - φ z₀ = ((t - 1 : ℝ) : ℂ) * φ z₀ := by push_cast; ring
    simpa only [Metric.mem_ball, dist_eq_norm, hsub, norm_mul, Complex.norm_real,
      hz₀_norm, mul_one, Real.norm_eq_abs] using ht_dist)
  have hw₀_U : ‖φ w₀‖ ∈ U := by
    simpa only [hw₀_eq, norm_mul, Complex.norm_real, hz₀_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos ht_pos] using ht_U
  have hacc : AccPt w₀ (Filter.principal ({z : ℂ | ‖φ z‖ ∈ U} ∩ Ω)) :=
    (hΩ_open.preperfect w₀ hw₀_mem).nhds_inter
      ((hφ_diff.continuousOn.continuousAt (hΩ_open.mem_nhds hw₀_mem)).norm.preimage_mem_nhds
        (hU_open.mem_nhds hw₀_U))
  exact ⟨w₀, hw₀_mem, hacc.mono (Filter.principal_mono.mpr fun _ hz ↦ ⟨hz.2, hz.1⟩)⟩

private lemma accPt_norm_lt_one_of_inter_sphere {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω)
    (hφ_nonconst : ¬ ∃ c : ℂ, ∀ z ∈ Ω, φ z = c)
    (hinter : (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty) :
    ∃ w₀ ∈ Ω, AccPt w₀ (Filter.principal {z ∈ Ω | ‖φ z‖ < 1}) :=
  accPt_norm_mem_of_inter_sphere hΩ_open hΩ_conn hφ_diff hφ_nonconst hinter isOpen_Iio
    fun δ hδ ↦ ⟨1 - min (δ / 2) (1 / 2), by linarith [min_le_right (δ / 2) (1 / 2)],
      abs_lt.mpr ⟨by linarith [min_le_left (δ / 2) (1 / 2)],
        by linarith [lt_min (half_pos hδ) (by positivity : (0 : ℝ) < 1 / 2)]⟩,
      by simp only [Set.mem_Iio]; linarith [lt_min (half_pos hδ) (by positivity : (0 : ℝ) < 1 / 2)]⟩

private lemma accPt_one_lt_norm_of_inter_sphere {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω)
    (hφ_nonconst : ¬ ∃ c : ℂ, ∀ z ∈ Ω, φ z = c)
    (hinter : (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty) :
    ∃ w₀ ∈ Ω, AccPt w₀ (Filter.principal {z ∈ Ω | 1 < ‖φ z‖}) :=
  accPt_norm_mem_of_inter_sphere hΩ_open hΩ_conn hφ_diff hφ_nonconst hinter isOpen_Ioi
    fun δ hδ ↦ ⟨1 + δ / 2, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩,
      by simp only [Set.mem_Ioi]; linarith⟩

private lemma exp_real_mul_pi_mul_I_eq_iff {a b : ℝ} (hab : |a - b| < 2) :
    Complex.exp ((a : ℂ) * Real.pi * Complex.I) =
      Complex.exp ((b : ℂ) * Real.pi * Complex.I) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hab_eq : a - b = 2 * (k : ℝ) := Complex.ofReal_injective (mul_right_cancel₀ hpiI (by
    push_cast
    calc (a - b : ℂ) * (↑Real.pi * Complex.I)
        = (a : ℂ) * ↑Real.pi * Complex.I - (b : ℂ) * ↑Real.pi * Complex.I := by ring
      _ = ↑k * (2 * ↑Real.pi * Complex.I) := sub_eq_iff_eq_add'.mpr hk
      _ = 2 * ↑k * (↑Real.pi * Complex.I) := by ring))
  have hk_lt : |(k : ℝ)| < 1 := by
    rw [hab_eq, abs_mul, abs_of_pos zero_lt_two] at hab; linarith
  have hk0 : k = 0 := by
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast (abs_lt.mp hk_lt).1
    have hk2 : k < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hk_lt).2
    omega
  linarith [show (k : ℝ) = 0 from by exact_mod_cast hk0]

private lemma exists_seq_rat_exp_mem_ball {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.sphere (0 : ℂ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ α : ℕ → ℚ,
      Function.Injective (fun n : ℕ ↦ Complex.exp ((α n : ℂ) * Real.pi * Complex.I)) ∧
        ∀ n : ℕ, Complex.exp ((α n : ℂ) * Real.pi * Complex.I) ∈ Metric.ball w₀ δ := by
  have hw₀_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀
  let g : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Real.pi * Complex.I)
  let t₀ : ℝ := Complex.arg w₀ / Real.pi
  have hg_t₀ : g t₀ = w₀ := by
    have hdiv : ((Complex.arg w₀ / Real.pi : ℝ) : ℂ) * Real.pi = (Complex.arg w₀ : ℂ) := by
      push_cast; exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    dsimp [g, t₀]; rw [hdiv]
    simpa [hw₀_norm] using Complex.norm_mul_exp_arg_mul_I w₀
  have hg_cont : Continuous g :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)
  obtain ⟨η₀, hη₀_pos, hη₀_ball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt δ hδ
  let η : ℝ := min η₀ (1 / 2)
  have hη_pos : 0 < η := lt_min hη₀_pos (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_right _ _
  have hη_le : η ≤ η₀ := min_le_left _ _
  choose α hα using fun n : ℕ ↦ exists_rat_btwn (add_lt_add_right
    (div_lt_div_of_pos_left hη_pos (by positivity) (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2)) t₀)
  have hα_sub : ∀ n : ℕ, (α n : ℝ) ∈ Set.Ioo t₀ (t₀ + η) := fun n ↦ by
    have h1 : 0 < η / ((n : ℝ) + 2) := by positivity
    have h2 : η / ((n : ℝ) + 1) ≤ η :=
      div_le_self hη_pos.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    exact ⟨by linarith [(hα n).1], by linarith [(hα n).2]⟩
  have hα_anti : StrictAnti (fun n : ℕ ↦ (α n : ℝ)) := fun m n hmn ↦ by
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : m + 2 ≤ n + 1)
    linarith [(hα n).2, (hα m).1, div_le_div_of_nonneg_left hη_pos.le (by positivity) hle]
  refine ⟨α, fun m n hmn_eq ↦ ?_, fun n ↦ ?_⟩
  · have hdiff : |(α m : ℝ) - (α n : ℝ)| < 2 :=
      abs_lt.mpr ⟨by linarith [(hα_sub m).1, (hα_sub n).2],
        by linarith [(hα_sub m).2, (hα_sub n).1]⟩
    exact hα_anti.injective ((exp_real_mul_pi_mul_I_eq_iff hdiff).mp (by
      simpa only [Complex.ofReal_ratCast] using hmn_eq))
  · rw [← hg_t₀, Metric.mem_ball]
    have hdist : dist (α n : ℝ) t₀ < η₀ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hα_sub n).1)]
      linarith [(hα_sub n).2]
    simpa only [g, Complex.ofReal_ratCast] using hη₀_ball hdist

private lemma accPt_rat_exp_of_inter_sphere {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω)
    (hφ_nonconst : ¬ ∃ c : ℂ, ∀ z ∈ Ω, φ z = c)
    (hinter : (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty) :
    ∃ w₀ ∈ Ω, AccPt w₀
      (Filter.principal {z ∈ Ω | ∃ α : ℚ, φ z = Complex.exp ((α : ℂ) * Real.pi * Complex.I)}) := by
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀_sph⟩ := hinter
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hΩ_open z₀ hz₀
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hr_closed_sub : Metric.closedBall z₀ r ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  have hr_ball_sub : Metric.ball z₀ r ⊆ Ω := Metric.ball_subset_closedBall.trans hr_closed_sub
  have hopen_img : IsOpen (φ '' Metric.ball z₀ r) :=
    isOpen_image_of_nonconst hΩ_open hΩ_conn hφ_diff hφ_nonconst hr_ball_sub Metric.isOpen_ball
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp hopen_img (φ z₀) ⟨z₀, Metric.mem_ball_self hr_pos, rfl⟩
  obtain ⟨α, hα_inj, hα_ball⟩ := exists_seq_rat_exp_mem_ball hz₀_sph hδ_pos
  choose z hz_ball hz_eq using fun n : ℕ ↦ hδ_sub (hα_ball n)
  have hz_inj : Function.Injective z := fun m n hmn ↦
    hα_inj ((hz_eq m).symm.trans ((congrArg φ hmn).trans (hz_eq n)))
  obtain ⟨w₀, hw₀_K, hw₀_acc⟩ :=
    (Set.infinite_range_of_injective hz_inj).exists_accPt_of_subset_isCompact
      (isCompact_closedBall z₀ r)
      (Set.range_subset_iff.mpr fun n ↦ Metric.ball_subset_closedBall (hz_ball n))
  refine ⟨w₀, hr_closed_sub hw₀_K, hw₀_acc.mono (Filter.principal_mono.mpr ?_)⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨hr_ball_sub (hz_ball n), α n, hz_eq n⟩

private lemma dense_span_of_accPt_subset {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [FunLike X ℂ ℂ] [IsAnalyticFunctionSpace X Ω]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    (heval : ∀ z ∈ Ω, Continuous (fun f : X ↦ f z))
    {P : ℂ → Prop} {V : Set (StrongDual ℂ X)}
    (hacc : ∃ w₀ ∈ Ω, AccPt w₀ (Filter.principal {z ∈ Ω | P z}))
    (hmem : ∀ z (hz : z ∈ Ω), P z → pointEvalCLM hz (heval z hz) ∈ V) :
    Dense (Submodule.span ℂ V : Set (StrongDual ℂ X)) := by
  have hd := dense_span_pointEvalCLM_of_accPt hΩ_open hΩ_conn hrefl heval
    (Λ := {z ∈ Ω | P z}) (fun _ hz ↦ hz.1) hacc
  refine hd.mono (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
  rintro _ ⟨z, hz, rfl⟩
  exact hmem z hz.1 hz.2

private lemma nontrivial_strongDual_of_nontrivial {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] : Nontrivial (StrongDual ℂ X) := by
  obtain ⟨x, hx0⟩ := exists_ne (0 : X)
  obtain ⟨f, _, hfx⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx0)
  refine ⟨⟨f, 0, fun hf0 ↦ ?_⟩⟩
  rw [hf0, zero_apply] at hfx
  exact (norm_ne_zero_iff.mpr hx0) (Complex.ofReal_eq_zero.mp hfx.symm)

private lemma norm_lt_one_or_one_lt_norm_of_disjoint_sphere {Ω : Set ℂ}
    (hΩ_conn : IsConnected Ω) {φ : ℂ → ℂ} (hφ_cont : ContinuousOn φ Ω)
    (hdisj : ¬ (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty) :
    (∀ z ∈ Ω, ‖φ z‖ < 1) ∨ (∀ z ∈ Ω, 1 < ‖φ z‖) := by
  have hne_one : ∀ z ∈ Ω, ‖φ z‖ ≠ 1 := fun z hz h1 ↦
    hdisj ⟨φ z, ⟨z, hz, rfl⟩, mem_sphere_zero_iff_norm.mpr h1⟩
  have hS_pre : IsPreconnected ((fun z ↦ ‖φ z‖) '' Ω) :=
    (hΩ_conn.image _ (continuous_norm.comp_continuousOn hφ_cont)).isPreconnected
  have hS_sub : (fun z ↦ ‖φ z‖) '' Ω ⊆ Set.Iio 1 ∪ Set.Ioi 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hne_one z hz).lt_or_gt
  by_cases hlt : ∃ z₁ ∈ Ω, ‖φ z₁‖ < 1
  · refine Or.inl fun z₂ hz₂ ↦ (hne_one z₂ hz₂).lt_or_gt.resolve_right fun hgt ↦ ?_
    obtain ⟨z₁, hz₁, hz₁_lt⟩ := hlt
    obtain ⟨t, _, ht_lt, ht_gt⟩ := hS_pre (Set.Iio 1) (Set.Ioi 1) isOpen_Iio isOpen_Ioi hS_sub
      ⟨‖φ z₁‖, ⟨z₁, hz₁, rfl⟩, hz₁_lt⟩ ⟨‖φ z₂‖, ⟨z₂, hz₂, rfl⟩, hgt⟩
    exact lt_asymm ht_lt ht_gt
  · push Not at hlt
    exact Or.inr fun z hz ↦ (hne_one z hz).lt_or_gt.resolve_left (not_lt.mpr (hlt z hz))

private lemma sSup_image_norm_le_one {Ω : Set ℂ} (hΩ_ne : Ω.Nonempty) {ψ : ℂ → ℂ}
    (hψ_le : ∀ z ∈ Ω, ‖ψ z‖ ≤ 1) : sSup ((fun z ↦ ‖ψ z‖) '' Ω) ≤ 1 := by
  obtain ⟨z₀, hz₀⟩ := hΩ_ne
  exact csSup_le ⟨‖ψ z₀‖, z₀, hz₀, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hψ_le z hz)

private lemma not_isHypercyclic_precomp_of_forall_one_lt_norm {Ω : Set ℂ} (hΩ_ne : Ω.Nonempty)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    [FunLike X ℂ ℂ] [IsAnalyticFunctionSpace X Ω]
    (hmul : ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω → BddAbove ((fun z ↦ ‖ψ z‖) '' Ω) →
      ∃ M : X →L[ℂ] X, (∀ f : X, ∀ z ∈ Ω, M f z = ψ z * f z) ∧
        ‖M‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Ω))
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω)
    (hφ_bdd : BddAbove ((fun z ↦ ‖φ z‖) '' Ω)) (hgt : ∀ z ∈ Ω, 1 < ‖φ z‖) :
    ¬ IsHypercyclic
      (ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd) :
        StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  have : Nontrivial (StrongDual ℂ X) := nontrivial_strongDual_of_nontrivial
  have hφ_ne : ∀ z ∈ Ω, φ z ≠ 0 := fun z hz ↦
    norm_ne_zero_iff.mp (zero_lt_one.trans (hgt z hz)).ne'
  let ψ : ℂ → ℂ := fun z ↦ (φ z)⁻¹
  have hψ_diff : DifferentiableOn ℂ ψ Ω := hφ_diff.inv hφ_ne
  have hψ_le_one : ∀ z ∈ Ω, ‖ψ z‖ ≤ 1 := fun z hz ↦ by
    simpa only [ψ, norm_inv] using (inv_lt_one_of_one_lt₀ (hgt z hz)).le
  have hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Ω) :=
    ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact hψ_le_one z hz⟩
  let Mφ : X →L[ℂ] X := analyticMulCLM hmul hφ_diff hφ_bdd
  let Mψ : X →L[ℂ] X := analyticMulCLM hmul hψ_diff hψ_bdd
  have hcomp : ∀ {ψ₁ ψ₂ : ℂ → ℂ} (h₁ : DifferentiableOn ℂ ψ₁ Ω) (h₂ : DifferentiableOn ℂ ψ₂ Ω)
      (hb₁ : BddAbove ((fun z ↦ ‖ψ₁ z‖) '' Ω)) (hb₂ : BddAbove ((fun z ↦ ‖ψ₂ z‖) '' Ω)),
      (∀ z ∈ Ω, ψ₁ z * ψ₂ z = 1) →
      (ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul h₂ hb₂) :
        StrongDual ℂ X →L[ℂ] StrongDual ℂ X).comp
          (ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul h₁ hb₁)) =
        ContinuousLinearMap.id ℂ (StrongDual ℂ X) := fun h₁ h₂ hb₁ hb₂ hprod ↦ by
    have hM : (analyticMulCLM hmul h₁ hb₁).comp (analyticMulCLM hmul h₂ hb₂) =
        ContinuousLinearMap.id ℂ X :=
      ContinuousLinearMap.ext fun f ↦ IsAnalyticFunctionSpace.ext_on (Ω := Ω) fun z hz ↦ by
        rw [ContinuousLinearMap.comp_apply, analyticMulCLM_apply hmul h₁ hb₁ _ hz,
          analyticMulCLM_apply hmul h₂ hb₂ f hz, ContinuousLinearMap.id_apply, ← mul_assoc,
          hprod z hz, one_mul]
    rw [← ContinuousLinearMap.precomp_comp, hM, ContinuousLinearMap.precomp_id]
  let Tφ : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := ContinuousLinearMap.precomp ℂ Mφ
  let Tψ : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := ContinuousLinearMap.precomp ℂ Mψ
  let e : StrongDual ℂ X ≃L[ℂ] StrongDual ℂ X := ContinuousLinearEquiv.equivOfInverse Tφ Tψ
    (DFunLike.congr_fun
      (hcomp hφ_diff hψ_diff hφ_bdd hψ_bdd fun z hz ↦ mul_inv_cancel₀ (hφ_ne z hz)))
    (DFunLike.congr_fun
      (hcomp hψ_diff hφ_diff hψ_bdd hφ_bdd fun z hz ↦ inv_mul_cancel₀ (hφ_ne z hz)))
  have he_symm_norm : ‖(e.symm : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)‖ ≤ 1 := by
    change ‖Tψ‖ ≤ 1
    calc ‖Tψ‖ = ‖Mψ‖ := ContinuousLinearMap.norm_precomp Mψ
      _ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Ω) := norm_analyticMulCLM_le hmul hψ_diff hψ_bdd
      _ ≤ 1 := sSup_image_norm_le_one hΩ_ne hψ_le_one
  exact fun hhc ↦ Dynamics.not_isHypercyclic_of_symm_opNorm_le_one he_symm_norm hhc

end Helpers

/-! ### Theorem 1.1: Dynamical Characterization of Conjugate Multipliers -/

section MainTheorem

variable {Ω : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
  [FunLike X ℂ ℂ] [IsAnalyticFunctionSpace X Ω]
  (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
  (heval : ∀ z ∈ Ω, Continuous (fun f : X ↦ f z))
  (hmul : ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω → BddAbove ((fun z ↦ ‖ψ z‖) '' Ω) →
    ∃ M : X →L[ℂ] X, (∀ f : X, ∀ z ∈ Ω, M f z = ψ z * f z) ∧
      ‖M‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Ω))
  {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω)
  (hφ_bdd : BddAbove ((fun z ↦ ‖φ z‖) '' Ω))
  (hφ_nonconst : ¬ ∃ c : ℂ, ∀ z ∈ Ω, φ z = c)

include hΩ_open hΩ_conn hrefl heval hmul hφ_diff hφ_bdd hφ_nonconst

/-- Let `Ω ⊆ ℂ` be an open connected set, let `X` be a nontrivial reflexive Banach space of
analytic functions on `Ω` on which every point evaluation `f ↦ f z` (`z ∈ Ω`) is continuous and
every bounded analytic symbol `ψ` on `Ω` induces a continuous linear multiplication operator
`M_ψ : X →L[ℂ] X` with `‖M_ψ‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Ω)`, and let `φ` be a nonconstant
bounded analytic function on `Ω`. Then the following four assertions are equivalent for the
conjugate multiplication operator
`ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd)` on `StrongDual ℂ X`:
1. `M_φ^*` is hypercyclic;
2. `M_φ^*` is topologically mixing;
3. `M_φ^*` is Devaney chaotic;
4. `φ(Ω) ∩ {w ∈ ℂ | ‖w‖ = 1}` is nonempty. -/
theorem tfae_precomp_analyticMulCLM :
    List.TFAE
      [IsHypercyclic
          (ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd) :
            StrongDual ℂ X →L[ℂ] StrongDual ℂ X),
        IsTopologicallyMixing
          ⇑(ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd) :
            StrongDual ℂ X →L[ℂ] StrongDual ℂ X),
        IsDevaneyChaotic
          ⇑(ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd) :
            StrongDual ℂ X →L[ℂ] StrongDual ℂ X),
        (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty] := by
  have : TopologicalSpace.SeparableSpace (StrongDual ℂ X) :=
    separableSpace_strongDual_of_isAnalyticFunctionSpace hΩ_open hΩ_conn hrefl heval
  let Tφ : StrongDual ℂ X →L[ℂ] StrongDual ℂ X :=
    ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd)
  have hlt_of_inter : (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty →
      Dense (Submodule.span ℂ
        {v : StrongDual ℂ X | ∃ μ : ℂ, ‖μ‖ < 1 ∧ Tφ v = μ • v} :
        Set (StrongDual ℂ X)) := fun hinter ↦
    dense_span_of_accPt_subset hΩ_open hΩ_conn hrefl heval
      (accPt_norm_lt_one_of_inter_sphere hΩ_open hΩ_conn hφ_diff hφ_nonconst hinter)
      fun z hz hlt ↦ ⟨φ z, hlt,
        precomp_analyticMulCLM_pointEvalCLM hmul hφ_diff hφ_bdd hz (heval z hz)⟩
  have hgt_of_inter : (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty →
      Dense (Submodule.span ℂ
        {v : StrongDual ℂ X | ∃ μ : ℂ, 1 < ‖μ‖ ∧ Tφ v = μ • v} :
        Set (StrongDual ℂ X)) := fun hinter ↦
    dense_span_of_accPt_subset hΩ_open hΩ_conn hrefl heval
      (accPt_one_lt_norm_of_inter_sphere hΩ_open hΩ_conn hφ_diff hφ_nonconst hinter)
      fun z hz hgt ↦ ⟨φ z, hgt,
        precomp_analyticMulCLM_pointEvalCLM hmul hφ_diff hφ_bdd hz (heval z hz)⟩
  tfae_have 4 → 2 := fun hinter ↦
    (godefroyShapiro_isTopologicallyMixing_and_isHypercyclic
      (hlt_of_inter hinter) (hgt_of_inter hinter)).1
  tfae_have 2 → 1 := fun hmix ↦ hmix.isTopologicallyTransitive.isHypercyclic
  tfae_have 1 → 4 := fun hhc ↦ by
    by_contra hdisj
    rcases norm_lt_one_or_one_lt_norm_of_disjoint_sphere hΩ_conn hφ_diff.continuousOn hdisj
      with hlt | hgt
    · have : Nontrivial (StrongDual ℂ X) := nontrivial_strongDual_of_nontrivial
      have hnorm_le : ‖Tφ‖ ≤ 1 := by
        calc
          ‖Tφ‖ = ‖analyticMulCLM hmul hφ_diff hφ_bdd‖ :=
            ContinuousLinearMap.norm_precomp (analyticMulCLM hmul hφ_diff hφ_bdd)
          _ ≤ sSup ((fun z ↦ ‖φ z‖) '' Ω) := norm_analyticMulCLM_le hmul hφ_diff hφ_bdd
          _ ≤ 1 := sSup_image_norm_le_one hΩ_conn.nonempty fun z hz ↦ (hlt z hz).le
      exact Dynamics.not_isHypercyclic_of_opNorm_le_one hnorm_le hhc
    · exact not_isHypercyclic_precomp_of_forall_one_lt_norm hΩ_conn.nonempty hmul hφ_diff
        hφ_bdd hgt hhc
  tfae_have 4 → 3 := fun hinter ↦ by
    have hrot : Dense (Submodule.span ℂ
        {v : StrongDual ℂ X |
          ∃ α : ℚ, Tφ v = Complex.exp ((α : ℂ) * Real.pi * Complex.I) • v} :
        Set (StrongDual ℂ X)) :=
      dense_span_of_accPt_subset hΩ_open hΩ_conn hrefl heval
        (accPt_rat_exp_of_inter_sphere hΩ_open hΩ_conn hφ_diff hφ_nonconst hinter)
        fun z hz ⟨α, hα⟩ ↦ ⟨α, by
          rw [← hα]
          exact precomp_analyticMulCLM_pointEvalCLM hmul hφ_diff hφ_bdd hz (heval z hz)⟩
    exact godefroyShapiro_isDevaneyChaotic (hlt_of_inter hinter) (hgt_of_inter hinter) hrot
  tfae_have 3 → 1 := fun hchaos ↦ hchaos.isHypercyclic
  tfae_finish

/-- Hypercyclicity characterization for the conjugate multiplier
`ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd)` on `StrongDual ℂ X`. -/
theorem isHypercyclic_precomp_analyticMulCLM_iff :
    IsHypercyclic
        (ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd) :
          StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ↔
      (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty :=
  (tfae_precomp_analyticMulCLM hΩ_open hΩ_conn hrefl heval hmul hφ_diff hφ_bdd
    hφ_nonconst).out 1 4

/-- Topological mixing characterization for the conjugate multiplier
`ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd)` on `StrongDual ℂ X`. -/
theorem isTopologicallyMixing_precomp_analyticMulCLM_iff :
    IsTopologicallyMixing
        ⇑(ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd) :
          StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ↔
      (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty :=
  (tfae_precomp_analyticMulCLM hΩ_open hΩ_conn hrefl heval hmul hφ_diff hφ_bdd
    hφ_nonconst).out 2 4

/-- Devaney chaos characterization for the conjugate multiplier
`ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd)` on `StrongDual ℂ X`. -/
theorem isDevaneyChaotic_precomp_analyticMulCLM_iff :
    IsDevaneyChaotic
        ⇑(ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd) :
          StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ↔
      (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty :=
  (tfae_precomp_analyticMulCLM hΩ_open hΩ_conn hrefl heval hmul hφ_diff hφ_bdd
    hφ_nonconst).out 3 4

/-- Four-way equivalence of hypercyclicity, topological mixing, Devaney chaos, and unit-circle
intersection for the Banach-space conjugate `ContinuousLinearMap.precomp ℂ Mφ` of any continuous
linear operator `Mφ : X →L[ℂ] X` acting as pointwise multiplication by a nonconstant bounded
analytic symbol `φ` on an open connected domain `Ω ⊆ ℂ`. -/
theorem tfae_precomp_of_forall_apply_eq_mul
    {Mφ : X →L[ℂ] X} (hMφ : ∀ f : X, ∀ z ∈ Ω, Mφ f z = φ z * f z) :
    List.TFAE
      [IsHypercyclic
          (ContinuousLinearMap.precomp ℂ Mφ : StrongDual ℂ X →L[ℂ] StrongDual ℂ X),
        IsTopologicallyMixing
          ⇑(ContinuousLinearMap.precomp ℂ Mφ : StrongDual ℂ X →L[ℂ] StrongDual ℂ X),
        IsDevaneyChaotic
          ⇑(ContinuousLinearMap.precomp ℂ Mφ : StrongDual ℂ X →L[ℂ] StrongDual ℂ X),
        (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty] := by
  rw [eq_analyticMulCLM_of_forall_apply_eq_mul hmul hφ_diff hφ_bdd hMφ]
  exact tfae_precomp_analyticMulCLM hΩ_open hΩ_conn hrefl heval hmul hφ_diff hφ_bdd hφ_nonconst

/-- Hypercyclicity characterization for the Banach-space conjugate
`ContinuousLinearMap.precomp ℂ Mφ` of any multiplier `Mφ : X →L[ℂ] X` with symbol `φ`. -/
theorem isHypercyclic_precomp_of_forall_apply_eq_mul_iff
    {Mφ : X →L[ℂ] X} (hMφ : ∀ f : X, ∀ z ∈ Ω, Mφ f z = φ z * f z) :
    IsHypercyclic
        (ContinuousLinearMap.precomp ℂ Mφ : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ↔
      (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty :=
  (tfae_precomp_of_forall_apply_eq_mul hΩ_open hΩ_conn hrefl heval hmul hφ_diff hφ_bdd
    hφ_nonconst hMφ).out 1 4

/-- Topological mixing characterization for the Banach-space conjugate
`ContinuousLinearMap.precomp ℂ Mφ` of any multiplier `Mφ : X →L[ℂ] X` with symbol `φ`. -/
theorem isTopologicallyMixing_precomp_of_forall_apply_eq_mul_iff
    {Mφ : X →L[ℂ] X} (hMφ : ∀ f : X, ∀ z ∈ Ω, Mφ f z = φ z * f z) :
    IsTopologicallyMixing
        ⇑(ContinuousLinearMap.precomp ℂ Mφ : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ↔
      (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty :=
  (tfae_precomp_of_forall_apply_eq_mul hΩ_open hΩ_conn hrefl heval hmul hφ_diff hφ_bdd
    hφ_nonconst hMφ).out 2 4

/-- Devaney chaos characterization for the Banach-space conjugate
`ContinuousLinearMap.precomp ℂ Mφ` of any multiplier `Mφ : X →L[ℂ] X` with symbol `φ`. -/
theorem isDevaneyChaotic_precomp_of_forall_apply_eq_mul_iff
    {Mφ : X →L[ℂ] X} (hMφ : ∀ f : X, ∀ z ∈ Ω, Mφ f z = φ z * f z) :
    IsDevaneyChaotic
        ⇑(ContinuousLinearMap.precomp ℂ Mφ : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ↔
      (φ '' Ω ∩ Metric.sphere (0 : ℂ) 1).Nonempty :=
  (tfae_precomp_of_forall_apply_eq_mul hΩ_open hΩ_conn hrefl heval hmul hφ_diff hφ_bdd
    hφ_nonconst hMφ).out 3 4

end MainTheorem

end Papers.arxiv_2209_12187
