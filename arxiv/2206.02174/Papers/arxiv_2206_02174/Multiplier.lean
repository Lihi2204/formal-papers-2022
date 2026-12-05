module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.EllipticUniqueness
public import Papers.arxiv_2206_02174.Existence
public import Papers.arxiv_2206_02174.Multiplier.EulerLagrange
public import Papers.arxiv_2206_02174.TravellingWave

import Mathlib.Analysis.Convolution

/-!
# Section 4 & Proposition 2.1: Compact Support and Uniqueness of Maximizers

Completes Section 4 (`\label{sect3}`) and Section 2 Proposition `2.1` (`\label{thm1.2}`) of Shanfa
Lai, Guolin Qin, and Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations* (`main.tex`,
`arXiv:2206.02174v1`), proved under standard Lean axioms, and re-exports the Euler–Lagrange
multiplier submodules `Multiplier.TestBasis`, `Multiplier.CramerVariation`, and
`Multiplier.EulerLagrange`.

## Main declarations

* `Papers.«arxiv-2206.02174».lemma_4_1_euler_lagrange`,
  `Papers.«arxiv-2206.02174».lemma_4_2_multiplier_gamma_zero_W_pos`,
  `Papers.«arxiv-2206.02174».lemma_4_2_exists_nu_multiplier_gamma_zero_W_pos` (re-exported from
  `Multiplier.EulerLagrange`).
* `Papers.«arxiv-2206.02174».lemma_4_3_maximizer_compact_support`: compact support in
  `closure PDE.upperHalfPlane` (and compactly-supported continuous representative) for every
  maximizer `ω ∈ maximizerSet μ ν lam` over all `1 < lam`, `0 < μ`, and `0 < ν`.
* `Papers.«arxiv-2206.02174».lambDipoleSpeed`, `Papers.«arxiv-2206.02174».lambDipoleSpeed_def`,
  `Papers.«arxiv-2206.02174».lambDipoleSpeed_pos`: dipole propagation speed
  `W = μ / I_Π(ω_L^{λ,1})`.
* `Papers.«arxiv-2206.02174».corollary_4_6_maximizerSet_eq`,
  `Papers.«arxiv-2206.02174».corollary_4_6_maximizerSetLp_eq`,
  `Papers.«arxiv-2206.02174».proposition_2_1_variational_characterization`: exact characterization
  of `maximizerSet μ ν lam` and `maximizerSetLp μ ν lam` as horizontal translates of the QGSW Lamb
  dipole `lambVorticity lam (lambDipoleSpeed lam μ)`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`):
  - Section 2 (`\label{sec1.5}`), Proposition `2.1` (`\label{thm1.2}`, lines 545–551):
    `lambDipoleSpeed`, `proposition_2_1_variational_characterization`.
  - Section 4 (`\label{sect3}`), Lemma `4.1` (`\label{lm3.1}`, lines 765–835):
    `lemma_4_1_euler_lagrange`.
  - Section 4 (`\label{sect3}`), Lemma `4.2` (`\label{lm3.2}`, lines 838–884):
    `lemma_4_2_multiplier_gamma_zero_W_pos`, `lemma_4_2_exists_nu_multiplier_gamma_zero_W_pos`.
  - Section 4 (`\label{sect3}`), Lemma `4.3` (`\label{lm3.3}`, lines 887–912):
    `lemma_4_3_maximizer_compact_support`.
  - Section 4 (`\label{sect3}`), Corollary `4.6` (`\label{add-cor}`, lines 1055–1061):
    `corollary_4_6_maximizerSet_eq`, `corollary_4_6_maximizerSetLp_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric PDE Set
open scoped Convolution ENNReal Laplacian NNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Continuity of bounded Bessel potentials and compact support of maximizers (Lemma 4.3) -/

private lemma continuous_besselStreamWhole_of_bdd {q : E2 → ℝ} {M : ℝ}
    (hq_int : Integrable q volume) (hq_bdd : ∀ y : E2, |q y| ≤ M) :
    Continuous (besselStreamWhole q) := by
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
  let K : ℕ → E2 → ℝ := fun n z ↦ (2 * π)⁻¹ * Real.besselK 0 (max ‖z‖ (r n))
  have hK_cont : ∀ n, Continuous (K n) := fun n ↦ by
    refine continuous_const.mul
      ((Real.contDiffOn_besselK_Ioi 0).continuousOn.comp_continuous
        (continuous_norm.max continuous_const) fun z ↦ ?_)
    exact (hr_pos n).trans_le (le_max_right _ _)
  have hK_bdd : ∀ n, BddAbove (range fun z : E2 ↦ ‖K n z‖) := fun n ↦ by
    refine ⟨(2 * π)⁻¹ * Real.besselK 0 (r n), ?_⟩
    rintro _ ⟨z, rfl⟩
    have hpos : 0 < max ‖z‖ (r n) := (hr_pos n).trans_le (le_max_right _ _)
    have hnn : 0 ≤ K n z :=
      mul_nonneg (by positivity) (Real.besselK_pos 0 hpos).le
    dsimp only
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left
      (Real.strictAntiOn_besselK_zero.antitoneOn (hr_pos n) hpos (le_max_right _ _))
      (by positivity)
  let f : ℕ → E2 → ℝ := fun n ↦ K n ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] q
  have hf_cont : ∀ n, Continuous (f n) := fun n ↦
    (hK_bdd n).continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
      (hK_cont n) hq_int
  have hf_eq : ∀ n x, f n x = ∫ y : E2, K n (x - y) * q y := fun n x ↦
    MeasureTheory.convolution_mul_swap
  have herr_tend : Tendsto (fun n : ℕ ↦
      M * ∫ z : E2, (Metric.ball (0 : E2) (r n)).indicator PDE.besselFundamental2D z)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦
        ∫ z : E2, (Metric.ball (0 : E2) (r n)).indicator PDE.besselFundamental2D z)
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : E2, (0 : ℝ) by simp]
      have hae_ne : ({0} : Set E2)ᶜ ∈ ae volume := by rw [compl_mem_ae_iff, measure_singleton]
      refine tendsto_integral_filter_of_dominated_convergence PDE.besselFundamental2D
        (Eventually.of_forall fun n ↦
          PDE.measurable_besselFundamental2D.aestronglyMeasurable.indicator measurableSet_ball)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ Metric.ball (0 : E2) (r n) <;>
            simp [hz, Real.norm_of_nonneg (PDE.besselFundamental2D_nonneg z),
              PDE.besselFundamental2D_nonneg z])
        PDE.integrable_besselFundamental2D ?_
      filter_upwards [hae_ne] with z hzne
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (mem_compl_singleton_iff.mp hzne))
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlt : r n < ‖z‖ := by
        have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
        exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hN
      have hnotB : z ∉ Metric.ball (0 : E2) (r n) := by simpa [mem_ball_zero_iff] using hlt.le
      rw [indicator_of_notMem hnotB]
    simpa only [mul_zero] using h0.const_mul M
  have hunif : TendstoUniformly f (besselStreamWhole q) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [herr_tend.eventually (Iio_mem_nhds hε)] with n hn x
    rw [Real.dist_eq, besselStreamWhole_apply, hf_eq n x]
    have hint1 : Integrable (fun y : E2 ↦ PDE.besselFundamental2D (x - y) * q y) volume := by
      refine ((PDE.integrable_besselFundamental2D.comp_sub_left x).bdd_mul
        hq_int.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hq_bdd y)).congr ?_
      exact Eventually.of_forall fun y ↦ mul_comm _ _
    have hint2 : Integrable (fun y : E2 ↦ K n (x - y) * q y) volume := by
      obtain ⟨B, hB⟩ := hK_bdd n
      exact hq_int.bdd_mul
        ((hK_cont n).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ hB ⟨x - y, rfl⟩)
    rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
    have hdom_z : Integrable (fun y : E2 ↦
        M * (Metric.ball (0 : E2) (r n)).indicator PDE.besselFundamental2D (x - y)) volume :=
      ((PDE.integrable_besselFundamental2D.indicator measurableSet_ball).comp_sub_left
        x).const_mul M
    have hae_le : ∀ᵐ y : E2 ∂volume,
        ‖PDE.besselFundamental2D (x - y) * q y - K n (x - y) * q y‖ ≤
          M * (Metric.ball (0 : E2) (r n)).indicator PDE.besselFundamental2D (x - y) := by
      have hne : ({x} : Set E2)ᶜ ∈ ae volume := by rw [compl_mem_ae_iff, measure_singleton]
      filter_upwards [hne] with y hy
      set z : E2 := x - y
      have hz0 : z ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_compl_singleton_iff.mp hy))
      have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      by_cases hzB : z ∈ Metric.ball (0 : E2) (r n)
      · have hlt : ‖z‖ < r n := by simpa [mem_ball_zero_iff] using hzB
        have hK_nn : 0 ≤ K n z :=
          mul_nonneg (by positivity)
            (Real.besselK_pos 0 ((hr_pos n).trans_le (le_max_right _ _))).le
        have hK_le : K n z ≤ PDE.besselFundamental2D z := by
          dsimp only [K]; rw [PDE.besselFundamental2D_def, max_eq_right hlt.le]
          exact mul_le_mul_of_nonneg_left
            (Real.strictAntiOn_besselK_zero.antitoneOn hzp (hr_pos n) hlt.le) (by positivity)
        rw [indicator_of_mem hzB, abs_of_nonneg (sub_nonneg.mpr hK_le), mul_comm M]
        exact mul_le_mul (sub_le_self _ hK_nn) (hq_bdd y) (abs_nonneg _)
          (PDE.besselFundamental2D_nonneg z)
      · have hge : r n ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hzB
        have heq_K : K n z = PDE.besselFundamental2D z := by
          dsimp only [K]; rw [PDE.besselFundamental2D_def, max_eq_left hge]
        rw [heq_K, sub_self, abs_zero, zero_mul, indicator_of_notMem hzB, mul_zero]
    calc ‖∫ y : E2, (PDE.besselFundamental2D (x - y) * q y - K n (x - y) * q y)‖
        ≤ ∫ y : E2, M * (Metric.ball (0 : E2) (r n)).indicator PDE.besselFundamental2D (x - y) :=
          norm_integral_le_of_norm_le hdom_z hae_le
      _ = M * ∫ z : E2, (Metric.ball (0 : E2) (r n)).indicator PDE.besselFundamental2D z := by
          rw [integral_const_mul,
            integral_sub_left_eq_self
              ((Metric.ball (0 : E2) (r n)).indicator PDE.besselFundamental2D) volume x]
      _ < ε := hn
  exact hunif.continuous (Frequently.of_forall hf_cont)

private lemma tendsto_closure_of_eq_besselPotentialHalfPlane {ω ψ : E2 → ℝ}
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane))
    (hψ_eq : ∀ x ∈ closure PDE.upperHalfPlane, ψ x = PDE.besselPotentialHalfPlane ω x) :
    Tendsto ψ (cocompact E2 ⊓ 𝓟 (closure PDE.upperHalfPlane)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, _, hR⟩ := PDE.exists_norm_ge_abs_besselPotentialHalfPlane_lt hω1 hω2 ε hε
  have hnorm : ∀ᶠ x : E2 in cocompact E2 ⊓ 𝓟 (closure PDE.upperHalfPlane), R ≤ ‖x‖ :=
    (tendsto_norm_cocompact_atTop.mono_left inf_le_left).eventually (eventually_ge_atTop R)
  have hmem : ∀ᶠ x : E2 in cocompact E2 ⊓ 𝓟 (closure PDE.upperHalfPlane),
      x ∈ closure PDE.upperHalfPlane :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hx ↦ hx)
  filter_upwards [hnorm, hmem] with x hxR hxS
  rw [Real.dist_eq, sub_zero, hψ_eq x hxS]
  rcases (mem_closure_upperHalfPlane_iff.mp hxS).eq_or_lt with hx0 | hx_pos
  · rw [PDE.besselPotentialHalfPlane_zero_boundary ω hx0.symm, abs_zero]
    exact hε
  · exact hR x (PDE.mem_upperHalfPlane_iff.mpr hx_pos) hxR

/-- Every maximizer `ω ∈ maximizerSet μ ν lam` (`1 < lam`, `0 < μ`, `0 < ν`) vanishes almost
everywhere outside a bounded disk on `PDE.upperHalfPlane` and admits a nonnegative, continuous,
compactly-supported representative `ω_c : ℝ² → ℝ` supported inside `PDE.upperHalfPlane`. -/
theorem lemma_4_3_maximizer_compact_support {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ)
    (hν : 0 < ν) {ω : E2 → ℝ} (hω : ω ∈ maximizerSet μ ν lam) :
    (∃ R > 0, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, R < ‖x‖ → ω x = 0) ∧
    ∃ ω_c : E2 → ℝ,
      Continuous ω_c ∧
      (∀ x, 0 ≤ ω_c x) ∧
      HasCompactSupport ω_c ∧
      Function.support ω_c ⊆ PDE.upperHalfPlane ∧
      (ω =ᵐ[volume.restrict PDE.upperHalfPlane] ω_c) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨⟨W, γ⟩, ⟨hW_nn, hγ_nn, haeeq⟩, -⟩ := lemma_4_1_euler_lagrange hlam hμ hν hω
  have hω_adm := (mem_maximizerSet_iff.mp hω).1
  rw [mem_admissibleSet_iff] at hω_adm
  obtain ⟨hω2, hω1, -, -, -, -⟩ := hω_adm
  -- Show `PDE.besselPotentialHalfPlane ω` is continuous on `ℝ²`
  have hpot_cont : Continuous (PDE.besselPotentialHalfPlane ω) := by
    let ω_r : E2 → ℝ := fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W * x 1 - γ) 0
    let q : E2 → ℝ := oddExtendSecond ω_r
    have hωr_1 : MemLp ω_r 1 μU := hω1.ae_eq haeeq
    have hωr_2 : MemLp ω_r 2 μU := hω2.ae_eq haeeq
    have hq_1 : MemLp q 1 volume := memLp_oddExtendSecond hωr_1
    set M₀ : ℝ := (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
      (eLpNorm ω 1 μU).toReal ^ (1 / 2 : ℝ) * (eLpNorm ω 2 μU).toReal ^ (1 / 2 : ℝ)
    have hM₀_nn : 0 ≤ M₀ := by dsimp [M₀]; positivity
    have hωr_bdd : ∀ x : E2, 0 < x 1 → |ω_r x| ≤ lam * M₀ := fun x hx ↦ by
      dsimp only [ω_r]
      rw [abs_mul, abs_of_pos hlam_pos, abs_of_nonneg (le_max_right _ _)]
      refine mul_le_mul_of_nonneg_left (max_le ?_ hM₀_nn) hlam_pos.le
      have hb := (le_abs_self _).trans (PDE.abs_besselPotentialHalfPlane_le hω1 hω2 hx.le)
      have hWx : 0 ≤ W * x 1 := mul_nonneg hW_nn hx.le
      dsimp only [M₀] at hb ⊢; linarith
    have hq_bdd : ∀ x : E2, |q x| ≤ lam * M₀ := fun x ↦ by
      dsimp only [q]
      rcases lt_trichotomy 0 (x 1) with hx | hx | hx
      · rw [oddExtendSecond_of_pos _ hx]; exact hωr_bdd x hx
      · rw [oddExtendSecond_of_zero _ hx.symm, abs_zero]; positivity
      · rw [oddExtendSecond_of_neg _ hx, abs_neg]
        exact hωr_bdd (PDE.reflectSecond x) (by simp [hx])
    have heq_pot : PDE.besselPotentialHalfPlane ω = besselStreamWhole q := by
      ext x
      rw [besselStreamWhole_oddExtendSecond_eq hωr_2 x,
        besselPotentialHalfPlane_congr_ae haeeq.symm x]
    rw [heq_pot]
    exact continuous_besselStreamWhole_of_bdd (memLp_one_iff_integrable.mp hq_1) hq_bdd
  -- Show `𝒢ω(x) - W x₂ - γ ≤ 0` for large `‖x‖` in `Π`
  have hex_R : ∃ R > 0, ∀ x ∈ PDE.upperHalfPlane, R < ‖x‖ →
      PDE.besselPotentialHalfPlane ω x - W * x 1 - γ ≤ 0 := by
    rcases hγ_nn.eq_or_lt with hγ0 | hγ_pos
    · subst hγ0
      have haeeq_W : ω =ᵐ[μU]
          fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W * x 1) 0 := by
        simpa only [sub_zero] using haeeq
      obtain ⟨hW_pos, _⟩ := pos_W_and_energy_eq_of_gamma_zero hlam hμ hν hω haeeq_W
      obtain ⟨u, _, hu_eq, _⟩ := exists_ckHolderSpace_eq_besselPotentialHalfPlane hω1 hω2
        hlam_pos.le hW_nn haeeq_W (α := 1 / 2) (by norm_num) (by norm_num)
      have hu_reg : IsHalfPlaneBUC2Holder (1 / 2) (u : E2 → ℝ) :=
        isHalfPlaneBUC2Holder_of_ckHolderSpace (by norm_num) (by norm_num) u
      have hu_bdry : ∀ x : E2, x 1 = 0 → (u : E2 → ℝ) x = 0 := fun x hx ↦ by
        rw [hu_eq x (mem_closure_upperHalfPlane_iff.mpr hx.ge),
          PDE.besselPotentialHalfPlane_zero_boundary ω hx]
      have hu_decay := tendsto_closure_of_eq_besselPotentialHalfPlane hω1 hω2 hu_eq
      have hdiv_tend := tendsto_div_second_cocompact hu_reg hu_bdry hu_decay
      have hev := (Metric.tendsto_nhds.mp hdiv_tend W hW_pos)
      rw [eventually_inf_principal] at hev
      obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp hev
      obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : E2)
      set R : ℝ := max R₀ 0 + 1
      refine ⟨R, by dsimp [R]; positivity, fun x hxU hRx ↦ ?_⟩
      have hxK : x ∈ Kᶜ := fun hm ↦ by
        have hb := mem_closedBall_zero_iff.mp (hR₀ hm)
        dsimp only [R] at hRx; linarith [le_max_left R₀ 0]
      have hlt := hK_sub hxK hxU
      rw [Real.dist_eq, sub_zero, hu_eq x (subset_closure hxU)] at hlt
      have hx1_pos : 0 < x 1 := PDE.mem_upperHalfPlane_iff.mp hxU
      have hquot : PDE.besselPotentialHalfPlane ω x / x 1 < W := (le_abs_self _).trans_lt hlt
      have hmul : PDE.besselPotentialHalfPlane ω x < W * x 1 := (div_lt_iff₀ hx1_pos).mp hquot
      linarith
    · obtain ⟨R, hR_pos, hR⟩ := PDE.exists_norm_ge_abs_besselPotentialHalfPlane_lt hω1 hω2
        (γ / 2) (half_pos hγ_pos)
      refine ⟨R, hR_pos, fun x hxU hRx ↦ ?_⟩
      have hp := (le_abs_self _).trans_lt (hR x hxU hRx.le)
      have hWx : 0 ≤ W * x 1 := mul_nonneg hW_nn (PDE.mem_upperHalfPlane_iff.mp hxU).le
      linarith
  obtain ⟨R, hR_pos, hR_le⟩ := hex_R
  let ω_c : E2 → ℝ := fun x ↦
    if 0 ≤ x 1 then lam * max (PDE.besselPotentialHalfPlane ω x - W * x 1 - γ) 0 else 0
  have hωc_cont : Continuous ω_c := by
    refine Continuous.if_le
      (continuous_const.mul (((hpot_cont.sub (continuous_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).sub
        continuous_const).max continuous_const))
      continuous_const continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous fun x hx ↦ ?_
    rw [PDE.besselPotentialHalfPlane_zero_boundary ω hx.symm, ← hx, mul_zero, sub_zero, zero_sub,
      max_eq_right (neg_nonpos.mpr hγ_nn), mul_zero]
  have hωc_nn : ∀ x, 0 ≤ ω_c x := fun x ↦ by
    dsimp only [ω_c]
    split_ifs
    · exact mul_nonneg hlam_pos.le (le_max_right _ _)
    · exact le_rfl
  have hωc_supp_U : Function.support ω_c ⊆ PDE.upperHalfPlane := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [PDE.mem_upperHalfPlane_iff]
    by_contra hle
    have hx1 : x 1 ≤ 0 := not_lt.mp hle
    rcases hx1.eq_or_lt with hx0 | hxneg
    · have h0 : ω_c x = 0 := by
        dsimp only [ω_c]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0.ge h,
          PDE.besselPotentialHalfPlane_zero_boundary ω hx0, hx0, mul_zero, sub_zero, zero_sub,
          max_eq_right (neg_nonpos.mpr hγ_nn), mul_zero]
      exact hx h0
    · have h0 : ω_c x = 0 := by
        dsimp only [ω_c]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hxneg.not_ge
      exact hx h0
  have hωc_out : ∀ x : E2, R < ‖x‖ → ω_c x = 0 := fun x hRx ↦ by
    by_cases hmem : x ∈ Function.support ω_c
    · exfalso
      have hxU := hωc_supp_U hmem
      have hle := hR_le x hxU hRx
      have h0 : ω_c x = 0 := by
        dsimp only [ω_c]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (PDE.mem_upperHalfPlane_iff.mp hxU).le h,
          max_eq_right hle, mul_zero]
      exact Function.mem_support.mp hmem h0
    · exact Function.notMem_support.mp hmem
  have hωc_comp : HasCompactSupport ω_c := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) R) ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra! hgt
    exact Function.mem_support.mp hx (hωc_out x hgt)
  have hae_ωc : ω =ᵐ[μU] ω_c := by
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, haeeq] with x hxU hx_eq
    dsimp only [ω_c]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (PDE.mem_upperHalfPlane_iff.mp hxU).le h]
    exact hx_eq
  refine ⟨⟨R, hR_pos, ?_⟩, ⟨ω_c, hωc_cont, hωc_nn, hωc_comp, hωc_supp_U, hae_ωc⟩⟩
  filter_upwards [hae_ωc] with x hx_eq hRx
  rw [hx_eq, hωc_out x hRx]

/-! ### 2. Dipole speed, horizontal shift invariance, Corollary 4.6, and Proposition 2.1 -/

/-- Propagation speed `W = μ / I_Π(ω_L^{λ,1})` of the QGSW Lamb dipole with impulse `μ`. -/
def lambDipoleSpeed (lam μ : ℝ) : ℝ :=
  μ / impulseHalfPlane (lambVorticity lam 1)

/-- Unapplied formula for `lambDipoleSpeed`. -/
theorem lambDipoleSpeed_def (lam μ : ℝ) :
    lambDipoleSpeed lam μ = μ / impulseHalfPlane (lambVorticity lam 1) := by rfl

/-- Strict positivity `0 < lambDipoleSpeed lam μ` for `1 < lam` and `0 < μ`. -/
theorem lambDipoleSpeed_pos {lam μ : ℝ} (hlam : 1 < lam) (hμ : 0 < μ) :
    0 < lambDipoleSpeed lam μ := by
  rw [lambDipoleSpeed_def, impulseHalfPlane_def, PDE.upperHalfPlane_def]
  exact div_pos hμ (setIntegral_impulse_lambVorticity_pos hlam zero_lt_one)

private lemma horizTranslate_admissible_and_energy (lam μ ν c : ℝ) {f : E2 → ℝ}
    (hf : f ∈ admissibleSet μ ν) :
    horizTranslate c f ∈ admissibleSet μ ν ∧
      qgswEnergy lam (horizTranslate c f) = qgswEnergy lam f := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hmp := measurePreserving_add_horizUnit_upperHalfPlane c
  let τ : E2 ≃ₜ E2 := Homeomorph.addRight (c • horizUnit)
  rw [mem_admissibleSet_iff] at hf
  obtain ⟨hf2, hf1, himp_int, hf_nn, himp_eq, hmass_le⟩ := hf
  have htr2 : MemLp (horizTranslate c f) 2 μU := by
    rw [horizTranslate_def]; exact hf2.comp_measurePreserving hmp
  have htr1 : MemLp (horizTranslate c f) 1 μU := by
    rw [horizTranslate_def]; exact hf1.comp_measurePreserving hmp
  have htr_nn : ∀ᵐ x ∂μU, 0 ≤ horizTranslate c f x := by
    simpa only [horizTranslate_apply] using hmp.quasiMeasurePreserving.ae hf_nn
  have htr_mass : (∫ x in PDE.upperHalfPlane, horizTranslate c f x) =
      ∫ x in PDE.upperHalfPlane, f x := by
    simpa only [horizTranslate_apply] using hmp.integral_comp τ.measurableEmbedding f
  have htr_sq : (∫ x in PDE.upperHalfPlane, (horizTranslate c f x) ^ 2) =
      ∫ x in PDE.upperHalfPlane, (f x) ^ 2 := by
    simpa only [horizTranslate_apply] using
      hmp.integral_comp τ.measurableEmbedding (fun x ↦ (f x) ^ 2)
  have himp_comp : (fun x : E2 ↦ x 1 * horizTranslate c f x) =
      (fun y : E2 ↦ y 1 * f y) ∘ τ := by
    ext x; simp [τ, horizTranslate_apply]
  have htr_imp_int :
      IntegrableOn (fun x ↦ x 1 * horizTranslate c f x) PDE.upperHalfPlane volume := by
    rw [IntegrableOn, himp_comp]
    exact (hmp.integrable_comp_emb τ.measurableEmbedding).mpr himp_int
  have htr_imp_eq : impulseHalfPlane (horizTranslate c f) = impulseHalfPlane f := by
    rw [impulseHalfPlane_def, impulseHalfPlane_def, himp_comp]
    exact hmp.integral_comp τ.measurableEmbedding (fun y ↦ y 1 * f y)
  have hvec_eq : c • horizUnit = (!₂[c, 0] : E2) := by
    ext i; fin_cases i <;> simp
  have hkin_eq : PDE.besselKineticEnergy (horizTranslate c f) = PDE.besselKineticEnergy f := by
    have hfun : horizTranslate c f = fun y ↦ f (y + !₂[c, 0]) := by
      ext y; rw [horizTranslate_apply, hvec_eq]
    rw [hfun, PDE.besselKineticEnergy_comp_add_horiz]
  refine ⟨?_, ?_⟩
  · rw [mem_admissibleSet_iff]
    exact ⟨htr2, htr1, htr_imp_int, htr_nn, htr_imp_eq.trans himp_eq,
      htr_mass.trans_le hmass_le⟩
  · rw [qgswEnergy_apply, qgswEnergy_apply, hkin_eq, htr_sq]

private lemma impulseHalfPlane_lambVorticity_eq (lam : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    impulseHalfPlane (lambVorticity lam W) = W * impulseHalfPlane (lambVorticity lam 1) := by
  rw [impulseHalfPlane_def, impulseHalfPlane_def, ← integral_const_mul]
  refine setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ ?_
  rw [lambVorticity_eq_mul_one lam hW x]
  ring

private lemma lambVorticity_mem_admissibleSet {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ)
    (hν : thresholdNu lam μ ≤ ν) :
    lambVorticity lam (lambDipoleSpeed lam μ) ∈ admissibleSet μ ν := by
  set W₀ : ℝ := lambDipoleSpeed lam μ
  have hW₀ : 0 < W₀ := lambDipoleSpeed_pos hlam hμ
  have hI_pos : 0 < impulseHalfPlane (lambVorticity lam 1) := by
    rw [impulseHalfPlane_def, PDE.upperHalfPlane_def]
    exact setIntegral_impulse_lambVorticity_pos hlam zero_lt_one
  rw [mem_admissibleSet_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PDE.upperHalfPlane_def]; exact memLp_two_lambVorticity hlam hW₀
  · rw [PDE.upperHalfPlane_def]; exact memLp_one_lambVorticity hlam hW₀
  · rw [PDE.upperHalfPlane_def]; exact integrableOn_impulse_lambVorticity hlam hW₀
  · exact Eventually.of_forall fun x ↦ by
      rw [lambVorticity_def]
      exact mul_nonneg (zero_lt_one.trans hlam).le (le_max_right _ _)
  · rw [impulseHalfPlane_lambVorticity_eq lam hW₀.le]
    dsimp only [W₀]; rw [lambDipoleSpeed_def]
    exact div_mul_cancel₀ μ hI_pos.ne'
  · have hmass_eq : (∫ x in PDE.upperHalfPlane, lambVorticity lam W₀ x) =
        μ * lambVarRho lam := by
      have hscale : (∫ x in PDE.upperHalfPlane, lambVorticity lam W₀ x) =
          W₀ * ∫ x in PDE.upperHalfPlane, lambVorticity lam 1 x := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦
          lambVorticity_eq_mul_one lam hW₀.le x
      rw [hscale]
      dsimp only [W₀]
      rw [lambDipoleSpeed_def, lambVarRho_def, impulseHalfPlane_def, PDE.upperHalfPlane_def]
      ring
    exact hmass_eq.trans_le ((mul_lambVarRho_lt_thresholdNu lam μ).le.trans hν)

private lemma besselPotentialHalfPlane_pos_of_impulse_pos {μ : ℝ} (hμ : 0 < μ) {ω : E2 → ℝ}
    (hω_nn : ∀ᵐ y ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω y)
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane))
    (himp : impulseHalfPlane ω = μ) {x : E2} (hx : x ∈ PDE.upperHalfPlane) :
    0 < PDE.besselPotentialHalfPlane ω x := by
  have hx0 : 0 ≤ x 1 := (PDE.mem_upperHalfPlane_iff.mp hx).le
  have hnn : 0 ≤ PDE.besselPotentialHalfPlane ω x :=
    PDE.besselPotentialHalfPlane_nonneg hω_nn hx0
  rcases hnn.eq_or_lt with h0 | hpos
  · exfalso
    rw [PDE.besselPotentialHalfPlane_def] at h0
    have hae_int_nn : ∀ᵐ y ∂volume.restrict PDE.upperHalfPlane,
        0 ≤ PDE.besselGreenHalfPlane x y * ω y := by
      filter_upwards [PDE.ae_besselGreenHalfPlane_nonneg hx0, hω_nn] with y hG hy
      exact mul_nonneg hG hy
    have hae_prod0 := (integral_eq_zero_iff_of_nonneg_ae hae_int_nn
      (PDE.integrableOn_besselGreenHalfPlane_mul hω1 hω2 x)).mp h0.symm
    have hne_x : ∀ᵐ y ∂volume.restrict PDE.upperHalfPlane, y ≠ x :=
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton x))
    have hae_ω0 : (fun y : E2 ↦ y 1 * ω y) =ᵐ[volume.restrict PDE.upperHalfPlane] 0 := by
      filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hae_prod0, hne_x]
        with y hyU hmul hyx
      have hG_pos := PDE.besselGreenHalfPlane_pos hx hyU (Ne.symm hyx)
      have hωy0 : ω y = 0 := (mul_eq_zero.mp hmul).resolve_left hG_pos.ne'
      simp [hωy0]
    have hzero : ∫ y in PDE.upperHalfPlane, y 1 * ω y = 0 := by
      simpa using integral_congr_ae hae_ω0
    rw [impulseHalfPlane_def, hzero] at himp
    linarith
  · exact hpos

/-- For `1 < lam`, `0 < μ`, and `thresholdNu lam μ ≤ ν`, a function `ω : ℝ² → ℝ` belongs to
`maximizerSet μ ν lam` if and only if it agrees almost everywhere on `PDE.upperHalfPlane` with a
horizontal translate `horizTranslate c (lambVorticity lam (lambDipoleSpeed lam μ))` of the QGSW
Lamb dipole. -/
theorem corollary_4_6_maximizerSet_eq {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ)
    (hν : thresholdNu lam μ ≤ ν) (ω : E2 → ℝ) :
    ω ∈ maximizerSet μ ν lam ↔
      ∃ c : ℝ, ω =ᵐ[volume.restrict PDE.upperHalfPlane]
        horizTranslate c (lambVorticity lam (lambDipoleSpeed lam μ)) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hν_pos : 0 < ν := (thresholdNu_pos hlam hμ).trans_le hν
  have forward : ∀ g ∈ maximizerSet μ ν lam,
      ∃ c : ℝ, g =ᵐ[μU] horizTranslate c (lambVorticity lam (lambDipoleSpeed lam μ)) := by
    intro g hg
    obtain ⟨_, ⟨W, ⟨hW_pos, hg_eq⟩, _⟩, _⟩ :=
      lemma_4_2_multiplier_gamma_zero_W_pos hlam hμ hν hg
    have hg_adm := (mem_maximizerSet_iff.mp hg).1
    rw [mem_admissibleSet_iff] at hg_adm
    obtain ⟨hg2, hg1, himp_int, hg_nn, himp_eq, _⟩ := hg_adm
    obtain ⟨u, _, hu_eq, hu_pde⟩ := exists_ckHolderSpace_eq_besselPotentialHalfPlane hg1 hg2
      hlam_pos.le hW_pos.le hg_eq (α := 1 / 2) (by norm_num) (by norm_num)
    have hu_reg : IsHalfPlaneBUC2Holder (1 / 2) (u : E2 → ℝ) :=
      isHalfPlaneBUC2Holder_of_ckHolderSpace (by norm_num) (by norm_num) u
    have hu_pos : ∀ x ∈ PDE.upperHalfPlane, 0 < (u : E2 → ℝ) x := fun x hxU ↦ by
      rw [hu_eq x (subset_closure hxU)]
      exact besselPotentialHalfPlane_pos_of_impulse_pos hμ hg_nn hg1 hg2 himp_eq hxU
    have hu_bdry : ∀ x : E2, x 1 = 0 → (u : E2 → ℝ) x = 0 := fun x hx ↦ by
      rw [hu_eq x (mem_closure_upperHalfPlane_iff.mpr hx.ge),
        PDE.besselPotentialHalfPlane_zero_boundary g hx]
    have hu_decay := tendsto_closure_of_eq_besselPotentialHalfPlane hg1 hg2 hu_eq
    obtain ⟨c, hc⟩ := lemma_4_4_positive_pde_uniqueness (α := 1 / 2) (by norm_num) (by norm_num)
      hlam hW_pos hu_reg hu_pos hu_pde hu_bdry hu_decay
    have hg_tr : g =ᵐ[μU] horizTranslate c (lambVorticity lam W) := by
      filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hg_eq] with x hxU hx_eq
      have hpot_x :
          PDE.besselPotentialHalfPlane g x = horizTranslate c (lambStreamFun lam W) x := by
        rw [← hu_eq x (subset_closure hxU), hc x (subset_closure hxU)]
      rw [hx_eq, hpot_x, horizTranslate_apply, horizTranslate_apply, lambVorticity_def]
      simp
    have hI_pos : 0 < impulseHalfPlane (lambVorticity lam 1) := by
      rw [impulseHalfPlane_def, PDE.upperHalfPlane_def]
      exact setIntegral_impulse_lambVorticity_pos hlam zero_lt_one
    have hW_eq : W = lambDipoleSpeed lam μ := by
      have himp_L : impulseHalfPlane (lambVorticity lam W) = μ := by
        have h1 : IntegrableOn (fun x ↦ x 1 * lambVorticity lam W x) PDE.upperHalfPlane volume := by
          rw [PDE.upperHalfPlane_def]; exact integrableOn_impulse_lambVorticity hlam hW_pos
        have h2 : MemLp (lambVorticity lam W) 2 μU := by
          dsimp only [μU]; rw [PDE.upperHalfPlane_def]; exact memLp_two_lambVorticity hlam hW_pos
        have h3 : MemLp (lambVorticity lam W) 1 μU := by
          dsimp only [μU]; rw [PDE.upperHalfPlane_def]; exact memLp_one_lambVorticity hlam hW_pos
        have hL_adm : lambVorticity lam W ∈ admissibleSet
            (impulseHalfPlane (lambVorticity lam W))
            (∫ x in PDE.upperHalfPlane, lambVorticity lam W x) := by
          rw [mem_admissibleSet_iff]
          refine ⟨h2, h3, h1, Eventually.of_forall fun x ↦ ?_, rfl, le_rfl⟩
          rw [lambVorticity_def]; exact mul_nonneg hlam_pos.le (le_max_right _ _)
        have htr_adm := (horizTranslate_admissible_and_energy lam _ _ c hL_adm).1
        have htr_eq := (mem_admissibleSet_iff.mp htr_adm).2.2.2.2.1
        have hae_imp : impulseHalfPlane g =
            impulseHalfPlane (horizTranslate c (lambVorticity lam W)) := by
          rw [impulseHalfPlane_def, impulseHalfPlane_def]
          exact integral_congr_ae (hg_tr.mono fun x hx ↦ by dsimp only; rw [hx])
        exact htr_eq.symm.trans (hae_imp.symm.trans himp_eq)
      rw [impulseHalfPlane_lambVorticity_eq lam hW_pos.le] at himp_L
      rw [lambDipoleSpeed_def, ← himp_L, mul_div_cancel_right₀ W hI_pos.ne']
    exact ⟨c, hW_eq ▸ hg_tr⟩
  refine ⟨forward ω, ?_⟩
  rintro ⟨c, hc_ae⟩
  obtain ⟨⟨ω₀, hω₀⟩, -⟩ := maximizerSet_nonempty hlam hμ hν_pos
  obtain ⟨c₀, hc₀_ae⟩ := forward ω₀ hω₀
  set W₀ : ℝ := lambDipoleSpeed lam μ
  have hL_adm : lambVorticity lam W₀ ∈ admissibleSet μ ν :=
    lambVorticity_mem_admissibleSet hlam hμ hν
  have htr_c := horizTranslate_admissible_and_energy lam μ ν c hL_adm
  have htr_c₀ := horizTranslate_admissible_and_energy lam μ ν c₀ hL_adm
  have hω_adm : ω ∈ admissibleSet μ ν := (admissibleSet_congr_ae hc_ae).mpr htr_c.1
  have hsup_eq : supEnergy μ ν lam = qgswEnergy lam (lambVorticity lam W₀) := by
    rw [← (mem_maximizerSet_iff.mp hω₀).2, qgswEnergy_congr_ae lam hc₀_ae, htr_c₀.2]
  rw [mem_maximizerSet_iff]
  exact ⟨hω_adm, (qgswEnergy_congr_ae lam hc_ae).trans (htr_c.2.trans hsup_eq.symm)⟩

/-- Set equality in `Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)` identifying
`maximizerSetLp μ ν lam` with the horizontal-translation orbit of the QGSW Lamb dipole for
`1 < lam`, `0 < μ`, and `thresholdNu lam μ ≤ ν`. -/
theorem corollary_4_6_maximizerSetLp_eq {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ)
    (hν : thresholdNu lam μ ≤ ν) :
    maximizerSetLp μ ν lam =
      Set.range (lambVorticityLp hlam (lambDipoleSpeed_pos hlam hμ)) := by
  ext u
  rw [mem_maximizerSetLp_iff, corollary_4_6_maximizerSet_eq hlam hμ hν, mem_range]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, Lp.ext ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · exact (coeFn_lambVorticityLp hlam (lambDipoleSpeed_pos hlam hμ) c).trans hc.symm
  · subst hc
    exact coeFn_lambVorticityLp hlam (lambDipoleSpeed_pos hlam hμ) c

/-- Variational characterization of the QGSW Lamb dipole family: for every `1 < lam` and `0 < μ`,
there exists `ν₀ > 0` such that for all `ν ≥ ν₀`, the maximizer set `Σ_{μ,ν,λ}` coincides (both in
`Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)` and up to almost-everywhere equality on `Π`) with the
horizontal-translation family of `lambVorticity lam (lambDipoleSpeed lam μ)`. -/
theorem proposition_2_1_variational_characterization {lam μ : ℝ} (hlam : 1 < lam)
    (hμ : 0 < μ) :
    ∃ ν₀ > 0, ∀ ν ≥ ν₀,
      maximizerSetLp μ ν lam =
        Set.range (lambVorticityLp hlam (lambDipoleSpeed_pos hlam hμ)) ∧
      ∀ ω : E2 → ℝ,
        ω ∈ maximizerSet μ ν lam ↔
          ∃ c : ℝ, ω =ᵐ[volume.restrict PDE.upperHalfPlane]
            horizTranslate c (lambVorticity lam (lambDipoleSpeed lam μ)) :=
  ⟨thresholdNu lam μ, thresholdNu_pos hlam hμ, fun ν hν ↦
    ⟨corollary_4_6_maximizerSetLp_eq (ν := ν) hlam hμ hν,
      corollary_4_6_maximizerSet_eq (ν := ν) hlam hμ hν⟩⟩

end Papers.arxiv_2206_02174

end
