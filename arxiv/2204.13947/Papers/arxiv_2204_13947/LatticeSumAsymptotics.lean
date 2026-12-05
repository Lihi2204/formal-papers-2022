module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaito Kawaai, Yugo Maruyama, and Fumihiko Nakano, "Limiting distribution of extremal eigenvalues of
d-dimensional random Schrödinger operator", arXiv:2204.13947, https://arxiv.org/abs/2204.13947
(published in Rev. Math. Phys. 35(2), 2023, 2250041, DOI: 10.1142/S0129055X22500416). Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2204_13947.Defs
public import Papers.arxiv_2204_13947.PowerLogTail

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Lattice-Sum Asymptotics via Unit-Cube Tiling

Unit-cube tiling comparison and asymptotic limits for cube and Euclidean-ball lattice sums of
power-log kernels `(Real.log (bracket n)) ^ l / (bracket n) ^ s` on `ℤ^d`
(`arXiv:2204.13947`, Section 4).

## Main declarations

* `euclidBallBox`: Euclidean lattice ball `{n ∈ box d L | euclidNorm n ≤ L}`,
  with `_def` and `mem_euclidBallBox`.
* `tendsto_sum_cube_log_pow_div_rpow`: subcritical (`0 ≤ s < d`) asymptotic over
  the discrete cube `box d L`, converging to `cubeRpowIntegral d s`.
* `tendsto_sum_ball_log_pow_div_rpow`: subcritical (`0 ≤ s < d`) asymptotic over
  `euclidBallBox d L`, converging to `unitSphereArea d / (d - s)`.
* `tendsto_sum_cube_log_pow_div_log_atTop`: critical (`s = d`) asymptotic over
  the discrete cube `box d L`, converging to `unitSphereArea d / (l + 1)`.

## Source correspondence

* Section 4 (`main.tex` lines 2722–2751, 3005–3017): lattice-sum asymptotics for Lemmas 3 and 4.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13947

open Filter Finset MeasureTheory Metric Real Set Topology
open scoped Pointwise

/-- Finite integer Euclidean ball `{n ∈ box d L | euclidNorm n ≤ L}`. -/
def euclidBallBox (d L : ℕ) : Finset (Fin d → ℤ) :=
  (box d L).filter (fun n ↦ euclidNorm n ≤ (L : ℝ))

/-- Unfolding identity for `euclidBallBox`. -/
theorem euclidBallBox_def (d L : ℕ) :
    euclidBallBox d L = (box d L).filter (fun n ↦ euclidNorm n ≤ (L : ℝ)) := by
  rw [euclidBallBox]

/-- Membership criterion for `euclidBallBox`. -/
@[simp]
theorem mem_euclidBallBox {d L : ℕ} {n : Fin d → ℤ} :
    n ∈ euclidBallBox d L ↔ n ∈ box d L ∧ euclidNorm n ≤ (L : ℝ) := by
  simp [euclidBallBox_def]

private def latEmbed {d : ℕ} (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (n i : ℝ))

private lemma norm_toLp_two_eq_sqrt {d : ℕ} (y : Fin d → ℝ) :
    ‖WithLp.toLp 2 y‖ = Real.sqrt (∑ i : Fin d, (y i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma norm_latEmbed {d : ℕ} (n : Fin d → ℤ) :
    ‖latEmbed n‖ = euclidNorm n := by
  rw [latEmbed, norm_toLp_two_eq_sqrt, euclidNorm_def]

private lemma euclidNorm_le_mem_box {d L : ℕ} {n : Fin d → ℤ} (hn : euclidNorm n ≤ (L : ℝ)) :
    n ∈ box d L := by
  rw [mem_box_iff]
  intro i
  have hcoord : |(n i : ℝ)| ≤ euclidNorm n := by
    rw [← norm_latEmbed]
    simpa [latEmbed, Real.norm_eq_abs] using PiLp.norm_apply_le (latEmbed n) i
  have habs : |(n i : ℝ)| ≤ (L : ℝ) := hcoord.trans hn
  exact_mod_cast habs

private lemma mem_euclidBallBox_iff_euclidNorm_le {d L : ℕ} {n : Fin d → ℤ} :
    n ∈ euclidBallBox d L ↔ euclidNorm n ≤ (L : ℝ) :=
  ⟨fun h ↦ (mem_euclidBallBox.mp h).2, fun h ↦ mem_euclidBallBox.mpr ⟨euclidNorm_le_mem_box h, h⟩⟩

private def euclidCube (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (-R) R}

private lemma measurableSet_euclidCube (d : ℕ) (R : ℝ) :
    MeasurableSet (euclidCube d R) := by
  have heq : euclidCube d R =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (-R) R := by
    ext x
    simp [euclidCube]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable measurableSet_Icc

private lemma preimage_toLp_euclidCube (d : ℕ) (R : ℝ) :
    (WithLp.toLp 2) ⁻¹' euclidCube d R =
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-R) R) := by
  ext y
  simp only [Set.mem_preimage, euclidCube, Set.mem_ofPred_eq, Set.mem_univ_pi]

private lemma euclidCube_subset_ball (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    euclidCube d R ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d * R + 1) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (d : ℝ) * R ^ 2 := by
    calc
      ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, R ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hxi := hx i
        rw [Real.norm_eq_abs, sq_abs]
        exact sq_le_sq.mpr (by rw [abs_of_nonneg hR]; exact abs_le.mpr hxi)
      _ = (d : ℝ) * R ^ 2 := by simp
  have hle : Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2) ≤ Real.sqrt d * R := by
    calc
      Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2) ≤ Real.sqrt ((d : ℝ) * R ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * Real.sqrt (R ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
      _ = Real.sqrt d * R := by rw [Real.sqrt_sq hR]
  linarith

private lemma euclidIocCube_ae_eq_euclidCube (d : ℕ) (R : ℝ) :
    ({x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioc (-R) R} : Set _) =ᵐ[volume]
      euclidCube d R := by
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  have hpre1 : (WithLp.toLp 2) ⁻¹'
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioc (-R) R} =
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (-R) R) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
  have hae_pi : (Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (-R) R) : Set (Fin d → ℝ)) =ᵐ[volume]
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-R) R) := by
    rw [volume_pi, Set.pi_univ_Icc (fun _ : Fin d ↦ -R) (fun _ : Fin d ↦ R)]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  rw [ae_eq_set] at hae_pi ⊢
  have hmeas1 : MeasurableSet
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioc (-R) R} := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioc (-R) R} =
        ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Ioc (-R) R := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable measurableSet_Ioc
  refine ⟨?_, ?_⟩
  · rw [← hmp.measure_preimage
      (MeasurableSet.diff hmeas1 (measurableSet_euclidCube d R)).nullMeasurableSet,
      Set.preimage_sdiff, hpre1, preimage_toLp_euclidCube]
    exact hae_pi.1
  · rw [← hmp.measure_preimage
      (MeasurableSet.diff (measurableSet_euclidCube d R) hmeas1).nullMeasurableSet,
      Set.preimage_sdiff, hpre1, preimage_toLp_euclidCube]
    exact hae_pi.2

/-- Half-open unit cell `∏_i (n_i - 1/2, n_i + 1/2]` around `n ∈ ℤ^d`. -/
private def unitCell {d : ℕ} (n : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) |
    ∀ i : Fin d, x i ∈ Set.Ioc ((n i : ℝ) - 1 / 2) ((n i : ℝ) + 1 / 2)}

private lemma measurableSet_unitCell {d : ℕ} (n : Fin d → ℤ) :
    MeasurableSet (unitCell n) := by
  have heq : unitCell n =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
        Set.Ioc ((n i : ℝ) - 1 / 2) ((n i : ℝ) + 1 / 2) := by
    ext x
    simp [unitCell]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable measurableSet_Ioc

private lemma preimage_toLp_unitCell {d : ℕ} (n : Fin d → ℤ) :
    (WithLp.toLp 2) ⁻¹' unitCell n =
      Set.pi Set.univ (fun i : Fin d ↦ Set.Ioc ((n i : ℝ) - 1 / 2) ((n i : ℝ) + 1 / 2)) := by
  ext y
  simp only [Set.mem_preimage, unitCell, Set.mem_ofPred_eq, Set.mem_univ_pi]

private lemma volume_unitCell {d : ℕ} (n : Fin d → ℤ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (unitCell n) = 1 := by
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  rw [← hmp.measure_preimage (measurableSet_unitCell n).nullMeasurableSet,
    preimage_toLp_unitCell, volume_pi_pi]
  simp [Real.volume_Ioc]
  norm_num

private lemma volume_real_unitCell {d : ℕ} (n : Fin d → ℤ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (unitCell n) = 1 := by
  rw [measureReal_def, volume_unitCell n, ENNReal.toReal_one]

private lemma disjoint_unitCell {d : ℕ} {m n : Fin d → ℤ} (hmn : m ≠ n) :
    Disjoint (unitCell m) (unitCell n) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  apply hmn
  ext i
  have hm := hxm i
  have hn := hxn i
  rw [Set.mem_Ioc] at hm hn
  have hlt1 : ((m i : ℝ) : ℝ) < (n i : ℝ) + 1 := by linarith
  have hlt2 : ((n i : ℝ) : ℝ) < (m i : ℝ) + 1 := by linarith
  have hi1 : m i < n i + 1 := by exact_mod_cast hlt1
  have hi2 : n i < m i + 1 := by exact_mod_cast hlt2
  omega

private lemma norm_sub_latEmbed_le {d : ℕ} {n : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCell n) :
    ‖x - latEmbed n‖ ≤ Real.sqrt d / 2 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖(x - latEmbed n) i‖ ^ 2 ≤ (d : ℝ) * (1 / 2 : ℝ) ^ 2 := by
    calc
      ∑ i : Fin d, ‖(x - latEmbed n) i‖ ^ 2 ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hxi := hx i
        rw [Set.mem_Ioc] at hxi
        have habs : |x i - (n i : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        change ‖x i - (n i : ℝ)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_abs (x i - (n i : ℝ)), abs_nonneg (x i - (n i : ℝ)), habs]
      _ = (d : ℝ) * (1 / 2 : ℝ) ^ 2 := by simp
  calc
    Real.sqrt (∑ i : Fin d, ‖(x - latEmbed n) i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * (1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt d / 2 := by
      rw [Real.sqrt_sq (by norm_num)]
      ring

private lemma abs_norm_sub_euclidNorm_le {d : ℕ} {n : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCell n) :
    |‖x‖ - euclidNorm n| ≤ Real.sqrt d / 2 := by
  rw [← norm_latEmbed]
  exact (abs_norm_sub_norm_le x (latEmbed n)).trans (norm_sub_latEmbed_le hx)

private lemma biUnion_box_unitCell (d L : ℕ) :
    (⋃ n ∈ box d L, unitCell n) =
      {x : EuclideanSpace ℝ (Fin d) |
        ∀ i : Fin d, x i ∈ Set.Ioc (-(L : ℝ) - 1 / 2) ((L : ℝ) + 1 / 2)} := by
  ext x
  simp only [Set.mem_iUnion, mem_box_iff, abs_le, unitCell, Set.mem_ofPred_eq, Set.mem_Ioc]
  constructor
  · rintro ⟨n, hn, hx⟩ i
    obtain ⟨h1, h2⟩ := hn i
    have h1' : -(L : ℝ) ≤ (n i : ℝ) := by exact_mod_cast h1
    have h2' : (n i : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2
    obtain ⟨hx1, hx2⟩ := hx i
    exact ⟨by linarith, by linarith⟩
  · intro hx
    refine ⟨fun i ↦ ⌈x i - 1 / 2⌉, ?_, ?_⟩
    · intro i
      dsimp only
      obtain ⟨hx1, hx2⟩ := hx i
      have hceil_gt : x i - 1 / 2 ≤ (⌈x i - 1 / 2⌉ : ℝ) := Int.le_ceil _
      have hceil_lt : (⌈x i - 1 / 2⌉ : ℝ) < x i - 1 / 2 + 1 := Int.ceil_lt_add_one _
      have hge : (-(L : ℤ) : ℝ) - 1 < (⌈x i - 1 / 2⌉ : ℝ) := by push_cast; linarith
      have hle : (⌈x i - 1 / 2⌉ : ℝ) < ((L : ℤ) : ℝ) + 1 := by push_cast; linarith
      have hi1 : -(L : ℤ) - 1 < ⌈x i - 1 / 2⌉ := by exact_mod_cast hge
      have hi2 : ⌈x i - 1 / 2⌉ < (L : ℤ) + 1 := by exact_mod_cast hle
      omega
    · intro i
      dsimp only
      have h1 : x i - 1 / 2 ≤ (⌈x i - 1 / 2⌉ : ℝ) := Int.le_ceil _
      have h2 : (⌈x i - 1 / 2⌉ : ℝ) < x i - 1 / 2 + 1 := Int.ceil_lt_add_one _
      exact ⟨by linarith, by linarith⟩

/-- Two-sided multiplicative approximation squeeze for `Tendsto`. -/
private lemma tendsto_of_approx_squeeze {A D : ℕ → ℝ} {c : ℝ}
    (hD : ∀ᶠ L in atTop, 0 < D L)
    (h_approx : ∀ ε > 0, ∃ B₁ B₂ C : ℕ → ℝ,
      Tendsto (fun L ↦ B₁ L / D L) atTop (𝓝 c) ∧
      Tendsto (fun L ↦ B₂ L / D L) atTop (𝓝 c) ∧
      Tendsto (fun L ↦ C L / D L) atTop (𝓝 0) ∧
      ∀ᶠ L in atTop, (1 - ε) * B₁ L - C L ≤ A L ∧ A L ≤ (1 + ε) * B₂ L + C L) :
    Tendsto (fun L ↦ A L / D L) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let δ₀ : ℝ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  have hδ₀_le_δ : δ₀ ≤ δ := min_le_left _ _
  have hδ₀_le_one : δ₀ ≤ 1 := min_le_right _ _
  let ε : ℝ := δ₀ / (4 * (|c| + 1))
  have hε : 0 < ε := div_pos hδ₀_pos (by positivity)
  have hε_le_one : ε ≤ 1 := by
    dsimp [ε]
    have h1 : (4 : ℝ) * (|c| + 1) ≥ 4 := by linarith [abs_nonneg c]
    exact (div_le_one (by positivity)).mpr (hδ₀_le_one.trans (by linarith))
  obtain ⟨B₁, B₂, C, hB₁, hB₂, hC, h_ineq⟩ := h_approx ε hε
  rw [Metric.tendsto_nhds] at hB₁ hB₂ hC
  filter_upwards [hD, h_ineq, hB₁ (δ₀ / 4) (by linarith), hB₂ (δ₀ / 4) (by linarith),
    hC (δ₀ / 4) (by linarith)] with L hDL ⟨hL1, hL2⟩ hdB₁ hdB₂ hdC
  rw [Real.dist_eq] at hdB₁ hdB₂ hdC ⊢
  rw [sub_zero] at hdC
  have h_low : ((1 - ε) * (B₁ L / D L) - C L / D L) ≤ A L / D L := by
    have := div_le_div_of_nonneg_right hL1 hDL.le
    rwa [sub_div, mul_div_assoc] at this
  have h_high : A L / D L ≤ (1 + ε) * (B₂ L / D L) + C L / D L := by
    have := div_le_div_of_nonneg_right hL2 hDL.le
    rwa [add_div, mul_div_assoc] at this
  have hb1_abs : |B₁ L / D L| ≤ |c| + 1 := by
    have := abs_sub_abs_le_abs_sub (B₁ L / D L) c
    linarith [hdB₁, hδ₀_le_one]
  have hb2_abs : |B₂ L / D L| ≤ |c| + 1 := by
    have := abs_sub_abs_le_abs_sub (B₂ L / D L) c
    linarith [hdB₂, hδ₀_le_one]
  have hε_b1 : ε * |B₁ L / D L| ≤ δ₀ / 4 := by
    calc
      ε * |B₁ L / D L| ≤ ε * (|c| + 1) := mul_le_mul_of_nonneg_left hb1_abs hε.le
      _ = δ₀ / 4 := by
        dsimp [ε]
        field_simp [show (|c| + 1 : ℝ) ≠ 0 by positivity]
  have hε_b2 : ε * |B₂ L / D L| ≤ δ₀ / 4 := by
    calc
      ε * |B₂ L / D L| ≤ ε * (|c| + 1) := mul_le_mul_of_nonneg_left hb2_abs hε.le
      _ = δ₀ / 4 := by
        dsimp [ε]
        field_simp [show (|c| + 1 : ℝ) ≠ 0 by positivity]
  have habs_b1 := abs_le.mp hdB₁.le
  have habs_b2 := abs_le.mp hdB₂.le
  have habs_c := abs_le.mp hdC.le
  have heb1 : -ε * |B₁ L / D L| ≤ -ε * (B₁ L / D L) := by
    nlinarith [le_abs_self (B₁ L / D L), hε]
  have heb2 : ε * (B₂ L / D L) ≤ ε * |B₂ L / D L| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
  have h_sub_low : -δ < A L / D L - c := by
    have : (1 - ε) * (B₁ L / D L) - C L / D L - c =
        (B₁ L / D L - c) - ε * (B₁ L / D L) - C L / D L := by ring
    linarith
  have h_sub_high : A L / D L - c < δ := by
    have : (1 + ε) * (B₂ L / D L) + C L / D L - c =
        (B₂ L / D L - c) + ε * (B₂ L / D L) + C L / D L := by ring
    linarith
  exact abs_lt.mpr ⟨h_sub_low, h_sub_high⟩

/-- Pointwise kernel `(Real.log ‖x‖) ^ l / ‖x‖ ^ s` on `ℝ^d`. -/
private def logRpowKernel {d : ℕ} (s : ℝ) (l : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.log ‖x‖) ^ l / ‖x‖ ^ s

/-- Pointwise comparison on `unitCell n` for large `euclidNorm n`. -/
private lemma cell_logRpowKernel_bounds {d : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (l : ℕ) :
    ∀ ε > 0, ∃ R ≥ (Real.exp 1 + Real.sqrt d),
      ∀ (n : Fin d → ℤ), R ≤ euclidNorm n → ∀ x ∈ unitCell n,
        (1 - ε) * logRpowKernel s l x ≤ (Real.log (bracket n)) ^ l / (bracket n) ^ s ∧
        (Real.log (bracket n)) ^ l / (bracket n) ^ s ≤ (1 + ε) * logRpowKernel s l x := by
  intro ε hε
  let δ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let c_shift : ℝ := 1 + Real.sqrt d / 2
  have hc_pos : 0 < c_shift := by
    dsimp [c_shift]
    positivity
  have h0 : Tendsto (fun t : ℝ ↦ c_shift / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h_ratio1 : Tendsto (fun t : ℝ ↦ ((1 - c_shift / t) ^ l) / ((1 + c_shift / t) ^ s))
      atTop (𝓝 1) := by
    have h1_sub : Tendsto (fun t : ℝ ↦ (1 : ℝ) - c_shift / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hnum : Tendsto (fun t : ℝ ↦ (1 - c_shift / t) ^ l) atTop (𝓝 1) := by
      simpa using h1_sub.pow l
    have h1_add : Tendsto (fun t : ℝ ↦ (1 : ℝ) + c_shift / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    have hden : Tendsto (fun t : ℝ ↦ (1 + c_shift / t) ^ s) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp h1_add
    simpa [div_one, Pi.div_def] using hnum.div hden one_ne_zero
  have h_ratio2 : Tendsto (fun t : ℝ ↦ ((1 + c_shift / t) ^ l) / ((1 - c_shift / t) ^ s))
      atTop (𝓝 1) := by
    have h1_add : Tendsto (fun t : ℝ ↦ (1 : ℝ) + c_shift / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    have hnum : Tendsto (fun t : ℝ ↦ (1 + c_shift / t) ^ l) atTop (𝓝 1) := by
      simpa using h1_add.pow l
    have h1_sub : Tendsto (fun t : ℝ ↦ (1 : ℝ) - c_shift / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hden : Tendsto (fun t : ℝ ↦ (1 - c_shift / t) ^ s) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp h1_sub
    simpa [div_one, Pi.div_def] using hnum.div hden one_ne_zero
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (h_ratio1.eventually
    (Ioo_mem_nhds (a := 1 - δ) (b := 1 + δ) (by linarith) (by linarith)))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (h_ratio2.eventually
    (Ioo_mem_nhds (a := 1 - δ) (b := 1 + δ) (by linarith) (by linarith)))
  let R := max (max R₁ R₂) (Real.exp (max (max R₁ R₂) (2 * c_shift + 2)) + Real.sqrt d + 2)
  have hR_ge : Real.exp 1 + Real.sqrt d ≤ R := by
    have h1 : Real.exp 1 ≤ Real.exp (max (max R₁ R₂) (2 * c_shift + 2)) :=
      Real.exp_le_exp.mpr (le_trans (by linarith) (le_max_right _ _))
    have h2 : Real.exp (max (max R₁ R₂) (2 * c_shift + 2)) + Real.sqrt d + 2 ≤ R :=
      le_max_right _ _
    linarith
  refine ⟨R, hR_ge, fun n hn x hx ↦ ?_⟩
  rw [bracket_def]
  have hdiff := abs_norm_sub_euclidNorm_le hx
  have habs_x : |(1 + euclidNorm n) - ‖x‖| ≤ c_shift := by
    dsimp [c_shift]
    have := abs_le.mp hdiff
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hR_exp : Real.exp (max (max R₁ R₂) (2 * c_shift + 2)) + Real.sqrt d + 2 ≤ euclidNorm n :=
    (le_max_right _ _).trans hn
  have hx_ge_exp : Real.exp (max (max R₁ R₂) (2 * c_shift + 2)) + 1 ≤ ‖x‖ := by
    have := (abs_le.mp hdiff).1
    have hsd : Real.sqrt d / 2 ≤ Real.sqrt d := by linarith [Real.sqrt_nonneg d]
    linarith
  have hx_gt_e : Real.exp 1 < ‖x‖ := by
    have h1 : Real.exp 1 ≤ Real.exp (max (max R₁ R₂) (2 * c_shift + 2)) :=
      Real.exp_le_exp.mpr (le_trans (by linarith) (le_max_right _ _))
    linarith
  have hx_pos : 0 < ‖x‖ := (Real.exp_pos 1).trans hx_gt_e
  have h1n_gt_e : Real.exp 1 < 1 + euclidNorm n := by
    have h1 : Real.exp 1 ≤ Real.exp (max (max R₁ R₂) (2 * c_shift + 2)) :=
      Real.exp_le_exp.mpr (le_trans (by linarith) (le_max_right _ _))
    linarith [Real.sqrt_nonneg d]
  have h1n_gt1 : 1 < 1 + euclidNorm n := (Real.one_lt_exp_iff.mpr zero_lt_one).trans h1n_gt_e
  have h1n_pos : 0 < 1 + euclidNorm n := zero_lt_one.trans h1n_gt1
  have hlog_x_ge : max (max R₁ R₂) (2 * c_shift + 2) ≤ Real.log ‖x‖ := by
    rw [← Real.log_exp (max (max R₁ R₂) (2 * c_shift + 2))]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hlog_x_gt1 : 1 < Real.log ‖x‖ := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hx_gt_e
  have hlog_x_pos : 0 < Real.log ‖x‖ := zero_lt_one.trans hlog_x_gt1
  have h_x_ge_log : Real.log ‖x‖ ≤ ‖x‖ := (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
  have hc_div_x_le_log : c_shift / ‖x‖ ≤ c_shift / Real.log ‖x‖ :=
    div_le_div_of_nonneg_left hc_pos.le hlog_x_pos h_x_ge_log
  have hc_div_log_lt_half : c_shift / Real.log ‖x‖ ≤ 1 / 2 := by
    have : 2 * c_shift + 2 ≤ Real.log ‖x‖ := (le_max_right _ _).trans hlog_x_ge
    rw [div_le_iff₀ hlog_x_pos]
    linarith
  have h_arg_upper : 1 + euclidNorm n ≤ ‖x‖ * (1 + c_shift / Real.log ‖x‖) := by
    have h1 : 1 + euclidNorm n ≤ ‖x‖ + c_shift := by linarith [(abs_le.mp habs_x).2]
    have h2 : ‖x‖ + c_shift = ‖x‖ * (1 + c_shift / ‖x‖) := by field_simp [hx_pos.ne']
    nlinarith [hc_div_x_le_log, hx_pos]
  have h_arg_lower : ‖x‖ * (1 - c_shift / Real.log ‖x‖) ≤ 1 + euclidNorm n := by
    have h1 : ‖x‖ - c_shift ≤ 1 + euclidNorm n := by linarith [(abs_le.mp habs_x).1]
    have h2 : ‖x‖ - c_shift = ‖x‖ * (1 - c_shift / ‖x‖) := by field_simp [hx_pos.ne']
    nlinarith [hc_div_x_le_log, hx_pos]
  have hlog_upper : Real.log (1 + euclidNorm n) ≤ Real.log ‖x‖ * (1 + c_shift / Real.log ‖x‖) := by
    have h1 : Real.log (1 + euclidNorm n) - Real.log ‖x‖ = Real.log ((1 + euclidNorm n) / ‖x‖) :=
      (Real.log_div h1n_pos.ne' hx_pos.ne').symm
    have h2 : Real.log ((1 + euclidNorm n) / ‖x‖) ≤ (1 + euclidNorm n) / ‖x‖ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h1n_pos hx_pos)
    have h3 : (1 + euclidNorm n) / ‖x‖ - 1 ≤ c_shift / ‖x‖ := by
      rw [div_sub_one hx_pos.ne']
      exact div_le_div_of_nonneg_right (abs_le.mp habs_x).2 hx_pos.le
    have h4 : c_shift / ‖x‖ ≤ c_shift := div_le_self hc_pos.le (by linarith)
    have h5 : Real.log ‖x‖ * (1 + c_shift / Real.log ‖x‖) = Real.log ‖x‖ + c_shift := by
      field_simp [hlog_x_pos.ne']
    linarith
  have hlog_lower : Real.log ‖x‖ * (1 - c_shift / Real.log ‖x‖) ≤ Real.log (1 + euclidNorm n) := by
    have h1 : Real.log ‖x‖ - Real.log (1 + euclidNorm n) = Real.log (‖x‖ / (1 + euclidNorm n)) :=
      (Real.log_div hx_pos.ne' h1n_pos.ne').symm
    have h2 : Real.log (‖x‖ / (1 + euclidNorm n)) ≤ ‖x‖ / (1 + euclidNorm n) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hx_pos h1n_pos)
    have h3 : ‖x‖ / (1 + euclidNorm n) - 1 ≤ c_shift / (1 + euclidNorm n) := by
      rw [div_sub_one h1n_pos.ne']
      have : ‖x‖ - (1 + euclidNorm n) ≤ c_shift := by linarith [(abs_le.mp habs_x).1]
      exact div_le_div_of_nonneg_right this h1n_pos.le
    have h4 : c_shift / (1 + euclidNorm n) ≤ c_shift := div_le_self hc_pos.le h1n_gt1.le
    have h5 : Real.log ‖x‖ * (1 - c_shift / Real.log ‖x‖) = Real.log ‖x‖ - c_shift := by
      field_simp [hlog_x_pos.ne']
    linarith
  set t := Real.log ‖x‖
  have ht_R1 : R₁ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans hlog_x_ge)
  have ht_R2 : R₂ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans hlog_x_ge)
  have h1_sub_pos : 0 < 1 - c_shift / t := by linarith [hc_div_log_lt_half]
  have h1_add_pos : 0 < 1 + c_shift / t := by positivity
  have h_ker_pos : 0 ≤ logRpowKernel s l x :=
    div_nonneg (pow_nonneg hlog_x_pos.le l) (Real.rpow_nonneg hx_pos.le s)
  constructor
  · have h_pow_low : (t * (1 - c_shift / t)) ^ l ≤ (Real.log (1 + euclidNorm n)) ^ l :=
      pow_le_pow_left₀ (mul_pos hlog_x_pos h1_sub_pos).le hlog_lower l
    have h_rpow_up : (1 + euclidNorm n) ^ s ≤ (‖x‖ * (1 + c_shift / t)) ^ s :=
      Real.rpow_le_rpow h1n_pos.le h_arg_upper hs0
    have h_div_low : (t * (1 - c_shift / t)) ^ l / (‖x‖ * (1 + c_shift / t)) ^ s ≤
        (Real.log (1 + euclidNorm n)) ^ l / (1 + euclidNorm n) ^ s :=
      div_le_div₀ (pow_nonneg (Real.log_pos h1n_gt1).le l) h_pow_low
        (Real.rpow_pos_of_pos h1n_pos s) h_rpow_up
    have h_eq : (t * (1 - c_shift / t)) ^ l / (‖x‖ * (1 + c_shift / t)) ^ s =
        (((1 - c_shift / t) ^ l) / ((1 + c_shift / t) ^ s)) * logRpowKernel s l x := by
      rw [logRpowKernel, mul_pow, Real.mul_rpow hx_pos.le h1_add_pos.le]; ring
    have hr1 := (hR₁ t ht_R1).1
    have hδ_le : 1 - ε ≤ 1 - δ := by linarith [min_le_left (ε / 2) (1 / 2)]
    calc
      (1 - ε) * logRpowKernel s l x ≤ (1 - δ) * logRpowKernel s l x :=
        mul_le_mul_of_nonneg_right hδ_le h_ker_pos
      _ ≤ (((1 - c_shift / t) ^ l) / ((1 + c_shift / t) ^ s)) * logRpowKernel s l x :=
        mul_le_mul_of_nonneg_right hr1.le h_ker_pos
      _ = (t * (1 - c_shift / t)) ^ l / (‖x‖ * (1 + c_shift / t)) ^ s := h_eq.symm
      _ ≤ (Real.log (1 + euclidNorm n)) ^ l / (1 + euclidNorm n) ^ s := h_div_low
  · have h_pow_up : (Real.log (1 + euclidNorm n)) ^ l ≤ (t * (1 + c_shift / t)) ^ l :=
      pow_le_pow_left₀ (Real.log_pos h1n_gt1).le hlog_upper l
    have h_rpow_low : (‖x‖ * (1 - c_shift / t)) ^ s ≤ (1 + euclidNorm n) ^ s :=
      Real.rpow_le_rpow (mul_pos hx_pos h1_sub_pos).le h_arg_lower hs0
    have h_div_up : (Real.log (1 + euclidNorm n)) ^ l / (1 + euclidNorm n) ^ s ≤
        (t * (1 + c_shift / t)) ^ l / (‖x‖ * (1 - c_shift / t)) ^ s :=
      div_le_div₀ (pow_nonneg (mul_pos hlog_x_pos h1_add_pos).le l) h_pow_up
        (Real.rpow_pos_of_pos (mul_pos hx_pos h1_sub_pos) s) h_rpow_low
    have h_eq : (t * (1 + c_shift / t)) ^ l / (‖x‖ * (1 - c_shift / t)) ^ s =
        (((1 + c_shift / t) ^ l) / ((1 - c_shift / t) ^ s)) * logRpowKernel s l x := by
      rw [logRpowKernel, mul_pow, Real.mul_rpow hx_pos.le h1_sub_pos.le]; ring
    have hr2 := (hR₂ t ht_R2).2
    have hδ_le : 1 + δ ≤ 1 + ε := by linarith [min_le_left (ε / 2) (1 / 2)]
    calc
      (Real.log (1 + euclidNorm n)) ^ l / (1 + euclidNorm n) ^ s
        ≤ (t * (1 + c_shift / t)) ^ l / (‖x‖ * (1 - c_shift / t)) ^ s := h_div_up
      _ = (((1 + c_shift / t) ^ l) / ((1 - c_shift / t) ^ s)) * logRpowKernel s l x := h_eq
      _ ≤ (1 + δ) * logRpowKernel s l x := mul_le_mul_of_nonneg_right hr2.le h_ker_pos
      _ ≤ (1 + ε) * logRpowKernel s l x := mul_le_mul_of_nonneg_right hδ_le h_ker_pos

private lemma continuousOn_logRpowKernel {d : ℕ} (s : ℝ) (l : ℕ) :
    ContinuousOn (logRpowKernel (d := d) s l) {x : EuclideanSpace ℝ (Fin d) | x ≠ 0} := by
  have hnorm : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) {x | x ≠ 0} :=
    continuous_norm.continuousOn
  have hlog : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖) {x | x ≠ 0} :=
    Real.continuousOn_log.comp hnorm fun x hx ↦ norm_ne_zero_iff.mpr hx
  have hrpow : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ s) {x | x ≠ 0} :=
    hnorm.rpow_const fun x hx ↦ Or.inl (norm_ne_zero_iff.mpr hx)
  exact (hlog.pow l).div hrpow fun x hx ↦
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) s).ne'

private lemma integrableOn_logRpowKernel_of_subset_annulus {d : ℕ} (s : ℝ) (l : ℕ)
    {A : Set (EuclideanSpace ℝ (Fin d))} {r R : ℝ} (hr : 0 < r)
    (hA : A ⊆ Metric.closedBall 0 R \ Metric.ball 0 r) :
    IntegrableOn (logRpowKernel s l) A volume := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R \ Metric.ball 0 r
  have hK_sub : K ⊆ {x : EuclideanSpace ℝ (Fin d) | x ≠ 0} := fun x hx h0 ↦
    hx.2 (by rw [h0, Metric.mem_ball, dist_self]; exact hr)
  exact (((continuousOn_logRpowKernel s l).mono hK_sub).integrableOn_compact
    ((isCompact_closedBall 0 R).diff isOpen_ball)).mono_set hA

private lemma logRpowKernel_nonneg {d : ℕ} {s : ℝ} {l : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : 1 ≤ ‖x‖) : 0 ≤ logRpowKernel s l x :=
  div_nonneg (pow_nonneg (Real.log_nonneg hx) l) (Real.rpow_nonneg (zero_le_one.trans hx) s)

private lemma integral_annulus_logRpowKernel {d : ℕ} (hd : 1 ≤ d) (s : ℝ) (l : ℕ)
    {r R : ℝ} (hr : 0 < r) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 r,
      logRpowKernel s l x =
      unitSphereArea d * ∫ t in Set.Ioo r R, t ^ ((d : ℝ) - 1 - s) * (Real.log t) ^ l := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let g : ℝ → ℝ := (Set.Ico r R).indicator (fun t ↦ (Real.log t) ^ l / t ^ s)
  have hconv : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 r,
      logRpowKernel s l x = ∫ x : EuclideanSpace ℝ (Fin d), g ‖x‖ := by
    rw [← integral_indicator (measurableSet_ball.diff measurableSet_ball)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 r
    · have hmem' : ‖x‖ ∈ Set.Ico r R := by
        simpa [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt, and_comm] using hmem
      simp [g, hmem, hmem', logRpowKernel]
    · have hmem' : ‖x‖ ∉ Set.Ico r R := by
        simpa [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt, and_comm] using hmem
      simp [g, hmem, hmem']
  rw [hconv, integral_fun_norm_addHaar volume g, finrank_euclideanSpace_fin,
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ← unitSphereArea_eq_mul_volume_ball d]
  congr 1
  have heq : Set.EqOn (fun t : ℝ ↦ t ^ (d - 1) • g t)
      ((Set.Ico r R).indicator fun t ↦ t ^ ((d : ℝ) - 1 - s) * (Real.log t) ^ l) (Set.Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    simp only [g, smul_eq_mul, Set.indicator]
    split_ifs with h
    · rw [← Real.rpow_natCast t (d - 1), Nat.cast_sub hd, Nat.cast_one,
        div_eq_mul_inv, ← Real.rpow_neg ht0.le, mul_left_comm, ← Real.rpow_add ht0]
      ring_nf
    · simp
  have hsub : Set.Ico r R ⊆ Set.Ioi 0 := fun t (ht : r ≤ t ∧ t < R) ↦ hr.trans_le ht.1
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_right.mpr hsub, MeasureTheory.integral_Ico_eq_integral_Ioo]

private lemma integrableOn_norm_rpow_mul_abs_log_ball {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : s < d)
    (l : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (-s) * (1 + |Real.log ‖y‖|) ^ l)
      (Metric.ball 0 M) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let δ := ((d : ℝ) - s) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hs)
  have hq : 0 < δ / ((l : ℝ) + 1) := div_pos hδ (by positivity)
  have h_lim0 : Tendsto (fun u : ℝ ↦ (1 + |Real.log u|) ^ l * u ^ δ) (𝓝[>] 0) (𝓝 0) := by
    have h_u0 : Tendsto (fun u : ℝ ↦ u ^ (δ / ((l : ℝ) + 1))) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 _ (Or.inr hq.le)).tendsto
      rw [Real.zero_rpow hq.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have h_lu0 := tendsto_log_mul_rpow_nhdsGT_zero hq
    have h_pow : Tendsto (fun u : ℝ ↦
        ((1 - Real.log u) * u ^ (δ / ((l : ℝ) + 1))) ^ (l + 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((h_u0.sub h_lu0).congr fun _ ↦ by ring).pow (l + 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_pow ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); positivity
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u ⟨hu0, hu1⟩
      rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1.le), ← sub_eq_add_neg, mul_pow,
        ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu0.le]
      have hexp : δ / ((l : ℝ) + 1) * ↑(l + 1) = δ := by
        push_cast; field_simp [show ((l : ℝ) + 1) ≠ 0 by positivity]
      rw [hexp]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [Real.log_nonpos hu0.le hu1.le]) (Nat.le_succ l))
        (Real.rpow_nonneg hu0.le _)
  obtain ⟨δ₀, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp (h_lim0 (Metric.ball_mem_nhds 0 zero_lt_one))
  let r₀ := min (δ₀ / 2) (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ₀.1) (by norm_num)
  have hr₀_le_M : r₀ ≤ M := ((min_le_right _ _).trans (by norm_num)).trans hM
  have hunion : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M =
      Metric.ball 0 r₀ ∪ (Metric.ball 0 M \ Metric.ball 0 r₀) := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff, Metric.mem_ball]
    exact ⟨fun h ↦ by by_cases hx : dist x 0 < r₀; exacts [Or.inl hx, Or.inr ⟨h, hx⟩],
      fun h ↦ h.elim (fun hx ↦ hx.trans_le hr₀_le_M) And.left⟩
  rw [hunion]
  have hcont_ne0 : ContinuousOn
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (-s) * (1 + |Real.log ‖y‖|) ^ l) {0}ᶜ := by
    intro y (hy : y ≠ 0)
    have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    exact (ContinuousAt.mul ((Real.continuousAt_rpow_const ‖y‖ (-s) (Or.inl hny)).comp
      continuous_norm.continuousAt) ((continuousAt_const.add (continuous_abs.continuousAt.comp
        ((Real.continuousAt_log hny).comp continuous_norm.continuousAt))).pow l)).continuousWithinAt
  have hzero : (volume : Measure (EuclideanSpace ℝ (Fin d))) {0} = 0 := measure_singleton 0
  refine IntegrableOn.union ?_ ?_
  · have hs' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < -s - δ := by
      rw [finrank_euclideanSpace_fin]; dsimp [δ]; linarith
    refine (TauCeti.integrableOn_norm_rpow_ball hs' (R := r₀)).mono' ?_ ?_
    · have hae_set : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀ \ {0} : Set _) =ᵐ[volume]
          Metric.ball 0 r₀ := sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hzero)
      change AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (-s) * (1 + |Real.log ‖y‖|) ^ l)
        (volume.restrict (Metric.ball 0 r₀))
      rw [← Measure.restrict_congr_set hae_set]
      exact (hcont_ne0.mono fun _ hy ↦ by
        simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hy
        exact hy.2).aestronglyMeasurable
        (measurableSet_ball.diff (measurableSet_singleton 0))
    · filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero)] with y hy hy0
      have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hny_r0 : ‖y‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hu_mem : ‖y‖ ∈ Metric.ball (0 : ℝ) δ₀ ∩ Set.Ioi 0 :=
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hny_pos]
            exact hny_r0.trans_le ((min_le_left _ _).trans (by linarith [hδ₀.1])), hny_pos⟩
      have h_le1 : (1 + |Real.log ‖y‖|) ^ l * ‖y‖ ^ δ ≤ 1 := by
        have hdist : (1 + |Real.log ‖y‖|) ^ l * ‖y‖ ^ δ ∈ Metric.ball (0 : ℝ) 1 := hδ₀.2 hu_mem
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
        exact hdist.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        ‖y‖ ^ (-s) * (1 + |Real.log ‖y‖|) ^ l
          = ((1 + |Real.log ‖y‖|) ^ l * ‖y‖ ^ δ) * ‖y‖ ^ (-s - δ) := by
            rw [mul_assoc, ← Real.rpow_add hny_pos]; ring_nf
        _ ≤ 1 * ‖y‖ ^ (-s - δ) :=
          mul_le_mul_of_nonneg_right h_le1 (Real.rpow_nonneg hny_pos.le _)
        _ = ‖y‖ ^ (-s - δ) := one_mul _
  · refine (ContinuousOn.integrableOn_compact ((isCompact_closedBall 0 M).diff isOpen_ball)
      (hcont_ne0.mono fun y hy h0 ↦
        hy.2 (by rw [h0, Metric.mem_ball, dist_self]; exact hr₀_pos))).mono_set
      (fun y hy ↦ ⟨Metric.ball_subset_closedBall hy.1, hy.2⟩)

private lemma tendsto_scaled_setIntegral_logRpowKernel {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : s < d)
    (l : ℕ) {r M : ℝ} (hr : 0 < r) (hM : 1 ≤ M)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_meas : MeasurableSet K) (hK_sub : K ⊆ Metric.ball 0 M)
    {a : ℕ → ℝ} (ha_lim : Tendsto (fun L ↦ a L / (L : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun L : ℕ ↦
      (∫ x in (a L • K) \ Metric.ball 0 r, logRpowKernel s l x) /
        ((L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l))
      atTop (𝓝 (∫ y in K, ‖y‖ ^ (-s))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hzero : (volume : Measure (EuclideanSpace ℝ (Fin d))) {0} = 0 := measure_singleton 0
  have ha_top : Tendsto a atTop atTop := by
    have h_half := ha_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    refine Filter.tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop 0, h_half] with L hL haL
    exact ((lt_div_iff₀ (Nat.cast_pos.mpr hL)).mp haL).le
  have hlog_a_div_log_L : Tendsto (fun L : ℕ ↦ Real.log (a L) / Real.log (L : ℝ)) atTop (𝓝 1) := by
    have hlog_rat : Tendsto (fun L : ℕ ↦ Real.log (a L / (L : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp ha_lim
    have h0 : Tendsto (fun L : ℕ ↦ Real.log (a L / (L : ℝ)) / Real.log (L : ℝ)) atTop (𝓝 0) :=
      hlog_rat.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0 :
      Tendsto (fun L : ℕ ↦ 1 + Real.log (a L / (L : ℝ)) / Real.log (L : ℝ)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop 1, ha_top.eventually_gt_atTop 0] with L hL haL
    have hL_gt1 : (1 : ℝ) < L := by exact_mod_cast hL
    rw [Real.log_div haL.ne' (zero_lt_one.trans hL_gt1).ne']
    field_simp [(Real.log_pos hL_gt1).ne']; ring
  have hdct : Tendsto (fun L : ℕ ↦
      ∫ y in K, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / a L))ᶜ.indicator
        (fun y ↦ ‖y‖ ^ (-s) * (1 + Real.log ‖y‖ / Real.log (a L)) ^ l) y)
      atTop (𝓝 (∫ y in K, ‖y‖ ^ (-s))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ ‖y‖ ^ (-s) * (1 + |Real.log ‖y‖|) ^ l) ?_ ?_
      ((integrableOn_norm_rpow_mul_abs_log_ball hd hs l hM).mono_set hK_sub) ?_
    · refine Eventually.of_forall fun L ↦ ?_
      have hae_K : (K \ {0} : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] K :=
        sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hzero)
      rw [← Measure.restrict_congr_set hae_K]
      refine (ContinuousOn.aestronglyMeasurable ?_
        (hK_meas.diff (measurableSet_singleton 0))).indicator measurableSet_ball.compl
      intro y hy
      have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy.2
      have hly :
          ContinuousAt (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖ / Real.log (a L)) y :=
        (((Real.continuousAt_log hny).comp continuous_norm.continuousAt).div_const _)
      exact (ContinuousAt.mul ((Real.continuousAt_rpow_const ‖y‖ (-s) (Or.inl hny)).comp
        continuous_norm.continuousAt) ((continuousAt_const.add hly).pow l)).continuousWithinAt
    · filter_upwards [ha_top.eventually_ge_atTop (Real.exp 1)] with L haL
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero)] with y hy0
      have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hloga_ge1 : 1 ≤ Real.log (a L) := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) haL
      rw [Real.norm_eq_abs]
      by_cases hmem : y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / a L))ᶜ
      · rw [Set.indicator_of_mem hmem, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hny_pos (-s)),
          abs_pow]
        have h_base : |1 + Real.log ‖y‖ / Real.log (a L)| ≤ 1 + |Real.log ‖y‖| := by
          calc
            |1 + Real.log ‖y‖ / Real.log (a L)|
              ≤ |1| + |Real.log ‖y‖ / Real.log (a L)| := abs_add_le _ _
            _ = 1 + |Real.log ‖y‖| / Real.log (a L) := by
              rw [abs_one, abs_div, abs_of_pos (zero_lt_one.trans_le hloga_ge1)]
            _ ≤ 1 + |Real.log ‖y‖| := by
              linarith [div_le_self (abs_nonneg (Real.log ‖y‖)) hloga_ge1]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h_base l)
          (Real.rpow_nonneg hny_pos.le _)
      · rw [Set.indicator_of_notMem hmem, abs_zero]; positivity
    · filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero)] with y hy0
      have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have h_mem_ev : ∀ᶠ L : ℕ in atTop,
          y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / a L))ᶜ := by
        filter_upwards [(tendsto_const_nhds.div_atTop ha_top).eventually
          (gt_mem_nhds hny_pos)] with L (hL : r / a L < ‖y‖)
        simp [Metric.mem_ball, dist_zero_right, not_lt, hL.le]
      have h0 : Tendsto (fun L : ℕ ↦ Real.log ‖y‖ / Real.log (a L)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp ha_top)
      have h1 : Tendsto (fun L : ℕ ↦ (1 : ℝ) + Real.log ‖y‖ / Real.log (a L)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
      exact (by simpa using (h1.pow l).const_mul (‖y‖ ^ (-s)) :
        Tendsto (fun L : ℕ ↦ ‖y‖ ^ (-s) * (1 + Real.log ‖y‖ / Real.log (a L)) ^ l)
          atTop (𝓝 (‖y‖ ^ (-s)))).congr'
        (by filter_upwards [h_mem_ev] with L hL; rw [Set.indicator_of_mem hL])
  have hscale_factor : Tendsto (fun L : ℕ ↦
      (a L / (L : ℝ)) ^ ((d : ℝ) - s) * (Real.log (a L) / Real.log (L : ℝ)) ^ l) atTop (𝓝 1) := by
    have h1 : Tendsto (fun L : ℕ ↦ (a L / (L : ℝ)) ^ ((d : ℝ) - s)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_rpow_const 1 ((d : ℝ) - s) (Or.inl one_ne_zero)).tendsto.comp ha_lim
    simpa using h1.mul (hlog_a_div_log_L.pow l)
  have hprod := hscale_factor.mul hdct
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 1, ha_top.eventually_gt_atTop 1] with L hL haL
  have hL_gt1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL_pos : (0 : ℝ) < L := zero_lt_one.trans hL_gt1
  have ha_pos : 0 < a L := zero_lt_one.trans haL
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos hL_gt1
  have hloga_pos : 0 < Real.log (a L) := Real.log_pos haL
  have h_set_eq : (a L • K) \ Metric.ball 0 r = a L • (K ∩ (Metric.ball 0 (r / a L))ᶜ) := by
    ext x; constructor
    · rintro ⟨⟨y, hyK, rfl⟩, hxr⟩
      refine ⟨y, ⟨hyK, ?_⟩, rfl⟩
      simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hxr ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos] at hxr
      exact (div_le_iff₀' ha_pos).mpr hxr
    · rintro ⟨y, ⟨hyK, hyr⟩, rfl⟩
      refine ⟨⟨y, hyK, rfl⟩, ?_⟩
      simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hyr ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos]
      exact (div_le_iff₀' ha_pos).mp hyr
  have hcomp := Measure.setIntegral_comp_smul_of_pos volume (logRpowKernel s l)
    (K ∩ (Metric.ball 0 (r / a L))ᶜ) ha_pos
  rw [finrank_euclideanSpace_fin, ← h_set_eq, smul_eq_mul] at hcomp
  have h_int_eq : ∫ x in (a L • K) \ Metric.ball 0 r, logRpowKernel s l x =
      (a L) ^ d * ∫ y in K ∩ (Metric.ball 0 (r / a L))ᶜ, logRpowKernel s l (a L • y) := by
    have h1 := congrArg (fun z ↦ (a L) ^ d * z) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ (pow_pos ha_pos d).ne', one_mul] at h1
    exact h1.symm
  have h_ind_eq : ∫ y in K, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / a L))ᶜ.indicator
      (fun y ↦ ‖y‖ ^ (-s) * (1 + Real.log ‖y‖ / Real.log (a L)) ^ l) y =
      ∫ y in K ∩ (Metric.ball 0 (r / a L))ᶜ,
        ‖y‖ ^ (-s) * (1 + Real.log ‖y‖ / Real.log (a L)) ^ l := by
    rw [setIntegral_indicator measurableSet_ball.compl, Set.inter_comm]
  rw [h_int_eq, h_ind_eq]
  have h_ker_scale : ∫ y in K ∩ (Metric.ball 0 (r / a L))ᶜ, logRpowKernel s l (a L • y) =
      ((a L) ^ (-s) * (Real.log (a L)) ^ l) *
        ∫ y in K ∩ (Metric.ball 0 (r / a L))ᶜ,
          ‖y‖ ^ (-s) * (1 + Real.log ‖y‖ / Real.log (a L)) ^ l := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun (hK_meas.inter measurableSet_ball.compl) fun y hy ↦ ?_
    have hy_pos : 0 < ‖y‖ := (div_pos hr ha_pos).trans_le
      (by simpa [Metric.mem_ball, dist_zero_right] using hy.2)
    have hlog_smul : Real.log ‖a L • y‖ = Real.log (a L) * (1 + Real.log ‖y‖ / Real.log (a L)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos, Real.log_mul ha_pos.ne' hy_pos.ne']
      field_simp [hloga_pos.ne']
    rw [logRpowKernel, hlog_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos,
      div_eq_mul_inv, ← Real.rpow_neg (mul_pos ha_pos hy_pos).le, Real.mul_rpow ha_pos.le hy_pos.le,
      mul_pow]; ring
  rw [h_ker_scale]
  have ha_pow : (a L) ^ d * (a L) ^ (-s) = (a L) ^ ((d : ℝ) - s) := by
    rw [← Real.rpow_natCast (a L) d, ← Real.rpow_add ha_pos, sub_eq_add_neg]
  rw [← mul_assoc ((a L) ^ d), ← mul_assoc ((a L) ^ d), ha_pow,
    Real.div_rpow ha_pos.le hL_pos.le, div_pow]
  have hd1 : (L : ℝ) ^ ((d : ℝ) - s) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
  have hd2 : (Real.log (L : ℝ)) ^ l ≠ 0 := pow_ne_zero l hlogL_pos.ne'
  field_simp [hd1, hd2]

private lemma integral_Ioo_inv_mul_log_pow (l : ℕ) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    ∫ t in Set.Ioo r R, t ^ (-1 : ℝ) * (Real.log t) ^ l =
      ((Real.log R) ^ (l + 1) - (Real.log r) ^ (l + 1)) / ((l : ℝ) + 1) := by
  let F : ℝ → ℝ := fun t ↦ (Real.log t) ^ (l + 1) / ((l : ℝ) + 1)
  have hl1 : ((l : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.Icc r R, HasDerivAt F (t ^ (-1 : ℝ) * (Real.log t) ^ l) t := fun t ht ↦ by
    have ht0 : 0 < t := hr.trans_le ht.1
    refine ((HasDerivAt.pow (Real.hasDerivAt_log ht0.ne') (l + 1)).div_const _).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Real.rpow_neg_one]; push_cast; field_simp [hl1]
  have hint : IntervalIntegrable (fun t ↦ t ^ (-1 : ℝ) * (Real.log t) ^ l) volume r R :=
    ContinuousOn.intervalIntegrable_of_Icc hR fun t ht ↦
      (ContinuousAt.mul (Real.continuousAt_rpow_const t (-1) (Or.inl (hr.trans_le ht.1).ne'))
        ((Real.continuousAt_log (hr.trans_le ht.1).ne').pow l)).continuousWithinAt
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hderiv t (by
      rw [Set.uIcc_of_le hR] at ht; exact ht)) hint]
  dsimp [F]; ring

private lemma sum_tiling_sandwich {d : ℕ} (s : ℝ) (l : ℕ) (S : ℕ → Finset (Fin d → ℤ))
    {ε R : ℝ} (hR : Real.exp 1 + Real.sqrt d ≤ R) (hε_nonneg : 0 ≤ ε) (hε0 : 0 ≤ 1 - ε)
    (hcell : ∀ (n : Fin d → ℤ), R ≤ euclidNorm n → ∀ x ∈ unitCell n,
      (1 - ε) * logRpowKernel s l x ≤ (Real.log (bracket n)) ^ l / (bracket n) ^ s ∧
      (Real.log (bracket n)) ^ l / (bracket n) ^ s ≤ (1 + ε) * logRpowKernel s l x)
    (A₁ A₂ : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hA₂_meas : ∀ L, MeasurableSet (A₂ L))
    (hA₁_sub : ∀ L, A₁ L ⊆ (⋃ n ∈ S L, unitCell n) \ Metric.ball 0 (R + Real.sqrt d / 2))
    (hA₂_sub : ∀ L, (⋃ n ∈ S L, unitCell n) \ Metric.ball 0 (R + Real.sqrt d / 2) ⊆ A₂ L)
    (hA₂_bnd : ∀ L, ∃ M, A₂ L ⊆ Metric.closedBall 0 M \ Metric.ball 0 (R - Real.sqrt d / 2)) :
    ∃ C_fin : ℝ, 0 ≤ C_fin ∧ ∀ L : ℕ,
      (1 - ε) * (∫ x in A₁ L, logRpowKernel s l x) - C_fin ≤
        ∑ n ∈ S L, (Real.log (bracket n)) ^ l / (bracket n) ^ s ∧
      ∑ n ∈ S L, (Real.log (bracket n)) ^ l / (bracket n) ^ s ≤
        (1 + ε) * (∫ x in A₂ L, logRpowKernel s l x) + C_fin := by
  let R' : ℝ := R + Real.sqrt d + 2
  let S_fin : Finset (Fin d → ℤ) :=
    (box d (Nat.ceil R' + 1)).filter (fun n ↦ euclidNorm n < R')
  let term : (Fin d → ℤ) → ℝ := fun n ↦ (Real.log (bracket n)) ^ l / (bracket n) ^ s
  have hterm_nonneg : ∀ n, 0 ≤ term n := fun n ↦
    div_nonneg (pow_nonneg (Real.log_nonneg (one_le_bracket n)) l)
      (Real.rpow_nonneg (bracket_pos n).le s)
  let C_fin : ℝ := ∑ n ∈ S_fin, term n
  refine ⟨C_fin, Finset.sum_nonneg fun n _ ↦ hterm_nonneg n, fun L ↦ ?_⟩
  let S_hi := (S L).filter (fun n ↦ R ≤ euclidNorm n)
  let S_lo := (S L).filter (fun n ↦ euclidNorm n < R)
  let S_mid := (S L).filter (fun n ↦ R ≤ euclidNorm n ∧ euclidNorm n < R + Real.sqrt d)
  let S_far := (S L).filter (fun n ↦ R + Real.sqrt d ≤ euclidNorm n)
  have h_to_fin : ∀ n, euclidNorm n < R' → n ∈ S_fin := fun n hn ↦ by
    rw [Finset.mem_filter]
    refine ⟨euclidNorm_le_mem_box ?_, hn⟩
    have := Nat.le_ceil R'
    push_cast; linarith
  have h_sum_split : ∑ n ∈ S L, term n = ∑ n ∈ S_hi, term n + ∑ n ∈ S_lo, term n := by
    rw [← Finset.sum_filter_add_sum_filter_not (S L) (fun n ↦ R ≤ euclidNorm n)]
    simp only [not_le, S_hi, S_lo]
  have h_hi_split : ∑ n ∈ S_hi, term n = ∑ n ∈ S_far, term n + ∑ n ∈ S_mid, term n := by
    rw [← Finset.sum_filter_add_sum_filter_not S_hi (fun n ↦ R + Real.sqrt d ≤ euclidNorm n)]
    congr 1 <;> refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
    · simp only [S_hi, S_far, Finset.mem_filter]; constructor
      · rintro ⟨⟨hnS, _⟩, hnF⟩; exact ⟨hnS, hnF⟩
      · rintro ⟨hnS, hnF⟩
        have h1 : R ≤ euclidNorm n := (le_add_of_nonneg_right (Real.sqrt_nonneg d)).trans hnF
        exact ⟨⟨hnS, h1⟩, hnF⟩
    · simp only [S_hi, S_mid, Finset.mem_filter, not_le]; tauto
  have h_lo_nonneg : 0 ≤ ∑ n ∈ S_lo, term n := Finset.sum_nonneg fun n _ ↦ hterm_nonneg n
  have hr_pos : 0 < R - Real.sqrt d / 2 := by
    have := Real.one_le_exp zero_le_one; linarith [Real.sqrt_nonneg d]
  have hr_ge1 : 1 ≤ R - Real.sqrt d / 2 := by
    have := Real.one_le_exp zero_le_one; linarith [Real.sqrt_nonneg d]
  have h_cell_ann : ∀ n ∈ S_hi, unitCell n ⊆
      Metric.closedBall 0 (euclidNorm n + Real.sqrt d / 2) \
        Metric.ball 0 (R - Real.sqrt d / 2) :=
    fun n hn x hx ↦ by
      have hnR := (Finset.mem_filter.mp hn).2
      have hdiff := abs_le.mp (abs_norm_sub_euclidNorm_le hx)
      exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith,
             by rw [Metric.mem_ball, dist_zero_right, not_lt]; linarith⟩
  have h_cell_int : ∀ n ∈ S_hi, IntegrableOn (logRpowKernel s l) (unitCell n) volume := fun n hn ↦
    integrableOn_logRpowKernel_of_subset_annulus s l hr_pos (h_cell_ann n hn)
  have h_hi_int_bound : ∀ (T : Finset (Fin d → ℤ)), T ⊆ S_hi →
      (1 - ε) * (∑ n ∈ T, ∫ x in unitCell n, logRpowKernel s l x) ≤ ∑ n ∈ T, term n ∧
      ∑ n ∈ T, term n ≤ (1 + ε) * (∑ n ∈ T, ∫ x in unitCell n, logRpowKernel s l x) := by
    intro T hT
    rw [Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun n hn ↦ ?_, Finset.sum_le_sum fun n hn ↦ ?_⟩
    · have hnR := (Finset.mem_filter.mp (hT hn)).2
      have hc_eq : term n = ∫ _x in unitCell n, term n ∂volume := by
        simp [smul_eq_mul, volume_real_unitCell]
      rw [hc_eq, ← MeasureTheory.integral_const_mul]
      exact setIntegral_mono_on ((h_cell_int n (hT hn)).const_mul (1 - ε))
        (integrableOn_const (by rw [volume_unitCell]; simp))
        (measurableSet_unitCell n) fun x hx ↦ (hcell n hnR x hx).1
    · have hnR := (Finset.mem_filter.mp (hT hn)).2
      have hc_eq : term n = ∫ _x in unitCell n, term n ∂volume := by
        simp [smul_eq_mul, volume_real_unitCell]
      rw [hc_eq, ← MeasureTheory.integral_const_mul]
      exact setIntegral_mono_on (integrableOn_const (by rw [volume_unitCell]; simp))
        ((h_cell_int n (hT hn)).const_mul (1 + ε))
        (measurableSet_unitCell n) fun x hx ↦ (hcell n hnR x hx).2
  have h_far_sub : S_far ⊆ S_hi := fun n hn ↦ by
    have hn' := Finset.mem_filter.mp hn
    have h1 : R ≤ euclidNorm n := (le_add_of_nonneg_right (Real.sqrt_nonneg d)).trans hn'.2
    exact Finset.mem_filter.mpr ⟨hn'.1, h1⟩
  have h_far_int : ∑ n ∈ S_far, ∫ x in unitCell n, logRpowKernel s l x =
      ∫ x in ⋃ n ∈ S_far, unitCell n, logRpowKernel s l x :=
    (MeasureTheory.integral_biUnion_finset S_far (fun n _ ↦ measurableSet_unitCell n)
      (fun _ _ _ _ hmn ↦ disjoint_unitCell hmn) fun n hn ↦ h_cell_int n (h_far_sub hn)).symm
  have h_hi_int : ∑ n ∈ S_hi, ∫ x in unitCell n, logRpowKernel s l x =
      ∫ x in ⋃ n ∈ S_hi, unitCell n, logRpowKernel s l x :=
    (MeasureTheory.integral_biUnion_finset S_hi (fun n _ ↦ measurableSet_unitCell n)
      (fun _ _ _ _ hmn ↦ disjoint_unitCell hmn) h_cell_int).symm
  have h_A1_sub_hi : A₁ L ⊆ ⋃ n ∈ S_hi, unitCell n := by
    intro x hx
    obtain ⟨hxU, hxB⟩ := hA₁_sub L hx
    rw [Set.mem_iUnion₂] at hxU ⊢
    obtain ⟨n, hnS, hxn⟩ := hxU
    refine ⟨n, Finset.mem_filter.mpr ⟨hnS, ?_⟩, hxn⟩
    have hdiff := (abs_le.mp (abs_norm_sub_euclidNorm_le hxn)).2
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hxB; linarith
  have h_far_sub_A2 : ⋃ n ∈ S_far, unitCell n ⊆ A₂ L := by
    intro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨n, hn, hxn⟩ := hx
    refine hA₂_sub L ⟨Set.mem_iUnion₂.mpr ⟨n, (Finset.mem_filter.mp hn).1, hxn⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, not_lt]
    linarith [(abs_le.mp (abs_norm_sub_euclidNorm_le hxn)).1, (Finset.mem_filter.mp hn).2]
  obtain ⟨M₂, hM₂⟩ := hA₂_bnd L
  have hA₂_int : IntegrableOn (logRpowKernel s l) (A₂ L) volume :=
    integrableOn_logRpowKernel_of_subset_annulus s l hr_pos hM₂
  have h_hi_int_integrable : IntegrableOn (logRpowKernel s l) (⋃ n ∈ S_hi, unitCell n) volume :=
    integrableOn_finset_iUnion.mpr fun n hn ↦ h_cell_int n hn
  have h_A1_le_hi : ∫ x in A₁ L, logRpowKernel s l x ≤
      ∫ x in ⋃ n ∈ S_hi, unitCell n, logRpowKernel s l x := by
    refine setIntegral_mono_set h_hi_int_integrable ?_ (Eventually.of_forall h_A1_sub_hi)
    rw [EventuallyLE]
    refine (ae_restrict_iff' (MeasurableSet.biUnion (Finset.countable_toSet S_hi)
      fun n _ ↦ measurableSet_unitCell n)).mpr (ae_of_all _ fun x hx ↦ ?_)
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨n, hn, hxn⟩ := hx
    exact logRpowKernel_nonneg (hr_ge1.trans (by
      have := (h_cell_ann n hn hxn).2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this))
  have h_far_le_A2 : ∫ x in ⋃ n ∈ S_far, unitCell n, logRpowKernel s l x ≤
      ∫ x in A₂ L, logRpowKernel s l x := by
    refine setIntegral_mono_set hA₂_int ?_ (Eventually.of_forall h_far_sub_A2)
    rw [EventuallyLE]
    refine (ae_restrict_iff' (hA₂_meas L)).mpr (ae_of_all _ fun x hx ↦ ?_)
    exact logRpowKernel_nonneg (hr_ge1.trans (by
      have := (hM₂ hx).2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this))
  have hC_nonneg : 0 ≤ C_fin := Finset.sum_nonneg fun n _ ↦ hterm_nonneg n
  have h_low_hi := (h_hi_int_bound S_hi Finset.Subset.rfl).1
  have h_up_far := (h_hi_int_bound S_far h_far_sub).2
  have h1 : (1 - ε) * ∫ x in A₁ L, logRpowKernel s l x ≤
      (1 - ε) * ∫ x in ⋃ n ∈ S_hi, unitCell n, logRpowKernel s l x :=
    mul_le_mul_of_nonneg_left h_A1_le_hi hε0
  have h2 : (1 + ε) * ∫ x in ⋃ n ∈ S_far, unitCell n, logRpowKernel s l x ≤
      (1 + ε) * ∫ x in A₂ L, logRpowKernel s l x :=
    mul_le_mul_of_nonneg_left h_far_le_A2 (by linarith [hε_nonneg])
  have h_mid_lo_le : ∑ n ∈ S_mid, term n + ∑ n ∈ S_lo, term n ≤ C_fin := by
    have hdisj : Disjoint S_mid S_lo := by
      rw [Finset.disjoint_left]
      intro n hm hl
      linarith [(Finset.mem_filter.mp hm).2.1, (Finset.mem_filter.mp hl).2]
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset ?_ ?_) (fun n _ _ ↦ hterm_nonneg n)
    · exact fun n hn ↦ h_to_fin n (lt_of_lt_of_le (Finset.mem_filter.mp hn).2.2 (by linarith))
    · exact fun n hn ↦ h_to_fin n (lt_of_lt_of_le (Finset.mem_filter.mp hn).2
        (by linarith [Real.sqrt_nonneg d]))
  refine ⟨?_, ?_⟩
  · have h_hi_rw : (1 - ε) * ∫ x in ⋃ n ∈ S_hi, unitCell n, logRpowKernel s l x =
        (1 - ε) * ∑ n ∈ S_hi, ∫ x in unitCell n, logRpowKernel s l x :=
      congrArg (fun z ↦ (1 - ε) * z) h_hi_int.symm
    linarith [h1, h_hi_rw, h_low_hi, h_sum_split, h_lo_nonneg, hC_nonneg]
  · have h_far_rw : (1 + ε) * ∑ n ∈ S_far, ∫ x in unitCell n, logRpowKernel s l x =
        (1 + ε) * ∫ x in ⋃ n ∈ S_far, unitCell n, logRpowKernel s l x :=
      congrArg (fun z ↦ (1 + ε) * z) h_far_int
    linarith [h2, h_far_rw, h_up_far, h_sum_split, h_hi_split, h_mid_lo_le]

private lemma setIntegral_sdiff_ball_logRpowKernel_nonneg {d : ℕ} (s : ℝ) (l : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ ∫ x in S \ Metric.ball 0 r, logRpowKernel s l x :=
  setIntegral_nonneg (hS.diff measurableSet_ball) fun x hx ↦
    logRpowKernel_nonneg (hr.trans (by
      simpa [Metric.mem_ball, dist_zero_right] using hx.2))

private lemma exists_approx_cell_bounds {d : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (l : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ε' R : ℝ), 0 < ε' ∧ ε' ≤ ε ∧ 0 ≤ 1 - ε' ∧ Real.exp 1 + Real.sqrt d ≤ R ∧
      0 < R + Real.sqrt d / 2 ∧
      ∀ (n : Fin d → ℤ), R ≤ euclidNorm n → ∀ x ∈ unitCell n,
        (1 - ε') * logRpowKernel s l x ≤ (Real.log (bracket n)) ^ l / (bracket n) ^ s ∧
        (Real.log (bracket n)) ^ l / (bracket n) ^ s ≤ (1 + ε') * logRpowKernel s l x := by
  let ε' := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  obtain ⟨R, hR, hcell⟩ := cell_logRpowKernel_bounds (d := d) hs0 l ε' hε'
  have hr₀_pos : 0 < R + Real.sqrt d / 2 := by
    have := Real.one_le_exp zero_le_one; linarith [Real.sqrt_nonneg d]
  exact ⟨ε', R, hε', min_le_left _ _, by linarith [min_le_right ε (1 / 2)], hR, hr₀_pos, hcell⟩

/-- **Subcritical cube lattice-sum asymptotic (`0 ≤ s < d`)**:
`(∑_{n ∈ box d L} (log(⟨n⟩))^l / ⟨n⟩^s) / (L^{d-s} (log L)^l) → ∫_{[-1,1]^d} |y|^{-s} dy`. -/
theorem tendsto_sum_cube_log_pow_div_rpow {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < d) (l : ℕ) :
    Tendsto (fun L : ℕ ↦
      (∑ n ∈ box d L, (Real.log (bracket n)) ^ l / (bracket n) ^ s) /
        ((L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l))
      atTop (𝓝 (cubeRpowIntegral d s)) := by
  have hD : ∀ᶠ L : ℕ in atTop, 0 < (L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l := by
    filter_upwards [eventually_gt_atTop 1] with L hL
    have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hL1) _) (pow_pos (Real.log_pos hL1) l)
  refine tendsto_of_approx_squeeze hD fun ε hε ↦ ?_
  obtain ⟨ε', R, hε', hε'_le_ε, hε'_le_one, hR, hr₀_pos, hcell⟩ :=
    exists_approx_cell_bounds (d := d) hs0 l hε
  let r₀ := R + Real.sqrt d / 2
  let a : ℕ → ℝ := fun L ↦ (L : ℝ) + 1 / 2
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun L ↦ (a L • euclidCube d 1) \ Metric.ball 0 r₀
  have h_cube_smul : ∀ L : ℕ, a L • euclidCube d 1 = euclidCube d (a L) := fun L ↦ by
    have ha_pos : 0 < a L := by positivity
    ext x; simp only [Set.mem_smul_set, euclidCube, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      have hyi := hy i
      rw [PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [hyi.1], by nlinarith [hyi.2]⟩
    · intro hx
      refine ⟨(a L)⁻¹ • x, fun i ↦ ?_, smul_inv_smul₀ ha_pos.ne' x⟩
      have hxi := hx i
      rw [PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [inv_pos.mpr ha_pos, mul_inv_cancel₀ ha_pos.ne'],
             by nlinarith [inv_pos.mpr ha_pos, mul_inv_cancel₀ ha_pos.ne']⟩
  have hA_ae_eq : ∀ L : ℕ, (A L : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      ((⋃ n ∈ box d L, unitCell n) \ Metric.ball 0 r₀) := fun L ↦ by
    rw [biUnion_box_unitCell]
    have hae := (euclidIocCube_ae_eq_euclidCube d (a L)).symm
    have heq_set : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioc (-(a L)) (a L)} =
        {x : EuclideanSpace ℝ (Fin d) |
          ∀ i : Fin d, x i ∈ Set.Ioc (-(L : ℝ) - 1 / 2) ((L : ℝ) + 1 / 2)} := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_ofPred_eq]
      constructor <;> intro h i <;>
        exact ⟨by dsimp [a] at *; linarith [(h i).1], by dsimp [a] at *; linarith [(h i).2]⟩
    rw [← heq_set]
    change (a L • euclidCube d 1) \ Metric.ball 0 r₀ =ᵐ[volume] _
    rw [h_cube_smul L]
    exact hae.diff (ae_eq_set.mpr ⟨by simp, by simp⟩)
  have hA_meas : ∀ L, MeasurableSet (A L) := fun L ↦ by
    dsimp [A]; rw [h_cube_smul L]; exact (measurableSet_euclidCube d (a L)).diff measurableSet_ball
  let U : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun L ↦ (⋃ n ∈ box d L, unitCell n) \ Metric.ball 0 r₀
  have hU_meas : ∀ L, MeasurableSet (U L) := fun L ↦
    (MeasurableSet.biUnion (Finset.countable_toSet (box d L))
      fun n _ ↦ measurableSet_unitCell n).diff measurableSet_ball
  have hU_bnd : ∀ L, ∃ M, U L ⊆ Metric.closedBall 0 M \ Metric.ball 0 (R - Real.sqrt d / 2) :=
    fun L ↦ ⟨Real.sqrt d * a L + 1, fun x hx ↦ by
      change x ∈ (⋃ n ∈ box d L, unitCell n) \ Metric.ball 0 r₀ at hx
      rw [biUnion_box_unitCell] at hx
      have hcube : x ∈ euclidCube d (a L) := fun i ↦ by
        dsimp [a]
        exact ⟨by linarith [(hx.1 i).1], by linarith [(hx.1 i).2]⟩
      refine ⟨Metric.ball_subset_closedBall (euclidCube_subset_ball d (by positivity) hcube), ?_⟩
      have hxr0 : r₀ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx.2
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      dsimp [r₀] at hxr0
      linarith [Real.sqrt_nonneg d]⟩
  obtain ⟨C_fin, hC_nonneg, h_sand⟩ := sum_tiling_sandwich s l (box d) hR hε'.le hε'_le_one
    hcell U U hU_meas (fun _ ↦ Set.Subset.rfl) (fun _ ↦ Set.Subset.rfl) hU_bnd
  let B : ℕ → ℝ := fun L ↦ ∫ x in A L, logRpowKernel s l x
  have h_AB : ∀ L : ℕ, ∫ x in U L, logRpowKernel s l x = B L := fun L ↦
    setIntegral_congr_set (hA_ae_eq L).symm
  have hB_lim : Tendsto (fun L ↦ B L / ((L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l))
      atTop (𝓝 (cubeRpowIntegral d s)) := by
    have hcube_eq : cubeRpowIntegral d s = ∫ x in euclidCube d 1, ‖x‖ ^ (-s) := by
      rw [cubeRpowIntegral_def, ← preimage_toLp_euclidCube d 1]
      have hmp := PiLp.volume_preserving_toLp (Fin d)
      have hemb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      symm
      rw [← hmp.setIntegral_preimage_emb hemb]
      have hmeas : MeasurableSet ((WithLp.toLp 2) ⁻¹' euclidCube d 1) := by
        rw [preimage_toLp_euclidCube]
        exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      refine setIntegral_congr_fun hmeas fun y _ ↦ ?_
      rw [norm_toLp_two_eq_sqrt]
    rw [hcube_eq]
    refine tendsto_scaled_setIntegral_logRpowKernel hd hs l hr₀_pos
      (by linarith [Real.sqrt_nonneg d])
      (measurableSet_euclidCube d 1) (euclidCube_subset_ball d zero_le_one) ?_
    have h0 : Tendsto (fun L : ℕ ↦ (1 / 2 : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0 :
      Tendsto (fun L : ℕ ↦ 1 + (1 / 2 : ℝ) / (L : ℝ)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hL0 : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
    dsimp [a]; field_simp [hL0]
  have hC_lim : Tendsto (fun L : ℕ ↦ C_fin / ((L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l))
      atTop (𝓝 0) := by
    have hden : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l)
        atTop atTop := by
      have h1 : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ ((d : ℝ) - s)) atTop atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simpa using h1
      · exact h1.atTop_mul_atTop₀ ((tendsto_pow_atTop hl.ne').comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    exact tendsto_const_nhds.div_atTop hden
  refine ⟨B, B, fun _ ↦ C_fin, hB_lim, hB_lim, hC_lim, ?_⟩
  filter_upwards [eventually_gt_atTop 1] with L hL
  obtain ⟨h1, h2⟩ := h_sand L
  rw [h_AB] at h1 h2
  have hr₀_ge1 : 1 ≤ r₀ := by
    have := Real.one_le_exp zero_le_one; dsimp [r₀]; linarith [Real.sqrt_nonneg d]
  have hB_nonneg : 0 ≤ B L := by
    dsimp [B, A]; rw [h_cube_smul L]
    exact setIntegral_sdiff_ball_logRpowKernel_nonneg s l (measurableSet_euclidCube d (a L)) hr₀_ge1
  have h_low : (1 - ε) * B L - C_fin ≤ (1 - ε') * B L - C_fin := by nlinarith
  have h_up : (1 + ε') * B L + C_fin ≤ (1 + ε) * B L + C_fin := by nlinarith
  exact ⟨h_low.trans h1, h2.trans h_up⟩

/-- **Subcritical Euclidean ball lattice-sum asymptotic (`0 ≤ s < d`)**:
`(∑_{n ∈ euclidBallBox d L} (log(⟨n⟩))^l / ⟨n⟩^s) / (L^{d-s} (log L)^l) → |S^{d-1}| / (d - s)`. -/
theorem tendsto_sum_ball_log_pow_div_rpow {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < d) (l : ℕ) :
    Tendsto (fun L : ℕ ↦
      (∑ n ∈ euclidBallBox d L, (Real.log (bracket n)) ^ l / (bracket n) ^ s) /
        ((L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l))
      atTop (𝓝 (unitSphereArea d / ((d : ℝ) - s))) := by
  have hD : ∀ᶠ L : ℕ in atTop, 0 < (L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l := by
    filter_upwards [eventually_gt_atTop 1] with L hL
    have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hL1) _) (pow_pos (Real.log_pos hL1) l)
  refine tendsto_of_approx_squeeze hD fun ε hε ↦ ?_
  obtain ⟨ε', R, hε', hε'_le_ε, hε'_le_one, hR, hr₀_pos, hcell⟩ :=
    exists_approx_cell_bounds (d := d) hs0 l hε
  let r₀ := R + Real.sqrt d / 2
  let a₁ : ℕ → ℝ := fun L ↦ max ((L : ℝ) - Real.sqrt d / 2) 1
  let a₂ : ℕ → ℝ := fun L ↦ (L : ℝ) + Real.sqrt d / 2 + 1
  let A₁ : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun L ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (a₁ L) \ Metric.ball 0 r₀
  let A₂ : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun L ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (a₂ L) \ Metric.ball 0 r₀
  have hA₁_sub : ∀ L : ℕ, A₁ L ⊆ (⋃ n ∈ euclidBallBox d L, unitCell n) \ Metric.ball 0 r₀ := by
    intro L x ⟨hx1, hx2⟩
    refine ⟨?_, hx2⟩
    have hx_norm : ‖x‖ < a₁ L := by simpa [Metric.mem_ball, dist_zero_right] using hx1
    have hx_r0 : r₀ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx2
    have hx_sub : ‖x‖ < (L : ℝ) - Real.sqrt d / 2 := by
      dsimp [a₁] at hx_norm
      rcases le_total ((L : ℝ) - Real.sqrt d / 2) 1 with hle | hge
      · rw [max_eq_right hle] at hx_norm
        have h1r : 1 < r₀ := by
          have := Real.one_lt_exp_iff.mpr zero_lt_one; dsimp [r₀]; linarith [Real.sqrt_nonneg d]
        linarith
      · rwa [max_eq_left hge] at hx_norm
    let n : Fin d → ℤ := fun i ↦ ⌈x i - 1 / 2⌉
    have hxn : x ∈ unitCell n := fun i ↦ by
      have h1 : x i - 1 / 2 ≤ (n i : ℝ) := Int.le_ceil _
      have h2 : (n i : ℝ) < x i - 1 / 2 + 1 := Int.ceil_lt_add_one _
      exact ⟨by linarith, by linarith⟩
    have hn_norm : euclidNorm n ≤ (L : ℝ) := by
      have hdiff := (abs_le.mp (abs_norm_sub_euclidNorm_le hxn)).1
      linarith
    exact Set.mem_iUnion₂.mpr ⟨n, mem_euclidBallBox_iff_euclidNorm_le.mpr hn_norm, hxn⟩
  have hA₂_sub : ∀ L : ℕ, (⋃ n ∈ euclidBallBox d L, unitCell n) \ Metric.ball 0 r₀ ⊆ A₂ L := by
    intro L x ⟨hxU, hx2⟩
    rw [Set.mem_iUnion₂] at hxU
    obtain ⟨n, hn, hxn⟩ := hxU
    have hnL : euclidNorm n ≤ (L : ℝ) := (mem_euclidBallBox.mp hn).2
    have hdiff := (abs_le.mp (abs_norm_sub_euclidNorm_le hxn)).2
    refine ⟨?_, hx2⟩
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [a₂]
    linarith
  have hA₂_meas : ∀ L, MeasurableSet (A₂ L) := fun _ ↦ measurableSet_ball.diff measurableSet_ball
  have hA₂_bnd : ∀ L, ∃ M, A₂ L ⊆ Metric.closedBall 0 M \ Metric.ball 0 (R - Real.sqrt d / 2) :=
    fun L ↦ ⟨a₂ L, fun x ⟨hx1, hx2⟩ ↦ ⟨Metric.ball_subset_closedBall hx1, by
      have hxr0 : r₀ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx2
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      dsimp [r₀] at hxr0
      linarith [Real.sqrt_nonneg d]⟩⟩
  obtain ⟨C_fin, hC_nonneg, h_sand⟩ := sum_tiling_sandwich s l (euclidBallBox d) hR
    hε'.le hε'_le_one hcell A₁ A₂ hA₂_meas hA₁_sub hA₂_sub hA₂_bnd
  have hball_eq : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖y‖ ^ (-s) =
      unitSphereArea d / ((d : ℝ) - s) := by
    have hs' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < -s := by
      rw [finrank_euclideanSpace_fin]; linarith
    rw [TauCeti.integral_norm_rpow_ball hs' zero_le_one, finrank_euclideanSpace_fin,
      ← unitSphereArea_eq_mul_volume_ball d, Real.one_rpow]
    ring
  have h_ann_smul : ∀ (c : ℕ → ℝ) (L : ℕ), 0 < c L →
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (c L) \ Metric.ball 0 r₀) =
        (c L • Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) \ Metric.ball 0 r₀ := by
    intro c L hc_pos
    ext x
    simp only [Set.mem_sdiff, Set.mem_smul_set, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨hx1, hx2⟩
      refine ⟨⟨(c L)⁻¹ • x, ?_, smul_inv_smul₀ hc_pos.ne' x⟩, hx2⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos), inv_mul_lt_iff₀ hc_pos]
      simpa using hx1
    · rintro ⟨⟨y, hy, rfl⟩, hx2⟩
      refine ⟨?_, hx2⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      nlinarith
  have hA₁_eq (L : ℕ) := h_ann_smul a₁ L (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hA₂_eq (L : ℕ) := h_ann_smul a₂ L (by positivity)
  let B₁ : ℕ → ℝ := fun L ↦ ∫ x in A₁ L, logRpowKernel s l x
  let B₂ : ℕ → ℝ := fun L ↦ ∫ x in A₂ L, logRpowKernel s l x
  have hB₁_lim : Tendsto (fun L ↦ B₁ L / ((L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l))
      atTop (𝓝 (unitSphereArea d / ((d : ℝ) - s))) := by
    rw [← hball_eq]
    have hfun : (fun L ↦ B₁ L / ((L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l)) =
        fun L ↦ (∫ x in (a₁ L • Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) \ Metric.ball 0 r₀,
          logRpowKernel s l x) / ((L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l) := by
      funext L; simp [B₁, A₁, hA₁_eq L]
    rw [hfun]
    refine tendsto_scaled_setIntegral_logRpowKernel hd hs l hr₀_pos (le_refl 1)
      measurableSet_ball (Set.Subset.rfl) ?_
    have h0 : Tendsto (fun L : ℕ ↦ (-(Real.sqrt d / 2)) / (L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun L : ℕ ↦ 1 + (-(Real.sqrt d / 2)) / (L : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    refine hlim.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt d / 2 + 1)
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with L hLN hL0
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL0
    have hge1 : 1 ≤ (L : ℝ) - Real.sqrt d / 2 := by
      have : (N : ℝ) ≤ L := Nat.cast_le.mpr hLN
      linarith
    dsimp [a₁]
    rw [max_eq_left hge1]
    field_simp [hL_pos.ne']
    ring
  have hB₂_lim : Tendsto (fun L ↦ B₂ L / ((L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l))
      atTop (𝓝 (unitSphereArea d / ((d : ℝ) - s))) := by
    rw [← hball_eq]
    have hfun : (fun L ↦ B₂ L / ((L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l)) =
        fun L ↦ (∫ x in (a₂ L • Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) \ Metric.ball 0 r₀,
          logRpowKernel s l x) / ((L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l) := by
      funext L; simp [B₂, A₂, hA₂_eq L]
    rw [hfun]
    refine tendsto_scaled_setIntegral_logRpowKernel hd hs l hr₀_pos (le_refl 1)
      measurableSet_ball (Set.Subset.rfl) ?_
    have h0 : Tendsto (fun L : ℕ ↦ (Real.sqrt d / 2 + 1) / (L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0 :
      Tendsto (fun L : ℕ ↦ 1 + (Real.sqrt d / 2 + 1) / (L : ℝ)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL0
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL0
    dsimp [a₂]
    field_simp [hL_pos.ne']
    ring
  have hC_lim : Tendsto (fun L : ℕ ↦ C_fin / ((L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l))
      atTop (𝓝 0) := by
    have hden : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ ((d : ℝ) - s) * (Real.log (L : ℝ)) ^ l)
        atTop atTop := by
      have h1 : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ ((d : ℝ) - s)) atTop atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simpa using h1
      · exact h1.atTop_mul_atTop₀ ((tendsto_pow_atTop hl.ne').comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    exact tendsto_const_nhds.div_atTop hden
  refine ⟨B₁, B₂, fun _ ↦ C_fin, hB₁_lim, hB₂_lim, hC_lim, ?_⟩
  filter_upwards [eventually_gt_atTop 1] with L _
  obtain ⟨h1, h2⟩ := h_sand L
  have hr₀_ge1 : 1 ≤ r₀ := by
    have := Real.one_le_exp zero_le_one; dsimp [r₀]; linarith [Real.sqrt_nonneg d]
  have hB₁_nonneg : 0 ≤ B₁ L :=
    setIntegral_sdiff_ball_logRpowKernel_nonneg s l measurableSet_ball hr₀_ge1
  have hB₂_nonneg : 0 ≤ B₂ L :=
    setIntegral_sdiff_ball_logRpowKernel_nonneg s l measurableSet_ball hr₀_ge1
  have h_low : (1 - ε) * B₁ L - C_fin ≤ (1 - ε') * B₁ L - C_fin := by nlinarith
  have h_up : (1 + ε') * B₂ L + C_fin ≤ (1 + ε) * B₂ L + C_fin := by nlinarith
  exact ⟨h_low.trans h1, h2.trans h_up⟩

private lemma tendsto_log_linear_div_log_atTop {c b : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℕ ↦ Real.log (c * (L : ℝ) + b) / Real.log (L : ℝ)) atTop (𝓝 1) := by
  have hlogL : Tendsto (fun L : ℕ ↦ Real.log (L : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrat : Tendsto (fun L : ℕ ↦ (c * (L : ℝ) + b) / (L : ℝ)) atTop (𝓝 c) := by
    have h0 : Tendsto (fun L : ℕ ↦ b / (L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine (by simpa using (tendsto_const_nhds (x := c)).add h0 :
      Tendsto (fun L : ℕ ↦ c + b / (L : ℝ)) atTop (𝓝 c)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hL0 : ((L : ℝ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
    field_simp [hL0]
  have hlog_rat : Tendsto (fun L : ℕ ↦ Real.log ((c * (L : ℝ) + b) / (L : ℝ)))
      atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hrat
  have h0 : Tendsto (fun L : ℕ ↦ Real.log ((c * (L : ℝ) + b) / (L : ℝ)) / Real.log (L : ℝ))
      atTop (𝓝 0) :=
    hlog_rat.div_atTop hlogL
  refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0 :
    Tendsto (fun L : ℕ ↦ 1 + Real.log ((c * (L : ℝ) + b) / (L : ℝ)) / Real.log (L : ℝ))
      atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop 1, hrat.eventually (lt_mem_nhds hc)] with L hL hpos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL_pos : (0 : ℝ) < L := zero_lt_one.trans hL1
  have hnum_pos : 0 < c * (L : ℝ) + b := (div_pos_iff_of_pos_right hL_pos).mp hpos
  rw [Real.log_div hnum_pos.ne' hL_pos.ne']
  field_simp [(Real.log_pos hL1).ne']
  ring

/-- **Critical cube lattice-sum asymptotic (`s = d`)**:
`(∑_{n ∈ box d L} (log(⟨n⟩))^l / ⟨n⟩^d) / (log L)^{l + 1} → |S^{d-1}| / (l + 1)`. -/
theorem tendsto_sum_cube_log_pow_div_log_atTop {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    Tendsto (fun L : ℕ ↦
      (∑ n ∈ box d L, (Real.log (bracket n)) ^ l / (bracket n) ^ (d : ℝ)) /
        (Real.log (L : ℝ)) ^ (l + 1))
      atTop (𝓝 (unitSphereArea d / ((l : ℝ) + 1))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hD : ∀ᶠ L : ℕ in atTop, 0 < (Real.log (L : ℝ)) ^ (l + 1) := by
    filter_upwards [eventually_gt_atTop 1] with L hL
    have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
    exact pow_pos (Real.log_pos hL1) (l + 1)
  refine tendsto_of_approx_squeeze hD fun ε hε ↦ ?_
  obtain ⟨ε', R, hε', hε'_le_ε, hε'_le_one, hR, hr₀_pos, hcell⟩ :=
    exists_approx_cell_bounds (d := d) hd_pos.le l hε
  let r₀ := R + Real.sqrt d / 2
  let a₁ : ℕ → ℝ := fun L ↦ max ((L : ℝ) + 1 / 2) r₀
  let a₂ : ℕ → ℝ := fun L ↦ Real.sqrt d * ((L : ℝ) + 1 / 2) + 1
  let A₁ : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun L ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (a₁ L) \ Metric.ball 0 r₀
  let A₂ : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun L ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (a₂ L) \ Metric.ball 0 r₀
  have hA₁_sub : ∀ L : ℕ, A₁ L ⊆ (⋃ n ∈ box d L, unitCell n) \ Metric.ball 0 r₀ := by
    intro L x ⟨hx1, hx2⟩
    refine ⟨?_, hx2⟩
    rw [biUnion_box_unitCell]
    have hx_norm : ‖x‖ < a₁ L := by simpa [Metric.mem_ball, dist_zero_right] using hx1
    have hx_r0 : r₀ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx2
    have hx_lt : ‖x‖ < (L : ℝ) + 1 / 2 := by
      dsimp [a₁] at hx_norm
      rcases le_total ((L : ℝ) + 1 / 2) r₀ with hle | hge
      · rw [max_eq_right hle] at hx_norm; linarith
      · rwa [max_eq_left hge] at hx_norm
    intro i
    have hxi : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    obtain ⟨h1, h2⟩ := abs_lt.mp (hxi.trans_lt hx_lt)
    exact ⟨by linarith, by linarith⟩
  have hA₂_sub : ∀ L : ℕ, (⋃ n ∈ box d L, unitCell n) \ Metric.ball 0 r₀ ⊆ A₂ L := by
    intro L x ⟨hxU, hx2⟩
    rw [biUnion_box_unitCell] at hxU
    have hcube : x ∈ euclidCube d ((L : ℝ) + 1 / 2) := fun i ↦
      ⟨by linarith [(hxU i).1], by linarith [(hxU i).2]⟩
    exact ⟨euclidCube_subset_ball d (by positivity) hcube, hx2⟩
  have hA₂_meas : ∀ L, MeasurableSet (A₂ L) := fun _ ↦ measurableSet_ball.diff measurableSet_ball
  have hA₂_bnd : ∀ L, ∃ M, A₂ L ⊆ Metric.closedBall 0 M \ Metric.ball 0 (R - Real.sqrt d / 2) :=
    fun L ↦ ⟨a₂ L, fun x ⟨hx1, hx2⟩ ↦ ⟨Metric.ball_subset_closedBall hx1, by
      have hxr0 : r₀ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx2
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      dsimp [r₀] at hxr0
      linarith [Real.sqrt_nonneg d]⟩⟩
  obtain ⟨C_fin, hC_nonneg, h_sand⟩ := sum_tiling_sandwich (d : ℝ) l (box d) hR hε'.le hε'_le_one
    hcell A₁ A₂ hA₂_meas hA₁_sub hA₂_sub hA₂_bnd
  let B₁ : ℕ → ℝ := fun L ↦ ∫ x in A₁ L, logRpowKernel (d : ℝ) l x
  let B₂ : ℕ → ℝ := fun L ↦ ∫ x in A₂ L, logRpowKernel (d : ℝ) l x
  have h_ann_eval {r R' : ℝ} (hr : 0 < r) (hR' : r ≤ R') :
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R' \ Metric.ball 0 r,
        logRpowKernel (d : ℝ) l x =
      unitSphereArea d / ((l : ℝ) + 1) * ((Real.log R') ^ (l + 1) - (Real.log r) ^ (l + 1)) := by
    rw [integral_annulus_logRpowKernel hd (d : ℝ) l hr]
    have hexp : (d : ℝ) - 1 - (d : ℝ) = -1 := by ring
    simp_rw [hexp, integral_Ioo_inv_mul_log_pow l hr hR']
    ring
  have hlogL : Tendsto (fun L : ℕ ↦ Real.log (L : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hB₁_lim : Tendsto (fun L ↦ B₁ L / (Real.log (L : ℝ)) ^ (l + 1))
      atTop (𝓝 (unitSphereArea d / ((l : ℝ) + 1))) := by
    have hlog_a1 : Tendsto (fun L : ℕ ↦ Real.log (a₁ L) / Real.log (L : ℝ)) atTop (𝓝 1) := by
      refine (tendsto_log_linear_div_log_atTop (c := 1) (b := 1 / 2) zero_lt_one).congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt r₀
      filter_upwards [eventually_ge_atTop N] with L hL
      have hge : r₀ ≤ 1 * (L : ℝ) + 1 / 2 := by
        have : (N : ℝ) ≤ L := Nat.cast_le.mpr hL
        linarith
      dsimp [a₁]
      rw [one_mul, max_eq_left (by linarith)]
    have hsub : Tendsto (fun L : ℕ ↦
        unitSphereArea d / ((l : ℝ) + 1) *
          ((Real.log (a₁ L) / Real.log (L : ℝ)) ^ (l + 1) -
            (Real.log r₀) ^ (l + 1) / (Real.log (L : ℝ)) ^ (l + 1)))
        atTop (𝓝 (unitSphereArea d / ((l : ℝ) + 1))) := by
      have hconst : Tendsto (fun L : ℕ ↦ (Real.log r₀) ^ (l + 1) / (Real.log (L : ℝ)) ^ (l + 1))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (Nat.succ_ne_zero l)).comp hlogL)
      simpa using ((hlog_a1.pow (l + 1)).sub hconst).const_mul (unitSphereArea d / ((l : ℝ) + 1))
    refine hsub.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt r₀
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 1] with L hLN hL1
    have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
    have hlog_pos : 0 < Real.log (L : ℝ) := Real.log_pos hL1'
    have hr0_le : r₀ ≤ a₁ L := le_max_right _ _
    dsimp [B₁, A₁]
    rw [h_ann_eval hr₀_pos hr0_le, mul_div_assoc, div_pow, sub_div]
  have hB₂_lim : Tendsto (fun L ↦ B₂ L / (Real.log (L : ℝ)) ^ (l + 1))
      atTop (𝓝 (unitSphereArea d / ((l : ℝ) + 1))) := by
    have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hlog_a2 : Tendsto (fun L : ℕ ↦ Real.log (a₂ L) / Real.log (L : ℝ)) atTop (𝓝 1) := by
      refine (tendsto_log_linear_div_log_atTop (c := Real.sqrt d)
        (b := Real.sqrt d / 2 + 1) hsd_pos).congr fun L ↦ ?_
      dsimp [a₂]; ring_nf
    have hsub : Tendsto (fun L : ℕ ↦
        unitSphereArea d / ((l : ℝ) + 1) *
          ((Real.log (a₂ L) / Real.log (L : ℝ)) ^ (l + 1) -
            (Real.log r₀) ^ (l + 1) / (Real.log (L : ℝ)) ^ (l + 1)))
        atTop (𝓝 (unitSphereArea d / ((l : ℝ) + 1))) := by
      have hconst : Tendsto (fun L : ℕ ↦ (Real.log r₀) ^ (l + 1) / (Real.log (L : ℝ)) ^ (l + 1))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (Nat.succ_ne_zero l)).comp hlogL)
      simpa using ((hlog_a2.pow (l + 1)).sub hconst).const_mul (unitSphereArea d / ((l : ℝ) + 1))
    refine hsub.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (r₀ / Real.sqrt d)
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 1] with L hLN hL1
    have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
    have hlog_pos : 0 < Real.log (L : ℝ) := Real.log_pos hL1'
    have hr0_le : r₀ ≤ a₂ L := by
      have h1 : r₀ < Real.sqrt d * (N : ℝ) := (div_lt_iff₀' hsd_pos).mp hN
      have h2 : (N : ℝ) ≤ L := Nat.cast_le.mpr hLN
      dsimp [a₂]
      nlinarith
    dsimp [B₂, A₂]
    rw [h_ann_eval hr₀_pos hr0_le, mul_div_assoc, div_pow, sub_div]
  have hC_lim : Tendsto (fun L : ℕ ↦ C_fin / (Real.log (L : ℝ)) ^ (l + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (Nat.succ_ne_zero l)).comp hlogL)
  refine ⟨B₁, B₂, fun _ ↦ C_fin, hB₁_lim, hB₂_lim, hC_lim, ?_⟩
  filter_upwards [eventually_gt_atTop 1] with L _
  obtain ⟨h1, h2⟩ := h_sand L
  have hr₀_ge1 : 1 ≤ r₀ := by
    have := Real.one_le_exp zero_le_one; dsimp [r₀]; linarith [Real.sqrt_nonneg d]
  have hB₁_nonneg : 0 ≤ B₁ L :=
    setIntegral_sdiff_ball_logRpowKernel_nonneg (d : ℝ) l measurableSet_ball hr₀_ge1
  have hB₂_nonneg : 0 ≤ B₂ L :=
    setIntegral_sdiff_ball_logRpowKernel_nonneg (d : ℝ) l measurableSet_ball hr₀_ge1
  have h_low : (1 - ε) * B₁ L - C_fin ≤ (1 - ε') * B₁ L - C_fin := by nlinarith
  have h_up : (1 + ε') * B₂ L + C_fin ≤ (1 + ε) * B₂ L + C_fin := by nlinarith
  exact ⟨h_low.trans h1, h2.trans h_up⟩

end Papers.arxiv_2204_13947
