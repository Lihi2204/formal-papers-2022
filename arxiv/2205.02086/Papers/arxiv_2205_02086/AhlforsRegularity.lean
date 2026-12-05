module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato, Enrico Le Donne,
   "Intrinsically Lipschitz sections and applications to metric groups", arXiv:2205.02086v2,
   https://arxiv.org/abs/2205.02086v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2205_02086.InfimaAndInducedDist

/-!
# Local Ahlfors Regularity of Intrinsically Lipschitz Graphs

This module formalizes Theorem `thm2` (Section 1 / Section 4) and Example `exaAhlfors1711`
(Section 4) of Daniela Di Donato and Enrico Le Donne, *Intrinsically Lipschitz sections and
applications to metric groups* (`arXiv:2205.02086`, `2023_10_02-DD_LD.tex`).

For an open quotient map $\pi : X \to Y$ equipped with a measure $\mu$ on $Y$ satisfying the
fiber-ball measure comparison condition (`HasFiberBallMeasureComparison`), local $Q$-Ahlfors
regularity transfers from the graph of any intrinsically Lipschitz section $\phi : Y \to X$ (with
respect to $\phi_* \mu$) to the graph of every other intrinsically Lipschitz section
$\psi : Y \to X$ (with respect to $\psi_* \mu$). Example `exaAhlfors1711` constructs a concrete
two-sheet interval `TwoSheetInterval` admitting two intrinsically $1$-Lipschitz sections whose
graphs are locally $1$- and $2$-Ahlfors regular respectively, proving that the fiber-ball measure
comparison condition is genuinely necessary.

## Main declarations

- `IsLocallyAhlforsRegularOn`, `isLocallyAhlforsRegularOn_def`,
  `isLocallyAhlforsRegularOn_iff`: local $Q$-Ahlfors regularity of a subset `S : Set X` with
  respect to a measure `ν : Measure X`.
- `HasFiberBallMeasureComparison`, `hasFiberBallMeasureComparison_def`,
  `hasFiberBallMeasureComparison_iff`: the fiber-ball measure comparison condition on `(π, μ)`.
- `IsLocallyAhlforsRegularOn.of_isAhlforsRegular`: bridge from global
  `MeasureTheory.IsAhlforsRegular` (on positive-diameter spaces) to
  `IsLocallyAhlforsRegularOn Q Set.univ ν`.
- `preimage_ball_inter_range_eq_image`, `map_measure_ball_inter_range`: pushforward measure
  identity on ball-graph intersections.
- `isLocallyAhlforsRegularOn_of_isIntrinsicallyLipschitz`: Theorem `thm2`, invariance of local
  $Q$-Ahlfors regularity across intrinsically Lipschitz graphs.
- `TwoSheetInterval`, `twoSheetDist`, `twoSheetDist_def`, `twoSheetDist_triangle`,
  `twoSheetInterval_dist_eq`, `twoSheetProj`, `twoSheetProj_def`, `twoSheetProj_apply`,
  `twoSheetProj_isOpenQuotientMap`, `twoSheetSec₀`, `twoSheetSec₀_def`,
  `twoSheetProj_twoSheetSec₀`, `twoSheetSec₁`, `twoSheetSec₁_def`, `twoSheetProj_twoSheetSec₁`,
  `twoSheetSec₀_isIntrinsicallyLipschitz`, `twoSheetSec₁_isIntrinsicallyLipschitz`,
  `unitIntervalMeasure`, `unitIntervalMeasure_def`, `unitIntervalMeasure_preimage`,
  `twoSheetSec₀_isLocallyAhlforsRegularOn`, `twoSheetSec₁_isLocallyAhlforsRegularOn`,
  `not_twoSheetSec₁_isLocallyAhlforsRegularOn_one`,
  `not_hasFiberBallMeasureComparison_twoSheetProj`: formalization of Example `exaAhlfors1711`.

## Source correspondence

In `2023_10_02-DD_LD.tex` (`arXiv:2205.02086`):
- `\eqref{Ahlfors_IN_N}`: `IsLocallyAhlforsRegularOn`.
- `\eqref{Ahlfors27ott.112}`: `HasFiberBallMeasureComparison`.
- `\eqref{serveperAhlfors27}`: `preimage_ball_inter_range_eq_image`,
  `map_measure_ball_inter_range`.
- Theorem `\label{thm2}` (Section 1 lines 244–264, Section 4 lines 894–930):
  `isLocallyAhlforsRegularOn_of_isIntrinsicallyLipschitz`.
- Example `\label{exaAhlfors1711}` (lines 933–962): `TwoSheetInterval` through
  `not_hasFiberBallMeasureComparison_twoSheetProj`.
-/

public section

namespace Papers.arxiv_2205_02086

open Filter Function Metric MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Part 1: Local Ahlfors Regularity and Theorem `thm2` -/

section LocalAhlforsRegularity

/-- A subset `S : Set X` is *locally `Q`-Ahlfors regular* with respect to a measure `ν : Measure X`
if every `x ∈ S` admits a radius `r₀ > 0` and a constant `C > 0` such that
`ENNReal.ofReal (C⁻¹ * r ^ Q) ≤ ν (Metric.ball x r ∩ S) ≤ ENNReal.ofReal (C * r ^ Q)` for all
`r ∈ Set.Ioo (0 : ℝ) r₀`. -/
def IsLocallyAhlforsRegularOn {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Q : ℝ) (S : Set X) (ν : Measure X) : Prop :=
  ∀ x ∈ S, ∃ r₀ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
      ENNReal.ofReal (C⁻¹ * r ^ Q) ≤ ν (Metric.ball x r ∩ S) ∧
        ν (Metric.ball x r ∩ S) ≤ ENNReal.ofReal (C * r ^ Q)

/-- Definitional unfolding of `IsLocallyAhlforsRegularOn`. -/
theorem isLocallyAhlforsRegularOn_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Q : ℝ) (S : Set X) (ν : Measure X) :
    IsLocallyAhlforsRegularOn Q S ν =
      (∀ x ∈ S, ∃ r₀ > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
          ENNReal.ofReal (C⁻¹ * r ^ Q) ≤ ν (Metric.ball x r ∩ S) ∧
            ν (Metric.ball x r ∩ S) ≤ ENNReal.ofReal (C * r ^ Q)) := by
  rfl

/-- Logical characterization of `IsLocallyAhlforsRegularOn`. -/
@[simp, grind =]
theorem isLocallyAhlforsRegularOn_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {Q : ℝ} {S : Set X} {ν : Measure X} :
    IsLocallyAhlforsRegularOn Q S ν ↔
      ∀ x ∈ S, ∃ r₀ > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
          ENNReal.ofReal (C⁻¹ * r ^ Q) ≤ ν (Metric.ball x r ∩ S) ∧
            ν (Metric.ball x r ∩ S) ≤ ENNReal.ofReal (C * r ^ Q) := by
  rfl

/-- A measure `μ : Measure Y` satisfies the *fiber-ball measure comparison* condition with respect
to `π : X → Y` if for every `r₀ > 0` and `x, x' : X` with `π x = π x'`, there exists `C > 0` such
that `μ (π '' Metric.ball x r) ≤ ENNReal.ofReal C * μ (π '' Metric.ball x' r)` for all
`r ∈ Set.Ioo (0 : ℝ) r₀`. -/
def HasFiberBallMeasureComparison {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace Y]
    (π : X → Y) (μ : Measure Y) : Prop :=
  ∀ r₀ > (0 : ℝ), ∀ x x' : X, π x = π x' →
    ∃ C > (0 : ℝ), ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
      μ (π '' Metric.ball x r) ≤ ENNReal.ofReal C * μ (π '' Metric.ball x' r)

/-- Definitional unfolding of `HasFiberBallMeasureComparison`. -/
theorem hasFiberBallMeasureComparison_def {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace Y]
    (π : X → Y) (μ : Measure Y) :
    HasFiberBallMeasureComparison π μ =
      (∀ r₀ > (0 : ℝ), ∀ x x' : X, π x = π x' →
        ∃ C > (0 : ℝ), ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
          μ (π '' Metric.ball x r) ≤ ENNReal.ofReal C * μ (π '' Metric.ball x' r)) := by
  rfl

/-- Logical characterization of `HasFiberBallMeasureComparison`. -/
@[simp, grind =]
theorem hasFiberBallMeasureComparison_iff {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace Y]
    {π : X → Y} {μ : Measure Y} :
    HasFiberBallMeasureComparison π μ ↔
      ∀ r₀ > (0 : ℝ), ∀ x x' : X, π x = π x' →
        ∃ C > (0 : ℝ), ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
          μ (π '' Metric.ball x r) ≤ ENNReal.ofReal C * μ (π '' Metric.ball x' r) := by
  rfl

/-- Bridge from global `MeasureTheory.IsAhlforsRegular` on a positive-diameter space (`0 < Q`) to
`IsLocallyAhlforsRegularOn Q Set.univ ν`. -/
theorem IsLocallyAhlforsRegularOn.of_isAhlforsRegular {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {Q : ℝ} (hQ : 0 < Q) {ν : Measure X} [MeasureTheory.IsAhlforsRegular Q ν]
    (hdiam : 0 < Metric.ediam (Set.univ : Set X)) :
    IsLocallyAhlforsRegularOn Q Set.univ ν := by
  have h := MeasureTheory.isAhlforsRegularWith_constants Q ν
  obtain ⟨r₀, hr₀_pos, hr₀_diam⟩ :
      ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < Metric.ediam (Set.univ : Set X) := by
    by_cases htop : Metric.ediam (Set.univ : Set X) = ⊤
    · exact ⟨1, one_pos, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hd_pos : 0 < (Metric.ediam (Set.univ : Set X)).toReal :=
        ENNReal.toReal_pos hdiam.ne' htop
      refine ⟨(Metric.ediam (Set.univ : Set X)).toReal / 2, half_pos hd_pos, ?_⟩
      nth_rw 2 [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (half_lt_self hd_pos)
  set C₁ : ℝ := (lowerAhlforsRegularConstant Q ν : ℝ)
  set C₂ : ℝ := (upperAhlforsRegularConstant Q ν : ℝ)
  have hC₁_pos : 0 < C₁ := NNReal.coe_pos.mpr h.left_pos
  have hC₂_pos : 0 < C₂ := NNReal.coe_pos.mpr h.right_pos
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (-Q) := Real.rpow_pos_of_pos two_pos (-Q)
  have hlow_pos : 0 < C₁ * (2 : ℝ) ^ (-Q) := mul_pos hC₁_pos h2pow_pos
  let C : ℝ := max C₂ (C₁ * (2 : ℝ) ^ (-Q))⁻¹
  have hC_pos : 0 < C := lt_of_lt_of_le hC₂_pos (le_max_left _ _)
  rw [isLocallyAhlforsRegularOn_iff]
  intro x _
  refine ⟨r₀, hr₀_pos, C, hC_pos, fun r hr ↦ ?_⟩
  rw [Set.inter_univ]
  have hr_pos : 0 < r := hr.1
  have hr_nonneg : 0 ≤ r := hr_pos.le
  have hrpow_nonneg : 0 ≤ r ^ Q := Real.rpow_nonneg hr_nonneg Q
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hr2_diam : ENNReal.ofReal (r / 2) < Metric.ediam (Set.univ : Set X) :=
    (ENNReal.ofReal_le_ofReal (half_lt_self hr_pos).le).trans_lt
      ((ENNReal.ofReal_le_ofReal hr.2.le).trans_lt hr₀_diam)
  have hsub : Metric.closedBall x (r / 2) ⊆ Metric.ball x r := fun y hy ↦ by
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    exact hy.trans_lt (half_lt_self hr_pos)
  have hlow_coe : ENNReal.ofReal (C₁ * (r / 2) ^ Q) =
      (lowerAhlforsRegularConstant Q ν : ℝ≥0∞) * ENNReal.ofReal (r / 2) ^ Q := by
    rw [ENNReal.ofReal_mul hC₁_pos.le, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg hr2_pos.le hQ.le]
  have hupp_coe : ENNReal.ofReal (C₂ * r ^ Q) =
      (upperAhlforsRegularConstant Q ν : ℝ≥0∞) * ENNReal.ofReal r ^ Q := by
    rw [ENNReal.ofReal_mul hC₂_pos.le, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg hr_nonneg hQ.le]
  have hr2_pow : (r / 2) ^ Q = (2 : ℝ) ^ (-Q) * r ^ Q := by
    rw [div_eq_mul_inv, Real.mul_rpow hr_nonneg (by positivity), Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, mul_comm]
  constructor
  · have hC_inv : C⁻¹ ≤ C₁ * (2 : ℝ) ^ (-Q) :=
      inv_le_of_inv_le₀ hlow_pos (le_max_right _ _)
    calc
      ENNReal.ofReal (C⁻¹ * r ^ Q)
        ≤ ENNReal.ofReal ((C₁ * (2 : ℝ) ^ (-Q)) * r ^ Q) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC_inv hrpow_nonneg)
      _ = ENNReal.ofReal (C₁ * (r / 2) ^ Q) := by rw [hr2_pow, mul_assoc]
      _ = (lowerAhlforsRegularConstant Q ν : ℝ≥0∞) * ENNReal.ofReal (r / 2) ^ Q := hlow_coe
      _ ≤ ν (Metric.closedBall x (r / 2)) := h.le_measure_closedBall x hr2_pos hr2_diam
      _ ≤ ν (Metric.ball x r) := measure_mono hsub
  · calc
      ν (Metric.ball x r) ≤ (upperAhlforsRegularConstant Q ν : ℝ≥0∞) * ENNReal.ofReal r ^ Q :=
        h.measure_ball_le x hr_pos
      _ = ENNReal.ofReal (C₂ * r ^ Q) := hupp_coe.symm
      _ ≤ ENNReal.ofReal (C * r ^ Q) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_nonneg)

/-- For any section `φ` of `π`, the preimage of `Metric.ball (φ y) r ∩ Set.range φ` under `φ`
coincides with the projection `π '' (Metric.ball (φ y) r ∩ Set.range φ)`. -/
theorem preimage_ball_inter_range_eq_image {X Y : Type*} [PseudoMetricSpace X] {π : X → Y}
    {φ : Y → X} (hφ : Function.LeftInverse π φ) (y : Y) (r : ℝ) :
    φ ⁻¹' (Metric.ball (φ y) r ∩ Set.range φ) = π '' (Metric.ball (φ y) r ∩ Set.range φ) := by
  ext y'
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
  constructor
  · rintro ⟨hy', _⟩
    exact ⟨φ y', ⟨hy', ⟨y', rfl⟩⟩, hφ y'⟩
  · rintro ⟨x, ⟨hx_ball, ⟨y'', rfl⟩⟩, rfl⟩
    rw [hφ y'']
    exact ⟨hx_ball, ⟨y'', rfl⟩⟩

/-- Pushforward measure identity on the intersection of a ball with an intrinsically Lipschitz
graph. -/
theorem map_measure_ball_inter_range {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {φ : Y → X} {L : ℝ}
    (hφ : IsIntrinsicallyLipschitz π φ L) (μ : Measure Y) (y : Y) (r : ℝ) :
    (Measure.map φ μ) (Metric.ball (φ y) r ∩ Set.range φ) =
      μ (π '' (Metric.ball (φ y) r ∩ Set.range φ)) := by
  have hmeas : MeasurableSet (Metric.ball (φ y) r ∩ Set.range φ) :=
    Metric.isOpen_ball.measurableSet.inter (hφ.isClosed_range hπ).measurableSet
  rw [Measure.map_apply (hφ.continuous hπ).measurable hmeas,
    preimage_ball_inter_range_eq_image hφ.leftInverse]

/-- Under an open quotient map `π : X → Y` and a measure `μ` on `Y` satisfying
`HasFiberBallMeasureComparison π μ`, if the graph of one intrinsically Lipschitz section `φ` is
locally `Q`-Ahlfors regular with respect to `Measure.map φ μ` (`0 < Q`), then the graph of every
intrinsically Lipschitz section `ψ` is locally `Q`-Ahlfors regular with respect to
`Measure.map ψ μ`. -/
theorem isLocallyAhlforsRegularOn_of_isIntrinsicallyLipschitz {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {μ : Measure Y}
    (hμ : HasFiberBallMeasureComparison π μ) {Q : ℝ} (hQ : 0 < Q)
    {φ : Y → X} {Lφ : ℝ} (hφ : IsIntrinsicallyLipschitz π φ Lφ)
    (hreg : IsLocallyAhlforsRegularOn Q (Set.range φ) (Measure.map φ μ))
    {ψ : Y → X} {Lψ : ℝ} (hψ : IsIntrinsicallyLipschitz π ψ Lψ) :
    IsLocallyAhlforsRegularOn Q (Set.range ψ) (Measure.map ψ μ) := by
  let L : ℝ := max Lφ Lψ
  have hL_ge : 1 ≤ L := hφ.one_le.trans (le_max_left Lφ Lψ)
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge
  have hφL : IsIntrinsicallyLipschitz π φ L := hφ.mono (le_max_left Lφ Lψ)
  have hψL : IsIntrinsicallyLipschitz π ψ L := hψ.mono (le_max_right Lφ Lψ)
  rw [isLocallyAhlforsRegularOn_iff] at hreg ⊢
  rintro x ⟨y, rfl⟩
  obtain ⟨r₀, hr₀_pos, c, hc_pos, hc_bounds⟩ := hreg (φ y) ⟨y, rfl⟩
  have hπ_eq : π (φ y) = π (ψ y) := by rw [hφ.leftInverse y, hψ.leftInverse y]
  rw [hasFiberBallMeasureComparison_iff] at hμ
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hμ (L * r₀) (mul_pos hL_pos hr₀_pos) (φ y) (ψ y) hπ_eq
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := hμ (L * r₀) (mul_pos hL_pos hr₀_pos) (ψ y) (φ y) hπ_eq.symm
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left C₁ C₂)
  have hC_symm : ∀ s ∈ Set.Ioo (0 : ℝ) (L * r₀),
      ENNReal.ofReal C⁻¹ * μ (π '' Metric.ball (φ y) s) ≤ μ (π '' Metric.ball (ψ y) s) ∧
        μ (π '' Metric.ball (ψ y) s) ≤ ENNReal.ofReal C * μ (π '' Metric.ball (φ y) s) := by
    intro s hs
    have h1 : μ (π '' Metric.ball (φ y) s) ≤ ENNReal.ofReal C * μ (π '' Metric.ball (ψ y) s) :=
      (hC₁ s hs).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left C₁ C₂)) _)
    have h2 : μ (π '' Metric.ball (ψ y) s) ≤ ENNReal.ofReal C * μ (π '' Metric.ball (φ y) s) :=
      (hC₂ s hs).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right C₁ C₂)) _)
    refine ⟨?_, h2⟩
    calc
      ENNReal.ofReal C⁻¹ * μ (π '' Metric.ball (φ y) s)
        ≤ ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C * μ (π '' Metric.ball (ψ y) s)) :=
          mul_le_mul_right h1 _
      _ = (ENNReal.ofReal C⁻¹ * ENNReal.ofReal C) * μ (π '' Metric.ball (ψ y) s) :=
          (mul_assoc _ _ _).symm
      _ = μ (π '' Metric.ball (ψ y) s) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le), inv_mul_cancel₀ hC_pos.ne',
            ENNReal.ofReal_one, one_mul]
  let C' : ℝ := c * C * L ^ Q
  have hLQ_pos : 0 < L ^ Q := zero_lt_one.trans_le (Real.one_le_rpow hL_ge hQ.le)
  have hC'_pos : 0 < C' := mul_pos (mul_pos hc_pos hC_pos) hLQ_pos
  refine ⟨r₀ / L, div_pos hr₀_pos hL_pos, C', hC'_pos, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr.1
  have hr_div_pos : 0 < r / L := div_pos hr_pos hL_pos
  have hr_div_le_r : r / L ≤ r := div_le_self hr_pos.le hL_ge
  have hr_lt_r₀ : r < r₀ := hr.2.trans_le (div_le_self hr₀_pos.le hL_ge)
  have hr₀_le : r₀ ≤ L * r₀ := le_mul_of_one_le_left hr₀_pos.le hL_ge
  have hr_div_mem : r / L ∈ Set.Ioo (0 : ℝ) r₀ := ⟨hr_div_pos, hr_div_le_r.trans_lt hr_lt_r₀⟩
  have hr_div_memL : r / L ∈ Set.Ioo (0 : ℝ) (L * r₀) :=
    ⟨hr_div_pos, (hr_div_le_r.trans_lt hr_lt_r₀).trans_le hr₀_le⟩
  have hr_memL : r ∈ Set.Ioo (0 : ℝ) (L * r₀) := ⟨hr_pos, hr_lt_r₀.trans_le hr₀_le⟩
  have hLr_mem : L * r ∈ Set.Ioo (0 : ℝ) r₀ :=
    ⟨mul_pos hL_pos hr_pos, (mul_lt_mul_of_pos_left hr.2 hL_pos).trans_eq
      (mul_div_cancel₀ r₀ hL_pos.ne')⟩
  have hψ_sub := image_ball_subset_image_ball_inter_range hψL ⟨y, rfl⟩ (r := r)
  have hφ_sub_div := image_ball_subset_image_ball_inter_range hφL ⟨y, rfl⟩ (r := r / L)
  have hφ_sub_mul := image_ball_subset_image_ball_inter_range hφL ⟨y, rfl⟩ (r := L * r)
  rw [mul_div_cancel_left₀ r hL_pos.ne'] at hφ_sub_mul
  constructor
  · have hdiv_pow : (r / L) ^ Q = r ^ Q * (L ^ Q)⁻¹ := by
      rw [div_eq_mul_inv, Real.mul_rpow hr_pos.le (inv_nonneg.mpr hL_pos.le),
        Real.inv_rpow hL_pos.le]
    have hlow_eq : C'⁻¹ * r ^ Q = C⁻¹ * (c⁻¹ * (r / L) ^ Q) := by
      dsimp [C']
      rw [hdiv_pow]
      simp only [mul_inv_rev]
      ring
    calc
      ENNReal.ofReal (C'⁻¹ * r ^ Q)
        = ENNReal.ofReal (C⁻¹ * (c⁻¹ * (r / L) ^ Q)) := by rw [hlow_eq]
      _ = ENNReal.ofReal C⁻¹ * ENNReal.ofReal (c⁻¹ * (r / L) ^ Q) :=
          ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le)
      _ ≤ ENNReal.ofReal C⁻¹ * (Measure.map φ μ) (Metric.ball (φ y) (r / L) ∩ Set.range φ) :=
          mul_le_mul_right (hc_bounds (r / L) hr_div_mem).1 _
      _ = ENNReal.ofReal C⁻¹ * μ (π '' (Metric.ball (φ y) (r / L) ∩ Set.range φ)) := by
          rw [map_measure_ball_inter_range hπ hφ μ y (r / L)]
      _ ≤ ENNReal.ofReal C⁻¹ * μ (π '' Metric.ball (φ y) (r / L)) :=
          mul_le_mul_right (measure_mono hφ_sub_div.2) _
      _ ≤ μ (π '' Metric.ball (ψ y) (r / L)) := (hC_symm (r / L) hr_div_memL).1
      _ ≤ μ (π '' (Metric.ball (ψ y) r ∩ Set.range ψ)) := measure_mono hψ_sub.1
      _ = (Measure.map ψ μ) (Metric.ball (ψ y) r ∩ Set.range ψ) :=
          (map_measure_ball_inter_range hπ hψ μ y r).symm
  · have hmul_pow : (L * r) ^ Q = L ^ Q * r ^ Q :=
      Real.mul_rpow hL_pos.le hr_pos.le
    have hupp_eq : C * (c * (L * r) ^ Q) = C' * r ^ Q := by
      dsimp [C']
      rw [hmul_pow]
      ring
    calc
      (Measure.map ψ μ) (Metric.ball (ψ y) r ∩ Set.range ψ)
        = μ (π '' (Metric.ball (ψ y) r ∩ Set.range ψ)) :=
          map_measure_ball_inter_range hπ hψ μ y r
      _ ≤ μ (π '' Metric.ball (ψ y) r) := measure_mono hψ_sub.2
      _ ≤ ENNReal.ofReal C * μ (π '' Metric.ball (φ y) r) := (hC_symm r hr_memL).2
      _ ≤ ENNReal.ofReal C * μ (π '' (Metric.ball (φ y) (L * r) ∩ Set.range φ)) :=
          mul_le_mul_right (measure_mono hφ_sub_mul.1) _
      _ = ENNReal.ofReal C * (Measure.map φ μ) (Metric.ball (φ y) (L * r) ∩ Set.range φ) := by
          rw [map_measure_ball_inter_range hπ hφ μ y (L * r)]
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (c * (L * r) ^ Q) :=
          mul_le_mul_right (hc_bounds (L * r) hLr_mem).2 _
      _ = ENNReal.ofReal (C * (c * (L * r) ^ Q)) := (ENNReal.ofReal_mul hC_pos.le).symm
      _ = ENNReal.ofReal (C' * r ^ Q) := by rw [hupp_eq]

end LocalAhlforsRegularity

/-! ### Part 2: Example `exaAhlfors1711` (Two-Sheet Unit Interval) -/

section TwoSheetExample

/-- The disjoint union of two copies of `[0, 1]` (`false` for the Euclidean sheet `I₀` and `true`
for the `1/2`-snowflake sheet `I₁`). -/
@[ext]
structure TwoSheetInterval where
  /-- Sheet selector (`false` = Euclidean sheet `I₀`, `true` = snowflake sheet `I₁`). -/
  sheet : Bool
  /-- Coordinate in `[0, 1]`. -/
  pt : Set.Icc (0 : ℝ) 1

/-- Explicit distance function on `TwoSheetInterval`: Euclidean `|x - y|` on sheet `false`,
snowflake `Real.sqrt |x - y|` on sheet `true`, and `1` between distinct sheets. -/
noncomputable def twoSheetDist (p q : TwoSheetInterval) : ℝ :=
  if p.sheet = q.sheet then
    if p.sheet then Real.sqrt |(p.pt : ℝ) - q.pt| else |(p.pt : ℝ) - q.pt|
  else 1

/-- Definitional unfolding of `twoSheetDist`. -/
theorem twoSheetDist_def (p q : TwoSheetInterval) :
    twoSheetDist p q =
      (if p.sheet = q.sheet then
        if p.sheet then Real.sqrt |(p.pt : ℝ) - q.pt| else |(p.pt : ℝ) - q.pt|
      else 1) := by
  rfl

/-- Evaluation of `twoSheetDist` on two points of sheet `false`. -/
@[simp]
theorem twoSheetDist_false_false (x y : Set.Icc (0 : ℝ) 1) :
    twoSheetDist ⟨false, x⟩ ⟨false, y⟩ = |(x : ℝ) - y| := by
  simp [twoSheetDist]

/-- Evaluation of `twoSheetDist` on two points of sheet `true`. -/
@[simp]
theorem twoSheetDist_true_true (x y : Set.Icc (0 : ℝ) 1) :
    twoSheetDist ⟨true, x⟩ ⟨true, y⟩ = Real.sqrt |(x : ℝ) - y| := by
  simp [twoSheetDist]

/-- Evaluation of `twoSheetDist` from sheet `false` to sheet `true`. -/
@[simp]
theorem twoSheetDist_false_true (x y : Set.Icc (0 : ℝ) 1) :
    twoSheetDist ⟨false, x⟩ ⟨true, y⟩ = 1 := by
  simp [twoSheetDist]

/-- Evaluation of `twoSheetDist` from sheet `true` to sheet `false`. -/
@[simp]
theorem twoSheetDist_true_false (x y : Set.Icc (0 : ℝ) 1) :
    twoSheetDist ⟨true, x⟩ ⟨false, y⟩ = 1 := by
  simp [twoSheetDist]

private lemma abs_sub_le_one_Icc (x y : Set.Icc (0 : ℝ) 1) : |(x : ℝ) - y| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨by linarith [x.2.1, x.2.2, y.2.1, y.2.2],
    by linarith [x.2.1, x.2.2, y.2.1, y.2.2]⟩

private lemma sqrt_abs_sub_le_one_Icc (x y : Set.Icc (0 : ℝ) 1) :
    Real.sqrt |(x : ℝ) - y| ≤ 1 :=
  Real.sqrt_le_one.mpr (abs_sub_le_one_Icc x y)

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

/-- Triangle inequality for `twoSheetDist`. -/
theorem twoSheetDist_triangle (p q r : TwoSheetInterval) :
    twoSheetDist p r ≤ twoSheetDist p q + twoSheetDist q r := by
  rcases p with ⟨sp, xp⟩
  rcases q with ⟨sq, xq⟩
  rcases r with ⟨sr, xr⟩
  cases sp <;> cases sq <;> cases sr <;> simp only [twoSheetDist_false_false,
    twoSheetDist_true_true, twoSheetDist_false_true, twoSheetDist_true_false]
  · exact abs_sub_le _ _ _
  · linarith [abs_nonneg ((xp : ℝ) - xq)]
  · linarith [abs_sub_le_one_Icc xp xr]
  · linarith [Real.sqrt_nonneg |(xq : ℝ) - xr|]
  · linarith [abs_nonneg ((xq : ℝ) - xr)]
  · linarith [sqrt_abs_sub_le_one_Icc xp xr]
  · linarith [Real.sqrt_nonneg |(xp : ℝ) - xq|]
  · exact (Real.sqrt_le_sqrt (abs_sub_le _ _ _)).trans
      (sqrt_add_le_sqrt_add_sqrt (abs_nonneg _) (abs_nonneg _))

/-- `MetricSpace` structure on `TwoSheetInterval` induced by `twoSheetDist`. -/
noncomputable instance instMetricSpaceTwoSheetInterval : MetricSpace TwoSheetInterval where
  dist := twoSheetDist
  dist_self p := by
    rcases p with ⟨s, x⟩
    cases s <;> simp
  dist_comm p q := by
    rcases p with ⟨sp, xp⟩
    rcases q with ⟨sq, xq⟩
    cases sp <;> cases sq <;> simp [abs_sub_comm]
  dist_triangle := twoSheetDist_triangle
  eq_of_dist_eq_zero {p q} h := by
    rcases p with ⟨sp, xp⟩
    rcases q with ⟨sq, xq⟩
    cases sp <;> cases sq
    · simp only [twoSheetDist_false_false, abs_eq_zero, sub_eq_zero] at h
      exact TwoSheetInterval.ext rfl (Subtype.ext h)
    · simp only [twoSheetDist_false_true, one_ne_zero] at h
    · simp only [twoSheetDist_true_false, one_ne_zero] at h
    · simp only [twoSheetDist_true_true, Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero,
        sub_eq_zero] at h
      exact TwoSheetInterval.ext rfl (Subtype.ext h)
  edist_dist _ _ := rfl

/-- Evaluation of `dist` on `TwoSheetInterval` in terms of `twoSheetDist`. -/
@[simp]
theorem twoSheetInterval_dist_eq (p q : TwoSheetInterval) : dist p q = twoSheetDist p q := by
  rfl

/-- Borel measurable space on `TwoSheetInterval`. -/
noncomputable instance instMeasurableSpaceTwoSheetInterval : MeasurableSpace TwoSheetInterval :=
  borel TwoSheetInterval

/-- `TwoSheetInterval` is a Borel space. -/
instance instBorelSpaceTwoSheetInterval : BorelSpace TwoSheetInterval :=
  ⟨rfl⟩

/-- Canonical projection `TwoSheetInterval → [0, 1]` forgetting the sheet index. -/
def twoSheetProj (p : TwoSheetInterval) : Set.Icc (0 : ℝ) 1 :=
  p.pt

/-- Definitional unfolding of `twoSheetProj`. -/
theorem twoSheetProj_def (p : TwoSheetInterval) : twoSheetProj p = p.pt := by
  rfl

/-- Evaluation of `twoSheetProj` on `⟨s, x⟩`. -/
@[simp]
theorem twoSheetProj_apply (s : Bool) (x : Set.Icc (0 : ℝ) 1) :
    twoSheetProj ⟨s, x⟩ = x := by
  rfl

/-- The projection `twoSheetProj : TwoSheetInterval → [0, 1]` is an open quotient map. -/
theorem twoSheetProj_isOpenQuotientMap : IsOpenQuotientMap twoSheetProj := by
  refine ⟨fun x ↦ ⟨⟨false, x⟩, by simp⟩, ?_, ?_⟩
  · rw [Metric.continuous_iff]
    intro p ε hε
    let δ : ℝ := min (min ε (Real.sqrt ε)) 1
    have hδ_pos : 0 < δ := lt_min (lt_min hε (Real.sqrt_pos.mpr hε)) zero_lt_one
    refine ⟨δ, hδ_pos, fun q hq ↦ ?_⟩
    rw [twoSheetInterval_dist_eq] at hq
    rcases p with ⟨sp, xp⟩
    rcases q with ⟨sq, xq⟩
    have hq1 : twoSheetDist ⟨sq, xq⟩ ⟨sp, xp⟩ < 1 := hq.trans_le (min_le_right _ _)
    cases sp <;> cases sq
    · rw [twoSheetDist_false_false] at hq
      exact hq.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · simp at hq1
    · simp at hq1
    · rw [twoSheetDist_true_true] at hq
      have hsq : Real.sqrt |(xq : ℝ) - xp| < Real.sqrt ε :=
        hq.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have habs : |(xq : ℝ) - xp| < ε := by
        nlinarith [Real.sq_sqrt (abs_nonneg ((xq : ℝ) - xp)), Real.sq_sqrt hε.le,
          Real.sqrt_nonneg |(xq : ℝ) - xp|]
      exact habs
  · intro U hU
    rw [Metric.isOpen_iff]
    rintro y ⟨p, hpU, rfl⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU p hpU
    let r' : ℝ := min r 1
    have hr'_pos : 0 < r' := lt_min hr_pos zero_lt_one
    rcases p with ⟨sp, xp⟩
    cases sp
    · refine ⟨r', hr'_pos, fun y' hy' ↦ ⟨⟨false, y'⟩, hr_sub ?_, by simp⟩⟩
      rw [Metric.mem_ball, twoSheetInterval_dist_eq, twoSheetDist_false_false]
      exact (Metric.mem_ball.mp hy').trans_le (min_le_left _ _)
    · refine ⟨r' ^ 2, sq_pos_of_pos hr'_pos, fun y' hy' ↦ ⟨⟨true, y'⟩, hr_sub ?_, by simp⟩⟩
      rw [Metric.mem_ball, twoSheetInterval_dist_eq, twoSheetDist_true_true]
      have hy'_lt : |(y' : ℝ) - xp| < r' ^ 2 := Metric.mem_ball.mp hy'
      exact ((Real.sqrt_lt' hr'_pos).mpr hy'_lt).trans_le (min_le_left _ _)

/-- The section into the Euclidean sheet `I₀`: `twoSheetSec₀ x = ⟨false, x⟩`. -/
def twoSheetSec₀ (x : Set.Icc (0 : ℝ) 1) : TwoSheetInterval :=
  ⟨false, x⟩

/-- Definitional unfolding of `twoSheetSec₀`. -/
theorem twoSheetSec₀_def (x : Set.Icc (0 : ℝ) 1) : twoSheetSec₀ x = ⟨false, x⟩ := by
  rfl

/-- Left-inverse property of `twoSheetProj` and `twoSheetSec₀`. -/
@[simp]
theorem twoSheetProj_twoSheetSec₀ (x : Set.Icc (0 : ℝ) 1) : twoSheetProj (twoSheetSec₀ x) = x := by
  rfl

/-- The section into the snowflake sheet `I₁`: `twoSheetSec₁ x = ⟨true, x⟩`. -/
def twoSheetSec₁ (x : Set.Icc (0 : ℝ) 1) : TwoSheetInterval :=
  ⟨true, x⟩

/-- Definitional unfolding of `twoSheetSec₁`. -/
theorem twoSheetSec₁_def (x : Set.Icc (0 : ℝ) 1) : twoSheetSec₁ x = ⟨true, x⟩ := by
  rfl

/-- Left-inverse property of `twoSheetProj` and `twoSheetSec₁`. -/
@[simp]
theorem twoSheetProj_twoSheetSec₁ (x : Set.Icc (0 : ℝ) 1) : twoSheetProj (twoSheetSec₁ x) = x := by
  rfl

/-- `twoSheetSec₀` is an intrinsically `1`-Lipschitz section of `twoSheetProj`. -/
theorem twoSheetSec₀_isIntrinsicallyLipschitz :
    IsIntrinsicallyLipschitz twoSheetProj twoSheetSec₀ 1 := by
  refine isIntrinsicallyLipschitz_iff.mpr ⟨twoSheetProj_twoSheetSec₀, le_rfl, fun y₁ y₂ ↦ ?_⟩
  rw [one_mul, le_infDist ⟨twoSheetSec₀ y₂, by simp⟩]
  rintro ⟨s, x⟩ hx
  rw [Set.mem_preimage, Set.mem_singleton_iff, twoSheetProj_apply] at hx
  subst hx
  rw [twoSheetSec₀_def, twoSheetSec₀_def, twoSheetInterval_dist_eq, twoSheetInterval_dist_eq]
  cases s
  · simp
  · simpa using abs_sub_le_one_Icc y₁ x

/-- `twoSheetSec₁` is an intrinsically `1`-Lipschitz section of `twoSheetProj`. -/
theorem twoSheetSec₁_isIntrinsicallyLipschitz :
    IsIntrinsicallyLipschitz twoSheetProj twoSheetSec₁ 1 := by
  refine isIntrinsicallyLipschitz_iff.mpr ⟨twoSheetProj_twoSheetSec₁, le_rfl, fun y₁ y₂ ↦ ?_⟩
  rw [one_mul, le_infDist ⟨twoSheetSec₁ y₂, by simp⟩]
  rintro ⟨s, x⟩ hx
  rw [Set.mem_preimage, Set.mem_singleton_iff, twoSheetProj_apply] at hx
  subst hx
  rw [twoSheetSec₁_def, twoSheetSec₁_def, twoSheetInterval_dist_eq, twoSheetInterval_dist_eq]
  cases s
  · simpa using sqrt_abs_sub_le_one_Icc y₁ x
  · simp

/-- Canonical Lebesgue measure on `[0, 1]`, defined via `Measure.comap Subtype.val volume`. -/
noncomputable def unitIntervalMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val volume

/-- Definitional unfolding of `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def :
    unitIntervalMeasure = Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume := by
  rfl

/-- For every measurable `s : Set ℝ`, `unitIntervalMeasure (Subtype.val ⁻¹' s)` equals
`volume (s ∩ Set.Icc 0 1)`. -/
theorem unitIntervalMeasure_preimage {s : Set ℝ} (hs : MeasurableSet s) :
    unitIntervalMeasure (Subtype.val ⁻¹' s) = volume (s ∩ Set.Icc 0 1) := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [unitIntervalMeasure_def, Measure.comap_apply Subtype.val Subtype.coe_injective
    (fun _ ht ↦ hemb.measurableSet_image' ht) volume (hs.preimage measurable_subtype_coe),
    Set.image_preimage_eq_inter_range, Subtype.range_coe]

private lemma unitIntervalMeasure_ball_bounds (x : Set.Icc (0 : ℝ) 1) {s : ℝ}
    (hs1 : s ≤ 1 / 2) :
    ENNReal.ofReal s ≤ unitIntervalMeasure (Metric.ball x s) ∧
      unitIntervalMeasure (Metric.ball x s) ≤ ENNReal.ofReal (2 * s) := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hmeas_ball :
      unitIntervalMeasure (Metric.ball x s) = volume (Subtype.val '' Metric.ball x s) := by
    rw [unitIntervalMeasure_def, Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ ht ↦ hemb.measurableSet_image' ht) volume Metric.isOpen_ball.measurableSet]
  have himg : Subtype.val '' Metric.ball x s = Metric.ball (x : ℝ) s ∩ Set.Icc 0 1 := by
    ext t
    simp only [Set.mem_image, Metric.mem_ball, Subtype.dist_eq, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun ⟨y, hy, hyt⟩ ↦ hyt ▸ ⟨hy, y.2⟩,
      fun ⟨ht_ball, ht_mem⟩ ↦ ⟨⟨t, ht_mem⟩, ht_ball, rfl⟩⟩
  rw [hmeas_ball, himg]
  refine ⟨?_, (measure_mono Set.inter_subset_left).trans_eq (Real.volume_ball (x : ℝ) s)⟩
  by_cases hx : (x : ℝ) ≤ 1 / 2
  · have hsub : Set.Ioo (x : ℝ) ((x : ℝ) + s) ⊆ Metric.ball (x : ℝ) s ∩ Set.Icc 0 1 := by
      intro t ht
      refine ⟨?_, x.2.1.trans ht.1.le, ht.2.le.trans (by linarith)⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2]
    calc
      ENNReal.ofReal s = volume (Set.Ioo (x : ℝ) ((x : ℝ) + s)) := by
        rw [Real.volume_Ioo, add_sub_cancel_left]
      _ ≤ volume (Metric.ball (x : ℝ) s ∩ Set.Icc 0 1) := measure_mono hsub
  · have hsub : Set.Ioo ((x : ℝ) - s) (x : ℝ) ⊆ Metric.ball (x : ℝ) s ∩ Set.Icc 0 1 := by
      intro t ht
      refine ⟨?_, (by linarith : (0 : ℝ) ≤ (x : ℝ) - s).trans ht.1.le, ht.2.le.trans x.2.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
      linarith [ht.1]
    calc
      ENNReal.ofReal s = volume (Set.Ioo ((x : ℝ) - s) (x : ℝ)) := by
        rw [Real.volume_Ioo, sub_sub_cancel]
      _ ≤ volume (Metric.ball (x : ℝ) s ∩ Set.Icc 0 1) := measure_mono hsub

private lemma map_twoSheetSec₀_ball (x : Set.Icc (0 : ℝ) 1) (r : ℝ) :
    (Measure.map twoSheetSec₀ unitIntervalMeasure)
        (Metric.ball (twoSheetSec₀ x) r ∩ Set.range twoSheetSec₀) =
      unitIntervalMeasure (Metric.ball x r) := by
  have hmeas : MeasurableSet (Metric.ball (twoSheetSec₀ x) r ∩ Set.range twoSheetSec₀) :=
    Metric.isOpen_ball.measurableSet.inter
      (twoSheetSec₀_isIntrinsicallyLipschitz.isClosed_range
        twoSheetProj_isOpenQuotientMap).measurableSet
  rw [Measure.map_apply
    (twoSheetSec₀_isIntrinsicallyLipschitz.continuous twoSheetProj_isOpenQuotientMap).measurable
    hmeas]
  congr 1
  ext y
  simp [twoSheetSec₀_def, Subtype.dist_eq, Real.dist_eq]

private lemma map_twoSheetSec₁_ball (x : Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) :
    (Measure.map twoSheetSec₁ unitIntervalMeasure)
        (Metric.ball (twoSheetSec₁ x) r ∩ Set.range twoSheetSec₁) =
      unitIntervalMeasure (Metric.ball x (r ^ 2)) := by
  have hmeas : MeasurableSet (Metric.ball (twoSheetSec₁ x) r ∩ Set.range twoSheetSec₁) :=
    Metric.isOpen_ball.measurableSet.inter
      (twoSheetSec₁_isIntrinsicallyLipschitz.isClosed_range
        twoSheetProj_isOpenQuotientMap).measurableSet
  rw [Measure.map_apply
    (twoSheetSec₁_isIntrinsicallyLipschitz.continuous twoSheetProj_isOpenQuotientMap).measurable
    hmeas]
  congr 1
  ext y
  simp [twoSheetSec₁_def, Subtype.dist_eq, Real.dist_eq, Real.sqrt_lt' hr]

/-- The Euclidean sheet `Set.range twoSheetSec₀` is locally `1`-Ahlfors regular with respect to
`Measure.map twoSheetSec₀ unitIntervalMeasure`. -/
theorem twoSheetSec₀_isLocallyAhlforsRegularOn :
    IsLocallyAhlforsRegularOn 1 (Set.range twoSheetSec₀)
      (Measure.map twoSheetSec₀ unitIntervalMeasure) := by
  rw [isLocallyAhlforsRegularOn_iff]
  rintro p ⟨x, rfl⟩
  refine ⟨1 / 2, one_half_pos, 2, two_pos, fun r hr ↦ ?_⟩
  have hr_half : r ≤ 1 / 2 := hr.2.le
  rw [map_twoSheetSec₀_ball, Real.rpow_one]
  obtain ⟨hlow, hupp⟩ := unitIntervalMeasure_ball_bounds x hr_half
  refine ⟨?_, hupp⟩
  exact (ENNReal.ofReal_le_ofReal (by linarith [hr.1])).trans hlow

/-- The snowflake sheet `Set.range twoSheetSec₁` is locally `2`-Ahlfors regular with respect to
`Measure.map twoSheetSec₁ unitIntervalMeasure`. -/
theorem twoSheetSec₁_isLocallyAhlforsRegularOn :
    IsLocallyAhlforsRegularOn 2 (Set.range twoSheetSec₁)
      (Measure.map twoSheetSec₁ unitIntervalMeasure) := by
  rw [isLocallyAhlforsRegularOn_iff]
  rintro p ⟨x, rfl⟩
  refine ⟨1 / 2, one_half_pos, 2, two_pos, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr.1
  have hr2_half : r ^ 2 ≤ 1 / 2 := by nlinarith [hr.2]
  rw [map_twoSheetSec₁_ball x hr_pos, Real.rpow_two]
  obtain ⟨hlow, hupp⟩ := unitIntervalMeasure_ball_bounds x hr2_half
  refine ⟨?_, hupp⟩
  exact (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg r])).trans hlow

/-- The snowflake sheet `Set.range twoSheetSec₁` is NOT locally `1`-Ahlfors regular with respect
to `Measure.map twoSheetSec₁ unitIntervalMeasure`. -/
theorem not_twoSheetSec₁_isLocallyAhlforsRegularOn_one :
    ¬ IsLocallyAhlforsRegularOn 1 (Set.range twoSheetSec₁)
        (Measure.map twoSheetSec₁ unitIntervalMeasure) := by
  intro hreg
  rw [isLocallyAhlforsRegularOn_iff] at hreg
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  obtain ⟨r₀, hr₀_pos, C, hC_pos, hbounds⟩ := hreg (twoSheetSec₁ x₀) ⟨x₀, rfl⟩
  let r : ℝ := min (min (r₀ / 2) (1 / 2)) (1 / (4 * C))
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hr₀_pos) one_half_pos) (by positivity)
  have hr_lt_r₀ : r < r₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₀_pos)
  have hr_half : r ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_small : r ≤ 1 / (4 * C) := min_le_right _ _
  have hr2_half : r ^ 2 ≤ 1 / 2 := by nlinarith
  have hlow := (hbounds r ⟨hr_pos, hr_lt_r₀⟩).1
  rw [map_twoSheetSec₁_ball x₀ hr_pos, Real.rpow_one] at hlow
  have hupp := (unitIntervalMeasure_ball_bounds x₀ hr2_half).2
  have hreal : C⁻¹ * r ≤ 2 * r ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlow.trans hupp)
  have hmul : 1 ≤ 2 * C * r := by
    have h1 : C⁻¹ ≤ 2 * r := by nlinarith
    have h2 : C * C⁻¹ ≤ C * (2 * r) := mul_le_mul_of_nonneg_left h1 hC_pos.le
    rw [mul_inv_cancel₀ hC_pos.ne'] at h2
    linarith
  have h4Cr : 4 * C * r ≤ 1 := by
    calc
      4 * C * r ≤ 4 * C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left hr_small (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  linarith

/-- `HasFiberBallMeasureComparison twoSheetProj unitIntervalMeasure` fails, demonstrating that the
fiber-ball measure comparison hypothesis in
`isLocallyAhlforsRegularOn_of_isIntrinsicallyLipschitz` cannot be dropped. -/
theorem not_hasFiberBallMeasureComparison_twoSheetProj :
    ¬ HasFiberBallMeasureComparison twoSheetProj unitIntervalMeasure := by
  intro hcomp
  have : BorelSpace (Set.Icc (0 : ℝ) 1) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).borelSpace IsInducing.subtypeVal
  exact not_twoSheetSec₁_isLocallyAhlforsRegularOn_one
    (isLocallyAhlforsRegularOn_of_isIntrinsicallyLipschitz twoSheetProj_isOpenQuotientMap hcomp
      one_pos twoSheetSec₀_isIntrinsicallyLipschitz twoSheetSec₀_isLocallyAhlforsRegularOn
      twoSheetSec₁_isIntrinsicallyLipschitz)

end TwoSheetExample

end Papers.arxiv_2205_02086
