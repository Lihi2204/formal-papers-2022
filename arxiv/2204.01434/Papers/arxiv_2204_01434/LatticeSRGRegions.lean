module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaffey, Alberto Padoan, "Circuit
   Model Reduction with Scaled Relative Graphs", arXiv:2204.01434 (v2),
   https://arxiv.org/abs/2204.01434. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01434.IncrementalPositivity
public import Papers.arxiv_2204_01434.ScaledRelativeGraphs

/-!
# Real-Diameter Disks, Crescents, and Sector-Bounded SRG Characterizations

Formalization of the input/output property SRG bridges (Section III-A / Section IV-A, Proposition 2
) and the real-diameter disk, open disk, crescent (lunule), Minkowski sum,
complex inversion, and nonlinear-resistor SRG geometry (Section II  and Section V
) of Thomas Chaffey and Alberto Padoan, *"Circuit Model Reduction with Scaled
Relative Graphs"* (`arXiv:2204.01434v2`):

- Direct equivalences between the input/output incremental properties of Section III-A
  (`HasIncrementalGainBound`, `IsOutputStrictlyIncrementallyPositive`,
  `IsInputStrictlyIncrementallyPositive`, `IsIncrementallyPositive`) and the Scaled Relative Graph
  (SRG) regions of Section IV-A (`gainDiskRegion`, `secantDiskRegion`, `coerciveHalfPlaneRegion`).
- Geometry of closed and open complex disks with real-axis diameter $[a, b]$ (`realDiamDisk`,
  `realDiamOpenDisk`), crescent (lunule) regions $D([0, r_{\mathrm{outer}}]) \setminus
  D^\circ([0, r_{\mathrm{inner}}])$ (`srgCrescent`), chord property, quadratic norm-real-part
  characterizations, Minkowski addition of real-diameter disks, complex inversion of positive
  real-diameter disks, and complex inversion of vertical strips into crescents.
- Equivalence between the Hilbert-space incremental sector bound $[\mu, \lambda]$
  (`SatisfiesHilbertSectorBound`) and containment of the operator SRG in `realDiamDisk μ lam`.

## Main declarations
- `srg_subset_gainDiskRegion_iff_hasIncrementalGainBound`,
  `srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive`,
  `srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive`,
  `srg_subset_coerciveHalfPlaneRegion_zero_iff_isIncrementallyPositive`
- `realDiamDisk`, `realDiamOpenDisk`, `srgCrescent`, `realDiamDisk_zero_left`,
  `realDiamDisk_neg_self`, `hasChordProperty_realDiamDisk`, `mem_realDiamDisk_iff_norm_sq`,
  `mem_realDiamOpenDisk_iff_norm_sq`, `re_mem_Icc_of_mem_realDiamDisk`,
  `realDiamDisk_add_realDiamDisk`, `realDiamDisk_sub_self`, `inv_mem_realDiamDisk_iff`,
  `inv_image_realDiamDisk`, `inv_mem_verticalStrip_iff_mem_srgCrescent`,
  `realDiamOpenDisk_self`, `srgCrescent_zero_left`, `srgCrescent_subset_realDiamDisk`,
  `srg_subset_realDiamDisk_iff_satisfiesHilbertSectorBound`

## Source correspondence
- Section III-A (Definition 1) & Section IV-A (Proposition 2, ):
  `srg_subset_gainDiskRegion_iff_hasIncrementalGainBound`,
  `srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive`,
  `srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive`,
  `srg_subset_coerciveHalfPlaneRegion_zero_iff_isIncrementallyPositive`.
- Section II (, eq. ) & Section V
  (, diagrams `SRG_derivation_1.pdf`, `SRG_derivation_A1.pdf`,
  `SRG_derivation_A2.pdf`, `SRG_derivation_final.pdf`): `realDiamDisk`, `realDiamOpenDisk`,
  `srgCrescent`, `srgCrescent_subset_realDiamDisk`, `realDiamDisk_add_realDiamDisk`,
  `inv_image_realDiamDisk`, `inv_mem_verticalStrip_iff_mem_srgCrescent`,
  `srg_subset_realDiamDisk_iff_satisfiesHilbertSectorBound`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2204_01434

open ComplexConjugate Set
open scoped InnerProductSpace Pointwise Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Direct Bridges Between Incremental Circuit Properties and SRG Regions -/

/-- For `0 ≤ lam`, the Scaled Relative Graph of `R : H → Set H` is contained in
`gainDiskRegion lam` if and only if `R` has incremental gain bound `lam`
(`HasIncrementalGainBound lam R`). -/
theorem srg_subset_gainDiskRegion_iff_hasIncrementalGainBound {lam : ℝ} (hlam : 0 ≤ lam)
    {R : H → Set H} :
    MonotoneOperator.srg R ⊆ gainDiskRegion lam ↔ HasIncrementalGainBound lam R :=
  srg_subset_gainDiskRegion_iff hlam
/-- For `0 ≤ γ`, the Scaled Relative Graph of `R : H → Set H` is contained in
`secantDiskRegion γ` if and only if `R` is $1/\gamma$-output strictly incrementally positive with
incremental secant gain `γ` (`IsOutputStrictlyIncrementallyPositive γ R`). -/
theorem srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive {γ : ℝ} (hγ : 0 ≤ γ)
    {R : H → Set H} :
    MonotoneOperator.srg R ⊆ secantDiskRegion γ ↔ IsOutputStrictlyIncrementallyPositive γ R :=
  srg_subset_secantDiskRegion_iff_of_nonneg hγ
/-- For any `μ : ℝ`, the Scaled Relative Graph of `R : H → Set H` is contained in
`coerciveHalfPlaneRegion μ` if and only if `R` is $\mu$-input strictly incrementally positive
(`IsInputStrictlyIncrementallyPositive μ R`). -/
theorem srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive (μ : ℝ)
    {R : H → Set H} :
    MonotoneOperator.srg R ⊆ coerciveHalfPlaneRegion μ ↔
      IsInputStrictlyIncrementallyPositive μ R :=
  srg_subset_coerciveHalfPlaneRegion_iff μ
/-- The Scaled Relative Graph of `R : H → Set H` is contained in the closed right half-plane
`coerciveHalfPlaneRegion 0` if and only if `R` is incrementally positive
(`IsIncrementallyPositive R`). -/
theorem srg_subset_coerciveHalfPlaneRegion_zero_iff_isIncrementallyPositive {R : H → Set H} :
    MonotoneOperator.srg R ⊆ coerciveHalfPlaneRegion 0 ↔ IsIncrementallyPositive R :=
  (srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive 0).trans
    isInputStrictlyIncrementallyPositive_zero_iff

/-! ### Real-Diameter Disks, Crescents, Minkowski Sums, and Complex Inversion Geometry -/

/-- Closed complex disk $D([a, b]) = \{z \in \mathbb{C} \mid |z - (a + b)/2| \le (b - a)/2\}$
whose intersection with the real axis is the diameter interval $[a, b]$. -/
noncomputable def realDiamDisk (a b : ℝ) : Set ℂ :=
  Metric.closedBall (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2)
/-- Definitional expansion of `realDiamDisk`. -/
theorem realDiamDisk_def (a b : ℝ) :
    realDiamDisk a b = Metric.closedBall (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2) := rfl
/-- Membership characterization for `realDiamDisk a b`. -/
@[simp, grind =] theorem mem_realDiamDisk_iff {a b : ℝ} {z : ℂ} :
    z ∈ realDiamDisk a b ↔ z ∈ Metric.closedBall (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2) := Iff.rfl
/-- Open complex disk $D^\circ([a, b]) = \{z \in \mathbb{C} \mid |z - (a + b)/2| < (b - a)/2\}$
with real-axis diameter $(a, b)$. -/
noncomputable def realDiamOpenDisk (a b : ℝ) : Set ℂ :=
  Metric.ball (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2)
/-- Definitional expansion of `realDiamOpenDisk`. -/
theorem realDiamOpenDisk_def (a b : ℝ) :
    realDiamOpenDisk a b = Metric.ball (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2) := rfl
/-- Membership characterization for `realDiamOpenDisk a b`. -/
@[simp, grind =] theorem mem_realDiamOpenDisk_iff {a b : ℝ} {z : ℂ} :
    z ∈ realDiamOpenDisk a b ↔ z ∈ Metric.ball (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2) := Iff.rfl
/-- When the diameter degenerates ($a = b$), the open disk `realDiamOpenDisk a a` is empty. -/
theorem realDiamOpenDisk_self (a : ℝ) : realDiamOpenDisk a a = ∅ := by
  rw [realDiamOpenDisk_def, sub_self, zero_div, Metric.ball_zero]
/-- Crescent (lunule) region $D([0, r_{\mathrm{outer}}]) \setminus D^\circ([0, r_{\mathrm{inner}}])$
bounded externally by the closed circle with real diameter $[0, r_{\mathrm{outer}}]$ and internally
by the open disk with real diameter $(0, r_{\mathrm{inner}})$. -/
noncomputable def srgCrescent (rInner rOuter : ℝ) : Set ℂ :=
  realDiamDisk 0 rOuter \ realDiamOpenDisk 0 rInner
/-- Definitional expansion of `srgCrescent`. -/
theorem srgCrescent_def (rInner rOuter : ℝ) :
    srgCrescent rInner rOuter = realDiamDisk 0 rOuter \ realDiamOpenDisk 0 rInner := rfl
/-- Membership characterization for `srgCrescent rInner rOuter`. -/
@[simp, grind =] theorem mem_srgCrescent_iff {rInner rOuter : ℝ} {z : ℂ} :
    z ∈ srgCrescent rInner rOuter ↔
      z ∈ realDiamDisk 0 rOuter ∧ z ∉ realDiamOpenDisk 0 rInner := Iff.rfl
/-- Every crescent `srgCrescent rInner rOuter` is contained in its outer disk
`realDiamDisk 0 rOuter`. -/
theorem srgCrescent_subset_realDiamDisk (rInner rOuter : ℝ) :
    srgCrescent rInner rOuter ⊆ realDiamDisk 0 rOuter := Set.sdiff_subset
/-- At $\mu = 0$, the inner open disk `realDiamOpenDisk 0 0` is empty, so `srgCrescent 0 rOuter`
degenerates to `realDiamDisk 0 rOuter`. -/
@[simp] theorem srgCrescent_zero_left (rOuter : ℝ) :
    srgCrescent 0 rOuter = realDiamDisk 0 rOuter := by
  rw [srgCrescent_def, realDiamOpenDisk_self]
  ext z; simp
/-- The real-diameter disk `realDiamDisk 0 γ` with diameter $[0, \gamma]$ is the closed ball
`Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2)`. -/
theorem realDiamDisk_zero_left_eq_closedBall (γ : ℝ) :
    realDiamDisk 0 γ = Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2) := by simp [realDiamDisk_def]
/-- Embedding `realDiamDisk 0 γ` into `OnePoint ℂ` yields `secantDiskRegion γ`. -/
theorem realDiamDisk_zero_left (γ : ℝ) :
    ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk 0 γ = secantDiskRegion γ := by
  rw [realDiamDisk_zero_left_eq_closedBall, secantDiskRegion_def]
/-- The symmetric real-diameter disk `realDiamDisk (-r) r` with diameter $[-r, r]$ is the
origin-centered closed ball `Metric.closedBall (0 : ℂ) r`. -/
theorem realDiamDisk_neg_self_eq_closedBall (r : ℝ) :
    realDiamDisk (-r) r = Metric.closedBall (0 : ℂ) r := by
  rw [realDiamDisk_def, neg_add_cancel, zero_div, Complex.ofReal_zero, sub_neg_eq_add,
    add_self_div_two]
/-- Embedding `realDiamDisk (-r) r` into `OnePoint ℂ` yields `gainDiskRegion r`. -/
theorem realDiamDisk_neg_self (r : ℝ) :
    ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk (-r) r = gainDiskRegion r := by
  rw [realDiamDisk_neg_self_eq_closedBall, gainDiskRegion_def]
/-- Every closed disk `realDiamDisk a b` with real-axis diameter $[a, b]$ satisfies the chord
property. -/
theorem hasChordProperty_realDiamDisk (a b : ℝ) : HasChordProperty (realDiamDisk a b) :=
  hasChordProperty_closedBall_ofReal ((a + b) / 2) ((b - a) / 2)
/-- Monotonicity of `realDiamDisk` under nested diameter intervals
$[a_2, b_2] \subseteq [a_1, b_1]$. -/
theorem realDiamDisk_subset_realDiamDisk {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    realDiamDisk a₂ b₂ ⊆ realDiamDisk a₁ b₁ := by
  intro z hz; rw [mem_realDiamDisk_iff, Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  have hcenter : ‖(((a₂ + b₂) / 2 : ℝ) : ℂ) - (((a₁ + b₁) / 2 : ℝ) : ℂ)‖ =
      |(a₂ + b₂ - (a₁ + b₁)) / 2| := by
    rw [← Complex.ofReal_sub, sub_div, Complex.norm_real, Real.norm_eq_abs]
  have habs : |(a₂ + b₂ - (a₁ + b₁)) / 2| ≤ ((a₂ - a₁) + (b₁ - b₂)) / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc ‖z - (((a₁ + b₁) / 2 : ℝ) : ℂ)‖
      = ‖(z - (((a₂ + b₂) / 2 : ℝ) : ℂ)) +
          ((((a₂ + b₂) / 2 : ℝ) : ℂ) - (((a₁ + b₁) / 2 : ℝ) : ℂ))‖ := by ring_nf
    _ ≤ ‖z - (((a₂ + b₂) / 2 : ℝ) : ℂ)‖ +
          ‖(((a₂ + b₂) / 2 : ℝ) : ℂ) - (((a₁ + b₁) / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ (b₂ - a₂) / 2 + ((a₂ - a₁) + (b₁ - b₂)) / 2 := by rw [hcenter]; linarith
    _ = (b₁ - a₁) / 2 := by ring
/-- Quadratic characterization of the closed real-diameter disk `realDiamDisk a b` for `a ≤ b`:
$z \in D([a, b])$ if and only if $|z|^2 - (a + b)\,\mathrm{Re}(z) + a b \le 0$. -/
theorem mem_realDiamDisk_iff_norm_sq {a b : ℝ} (hab : a ≤ b) {z : ℂ} :
    z ∈ realDiamDisk a b ↔ ‖z‖ ^ 2 - (a + b) * z.re + a * b ≤ 0 := by
  have hr : 0 ≤ (b - a) / 2 := by linarith
  rw [realDiamDisk_def, Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  have hident : (z.re - (a + b) / 2) * (z.re - (a + b) / 2) + z.im * z.im - ((b - a) / 2) ^ 2 =
      z.re * z.re + z.im * z.im - (a + b) * z.re + a * b := by ring
  constructor <;> intro h <;> linarith
/-- Quadratic characterization of the open real-diameter disk `realDiamOpenDisk a b` for `a < b`:
$z \in D^\circ([a, b])$ if and only if $|z|^2 - (a + b)\,\mathrm{Re}(z) + a b < 0$. -/
theorem mem_realDiamOpenDisk_iff_norm_sq {a b : ℝ} (hab : a < b) {z : ℂ} :
    z ∈ realDiamOpenDisk a b ↔ ‖z‖ ^ 2 - (a + b) * z.re + a * b < 0 := by
  have hr : 0 < (b - a) / 2 := by linarith
  have hsq : ‖z - (((a + b) / 2 : ℝ) : ℂ)‖ < (b - a) / 2 ↔
      ‖z - (((a + b) / 2 : ℝ) : ℂ)‖ ^ 2 < ((b - a) / 2) ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_pos hr]
  rw [realDiamOpenDisk_def, Metric.mem_ball, dist_eq_norm, hsq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  have hident : (z.re - (a + b) / 2) * (z.re - (a + b) / 2) + z.im * z.im - ((b - a) / 2) ^ 2 =
      z.re * z.re + z.im * z.im - (a + b) * z.re + a * b := by ring
  constructor <;> intro h <;> linarith
/-- For `a ≤ b`, every point `z ∈ realDiamDisk a b` has real part `z.re ∈ [a, b]`. -/
theorem re_mem_Icc_of_mem_realDiamDisk {a b : ℝ} (hab : a ≤ b) {z : ℂ}
    (hz : z ∈ realDiamDisk a b) : z.re ∈ Set.Icc a b := by
  rw [mem_realDiamDisk_iff_norm_sq hab, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hz
  have hprod : 0 ≤ (z.re - a) * (b - z.re) := by
    have hident : (z.re - a) * (b - z.re) =
        -(z.re * z.re + z.im * z.im - (a + b) * z.re + a * b) + z.im ^ 2 := by ring
    linarith [sq_nonneg z.im]
  have hsum : 0 ≤ (z.re - a) + (b - z.re) := by linarith
  exact ⟨by nlinarith [sq_nonneg (z.re - a)], by nlinarith [sq_nonneg (b - z.re)]⟩
/-- Pointwise negation reflects `realDiamDisk a b` to `realDiamDisk (-b) (-a)`. -/
theorem neg_realDiamDisk (a b : ℝ) : -realDiamDisk a b = realDiamDisk (-b) (-a) := by
  ext z; simp only [Set.mem_neg, mem_realDiamDisk_iff, Metric.mem_closedBall, dist_eq_norm]
  have hnorm : ‖-z - (((a + b) / 2 : ℝ) : ℂ)‖ = ‖z - (((-b + -a) / 2 : ℝ) : ℂ)‖ := by
    rw [show ((-b + -a) / 2 : ℝ) = -((a + b) / 2) by ring, Complex.ofReal_neg,
      show -z - (((a + b) / 2 : ℝ) : ℂ) = -(z - -(((a + b) / 2 : ℝ) : ℂ)) by ring, norm_neg]
  have hrad : (b - a) / 2 = (-a - -b) / 2 := by ring
  rw [hnorm, hrad]
/-- Minkowski sum of two closed real-diameter disks: for $a \le b$ and $c \le d$,
$D([a, b]) + D([c, d]) = D([a + c, b + d])$. -/
theorem realDiamDisk_add_realDiamDisk {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    realDiamDisk a b + realDiamDisk c d = realDiamDisk (a + c) (b + d) := by
  let c₁ : ℂ := (((a + b) / 2 : ℝ) : ℂ); let c₂ : ℂ := (((c + d) / 2 : ℝ) : ℂ)
  let r₁ : ℝ := (b - a) / 2; let r₂ : ℝ := (d - c) / 2
  have hr₁ : 0 ≤ r₁ := by dsimp [r₁]; linarith
  have hr₂ : 0 ≤ r₂ := by dsimp [r₂]; linarith
  have hc_sum : ((((a + c) + (b + d)) / 2 : ℝ) : ℂ) = c₁ + c₂ := by dsimp [c₁, c₂]; push_cast; ring
  have hr_sum : ((b + d) - (a + c)) / 2 = r₁ + r₂ := by dsimp [r₁, r₂]; ring
  refine Set.Subset.antisymm ?_ ?_
  · rintro w ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rw [mem_realDiamDisk_iff, Metric.mem_closedBall, dist_eq_norm] at hz₁ hz₂ ⊢
    rw [hc_sum, hr_sum]
    calc ‖(z₁ + z₂) - (c₁ + c₂)‖ = ‖(z₁ - c₁) + (z₂ - c₂)‖ := by ring_nf
      _ ≤ ‖z₁ - c₁‖ + ‖z₂ - c₂‖ := norm_add_le _ _
      _ ≤ r₁ + r₂ := add_le_add hz₁ hz₂
  · intro w hw
    rw [mem_realDiamDisk_iff, Metric.mem_closedBall, dist_eq_norm, hc_sum, hr_sum] at hw
    rcases eq_or_lt_of_le (add_nonneg hr₁ hr₂) with hr0 | hr_pos
    · have hr₁0 : r₁ = 0 := by linarith
      have hr₂0 : r₂ = 0 := by linarith
      have hw_eq : w = c₁ + c₂ := sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
      refine ⟨c₁, ?_, c₂, ?_, hw_eq.symm⟩ <;>
        · rw [mem_realDiamDisk_iff, Metric.mem_closedBall, dist_self]; linarith
    · let u : ℂ := w - (c₁ + c₂)
      let t₁ : ℝ := r₁ / (r₁ + r₂); let t₂ : ℝ := r₂ / (r₁ + r₂)
      have ht₁ : 0 ≤ t₁ := div_nonneg hr₁ hr_pos.le
      have ht₂ : 0 ≤ t₂ := div_nonneg hr₂ hr_pos.le
      refine ⟨c₁ + (t₁ : ℂ) * u, ?_, c₂ + (t₂ : ℂ) * u, ?_, ?_⟩
      · rw [mem_realDiamDisk_iff, Metric.mem_closedBall, dist_eq_norm]
        change ‖(c₁ + (t₁ : ℂ) * u) - c₁‖ ≤ r₁
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₁]
        calc t₁ * ‖u‖ ≤ t₁ * (r₁ + r₂) := mul_le_mul_of_nonneg_left hw ht₁
          _ = r₁ := div_mul_cancel₀ r₁ hr_pos.ne'
      · rw [mem_realDiamDisk_iff, Metric.mem_closedBall, dist_eq_norm]
        change ‖(c₂ + (t₂ : ℂ) * u) - c₂‖ ≤ r₂
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₂]
        calc t₂ * ‖u‖ ≤ t₂ * (r₁ + r₂) := mul_le_mul_of_nonneg_left hw ht₂
          _ = r₂ := div_mul_cancel₀ r₂ hr_pos.ne'
      · have htsum : (t₁ : ℂ) + (t₂ : ℂ) = 1 := by
          rw [← Complex.ofReal_add]; dsimp [t₁, t₂]
          rw [← add_div, div_self hr_pos.ne', Complex.ofReal_one]
        calc (c₁ + (t₁ : ℂ) * u) + (c₂ + (t₂ : ℂ) * u)
            = (c₁ + c₂) + ((t₁ : ℂ) + (t₂ : ℂ)) * u := by ring
          _ = (c₁ + c₂) + u := by rw [htsum, one_mul]
          _ = w := add_sub_cancel _ _
/-- Minkowski difference of the secant disk `realDiamDisk 0 γ` with itself ($0 \le \gamma$) equals
the origin-centered gain disk `Metric.closedBall (0 : ℂ) γ` of radius $\gamma$. -/
theorem realDiamDisk_sub_self {γ : ℝ} (hγ : 0 ≤ γ) :
    realDiamDisk 0 γ + (-realDiamDisk 0 γ) = Metric.closedBall (0 : ℂ) γ := by
  rw [neg_realDiamDisk, neg_zero, realDiamDisk_add_realDiamDisk hγ (neg_nonpos.mpr hγ),
    zero_add, add_zero, realDiamDisk_neg_self_eq_closedBall]
/-- For $0 < a \le b$, the origin `0 : ℂ` does not belong to `realDiamDisk a b`. -/
theorem zero_notMem_realDiamDisk {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (0 : ℂ) ∉ realDiamDisk a b := by
  rw [mem_realDiamDisk_iff_norm_sq hab]
  have hab_pos : 0 < a * b := mul_pos ha (ha.trans_le hab)
  simp only [norm_zero, Complex.zero_re, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, not_le]
  exact hab_pos
/-- Complex inversion characterization of a positive real-diameter disk: for $0 < a \le b$ and
$z \in \mathbb{C}$, $z \in D([b^{-1}, a^{-1}])$ if and only if $z \ne 0$ and
$z^{-1} \in D([a, b])$. -/
theorem inv_mem_realDiamDisk_iff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {z : ℂ} :
    z ∈ realDiamDisk b⁻¹ a⁻¹ ↔ z ≠ 0 ∧ z⁻¹ ∈ realDiamDisk a b := by
  have hb : 0 < b := ha.trans_le hab
  have hba_inv : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha hab
  rcases eq_or_ne z 0 with rfl | hz
  · simp [zero_notMem_realDiamDisk (inv_pos.mpr hb) hba_inv]
  · rw [mem_realDiamDisk_iff_norm_sq hba_inv, mem_realDiamDisk_iff_norm_sq hab]
    have hnorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hscale_pos : 0 < a * b / ‖z‖ ^ 2 := div_pos (mul_pos ha hb) hnorm_pos
    have hre_inv : (z⁻¹).re = z.re / ‖z‖ ^ 2 := by rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    have hnorm_inv : ‖z⁻¹‖ ^ 2 = (‖z‖ ^ 2)⁻¹ := by rw [norm_inv, inv_pow]
    have hident :
        (a * b / ‖z‖ ^ 2) * (‖z‖ ^ 2 - (b⁻¹ + a⁻¹) * z.re + b⁻¹ * a⁻¹) =
          ‖z⁻¹‖ ^ 2 - (a + b) * (z⁻¹).re + a * b := by
      rw [hre_inv, hnorm_inv]
      have ha_ne : a ≠ 0 := ha.ne'
      have hb_ne : b ≠ 0 := hb.ne'
      have hn_ne : ‖z‖ ^ 2 ≠ 0 := hnorm_pos.ne'
      field_simp [ha_ne, hb_ne, hn_ne]; ring
    rw [← hident]
    exact ⟨fun h ↦ ⟨hz, mul_nonpos_of_nonneg_of_nonpos hscale_pos.le h⟩,
      fun ⟨_, h⟩ ↦ nonpos_of_mul_nonpos_right h hscale_pos⟩
/-- Complex inversion maps the closed real-diameter disk $D([a, b])$ ($0 < a \le b$) onto
$D([b^{-1}, a^{-1}])$. -/
theorem inv_image_realDiamDisk {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Inv.inv '' realDiamDisk a b = realDiamDisk b⁻¹ a⁻¹ := by
  ext z; simp only [Set.mem_image, inv_mem_realDiamDisk_iff ha hab]
  refine ⟨?_, fun ⟨hz, hz_inv⟩ ↦ ⟨z⁻¹, hz_inv, inv_inv z⟩⟩
  rintro ⟨w, hw, rfl⟩
  have hw0 : w ≠ 0 := fun h ↦ zero_notMem_realDiamDisk ha hab (h ▸ hw)
  exact ⟨inv_ne_zero hw0, by simpa using hw⟩
/-- Complex inversion of a vertical strip into a crescent: for $0 < a \le b$ and $z \in \mathbb{C}$
with $z \ne 0$, $a \le \mathrm{Re}(z^{-1}) \le b$ if and only if
$z \in \mathrm{srgCrescent}\ b^{-1}\ a^{-1}$. -/
theorem inv_mem_verticalStrip_iff_mem_srgCrescent {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {z : ℂ} (hz : z ≠ 0) :
    (a ≤ (z⁻¹).re ∧ (z⁻¹).re ≤ b) ↔ z ∈ srgCrescent b⁻¹ a⁻¹ := by
  have hb : 0 < b := ha.trans_le hab
  have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha
  have hb_inv : 0 < b⁻¹ := inv_pos.mpr hb
  have hnorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hre_inv : (z⁻¹).re = z.re / ‖z‖ ^ 2 := by rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  rw [mem_srgCrescent_iff, mem_realDiamDisk_iff_norm_sq ha_inv.le,
    mem_realDiamOpenDisk_iff_norm_sq hb_inv, hre_inv]
  simp only [zero_add, zero_mul, add_zero, not_lt]
  have hleft : a ≤ z.re / ‖z‖ ^ 2 ↔ ‖z‖ ^ 2 - a⁻¹ * z.re ≤ 0 := by
    rw [le_div_iff₀ hnorm_pos, sub_nonpos, le_inv_mul_iff₀ ha]
  have hright : z.re / ‖z‖ ^ 2 ≤ b ↔ 0 ≤ ‖z‖ ^ 2 - b⁻¹ * z.re := by
    rw [div_le_iff₀ hnorm_pos, sub_nonneg, inv_mul_le_iff₀ hb]
  exact and_congr hleft hright

/-! ### Scaled Relative Graph of a Sector-Bounded Nonlinear Resistor -/

/-- For $0 \le \mu \le \lambda$, the Scaled Relative Graph of a relation `R : H → Set H` is
contained in the closed disk with real-axis diameter $[\mu, \lambda]$ if and only if `R` satisfies
the Hilbert-space incremental sector bound `SatisfiesHilbertSectorBound μ lam R`. -/
theorem srg_subset_realDiamDisk_iff_satisfiesHilbertSectorBound {μ lam : ℝ} (hμ : 0 ≤ μ)
    (hμlam : μ ≤ lam) {R : H → Set H} :
    MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ lam ↔
      SatisfiesHilbertSectorBound μ lam R := by
  rw [satisfiesHilbertSectorBound_iff_norm_sq_le]
  refine ⟨fun hsub u₁ u₂ y₁ y₂ hy₁ hy₂ ↦ ?_, fun hsec z hz ↦ ?_⟩
  · rcases eq_or_ne u₁ u₂ with rfl | hne
    · have hsv : MonotoneOperator.IsAtMostSingleValued R := by
        by_contra hnot
        have hinf := hsub (MonotoneOperator.infty_mem_srg_iff.mpr hnot); simp at hinf
      rw [MonotoneOperator.isAtMostSingleValued_iff.mp hsv u₁ hy₁ hy₂]; simp
    · have hmem := hsub
        (MonotoneOperator.coe_mem_srg_iff.mpr ⟨u₁, u₂, y₁, y₂, true, hy₁, hy₂, hne, rfl⟩)
      simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right] at hmem
      rw [mem_realDiamDisk_iff_norm_sq hμlam, MonotoneOperator.norm_srgPoint,
        MonotoneOperator.srgPoint_re y₁ y₂ hne true, real_inner_comm] at hmem
      have hdu : 0 < ‖u₁ - u₂‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
      have hscaled := mul_nonpos_of_nonneg_of_nonpos hdu.le hmem
      have hident : ‖u₁ - u₂‖ ^ 2 * ((‖y₁ - y₂‖ / ‖u₁ - u₂‖) ^ 2 -
          (μ + lam) * (⟪u₁ - u₂, y₁ - y₂⟫_ℝ / ‖u₁ - u₂‖ ^ 2) + μ * lam) =
          ‖y₁ - y₂‖ ^ 2 + μ * lam * ‖u₁ - u₂‖ ^ 2 - (μ + lam) * ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := by
        have hne_norm : ‖u₁ - u₂‖ ≠ 0 := (norm_sub_pos_iff.mpr hne).ne'
        field_simp [hne_norm]; ring
      linarith
  · have hR : SatisfiesHilbertSectorBound μ lam R :=
      satisfiesHilbertSectorBound_iff_norm_sq_le.mpr hsec
    induction z using OnePoint.rec with
    | infty =>
      exact False.elim ((MonotoneOperator.infty_mem_srg_iff.mp hz)
        (hR.hasIncrementalGainBound hμ hμlam).isAtMostSingleValued)
    | coe w =>
      obtain ⟨u₁, u₂, y₁, y₂, sgn, hy₁, hy₂, hne, rfl⟩ := MonotoneOperator.coe_mem_srg_iff.mp hz
      simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right]
      rw [mem_realDiamDisk_iff_norm_sq hμlam, MonotoneOperator.norm_srgPoint,
        MonotoneOperator.srgPoint_re y₁ y₂ hne sgn, real_inner_comm]
      have hdu : 0 < ‖u₁ - u₂‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
      have hbound := hsec hy₁ hy₂
      have hident : ‖u₁ - u₂‖ ^ 2 * ((‖y₁ - y₂‖ / ‖u₁ - u₂‖) ^ 2 -
          (μ + lam) * (⟪u₁ - u₂, y₁ - y₂⟫_ℝ / ‖u₁ - u₂‖ ^ 2) + μ * lam) =
          ‖y₁ - y₂‖ ^ 2 + μ * lam * ‖u₁ - u₂‖ ^ 2 - (μ + lam) * ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := by
        have hne_norm : ‖u₁ - u₂‖ ≠ 0 := (norm_sub_pos_iff.mpr hne).ne'
        field_simp [hne_norm]; ring
      exact nonpos_of_mul_nonpos_right (by linarith) hdu

end Papers.arxiv_2204_01434
