module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Zhigljavsky, Jack Noonan, "Covering
   of high-dimensional sets", arXiv:2211.02312, https://arxiv.org/abs/2211.02312. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02312.OptimalCovering
public import Papers.arxiv_2211_02312.QuantizationAndWeakCovering
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Chebyshev

/-!
# Maximum-Resolution $2^{d-1}$ Half-Cube Design and High-Dimensional Weak Covering

This module formalizes the high-dimensional half-cube design phenomenon in the "Covering of high
dimensional sets" section of Anatoly Zhigljavsky and Jack Noonan's article *Covering of
high-dimensional sets* (`arXiv:2211.02312`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_02312.symmUnitCube`,
  `Papers.arxiv_2211_02312.isCompact_symmUnitCube`,
  `Papers.arxiv_2211_02312.convex_symmUnitCube`,
  `Papers.arxiv_2211_02312.volume_symmUnitCube`:
  the symmetric $d$-dimensional cube $[-1, 1]^d \subset \mathbb{R}^d$, its compactness, convexity,
  and Lebesgue volume $2^d$.
* `Papers.arxiv_2211_02312.halfCubeSign`,
  `Papers.arxiv_2211_02312.halfCubePoint`,
  `Papers.arxiv_2211_02312.halfCubeEvenSigns`,
  `Papers.arxiv_2211_02312.halfCubeEvenDesign`,
  `Papers.arxiv_2211_02312.halfCubeEvenDesign_card`:
  the $2^{d-1}$-point even-parity fractional design concentrated at vertices
  $(\pm 1/2, \dots, \pm 1/2) \in [-1, 1]^d$.
* `Papers.arxiv_2211_02312.absDiffHalfSumSq`,
  `Papers.arxiv_2211_02312.designPointDist_halfCubeEvenDesign_sq`,
  `Papers.arxiv_2211_02312.coveringRadius_halfCubeEvenDesign`,
  `Papers.arxiv_2211_02312.halfCubeEvenDesign_ten_card`,
  `Papers.arxiv_2211_02312.coveringRadius_halfCubeEvenDesign_ten`,
  `Papers.arxiv_2211_02312.coveringRadius_halfCubeEvenDesign_ten_bounds`:
  the exact squared-distance formula to the half-cube design, exact covering radius
  $\mathrm{CR}(X_n) = \sqrt{d + 8} / 2$ for all $d \ge 1$, and the $d = 10$ benchmark
  ($n = 512$, $\mathrm{CR}(X_n) = \sqrt{18}/2 \in (2.1213, 2.1214)$).
* `Papers.arxiv_2211_02312.measurePreserving_toLp_symmUnitCube`,
  `Papers.arxiv_2211_02312.integral_absDiffHalfSumSq_sub_mean_sq`,
  `Papers.arxiv_2211_02312.tendsto_weakCoveringRadius_sq_div_atTop`,
  `Papers.arxiv_2211_02312.tendsto_weakCoveringRadius_div_coveringRadius_halfCubeEvenDesign`,
  `Papers.arxiv_2211_02312.abs_inv_sqrt_three_sub_approx`:
  product-measure identification on $[-1, 1]^d$, second-moment concentration of
  $\rho(U, X_n)^2 / d \to 1/12$, and Theorem 3.4 of Noonan–Zhigljavsky [22]:
  $r_{1-\gamma} / r_1 \to 1/\sqrt{3} \approx 0.577$ as $d \to \infty$ for every $\gamma \in (0, 1)$.

## Source correspondence

`covering_encyclop.tex`, compiled lines 313–320 ("Covering of high
dimensional sets"):
* Lines 313–315 ($2^{d-1}$ design on $(\pm 1/2, \dots, \pm 1/2)$ in $[-1, 1]^d$): `symmUnitCube`,
  `halfCubeEvenDesign`, `halfCubeEvenDesign_card`, `halfCubeEvenDesign_subset_symmUnitCube`.
* Lines 315–318 ($\mathrm{CR}(X_n) = \sqrt{d+8}/2$ and $d = 10$, $n = 512$,
  $\mathrm{CR} \simeq 2.1213$): `designPointDist_halfCubeEvenDesign_sq`,
  `coveringRadius_halfCubeEvenDesign`, `halfCubeEvenDesign_ten_card`,
  `coveringRadius_halfCubeEvenDesign_ten`, `coveringRadius_halfCubeEvenDesign_ten_bounds`.
* Lines 319–320 (Theorem 3.4 of Noonan–Zhigljavsky [22], $r_{1-\gamma}/r_1 \to 1/\sqrt{3} \approx
  0.577$ as $d \to \infty$): `tendsto_weakCoveringRadius_sq_div_atTop`,
  `tendsto_weakCoveringRadius_div_coveringRadius_halfCubeEvenDesign`,
  `abs_inv_sqrt_three_sub_approx`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2211_02312

/-! ### Symmetric cube `[-1, 1]^d` and the `2^(d-1)` even-parity design -/

section SymmCubeAndDesign

/-- The $d$-dimensional symmetric unit cube $[-1, 1]^d \subset \mathbb{R}^d$. -/
def symmUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `symmUnitCube`. -/
theorem symmUnitCube_def (d : ℕ) :
    symmUnitCube d = {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

/-- Membership characterization for `symmUnitCube`. -/
@[simp, grind =]
theorem mem_symmUnitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ symmUnitCube d ↔ ∀ i, -1 ≤ x i ∧ x i ≤ 1 := by
  rfl

private lemma symmUnitCube_eq_preimage_pi (d : ℕ) :
    symmUnitCube d =
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹'
        Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) := by
  ext x
  simp [symmUnitCube, Pi.le_def, forall_and]
  rfl

/-- The symmetric cube `symmUnitCube d` is compact for every dimension $d$. -/
theorem isCompact_symmUnitCube (d : ℕ) : IsCompact (symmUnitCube d) := by
  rw [symmUnitCube_eq_preimage_pi]
  exact (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The symmetric cube `symmUnitCube d` is measurable for every dimension $d$. -/
theorem measurableSet_symmUnitCube (d : ℕ) : MeasurableSet (symmUnitCube d) :=
  (isCompact_symmUnitCube d).isClosed.measurableSet

/-- The symmetric cube `symmUnitCube d` is convex for every dimension $d$. -/
theorem convex_symmUnitCube (d : ℕ) : Convex ℝ (symmUnitCube d) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (-1 : ℝ) 1 (hx i) (hy i) ha hb hab

/-- The symmetric cube `symmUnitCube d` is nonempty (containing the origin). -/
theorem symmUnitCube_nonempty (d : ℕ) : (symmUnitCube d).Nonempty :=
  ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- The Lebesgue volume of `symmUnitCube d` in $\mathbb{R}^d$ equals $2^d$. -/
theorem volume_symmUnitCube (d : ℕ) : volume (symmUnitCube d) = (2 : ℝ≥0∞) ^ d := by
  have hpre :
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' (symmUnitCube d) =
        Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp [symmUnitCube, Pi.le_def, forall_and]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_symmUnitCube d).nullMeasurableSet, hpre]
  change Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))
      (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1)) = (2 : ℝ≥0∞) ^ d
  rw [Measure.pi_pi]
  have hvol1 : volume (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_Icc]
    norm_num
  simp [hvol1]

/-- The real Lebesgue volume of `symmUnitCube d` equals $2^d$. -/
theorem volume_real_symmUnitCube (d : ℕ) : volume.real (symmUnitCube d) = (2 : ℝ) ^ d := by
  rw [Measure.real, volume_symmUnitCube, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- The symmetric cube `symmUnitCube d` has strictly positive volume. -/
theorem volume_symmUnitCube_pos (d : ℕ) : 0 < volume (symmUnitCube d) := by
  rw [volume_symmUnitCube]
  exact ENNReal.pow_pos (by norm_num) d

/-- The symmetric cube `symmUnitCube d` has finite volume. -/
theorem volume_symmUnitCube_ne_top (d : ℕ) : volume (symmUnitCube d) ≠ ⊤ :=
  (isCompact_symmUnitCube d).measure_lt_top.ne

/-- Coordinate value $\pm 1/2$ associated with a boolean sign bit. -/
noncomputable def halfCubeSign (b : Bool) : ℝ :=
  if b then 1 / 2 else -(1 / 2)

/-- Definitional unfolding of `halfCubeSign`. -/
theorem halfCubeSign_def (b : Bool) :
    halfCubeSign b = if b then 1 / 2 else -(1 / 2) := by
  rfl

/-- Evaluation of `halfCubeSign` at `true`. -/
@[grind =]
theorem halfCubeSign_true : halfCubeSign true = 1 / 2 := by
  rfl

/-- Evaluation of `halfCubeSign` at `false`. -/
@[grind =]
theorem halfCubeSign_false : halfCubeSign false = -(1 / 2) := by
  rfl

/-- Every coordinate `halfCubeSign b` has absolute value $1/2$. -/
theorem abs_halfCubeSign (b : Bool) : |halfCubeSign b| = 1 / 2 := by
  rw [halfCubeSign_def]
  cases b <;> norm_num

/-- Every coordinate `halfCubeSign b` lies in $[-1, 1]$. -/
theorem halfCubeSign_mem_Icc (b : Bool) : halfCubeSign b ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [halfCubeSign_def]
  cases b <;> constructor <;> norm_num

/-- The map `halfCubeSign` is injective. -/
theorem halfCubeSign_injective : Function.Injective halfCubeSign := by
  intro b₁ b₂ h
  rw [halfCubeSign_def, halfCubeSign_def] at h
  cases b₁ <;> cases b₂ <;> simp_all <;> norm_num at h

/-- Point $(\pm 1/2, \dots, \pm 1/2) \in \mathbb{R}^d$ determined by sign bits `s : Fin d → Bool`.
-/
noncomputable def halfCubePoint {d : ℕ} (s : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ halfCubeSign (s i))

/-- Definitional unfolding of `halfCubePoint`. -/
theorem halfCubePoint_def {d : ℕ} (s : Fin d → Bool) :
    halfCubePoint s = WithLp.toLp 2 (fun i ↦ halfCubeSign (s i)) := by
  rfl

/-- Coordinate evaluation of `halfCubePoint`. -/
@[simp, grind =]
theorem halfCubePoint_apply {d : ℕ} (s : Fin d → Bool) (i : Fin d) :
    halfCubePoint s i = halfCubeSign (s i) := by
  rfl

/-- Distinct sign vectors yield distinct points `halfCubePoint`. -/
theorem halfCubePoint_injective {d : ℕ} : Function.Injective (halfCubePoint (d := d)) := by
  intro s₁ s₂ h
  ext i
  have hi : halfCubePoint s₁ i = halfCubePoint s₂ i := congrArg (fun x ↦ x i) h
  exact halfCubeSign_injective hi

/-- The set of sign vectors `s : Fin d → Bool` with even parity (product of $\pm 1$ signs equal to
$1$). -/
def halfCubeEvenSigns (d : ℕ) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun s ↦ (∏ i : Fin d, if s i then (1 : ℤ) else -1) = 1

/-- Definitional unfolding of `halfCubeEvenSigns`. -/
theorem halfCubeEvenSigns_def (d : ℕ) :
    halfCubeEvenSigns d =
      Finset.univ.filter fun s ↦ (∏ i : Fin d, if s i then (1 : ℤ) else -1) = 1 := by
  rfl

/-- Membership characterization for `halfCubeEvenSigns`. -/
@[simp, grind =]
theorem mem_halfCubeEvenSigns {d : ℕ} {s : Fin d → Bool} :
    s ∈ halfCubeEvenSigns d ↔ (∏ i : Fin d, if s i then (1 : ℤ) else -1) = 1 := by
  simp [halfCubeEvenSigns]

/-- The $2^{d-1}$-point maximum-resolution half-cube design in $[-1, 1]^d$, consisting of all
points $(\pm 1/2, \dots, \pm 1/2)$ whose coordinate signs have product $1$. -/
noncomputable def halfCubeEvenDesign (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (halfCubeEvenSigns d).image halfCubePoint

/-- Definitional unfolding of `halfCubeEvenDesign`. -/
theorem halfCubeEvenDesign_def (d : ℕ) :
    halfCubeEvenDesign d = (halfCubeEvenSigns d).image halfCubePoint := by
  rfl

/-- Membership characterization for `halfCubeEvenDesign`. -/
@[simp, grind =]
theorem mem_halfCubeEvenDesign {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ halfCubeEvenDesign d ↔
      ∃ s : Fin d → Bool,
        (∏ i : Fin d, if s i then (1 : ℤ) else -1) = 1 ∧ halfCubePoint s = x := by
  simp [halfCubeEvenDesign]

private def signParity {d : ℕ} (s : Fin d → Bool) : ℤ :=
  ∏ i : Fin d, if s i then (1 : ℤ) else -1

private lemma signParity_eq_one_or_neg_one {d : ℕ} (s : Fin d → Bool) :
    signParity s = 1 ∨ signParity s = -1 := by
  unfold signParity
  refine Finset.prod_induction _ (fun z ↦ z = 1 ∨ z = -1) ?_ (Or.inl rfl) ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · intro i _
    cases s i <;> simp

private lemma signParity_update_not {d : ℕ} (s : Fin d → Bool) (i₀ : Fin d) :
    signParity (Function.update s i₀ (!s i₀)) = -signParity s := by
  unfold signParity
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hprod :
      ∏ i ∈ Finset.univ.erase i₀,
          (if Function.update s i₀ (!s i₀) i then (1 : ℤ) else -1) =
        ∏ i ∈ Finset.univ.erase i₀, (if s i then (1 : ℤ) else -1) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod, Function.update_self]
  cases s i₀ <;> simp

/-- For every dimension $d \ge 1$, `halfCubeEvenDesign d` has cardinality $2^{d-1}$. -/
theorem halfCubeEvenDesign_card {d : ℕ} (hd : 0 < d) :
    (halfCubeEvenDesign d).card = 2 ^ (d - 1) := by
  rw [halfCubeEvenDesign, Finset.card_image_of_injective _ halfCubePoint_injective]
  let i₀ : Fin d := ⟨0, hd⟩
  let flip0 : (Fin d → Bool) → (Fin d → Bool) := fun s ↦ Function.update s i₀ (!s i₀)
  have hflip_inv : ∀ s, flip0 (flip0 s) = s := by
    intro s
    ext i
    by_cases hi : i = i₀
    · subst hi; simp [flip0]
    · simp [flip0, hi]
  have hflip_mem : ∀ s, flip0 s ∈ halfCubeEvenSigns d ↔ s ∉ halfCubeEvenSigns d := by
    intro s
    simp only [mem_halfCubeEvenSigns]
    change signParity (flip0 s) = 1 ↔ signParity s ≠ 1
    rw [signParity_update_not]
    rcases signParity_eq_one_or_neg_one s with hs | hs <;> simp [hs]
  have hcard_compl :
      (halfCubeEvenSigns d).card = (Finset.univ \ halfCubeEvenSigns d).card := by
    refine Finset.card_bij (fun s _ ↦ flip0 s) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hmem
      exact (hflip_mem s).mp hmem hs
    · intro s₁ _ s₂ _ h
      have := congrArg flip0 h
      rwa [hflip_inv, hflip_inv] at this
    · intro t ht
      rw [Finset.mem_sdiff] at ht
      exact ⟨flip0 t, (hflip_mem t).mpr ht.2, hflip_inv t⟩
  have hsum : (halfCubeEvenSigns d).card + (Finset.univ \ halfCubeEvenSigns d).card = 2 ^ d := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hmul : 2 * (halfCubeEvenSigns d).card = 2 * 2 ^ (d - 1) := by
    have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    calc
      2 * (halfCubeEvenSigns d).card
          = (halfCubeEvenSigns d).card + (Finset.univ \ halfCubeEvenSigns d).card := by omega
      _ = 2 ^ d := hsum
      _ = 2 * 2 ^ (d - 1) := by rw [hd1, pow_succ', Nat.add_sub_cancel]
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul

/-- For every dimension $d$, `halfCubeEvenDesign d` is nonempty (containing $(1/2, \dots, 1/2)$). -/
theorem halfCubeEvenDesign_nonempty (d : ℕ) : (halfCubeEvenDesign d).Nonempty :=
  ⟨halfCubePoint (fun _ ↦ true), mem_halfCubeEvenDesign.mpr ⟨fun _ ↦ true, by simp, rfl⟩⟩

/-- Every point of `halfCubeEvenDesign d` lies in the symmetric cube `symmUnitCube d`. -/
theorem halfCubeEvenDesign_subset_symmUnitCube (d : ℕ) :
    (halfCubeEvenDesign d : Set (EuclideanSpace ℝ (Fin d))) ⊆ symmUnitCube d := by
  intro x hx
  obtain ⟨s, _, rfl⟩ := mem_halfCubeEvenDesign.mp (Finset.mem_coe.mp hx)
  intro i
  exact halfCubeSign_mem_Icc (s i)

end SymmCubeAndDesign

/-! ### Exact distance formula, covering radius, and `d = 10` benchmark -/

section DistanceAndCoveringRadius

/-- The baseline sum of squares $\sum_{i=1}^d (|y_i| - 1/2)^2$ from $y \in \mathbb{R}^d$ to the
nearest unconstrained vertex $(\pm 1/2, \dots, \pm 1/2)$. -/
noncomputable def absDiffHalfSumSq {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (|y i| - 1 / 2) ^ 2

/-- Definitional unfolding of `absDiffHalfSumSq`. -/
theorem absDiffHalfSumSq_def {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    absDiffHalfSumSq y = ∑ i : Fin d, (|y i| - 1 / 2) ^ 2 := by
  rfl

/-- `absDiffHalfSumSq y` is always nonnegative. -/
theorem absDiffHalfSumSq_nonneg {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ absDiffHalfSumSq y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `absDiffHalfSumSq` is continuous on $\mathbb{R}^d$. -/
@[continuity, fun_prop]
theorem continuous_absDiffHalfSumSq (d : ℕ) :
    Continuous (absDiffHalfSumSq (d := d)) := by
  rw [show (absDiffHalfSumSq (d := d)) = fun y ↦ ∑ i : Fin d, (|y i| - 1 / 2) ^ 2 from
    funext absDiffHalfSumSq_def]
  exact continuous_finsetSum _ fun i _ ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).abs.sub continuous_const).pow 2

/-- On `symmUnitCube d`, `absDiffHalfSumSq y` is bounded above by $d / 4$. -/
theorem absDiffHalfSumSq_le_div_four {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ symmUnitCube d) :
    absDiffHalfSumSq y ≤ (d : ℝ) / 4 := by
  have hterm : ∀ i : Fin d, (|y i| - 1 / 2) ^ 2 ≤ (1 / 4 : ℝ) := by
    intro i
    have hi : |y i| ≤ 1 := abs_le.mpr (hy i)
    have hi0 : 0 ≤ |y i| := abs_nonneg _
    nlinarith
  calc
    absDiffHalfSumSq y ≤ ∑ _i : Fin d, (1 / 4 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (d : ℝ) / 4 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring

private lemma sq_sub_halfCubeSign_eq (r : ℝ) (b : Bool) :
    (r - halfCubeSign b) ^ 2 =
      (|r| - 1 / 2) ^ 2 + if b = decide (0 ≤ r) then 0 else 2 * |r| := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
    cases b
    · simp [hr, halfCubeSign]
      ring
    · simp [hr, halfCubeSign]
  · have hr_neg : r < 0 := not_le.mp hr
    rw [abs_of_neg hr_neg]
    cases b
    · simp [hr, halfCubeSign]
      ring
    · simp [hr, halfCubeSign]
      ring

private lemma dist_sq_halfCubePoint_eq {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (s : Fin d → Bool) :
    dist y (halfCubePoint s) ^ 2 =
      absDiffHalfSumSq y + ∑ i : Fin d, (if s i = decide (0 ≤ y i) then 0 else 2 * |y i|) := by
  rw [EuclideanSpace.dist_sq_eq]
  have hterm : ∀ i : Fin d,
      dist (y i) (halfCubePoint s i) ^ 2 =
        (|y i| - 1 / 2) ^ 2 + if s i = decide (0 ≤ y i) then 0 else 2 * |y i| := by
    intro i
    rw [Real.dist_eq, sq_abs, halfCubePoint_apply, sq_sub_halfCubeSign_eq]
  simp_rw [hterm, Finset.sum_add_distrib, absDiffHalfSumSq]

private lemma designPointDist_sq_eq_of_bounds {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {x : 𝒳} {X_n : Finset 𝒳} (hX : X_n.Nonempty) {v : ℝ} (hv : 0 ≤ v)
    (hlb : ∀ p ∈ X_n, v ≤ dist x p ^ 2) (hatt : ∃ p ∈ X_n, dist x p ^ 2 = v) :
    designPointDist x X_n ^ 2 = v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hdist⟩ := hatt
    have hle := designPointDist_le_dist_of_mem (x := x) hp
    calc
      designPointDist x X_n ^ 2 ≤ dist x p ^ 2 :=
        pow_le_pow_left₀ (designPointDist_nonneg x X_n) hle 2
      _ = v := hdist
  · have hsqrt_le : Real.sqrt v ≤ designPointDist x X_n := by
      refine (le_designPointDist_iff hX).mpr fun p hp ↦ ?_
      exact (Real.sqrt_le_sqrt (hlb p hp)).trans_eq (Real.sqrt_sq dist_nonneg)
    calc
      v = Real.sqrt v ^ 2 := (Real.sq_sqrt hv).symm
      _ ≤ designPointDist x X_n ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg v) hsqrt_le 2

/-- Exact squared distance from any point $y \in \mathbb{R}^d$ ($d \ge 1$) to
`halfCubeEvenDesign d`: if the coordinatewise sign vector $s_y(i) = \mathbf{1}_{y_i \ge 0}$ has
even parity, the squared distance equals `absDiffHalfSumSq y`; otherwise it incurs the minimal
sign-flip penalty $2 \min_i |y_i|$. -/
theorem designPointDist_halfCubeEvenDesign_sq {d : ℕ} (hd : 0 < d)
    (y : EuclideanSpace ℝ (Fin d)) :
    designPointDist y (halfCubeEvenDesign d) ^ 2 =
      if (∏ i : Fin d, if decide (0 ≤ y i) then (1 : ℤ) else -1) = 1 then
        absDiffHalfSumSq y
      else
        absDiffHalfSumSq y +
          2 * (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ |y i|) := by
  let s_y : Fin d → Bool := fun i ↦ decide (0 ≤ y i)
  let hne_fin : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hne_fin (fun i ↦ |y i|)
  by_cases heven : (∏ i : Fin d, if s_y i then (1 : ℤ) else -1) = 1
  · simp only [s_y] at heven
    simp only [heven, ↓reduceIte]
    refine designPointDist_sq_eq_of_bounds (halfCubeEvenDesign_nonempty d)
      (absDiffHalfSumSq_nonneg y) ?_ ?_
    · intro p hp
      obtain ⟨s, _, rfl⟩ := mem_halfCubeEvenDesign.mp hp
      rw [dist_sq_halfCubePoint_eq]
      have hpen : 0 ≤ ∑ i : Fin d, (if s i = s_y i then (0 : ℝ) else 2 * |y i|) := by
        refine Finset.sum_nonneg fun i _ ↦ ?_
        split_ifs
        · exact le_rfl
        · positivity
      linarith
    · refine ⟨halfCubePoint s_y, mem_halfCubeEvenDesign.mpr ⟨s_y, heven, rfl⟩, ?_⟩
      rw [dist_sq_halfCubePoint_eq]
      simp [s_y]
  · simp only [s_y] at heven
    simp only [heven, ↓reduceIte]
    have hm_nn : 0 ≤ m := Finset.le_inf' hne_fin _ fun i _ ↦ abs_nonneg (y i)
    refine designPointDist_sq_eq_of_bounds (halfCubeEvenDesign_nonempty d)
      (add_nonneg (absDiffHalfSumSq_nonneg y) (by positivity)) ?_ ?_
    · intro p hp
      obtain ⟨s, hs, rfl⟩ := mem_halfCubeEvenDesign.mp hp
      rw [dist_sq_halfCubePoint_eq]
      have hne_s : s ≠ s_y := by
        intro heq
        subst heq
        exact heven hs
      obtain ⟨j, hj⟩ : ∃ j : Fin d, s j ≠ s_y j := by
        by_contra hall
        apply hne_s
        ext i
        by_contra hi
        exact hall ⟨i, hi⟩
      have hterm_le :
          2 * m ≤ ∑ i : Fin d, (if s i = s_y i then (0 : ℝ) else 2 * |y i|) := by
        have hm_le : m ≤ |y j| := Finset.inf'_le (fun i ↦ |y i|) (Finset.mem_univ j)
        have hsingle :
            (if s j = s_y j then (0 : ℝ) else 2 * |y j|) ≤
              ∑ i : Fin d, (if s i = s_y i then (0 : ℝ) else 2 * |y i|) :=
          Finset.single_le_sum (f := fun i ↦ if s i = s_y i then (0 : ℝ) else 2 * |y i|)
            (fun i _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j)
        simp only [hj, ↓reduceIte] at hsingle
        linarith
      linarith
    · obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_mem_eq_inf' hne_fin (fun i ↦ |y i|)
      let s₀ : Fin d → Bool := Function.update s_y i₀ (!s_y i₀)
      have hs₀_even : (∏ i : Fin d, if s₀ i then (1 : ℤ) else -1) = 1 := by
        change signParity s₀ = 1
        rw [show s₀ = Function.update s_y i₀ (!s_y i₀) from rfl, signParity_update_not]
        rcases signParity_eq_one_or_neg_one s_y with h1 | h1
        · exact absurd h1 heven
        · rw [h1]; norm_num
      refine ⟨halfCubePoint s₀, mem_halfCubeEvenDesign.mpr ⟨s₀, hs₀_even, rfl⟩, ?_⟩
      rw [dist_sq_halfCubePoint_eq]
      have hsum_eq :
          ∑ i : Fin d, (if s₀ i = s_y i then (0 : ℝ) else 2 * |y i|) = 2 * m := by
        rw [Finset.sum_eq_single i₀]
        · have hne₀ : s₀ i₀ ≠ s_y i₀ := by simp [s₀]
          simp only [hne₀, ↓reduceIte]
          dsimp [m]
          rw [hi₀]
        · intro i _ hi
          have heq : s₀ i = s_y i := Function.update_of_ne hi _ s_y
          simp only [heq, ↓reduceIte]
        · intro hi₀_mem
          exact absurd (Finset.mem_univ i₀) hi₀_mem
      exact congrArg (absDiffHalfSumSq y + ·) hsum_eq

/-- Even-parity case of `designPointDist_halfCubeEvenDesign_sq`. -/
theorem designPointDist_halfCubeEvenDesign_sq_of_even {d : ℕ} (hd : 0 < d)
    {y : EuclideanSpace ℝ (Fin d)}
    (heven : (∏ i : Fin d, if decide (0 ≤ y i) then (1 : ℤ) else -1) = 1) :
    designPointDist y (halfCubeEvenDesign d) ^ 2 = absDiffHalfSumSq y := by
  rw [designPointDist_halfCubeEvenDesign_sq hd y]
  simp only [heven, ↓reduceIte]

/-- Odd-parity case of `designPointDist_halfCubeEvenDesign_sq`. -/
theorem designPointDist_halfCubeEvenDesign_sq_of_odd {d : ℕ} (hd : 0 < d)
    {y : EuclideanSpace ℝ (Fin d)}
    (hodd : (∏ i : Fin d, if decide (0 ≤ y i) then (1 : ℤ) else -1) ≠ 1) :
    designPointDist y (halfCubeEvenDesign d) ^ 2 =
      absDiffHalfSumSq y +
        2 * (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ |y i|) := by
  rw [designPointDist_halfCubeEvenDesign_sq hd y]
  simp only [hodd, ↓reduceIte]

/-- Lower bound of the universal distance sandwich: `absDiffHalfSumSq y` is bounded above by the
squared distance to `halfCubeEvenDesign d`. -/
theorem absDiffHalfSumSq_le_designPointDist_sq {d : ℕ} (hd : 0 < d)
    (y : EuclideanSpace ℝ (Fin d)) :
    absDiffHalfSumSq y ≤ designPointDist y (halfCubeEvenDesign d) ^ 2 := by
  rw [designPointDist_halfCubeEvenDesign_sq hd y]
  split_ifs
  · exact le_rfl
  · have hm : 0 ≤ (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        (fun i ↦ |y i|) :=
      Finset.le_inf' _ _ fun i _ ↦ abs_nonneg (y i)
    linarith

/-- Upper bound of the universal distance sandwich on `symmUnitCube d`: the squared distance to
`halfCubeEvenDesign d` exceeds `absDiffHalfSumSq y` by at most `2`. -/
theorem designPointDist_sq_le_absDiffHalfSumSq_add_two {d : ℕ} (hd : 0 < d)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ symmUnitCube d) :
    designPointDist y (halfCubeEvenDesign d) ^ 2 ≤ absDiffHalfSumSq y + 2 := by
  rw [designPointDist_halfCubeEvenDesign_sq hd y]
  split_ifs
  · linarith
  · have hmin :
        (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ |y i|) ≤ 1 := by
      refine (Finset.inf'_le (fun i ↦ |y i|) (Finset.mem_univ (⟨0, hd⟩ : Fin d))).trans ?_
      exact abs_le.mpr (hy ⟨0, hd⟩)
    linarith

/-- Exact covering radius of `halfCubeEvenDesign d` on `symmUnitCube d` for all $d \ge 1$:
$\mathrm{CR}(X_n) = \sqrt{d + 8} / 2$. -/
theorem coveringRadius_halfCubeEvenDesign {d : ℕ} (hd : 0 < d) :
    coveringRadius (symmUnitCube d) (halfCubeEvenDesign d) = Real.sqrt ((d : ℝ) + 8) / 2 := by
  have hne : (symmUnitCube d).Nonempty := symmUnitCube_nonempty d
  have hbd : Bornology.IsBounded (symmUnitCube d) := (isCompact_symmUnitCube d).isBounded
  refine le_antisymm ?_ ?_
  · refine (coveringRadius_le_iff hne hbd (halfCubeEvenDesign d)).mpr fun y hy ↦ ?_
    have hsq : designPointDist y (halfCubeEvenDesign d) ^ 2 ≤ ((d : ℝ) + 8) / 4 := by
      rw [designPointDist_halfCubeEvenDesign_sq hd y]
      split_ifs
      · exact (absDiffHalfSumSq_le_div_four hy).trans (by linarith)
      · obtain ⟨i₀, _, hi₀⟩ :=
          Finset.univ.exists_mem_eq_inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ |y i|)
        have hinf_eq :
            (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ |y i|) =
              |y i₀| := hi₀
        rw [hinf_eq, absDiffHalfSumSq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hi₀_le : |y i₀| ≤ 1 := abs_le.mpr (hy i₀)
        have hi₀_nn : 0 ≤ |y i₀| := abs_nonneg _
        have hhead : (|y i₀| - 1 / 2) ^ 2 + 2 * |y i₀| ≤ 9 / 4 := by
          have h1 : |y i₀| ^ 2 ≤ 1 := by nlinarith
          nlinarith
        have htail_term : ∀ i ∈ Finset.univ.erase i₀, (|y i| - 1 / 2) ^ 2 ≤ (1 / 4 : ℝ) := by
          intro i _
          have hi : |y i| ≤ 1 := abs_le.mpr (hy i)
          have hi0 : 0 ≤ |y i| := abs_nonneg _
          nlinarith
        have htail :
            ∑ i ∈ Finset.univ.erase i₀, (|y i| - 1 / 2) ^ 2 ≤ ((d : ℝ) - 1) / 4 := by
          calc
            ∑ i ∈ Finset.univ.erase i₀, (|y i| - 1 / 2) ^ 2
                ≤ ∑ _i ∈ Finset.univ.erase i₀, (1 / 4 : ℝ) :=
                  Finset.sum_le_sum htail_term
            _ = (((Finset.univ : Finset (Fin d)).erase i₀).card : ℝ) * (1 / 4) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((d : ℝ) - 1) / 4 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
                    Nat.cast_sub hd, Nat.cast_one]
                  ring
        linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (designPointDist_nonneg y _)] at hsqrt
    have hdiv : Real.sqrt (((d : ℝ) + 8) / 4) = Real.sqrt ((d : ℝ) + 8) / 2 := by
      rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    exact hsqrt.trans_eq hdiv
  · let y₀ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d ↦ if i = ⟨0, hd⟩ then (-1 : ℝ) else 1)
    have hy₀ : y₀ ∈ symmUnitCube d := by
      intro i
      dsimp [y₀]
      split_ifs <;> constructor <;> norm_num
    have hy₀_abs : ∀ i : Fin d, |y₀ i| = 1 := by
      intro i
      dsimp [y₀]
      split_ifs <;> norm_num
    have hy₀_odd : (∏ i : Fin d, if decide (0 ≤ y₀ i) then (1 : ℤ) else -1) ≠ 1 := by
      have hprod : (∏ i : Fin d, if decide (0 ≤ y₀ i) then (1 : ℤ) else -1) = -1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
        have h0 : (if decide (0 ≤ y₀ ⟨0, hd⟩) then (1 : ℤ) else -1) = -1 := by
          simp [y₀]
        have hrest :
            ∏ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d),
                (if decide (0 ≤ y₀ i) then (1 : ℤ) else -1) = 1 := by
          refine Finset.prod_eq_one fun i hi ↦ ?_
          have hne_i : i ≠ ⟨0, hd⟩ := Finset.ne_of_mem_erase hi
          simp [y₀, hne_i]
        rw [h0, hrest, mul_one]
      rw [hprod]
      norm_num
    have hsum_y₀ : absDiffHalfSumSq y₀ = (d : ℝ) / 4 := by
      unfold absDiffHalfSumSq
      simp_rw [hy₀_abs]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    have hinf_y₀ :
        (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ |y₀ i|) = 1 := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (fun i ↦ |y₀ i|) (Finset.mem_univ (⟨0, hd⟩ : Fin d))).trans_eq
          (hy₀_abs _)
      · exact Finset.le_inf' _ _ fun i _ ↦ (hy₀_abs i).ge
    have hsq_y₀ : designPointDist y₀ (halfCubeEvenDesign d) ^ 2 = ((d : ℝ) + 8) / 4 := by
      rw [designPointDist_halfCubeEvenDesign_sq_of_odd hd hy₀_odd, hsum_y₀, hinf_y₀]
      ring
    have hdist_y₀ : designPointDist y₀ (halfCubeEvenDesign d) = Real.sqrt ((d : ℝ) + 8) / 2 := by
      have h1 : designPointDist y₀ (halfCubeEvenDesign d) = Real.sqrt (((d : ℝ) + 8) / 4) := by
        rw [← hsq_y₀, Real.sqrt_sq (designPointDist_nonneg y₀ _)]
      rw [h1, Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    exact hdist_y₀ ▸ designPointDist_le_coveringRadius hbd (halfCubeEvenDesign d) hy₀

/-- For $d = 10$, `halfCubeEvenDesign 10` consists of $512$ points. -/
theorem halfCubeEvenDesign_ten_card : (halfCubeEvenDesign 10).card = 512 := by
  rw [halfCubeEvenDesign_card (by omega)]
  norm_num

/-- For $d = 10$, the covering radius of `halfCubeEvenDesign 10` on `symmUnitCube 10` equals
$\sqrt{18}/2$. -/
theorem coveringRadius_halfCubeEvenDesign_ten :
    coveringRadius (symmUnitCube 10) (halfCubeEvenDesign 10) = Real.sqrt 18 / 2 := by
  rw [coveringRadius_halfCubeEvenDesign (by omega)]
  norm_num

/-- For $d = 10$, the covering radius $\sqrt{18}/2$ lies strictly between $2.1213$ and $2.1214$.
-/
theorem coveringRadius_halfCubeEvenDesign_ten_bounds :
    (2.1213 : ℝ) < coveringRadius (symmUnitCube 10) (halfCubeEvenDesign 10) ∧
      coveringRadius (symmUnitCube 10) (halfCubeEvenDesign 10) < (2.1214 : ℝ) := by
  rw [coveringRadius_halfCubeEvenDesign_ten]
  have hlo : (4.2426 : ℝ) < Real.sqrt 18 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 18 < (4.2428 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

end DistanceAndCoveringRadius

/-! ### High-dimensional concentration and ratio limit `r_{1-γ} / r_1 → 1 / √3` -/

section AsymptoticRatio

/-- Product-measure bridge: pushing forward the $d$-fold product of the uniform distribution on
$[-1, 1]$ by `WithLp.toLp 2` gives `uniformDomainMeasure (symmUnitCube d)`. -/
theorem measurePreserving_toLp_symmUnitCube (d : ℕ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (Measure.pi (fun _ : Fin d ↦ uniformDomainMeasure (Set.Icc (-1 : ℝ) 1)))
      (uniformDomainMeasure (symmUnitCube d)) := by
  let ν₁ : Measure ℝ := uniformDomainMeasure (Set.Icc (-1 : ℝ) 1)
  have hvol_Icc : volume (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_Icc]
    norm_num
  have hν₁_prob : IsProbabilityMeasure ν₁ :=
    isProbabilityMeasure_uniformDomainMeasure (by rw [hvol_Icc]; norm_num)
      (by rw [hvol_Icc]; exact ENNReal.ofNat_ne_top)
  let Q_d : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1)
  have hQ_meas : MeasurableSet Q_d := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hvol_Q : volume Q_d = (2 : ℝ≥0∞) ^ d := by
    change Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) Q_d = (2 : ℝ≥0∞) ^ d
    rw [Measure.pi_pi]
    simp [hvol_Icc]
  have hpi_eq : Measure.pi (fun _ : Fin d ↦ ν₁) = uniformDomainMeasure Q_d := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [uniformDomainMeasure_apply hQ_meas, hvol_Q]
    have hinter : Set.univ.pi s ∩ Q_d = Set.univ.pi (fun i ↦ s i ∩ Set.Icc (-1 : ℝ) 1) := by
      ext x
      simp [Q_d, Pi.le_def, forall_and]
    rw [hinter]
    change ((2 : ℝ≥0∞) ^ d)⁻¹ *
        Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))
          (Set.univ.pi fun i ↦ s i ∩ Set.Icc (-1 : ℝ) 1) =
        ∏ i : Fin d, ν₁ (s i)
    rw [Measure.pi_pi, ENNReal.inv_pow]
    have hprod_inv : ((2 : ℝ≥0∞)⁻¹) ^ d = ∏ _i : Fin d, (2 : ℝ≥0∞)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_inv, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [uniformDomainMeasure_apply measurableSet_Icc, hvol_Icc]
  refine ⟨WithLp.measurable_toLp 2 (Fin d → ℝ), ?_⟩
  rw [hpi_eq]
  refine Measure.ext fun A hA ↦ ?_
  have hpre_Q :
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' (symmUnitCube d) = Q_d := by
    ext x
    simp [symmUnitCube, Q_d, Pi.le_def, forall_and]
  rw [Measure.map_apply (WithLp.measurable_toLp 2 (Fin d → ℝ)) hA,
    uniformDomainMeasure_apply hQ_meas, uniformDomainMeasure_apply (measurableSet_symmUnitCube d) A,
    hvol_Q, volume_symmUnitCube]
  congr 1
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (hA.inter (measurableSet_symmUnitCube d)).nullMeasurableSet]
  congr 1
  ext x
  simp [← hpre_Q]

private lemma integral_even_uniformIcc {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_even : ∀ t, f (-t) = f t) :
    ∫ t : ℝ, f t ∂uniformDomainMeasure (Set.Icc (-1 : ℝ) 1) = ∫ t in (0 : ℝ)..1, f t := by
  have hvol_Icc : volume (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_Icc]
    norm_num
  rw [uniformDomainMeasure_def, integral_smul_measure, hvol_Icc, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hint1 : IntervalIntegrable f volume (-1) 0 := hf_cont.intervalIntegrable _ _
  have hint2 : IntervalIntegrable f volume 0 1 := hf_cont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hneg : ∫ t in (-1 : ℝ)..0, f t = ∫ t in (0 : ℝ)..1, f t := by
    calc
      ∫ t in (-1 : ℝ)..0, f t = ∫ t in (-1 : ℝ)..0, f (-t) := by simp_rw [hf_even]
      _ = ∫ t in (-0 : ℝ)..(-(-1)), f t := intervalIntegral.integral_comp_neg f
      _ = ∫ t in (0 : ℝ)..1, f t := by norm_num
  rw [hneg]
  ring

/-- First moment of $(|t| - 1/2)^2$ under the uniform distribution on $[-1, 1]$. -/
theorem integral_abs_sub_half_sq_uniformIcc :
    ∫ t : ℝ, (|t| - 1 / 2) ^ 2 ∂uniformDomainMeasure (Set.Icc (-1 : ℝ) 1) = 1 / 12 := by
  have hf_cont : Continuous (fun t : ℝ ↦ (|t| - 1 / 2) ^ 2) := by fun_prop
  rw [integral_even_uniformIcc hf_cont (fun t ↦ by simp [abs_neg])]
  have hcongr :
      ∫ t in (0 : ℝ)..1, (|t| - 1 / 2) ^ 2 = ∫ t in (0 : ℝ)..1, (t - 1 / 2) ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [abs_of_nonneg ht.1]
  rw [hcongr]
  have hshift := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) (1 / 2)
    (a := (0 : ℝ)) (b := 1)
  rw [hshift]
  norm_num

/-- Second centered moment of $(|t| - 1/2)^2$ under the uniform distribution on $[-1, 1]$. -/
theorem integral_abs_sub_half_sq_sub_mean_sq_uniformIcc :
    ∫ t : ℝ, ((|t| - 1 / 2) ^ 2 - 1 / 12) ^ 2 ∂uniformDomainMeasure (Set.Icc (-1 : ℝ) 1) =
      1 / 180 := by
  have hf_cont : Continuous (fun t : ℝ ↦ ((|t| - 1 / 2) ^ 2 - 1 / 12) ^ 2) := by fun_prop
  rw [integral_even_uniformIcc hf_cont (fun t ↦ by simp [abs_neg])]
  have hcongr :
      ∫ t in (0 : ℝ)..1, ((|t| - 1 / 2) ^ 2 - 1 / 12) ^ 2 =
        ∫ t in (0 : ℝ)..1, ((t - 1 / 2) ^ 2 - 1 / 12) ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [abs_of_nonneg ht.1]
  rw [hcongr]
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ (u ^ 2 - 1 / 12) ^ 2) (1 / 2) (a := (0 : ℝ)) (b := 1)
  rw [hshift]
  have hexpand :
      ∫ u in (0 - 1 / 2 : ℝ)..(1 - 1 / 2), (u ^ 2 - 1 / 12) ^ 2 =
        ∫ u in (-1 / 2 : ℝ)..(1 / 2), (u ^ 4 - (1 / 6 : ℝ) * u ^ 2 + 1 / 144) := by
    norm_num
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  rw [hexpand]
  have hint4 : IntervalIntegrable (fun u : ℝ ↦ u ^ 4) volume (-1 / 2) (1 / 2) :=
    (continuous_pow 4).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ (1 / 6 : ℝ) * u ^ 2) volume (-1 / 2) (1 / 2) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hint0 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 144 : ℝ)) volume (-1 / 2) (1 / 2) :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hint4.sub hint2) hint0,
    intervalIntegral.integral_sub hint4 hint2,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow,
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- Second centered moment of `absDiffHalfSumSq` under `uniformDomainMeasure (symmUnitCube d)`:
$\mathbb{E}_U[(\sum_{i=1}^d (|U_i| - 1/2)^2 - d / 12)^2] = d / 180$. -/
theorem integral_absDiffHalfSumSq_sub_mean_sq (d : ℕ) :
    ∫ y : EuclideanSpace ℝ (Fin d), (absDiffHalfSumSq y - (d : ℝ) / 12) ^ 2 ∂
        uniformDomainMeasure (symmUnitCube d) =
      (d : ℝ) / 180 := by
  let ν₁ : Measure ℝ := uniformDomainMeasure (Set.Icc (-1 : ℝ) 1)
  have hvol_Icc : volume (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_Icc]
    norm_num
  have hν₁_prob : IsProbabilityMeasure ν₁ :=
    isProbabilityMeasure_uniformDomainMeasure (by rw [hvol_Icc]; norm_num)
      (by rw [hvol_Icc]; exact ENNReal.ofNat_ne_top)
  let μ_pi : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ ν₁)
  have hμ_prob : IsProbabilityMeasure μ_pi := inferInstance
  have hmp := measurePreserving_toLp_symmUnitCube d
  have hcont_f :
      Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ (absDiffHalfSumSq y - (d : ℝ) / 12) ^ 2) := by
    fun_prop
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont_f.aestronglyMeasurable]
  let g : ℝ → ℝ := fun t ↦ (|t| - 1 / 2) ^ 2 - 1 / 12
  have hg_cont : Continuous g := by fun_prop
  have hg_rewrite :
      (fun x : Fin d → ℝ ↦ (absDiffHalfSumSq (WithLp.toLp 2 x) - (d : ℝ) / 12) ^ 2) =
        fun x : Fin d → ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, g (x i) * g (x j) := by
    ext x
    have hsum : absDiffHalfSumSq (WithLp.toLp 2 x) - (d : ℝ) / 12 = ∑ i : Fin d, g (x i) := by
      rw [absDiffHalfSumSq_def]
      have hd12 : (d : ℝ) / 12 = ∑ _i : Fin d, (1 / 12 : ℝ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      rw [hd12, ← Finset.sum_sub_distrib]
    rw [hsum, sq, Finset.sum_mul_sum]
  rw [hg_rewrite]
  have hae_coord : ∀ i : Fin d, ∀ᵐ x ∂μ_pi, x i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    exact (measurePreserving_eval (fun _ : Fin d ↦ ν₁) i).quasiMeasurePreserving.ae
      (ae_mem_uniformDomainMeasure measurableSet_Icc)
  have hg_bd : ∀ i : Fin d, ∀ᵐ x ∂μ_pi, |g (x i)| ≤ 1 := by
    intro i
    filter_upwards [hae_coord i] with x hx
    have hxi : |x i| ≤ 1 := abs_le.mpr hx
    have hxi0 : 0 ≤ |x i| := abs_nonneg _
    have hsq_le : (|x i| - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have hsq_nn : 0 ≤ (|x i| - 1 / 2) ^ 2 := sq_nonneg _
    dsimp [g]
    rw [abs_le]
    constructor <;> linarith
  have hint_prod : ∀ i j : Fin d, Integrable (fun x : Fin d → ℝ ↦ g (x i) * g (x j)) μ_pi := by
    intro i j
    have haesm :
        AEStronglyMeasurable (fun x : Fin d → ℝ ↦ g (x i) * g (x j)) μ_pi :=
      ((hg_cont.comp (continuous_apply i)).mul
        (hg_cont.comp (continuous_apply j))).aestronglyMeasurable
    refine Integrable.of_bound haesm 1 ?_
    filter_upwards [hg_bd i, hg_bd j] with x hi hj
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (g (x i)), abs_nonneg (g (x j))]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j]
  have hinner_sum :
      ∀ i : Fin d,
        ∫ x, (∑ j : Fin d, g (x i) * g (x j)) ∂μ_pi =
          ∑ j : Fin d, ∫ x, g (x i) * g (x j) ∂μ_pi := by
    intro i
    exact integral_finsetSum _ fun j _ ↦ hint_prod i j
  simp_rw [hinner_sum]
  have hindep : iIndepFun (fun i (x : Fin d → ℝ) ↦ g (x i)) μ_pi :=
    iIndepFun_pi (X := fun _ ↦ g) (fun _ ↦ hg_cont.measurable.aemeasurable)
  have hmean_zero : ∀ i : Fin d, ∫ x, g (x i) ∂μ_pi = 0 := by
    intro i
    have hev := measurePreserving_eval (fun _ : Fin d ↦ ν₁) i
    have hm := integral_map (μ := μ_pi) (φ := Function.eval i) hev.measurable.aemeasurable
      (f := g) (by rw [hev.map_eq]; exact hg_cont.aestronglyMeasurable)
    rw [hev.map_eq] at hm
    rw [← hm]
    have hint_g1 : Integrable (fun t : ℝ ↦ (|t| - 1 / 2) ^ 2) ν₁ := by
      have haesm1 :
          AEStronglyMeasurable (fun t : ℝ ↦ (|t| - 1 / 2) ^ 2) ν₁ :=
        (by fun_prop : Continuous (fun t : ℝ ↦ (|t| - 1 / 2) ^ 2)).aestronglyMeasurable
      refine Integrable.of_bound haesm1 1 ?_
      filter_upwards [ae_mem_uniformDomainMeasure measurableSet_Icc] with t ht
      have ht1 : |t| ≤ 1 := abs_le.mpr ht
      have ht0 : 0 ≤ |t| := abs_nonneg _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith
    have hsub_int :
        ∫ t : ℝ, g t ∂ν₁ = (∫ t : ℝ, (|t| - 1 / 2) ^ 2 ∂ν₁) - ∫ _t : ℝ, (1 / 12 : ℝ) ∂ν₁ :=
      integral_sub hint_g1 (integrable_const _)
    rw [hsub_int, integral_abs_sub_half_sq_uniformIcc, integral_const, probReal_univ, one_smul,
      sub_self]
  have hdiag : ∀ i : Fin d, ∫ x, g (x i) * g (x i) ∂μ_pi = 1 / 180 := by
    intro i
    have hev := measurePreserving_eval (fun _ : Fin d ↦ ν₁) i
    have hcont_g2 : Continuous (fun t : ℝ ↦ g t * g t) := hg_cont.mul hg_cont
    have hm := integral_map (μ := μ_pi) (φ := Function.eval i) hev.measurable.aemeasurable
      (f := fun t : ℝ ↦ g t * g t) (by rw [hev.map_eq]; exact hcont_g2.aestronglyMeasurable)
    rw [hev.map_eq] at hm
    rw [← hm]
    simp_rw [← sq]
    exact integral_abs_sub_half_sq_sub_mean_sq_uniformIcc
  have hoff : ∀ i j : Fin d, i ≠ j → ∫ x, g (x i) * g (x j) ∂μ_pi = 0 := by
    intro i j hij
    have hij_ind : (fun x : Fin d → ℝ ↦ g (x i)) ⟂ᵢ[μ_pi] (fun x : Fin d → ℝ ↦ g (x j)) :=
      hindep.indepFun hij
    rw [hij_ind.integral_fun_mul_eq_mul_integral
      (hg_cont.comp (continuous_apply i)).aestronglyMeasurable
      (hg_cont.comp (continuous_apply j)).aestronglyMeasurable,
      hmean_zero i, hmean_zero j, mul_zero]
  have hrow : ∀ i : Fin d, (∑ j : Fin d, ∫ x, g (x i) * g (x j) ∂μ_pi) = 1 / 180 := by
    intro i
    rw [Finset.sum_eq_single i]
    · exact hdiag i
    · intro j _ hji
      exact hoff i j hji.symm
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private lemma integrable_absDiffHalfSumSq_sub_mean_sq (d : ℕ) :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (absDiffHalfSumSq y - (d : ℝ) / 12) ^ 2)
      (uniformDomainMeasure (symmUnitCube d)) := by
  have : IsProbabilityMeasure (uniformDomainMeasure (symmUnitCube d)) :=
    isProbabilityMeasure_uniformDomainMeasure (volume_symmUnitCube_pos d).ne'
      (volume_symmUnitCube_ne_top d)
  refine Integrable.of_bound
    (((continuous_absDiffHalfSumSq d).sub continuous_const).pow 2).aestronglyMeasurable
    (((d : ℝ) / 4) ^ 2) ?_
  filter_upwards [ae_mem_uniformDomainMeasure (measurableSet_symmUnitCube d)] with y hy
  have h0 : 0 ≤ absDiffHalfSumSq y := absDiffHalfSumSq_nonneg y
  have h1 : absDiffHalfSumSq y ≤ (d : ℝ) / 4 := absDiffHalfSumSq_le_div_four hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have habs : |absDiffHalfSumSq y - (d : ℝ) / 12| ≤ (d : ℝ) / 4 := by
    rw [abs_le]
    constructor <;> linarith
  exact sq_le_sq' (by linarith [abs_le.mp habs]) (abs_le.mp habs).2

private lemma meas_designPointDist_sq_le_sub_le {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    uniformDomainMeasure (symmUnitCube d)
        {y | designPointDist y (halfCubeEvenDesign d) ^ 2 ≤ (1 / 12 - ε) * (d : ℝ)} ≤
      ENNReal.ofReal (1 / (45 * ε ^ 2 * (d : ℝ))) := by
  let μ_d := uniformDomainMeasure (symmUnitCube d)
  let Y : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (d : ℝ) / 12 - absDiffHalfSumSq y
  have hint_Y : Integrable (fun y ↦ Y y ^ 2) μ_d := by
    have heq : (fun y ↦ Y y ^ 2) = fun y ↦ (absDiffHalfSumSq y - (d : ℝ) / 12) ^ 2 := by
      ext y
      dsimp [Y]
      ring
    rw [heq]
    exact integrable_absDiffHalfSumSq_sub_mean_sq d
  have hv : ∫ y, Y y ^ 2 ∂μ_d ≤ (d : ℝ) / 180 := by
    have heq : (fun y ↦ Y y ^ 2) = fun y ↦ (absDiffHalfSumSq y - (d : ℝ) / 12) ^ 2 := by
      ext y
      dsimp [Y]
      ring
    rw [heq, integral_absDiffHalfSumSq_sub_mean_sq d]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hη : 0 < ε * (d : ℝ) / 2 := by positivity
  have hcheb := TauCeti.meas_gt_le_div_sq_of_integral_sq_le hint_Y hv hη
  have hval : ((d : ℝ) / 180) / (ε * (d : ℝ) / 2) ^ 2 = 1 / (45 * ε ^ 2 * (d : ℝ)) := by
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp
    ring
  rw [hval] at hcheb
  refine (measure_mono fun y hy ↦ ?_).trans hcheb
  change designPointDist y (halfCubeEvenDesign d) ^ 2 ≤ (1 / 12 - ε) * (d : ℝ) at hy
  have hsand := absDiffHalfSumSq_le_designPointDist_sq hd y
  change ε * (d : ℝ) / 2 < (d : ℝ) / 12 - absDiffHalfSumSq y
  nlinarith

private lemma meas_gt_designPointDist_sq_add_le {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (hd_large : 4 / ε ≤ (d : ℝ)) :
    uniformDomainMeasure (symmUnitCube d)
        {y | (1 / 12 + ε) * (d : ℝ) < designPointDist y (halfCubeEvenDesign d) ^ 2} ≤
      ENNReal.ofReal (1 / (45 * ε ^ 2 * (d : ℝ))) := by
  let μ_d := uniformDomainMeasure (symmUnitCube d)
  let Y : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ absDiffHalfSumSq y - (d : ℝ) / 12
  have hint_Y : Integrable (fun y ↦ Y y ^ 2) μ_d := integrable_absDiffHalfSumSq_sub_mean_sq d
  have hv : ∫ y, Y y ^ 2 ∂μ_d ≤ (d : ℝ) / 180 :=
    (integral_absDiffHalfSumSq_sub_mean_sq d).le
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hη : 0 < ε * (d : ℝ) / 2 := by positivity
  have hcheb := TauCeti.meas_gt_le_div_sq_of_integral_sq_le hint_Y hv hη
  have hval : ((d : ℝ) / 180) / (ε * (d : ℝ) / 2) ^ 2 = 1 / (45 * ε ^ 2 * (d : ℝ)) := by
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp
    ring
  rw [hval] at hcheb
  have h2_le : 2 ≤ ε * (d : ℝ) / 2 := by
    have := mul_le_mul_of_nonneg_left hd_large hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at this
    linarith
  have hmono :
      μ_d {y | (1 / 12 + ε) * (d : ℝ) < designPointDist y (halfCubeEvenDesign d) ^ 2} ≤
        μ_d {y | ε * (d : ℝ) / 2 < Y y} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_mem_uniformDomainMeasure (measurableSet_symmUnitCube d)] with y hy hgt
    change (1 / 12 + ε) * (d : ℝ) < designPointDist y (halfCubeEvenDesign d) ^ 2 at hgt
    have hsand := designPointDist_sq_le_absDiffHalfSumSq_add_two hd hy
    change ε * (d : ℝ) / 2 < absDiffHalfSumSq y - (d : ℝ) / 12
    linarith
  exact hmono.trans hcheb

/-- Concentration of the normalized weak $(1 - \gamma)$-covering radius: for every
$\gamma \in (0, 1)$, $r_{1-\gamma}^2 / d \to 1 / 12$ as $d \to \infty$. -/
theorem tendsto_weakCoveringRadius_sq_div_atTop {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto
      (fun d : ℕ ↦
        weakCoveringRadius (symmUnitCube d) (halfCubeEvenDesign d) γ ^ 2 / (d : ℝ))
      atTop (nhds (1 / 12 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 / ε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (45 * ε ^ 2 * (1 - γ)))
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (1 / (45 * ε ^ 2 * γ))
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun d hd ↦ ?_⟩
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 _) hd)
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hd_N₁ : 4 / ε < (d : ℝ) :=
    hN₁.trans_le (by exact_mod_cast (le_trans (le_max_left N₁ _) (le_trans (le_max_right 1 _) hd)))
  have hd_N₂ : 1 / (45 * ε ^ 2 * (1 - γ)) < (d : ℝ) :=
    hN₂.trans_le (by exact_mod_cast (le_trans (le_max_left N₂ _)
      (le_trans (le_max_right N₁ _) (le_trans (le_max_right 1 _) hd))))
  have hd_N₃ : 1 / (45 * ε ^ 2 * γ) < (d : ℝ) :=
    hN₃.trans_le (by exact_mod_cast (le_trans (le_max_right N₂ _)
      (le_trans (le_max_right N₁ _) (le_trans (le_max_right 1 _) hd))))
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)), 0, fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd_pos⟩) h
      norm_num at h0⟩⟩
  let μ_d := uniformDomainMeasure (symmUnitCube d)
  have hvol0 : volume (symmUnitCube d) ≠ 0 := (volume_symmUnitCube_pos d).ne'
  have hvol_top : volume (symmUnitCube d) ≠ ⊤ := volume_symmUnitCube_ne_top d
  have hprob : IsProbabilityMeasure μ_d := isProbabilityMeasure_uniformDomainMeasure hvol0 hvol_top
  let w : ℝ := weakCoveringRadius (symmUnitCube d) (halfCubeEvenDesign d) γ
  have hw_pos : 0 < w :=
    weakCoveringRadius_pos (isCompact_symmUnitCube d) (volume_symmUnitCube_pos d)
      (halfCubeEvenDesign_nonempty d) hγ0 hγ1
  have hcdf_w : coveringCdf (symmUnitCube d) (halfCubeEvenDesign d) w = 1 - γ :=
    coveringCdf_weakCoveringRadius (isCompact_symmUnitCube d) (volume_symmUnitCube_pos d)
      (halfCubeEvenDesign_nonempty d) hγ0 hγ1
  have hmono := monotone_coveringCdf hvol0 hvol_top (halfCubeEvenDesign d)
  have htail_one_sub : 1 / (45 * ε ^ 2 * (d : ℝ)) < 1 - γ := by
    rw [div_lt_iff₀ (by positivity)] at hd_N₂ ⊢
    nlinarith
  have htail_gamma : 1 / (45 * ε ^ 2 * (d : ℝ)) < γ := by
    rw [div_lt_iff₀ (by positivity)] at hd_N₃ ⊢
    nlinarith
  have hlo : 1 / 12 - ε < w ^ 2 / (d : ℝ) := by
    by_cases hsign : 1 / 12 - ε ≤ 0
    · exact hsign.trans_lt (div_pos (sq_pos_of_pos hw_pos) hd_rpos)
    · have hpos_lhs : 0 < 1 / 12 - ε := lt_of_not_ge hsign
      let r : ℝ := Real.sqrt ((1 / 12 - ε) * (d : ℝ))
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have hr_sq : r ^ 2 = (1 / 12 - ε) * (d : ℝ) := Real.sq_sqrt (by positivity)
      have hset_eq :
          {y : EuclideanSpace ℝ (Fin d) | designPointDist y (halfCubeEvenDesign d) ≤ r} =
            {y : EuclideanSpace ℝ (Fin d) |
              designPointDist y (halfCubeEvenDesign d) ^ 2 ≤ (1 / 12 - ε) * (d : ℝ)} := by
        ext y
        simp only [Set.mem_ofPred_eq, ← hr_sq]
        exact ⟨fun h ↦ pow_le_pow_left₀ (designPointDist_nonneg y _) h 2,
          fun h ↦ (abs_le_of_sq_le_sq' h hr_nn).2⟩
      have hcdf_r_lt : coveringCdf (symmUnitCube d) (halfCubeEvenDesign d) r < 1 - γ := by
        rw [coveringCdf_apply, sublevelCdf_apply, hset_eq]
        have hmeas := meas_designPointDist_sq_le_sub_le hd_pos hε
        have hreal :
            μ_d.real {y | designPointDist y (halfCubeEvenDesign d) ^ 2 ≤ (1 / 12 - ε) * (d : ℝ)} ≤
              1 / (45 * ε ^ 2 * (d : ℝ)) := by
          rw [Measure.real,
            ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (45 * ε ^ 2 * (d : ℝ)))]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
        exact hreal.trans_lt htail_one_sub
      have hr_lt_w : r < w := by
        by_contra hle
        rw [not_lt] at hle
        have := hmono hle
        linarith [hcdf_w, hcdf_r_lt]
      have hsq_lt : r ^ 2 < w ^ 2 := by nlinarith [hr_nn, hw_pos, hr_lt_w]
      rw [hr_sq] at hsq_lt
      exact (lt_div_iff₀ hd_rpos).mpr hsq_lt
  have hhi : w ^ 2 / (d : ℝ) < 1 / 12 + ε := by
    let r' : ℝ := Real.sqrt ((1 / 12 + ε) * (d : ℝ))
    have hr'_pos : 0 < r' := Real.sqrt_pos.mpr (by positivity)
    have hr'_sq : r' ^ 2 = (1 / 12 + ε) * (d : ℝ) := Real.sq_sqrt (by positivity)
    have hD_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        designPointDist y (halfCubeEvenDesign d)) :=
      (continuous_designPointDist (halfCubeEvenDesign d)).measurable
    have hcompl_eq :
        {y : EuclideanSpace ℝ (Fin d) | designPointDist y (halfCubeEvenDesign d) ≤ r'}ᶜ =
          {y : EuclideanSpace ℝ (Fin d) |
            (1 / 12 + ε) * (d : ℝ) < designPointDist y (halfCubeEvenDesign d) ^ 2} := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, ← hr'_sq]
      constructor
      · intro h
        exact pow_lt_pow_left₀ h hr'_pos.le (by norm_num)
      · intro h
        by_contra hle
        rw [not_lt] at hle
        have hsq := pow_le_pow_left₀ (designPointDist_nonneg y _) hle 2
        linarith
    have hcdf_r'_gt : 1 - γ < coveringCdf (symmUnitCube d) (halfCubeEvenDesign d) r' := by
      have h1sub :
          1 - coveringCdf (symmUnitCube d) (halfCubeEvenDesign d) r' =
            μ_d.real
              {y | (1 / 12 + ε) * (d : ℝ) < designPointDist y (halfCubeEvenDesign d) ^ 2} := by
        rw [coveringCdf_apply, sublevelCdf_apply, ← hcompl_eq,
          probReal_compl_eq_one_sub (measurableSet_le hD_meas measurable_const)]
      have hmeas := meas_gt_designPointDist_sq_add_le hd_pos hε hd_N₁.le
      have hreal :
          μ_d.real {y | (1 / 12 + ε) * (d : ℝ) < designPointDist y (halfCubeEvenDesign d) ^ 2} ≤
            1 / (45 * ε ^ 2 * (d : ℝ)) := by
        rw [Measure.real,
          ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (45 * ε ^ 2 * (d : ℝ)))]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
      linarith [h1sub, hreal, htail_gamma]
    have hw_lt_r' : w < r' := by
      by_contra hle
      rw [not_lt] at hle
      have := hmono hle
      linarith [hcdf_w, hcdf_r'_gt]
    have hsq_lt : w ^ 2 < r' ^ 2 := by nlinarith [hw_pos, hr'_pos, hw_lt_r']
    rw [hr'_sq] at hsq_lt
    exact (div_lt_iff₀ hd_rpos).mpr hsq_lt
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic weak-to-full covering radius ratio for the $2^{d-1}$ half-cube design: for every
$\gamma \in (0, 1)$, $r_{1-\gamma} / r_1 \to 1 / \sqrt{3}$ as $d \to \infty$. -/
theorem tendsto_weakCoveringRadius_div_coveringRadius_halfCubeEvenDesign {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) :
    Tendsto
      (fun d : ℕ ↦
        weakCoveringRadius (symmUnitCube d) (halfCubeEvenDesign d) γ /
          coveringRadius (symmUnitCube d) (halfCubeEvenDesign d))
      atTop (nhds (1 / Real.sqrt 3)) := by
  have hnum := tendsto_weakCoveringRadius_sq_div_atTop hγ0 hγ1
  have hden_lim : Tendsto (fun d : ℕ ↦ (1 / 4 : ℝ) + 2 / (d : ℝ)) atTop (nhds (1 / 4 : ℝ)) := by
    have h0 : Tendsto (fun d : ℕ ↦ (2 : ℝ) / (d : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  have hden :
      Tendsto
        (fun d : ℕ ↦ coveringRadius (symmUnitCube d) (halfCubeEvenDesign d) ^ 2 / (d : ℝ))
        atTop (nhds (1 / 4 : ℝ)) := by
    refine hden_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : 0 < d := hd
    have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
    rw [coveringRadius_halfCubeEvenDesign hd_pos, div_pow,
      Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num]
    field_simp
    ring
  have hdiv :
      Tendsto
        (fun d : ℕ ↦
          (weakCoveringRadius (symmUnitCube d) (halfCubeEvenDesign d) γ ^ 2 / (d : ℝ)) /
            (coveringRadius (symmUnitCube d) (halfCubeEvenDesign d) ^ 2 / (d : ℝ)))
        atTop (nhds ((1 / 12 : ℝ) / (1 / 4))) :=
    hnum.div hden (by norm_num)
  have hsq_lim :
      Tendsto
        (fun d : ℕ ↦
          (weakCoveringRadius (symmUnitCube d) (halfCubeEvenDesign d) γ /
            coveringRadius (symmUnitCube d) (halfCubeEvenDesign d)) ^ 2)
        atTop (nhds (1 / 3 : ℝ)) := by
    rw [show ((1 / 12 : ℝ) / (1 / 4)) = 1 / 3 by norm_num] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    rw [div_pow]
    field_simp
  have hsqrt_lim := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_lim
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at hsqrt_lim
  refine hsqrt_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hratio_nn :
      0 ≤ weakCoveringRadius (symmUnitCube d) (halfCubeEvenDesign d) γ /
        coveringRadius (symmUnitCube d) (halfCubeEvenDesign d) :=
    div_nonneg
      (weakCoveringRadius_mem_Icc (isCompact_symmUnitCube d).isBounded
        (volume_symmUnitCube_pos d).ne' (volume_symmUnitCube_ne_top d)
        (halfCubeEvenDesign d) hγ0 hγ1).1
      (coveringRadius_nonneg _ _)
  exact Real.sqrt_sq hratio_nn

/-- Numerical verification that $1 / \sqrt{3} \approx 0.577$ within $0.001$. -/
theorem abs_inv_sqrt_three_sub_approx : |1 / Real.sqrt 3 - (0.577 : ℝ)| < 0.001 := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlo : (0.577 : ℝ) < 1 / Real.sqrt 3 := by
    rw [lt_div_iff₀ hsqrt_pos]
    have hlt : Real.sqrt 3 < 1 / 0.577 :=
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 0.577)).mpr (by norm_num)
    nlinarith
  have hhi : 1 / Real.sqrt 3 < (0.578 : ℝ) := by
    rw [div_lt_iff₀ hsqrt_pos]
    have hlt : (1 / 0.578 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    nlinarith
  rw [abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

end AsymptoticRatio

end Papers.arxiv_2211_02312

end
