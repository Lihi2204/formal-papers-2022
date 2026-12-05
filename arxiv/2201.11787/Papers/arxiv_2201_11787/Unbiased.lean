module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross Hyman, Nicolaus Tideman, "A New
   Perspective on Impartial and Unbiased Apportionment", arXiv:2201.11787 (v1),
   https://arxiv.org/abs/2201.11787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11787.SlideRule
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbiased Apportionment and Paradox Immunity

Formalizes Sections 8–9 ( and , Eqs. 2–11) of
Ross Hyman and Nicolaus Tideman, *A New Perspective on Impartial and Unbiased Apportionment*
(`arXiv:2201.11787v1`).

## Main declarations
* `Papers.arxiv_2201_11787.expectedFamilyQuota`: Expected quota $\langle Q_f \rangle$ of the
  $f$ family under population density $p$ at divisor $D$ (Eq. 2).
* `Papers.arxiv_2201_11787.expectedFamilySeats`: Expected seats $\langle S_f \rangle$ of the
  $f$ family with rounding mark $r \in [f, f+1]$ (Eq. 3).
* `Papers.arxiv_2201_11787.expectedFamilySeats_sub_quota_eq`: Integration-by-parts identity
  $\langle S_f \rangle - \langle Q_f \rangle = \frac{1}{D} \int_{fD}^{(f+1)D} I(v)\,dv - I(rD)$
  (Eq. 6).
* `Papers.arxiv_2201_11787.IsUnbiasedRoundingMark`,
  `Papers.arxiv_2201_11787.expectedFamilySeats_eq_quota_iff`: Unbiasedness condition (Eq. 7).
* `Papers.arxiv_2201_11787.exists_unique_unbiasedRoundingMark`,
  `Papers.arxiv_2201_11787.unbiasedRoundingMark`,
  `Papers.arxiv_2201_11787.unbiasedRoundingMark_eq_inv`: Existence, uniqueness, strict
  interiority, and inverse-CDF formula for unbiased rounding marks (Eq. 8).
* `Papers.arxiv_2201_11787.unbiasedRoundingMark_mul_mono`,
  `Papers.arxiv_2201_11787.unbiasedMethod_immune_to_paradoxes`: Monotonicity of $D \cdot r(f, D)$
  and immunity of unbiased apportionment methods to both the New States and Alabama paradoxes.
* `Papers.arxiv_2201_11787.unbiasedRoundingMark_hasDerivAt_mul`,
  `Papers.arxiv_2201_11787.unbiasedRoundingMark_logDeriv_ge_neg_one`: Derivative identities
  (Eqs. 9–11) showing $\frac{d(rD)}{dD} \ge 0$ and $\frac{d \log r}{d \log D} \ge -1$.

## Source correspondence
* `main.tex`, Section 8 and
  Section 9, Eqs. (2)–(11), lines 173–240.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2201_11787

open Filter MeasureTheory intervalIntegral
open scoped Topology

/-- Expected divisor-method quota $\langle Q_f \rangle = \int_{fD}^{(f+1)D} p(v) \frac{v}{D}\,dv$
for states in the $f$ family under population density $p$ and divisor $D$ (Eq. 2). -/
noncomputable def expectedFamilyQuota (p : ℝ → ℝ) (f : ℕ) (D : ℝ) : ℝ :=
  ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), p v * (v / D)

lemma expectedFamilyQuota_def (p : ℝ → ℝ) (f : ℕ) (D : ℝ) :
    expectedFamilyQuota p f D =
      ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), p v * (v / D) := by rfl

/-- Expected number of seats $\langle S_f \rangle = f \int_{fD}^{rD} p(v)\,dv + (f+1)
\int_{rD}^{(f+1)D} p(v)\,dv$ apportioned to the $f$ family with rounding mark $r$ (Eq. 3). -/
noncomputable def expectedFamilySeats (p : ℝ → ℝ) (f : ℕ) (r D : ℝ) : ℝ :=
  (f : ℝ) * (∫ v in ((f : ℝ) * D)..(r * D), p v) +
    ((f : ℝ) + 1) * (∫ v in (r * D)..(((f : ℝ) + 1) * D), p v)

lemma expectedFamilySeats_def (p : ℝ → ℝ) (f : ℕ) (r D : ℝ) :
    expectedFamilySeats p f r D =
      (f : ℝ) * (∫ v in ((f : ℝ) * D)..(r * D), p v) +
        ((f : ℝ) + 1) * (∫ v in (r * D)..(((f : ℝ) + 1) * D), p v) := by rfl

/-- Intermediate form of the expected family seats identity (Eq. 6, first line): for any
antiderivative $I$ of a continuous density $p$ on $[fD, (f+1)D]$ and any rounding mark
$r \in [f, f+1]$ with $D > 0$,
$\langle S_f \rangle = (f+1) I((f+1)D) - f I(fD) - I(rD)$. -/
theorem expectedFamilySeats_sub_quota_intermediate {p I : ℝ → ℝ} {f : ℕ} {r D : ℝ}
    (hD : 0 < D) (hr1 : (f : ℝ) ≤ r) (hr2 : r ≤ (f : ℝ) + 1)
    (hp : ContinuousOn p (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)))
    (hI : ∀ v ∈ Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D), HasDerivAt I (p v) v) :
    expectedFamilySeats p f r D =
      ((f : ℝ) + 1) * I (((f : ℝ) + 1) * D) - (f : ℝ) * I ((f : ℝ) * D) - I (r * D) := by
  have hfr : (f : ℝ) * D ≤ r * D := mul_le_mul_of_nonneg_right hr1 hD.le
  have hrf1 : r * D ≤ ((f : ℝ) + 1) * D := mul_le_mul_of_nonneg_right hr2 hD.le
  have hsub1 : Set.uIcc ((f : ℝ) * D) (r * D) ⊆ Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D) := by
    rw [Set.uIcc_of_le hfr]
    exact Set.Icc_subset_Icc le_rfl hrf1
  have hsub2 : Set.uIcc (r * D) (((f : ℝ) + 1) * D) ⊆
      Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D) := by
    rw [Set.uIcc_of_le hrf1]
    exact Set.Icc_subset_Icc hfr le_rfl
  have hint1 : IntervalIntegrable p volume ((f : ℝ) * D) (r * D) :=
    (hp.mono hsub1).intervalIntegrable
  have hint2 : IntervalIntegrable p volume (r * D) (((f : ℝ) + 1) * D) :=
    (hp.mono hsub2).intervalIntegrable
  have hftc1 : ∫ v in ((f : ℝ) * D)..(r * D), p v = I (r * D) - I ((f : ℝ) * D) :=
    integral_eq_sub_of_hasDerivAt (fun v hv ↦ hI v (hsub1 hv)) hint1
  have hftc2 : ∫ v in (r * D)..(((f : ℝ) + 1) * D), p v = I (((f : ℝ) + 1) * D) - I (r * D) :=
    integral_eq_sub_of_hasDerivAt (fun v hv ↦ hI v (hsub2 hv)) hint2
  rw [expectedFamilySeats_def, hftc1, hftc2]
  ring

/-- Integration-by-parts identity for the expected bias within the $f$ family (Eq. 6):
$\langle S_f \rangle - \langle Q_f \rangle = \frac{1}{D} \int_{fD}^{(f+1)D} I(v)\,dv - I(rD)$.
Works for any antiderivative $I$ of $p$ on $[fD, (f+1)D]$ (defined up to an additive constant). -/
theorem expectedFamilySeats_sub_quota_eq {p I : ℝ → ℝ} {f : ℕ} {r D : ℝ}
    (hD : 0 < D) (hr1 : (f : ℝ) ≤ r) (hr2 : r ≤ (f : ℝ) + 1)
    (hp : ContinuousOn p (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)))
    (hI : ∀ v ∈ Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D), HasDerivAt I (p v) v) :
    expectedFamilySeats p f r D - expectedFamilyQuota p f D =
      (1 / D) * (∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), I v) - I (r * D) := by
  have hle : (f : ℝ) * D ≤ ((f : ℝ) + 1) * D :=
    mul_le_mul_of_nonneg_right (by linarith) hD.le
  have hint_p : IntervalIntegrable p volume ((f : ℝ) * D) (((f : ℝ) + 1) * D) :=
    (hp.mono (by rw [Set.uIcc_of_le hle])).intervalIntegrable
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ 1 / D) volume
      ((f : ℝ) * D) (((f : ℝ) + 1) * D) :=
    intervalIntegrable_const
  have hibp :
      (∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), I v * (1 / D)) =
        I (((f : ℝ) + 1) * D) * (((f : ℝ) + 1) * D / D) -
          I ((f : ℝ) * D) * ((f : ℝ) * D / D) -
          ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), p v * (v / D) := by
    have hibp' := integral_mul_deriv_eq_deriv_mul
      (u := I) (u' := p) (v := fun x ↦ x / D) (v' := fun _ ↦ 1 / D)
      (a := (f : ℝ) * D) (b := ((f : ℝ) + 1) * D)
      (fun v hv ↦ hI v (by simpa [Set.uIcc_of_le hle] using hv))
      (fun v _ ↦ by
        have hd : HasDerivAt (fun x : ℝ ↦ x * D⁻¹) (1 * D⁻¹) v :=
          (hasDerivAt_id v).mul_const D⁻¹
        simpa [div_eq_mul_inv, one_div] using hd)
      hint_p hint_const
    simpa [one_div] using hibp'
  have hmul_const :
      ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), I v * (1 / D) =
        (1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), I v := by
    rw [intervalIntegral.integral_mul_const, mul_comm]
  have hboundary :
      I (((f : ℝ) + 1) * D) * (((f : ℝ) + 1) * D / D) - I ((f : ℝ) * D) * ((f : ℝ) * D / D) =
        ((f : ℝ) + 1) * I (((f : ℝ) + 1) * D) - (f : ℝ) * I ((f : ℝ) * D) := by
    have h1 : ((f : ℝ) + 1) * D / D = (f : ℝ) + 1 := mul_div_cancel_right₀ _ hD.ne'
    have h2 : (f : ℝ) * D / D = (f : ℝ) := mul_div_cancel_right₀ _ hD.ne'
    rw [h1, h2]
    ring
  have hseats := expectedFamilySeats_sub_quota_intermediate hD hr1 hr2 hp hI
  rw [hseats, expectedFamilyQuota_def]
  linarith [hibp, hmul_const, hboundary]

/-- The unbiasedness condition (Eq. 7) for rounding mark $r$ in the $f$ family at divisor $D$
with cumulative distribution function $I$:
$I(rD) = \frac{1}{D} \int_{fD}^{(f+1)D} I(v)\,dv$. -/
def IsUnbiasedRoundingMark (I : ℝ → ℝ) (f : ℕ) (D r : ℝ) : Prop :=
  I (r * D) = (1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), I v

lemma isUnbiasedRoundingMark_def (I : ℝ → ℝ) (f : ℕ) (D r : ℝ) :
    IsUnbiasedRoundingMark I f D r ↔
      I (r * D) = (1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), I v := by rfl

@[simp]
lemma isUnbiasedRoundingMark_iff (I : ℝ → ℝ) (f : ℕ) (D r : ℝ) :
    IsUnbiasedRoundingMark I f D r ↔
      I (r * D) = (1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), I v := by rfl

/-- Expected family seats equal expected family quota if and only if
`IsUnbiasedRoundingMark I f D r` holds (Eq. 7). -/
theorem expectedFamilySeats_eq_quota_iff {p I : ℝ → ℝ} {f : ℕ} {r D : ℝ}
    (hD : 0 < D) (hr1 : (f : ℝ) ≤ r) (hr2 : r ≤ (f : ℝ) + 1)
    (hp : ContinuousOn p (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)))
    (hI : ∀ v ∈ Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D), HasDerivAt I (p v) v) :
    expectedFamilySeats p f r D = expectedFamilyQuota p f D ↔
      IsUnbiasedRoundingMark I f D r := by
  have hsub := expectedFamilySeats_sub_quota_eq hD hr1 hr2 hp hI
  rw [isUnbiasedRoundingMark_iff]
  constructor <;> intro h <;> linarith

private lemma strict_bounds_avg_integral {I : ℝ → ℝ} {f : ℕ} {D : ℝ} (hD : 0 < D)
    (hcont : ContinuousOn I (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)))
    (hmono : StrictMonoOn I (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D))) :
    I ((f : ℝ) * D) < (1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), I v ∧
      (1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), I v < I (((f : ℝ) + 1) * D) := by
  set a : ℝ := (f : ℝ) * D
  set b : ℝ := ((f : ℝ) + 1) * D
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hba : b - a = D := by dsimp [a, b]; ring
  have hmid_mem : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have h_left_lt : I a < (1 / D) * ∫ v in a..b, I v := by
    have hlt_int : ∫ _ in a..b, I a < ∫ v in a..b, I v := by
      refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
        continuousOn_const hcont ?_ ?_
      · intro v hv
        rcases eq_or_lt_of_le hv.1.le with hEq | hgt
        · rw [hEq]
        · exact (hmono ⟨le_rfl, hab.le⟩ ⟨hv.1.le, hv.2⟩ hgt).le
      · refine ⟨(a + b) / 2, hmid_mem, hmono ⟨le_rfl, hab.le⟩ hmid_mem (by linarith)⟩
    have hconst : ∫ _ in a..b, I a = D * I a := by
      rw [intervalIntegral.integral_const, hba, smul_eq_mul]
    rw [hconst] at hlt_int
    calc
      I a = (1 / D) * (D * I a) := by field_simp [hD.ne']
      _ < (1 / D) * ∫ v in a..b, I v :=
        mul_lt_mul_of_pos_left hlt_int (by positivity)
  have h_right_lt : (1 / D) * ∫ v in a..b, I v < I b := by
    have hlt_int : ∫ v in a..b, I v < ∫ _ in a..b, I b := by
      refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
        hcont continuousOn_const ?_ ?_
      · intro v hv
        rcases eq_or_lt_of_le hv.2 with hEq | hlt
        · rw [hEq]
        · exact (hmono ⟨hv.1.le, hv.2⟩ ⟨hab.le, le_rfl⟩ hlt).le
      · refine ⟨(a + b) / 2, hmid_mem, hmono hmid_mem ⟨hab.le, le_rfl⟩ (by linarith)⟩
    have hconst : ∫ _ in a..b, I b = D * I b := by
      rw [intervalIntegral.integral_const, hba, smul_eq_mul]
    rw [hconst] at hlt_int
    calc
      (1 / D) * ∫ v in a..b, I v < (1 / D) * (D * I b) :=
        mul_lt_mul_of_pos_left hlt_int (by positivity)
      _ = I b := by field_simp [hD.ne']
  exact ⟨h_left_lt, h_right_lt⟩

/-- Existence and uniqueness of an unbiased rounding mark $r \in (f, f+1)$ whenever $I$ is
continuous and strictly increasing on $[fD, (f+1)D]$ and $D > 0$. -/
theorem exists_unique_unbiasedRoundingMark {I : ℝ → ℝ} {f : ℕ} {D : ℝ} (hD : 0 < D)
    (hcont : ContinuousOn I (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)))
    (hmono : StrictMonoOn I (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D))) :
    ∃! r : ℝ, r ∈ Set.Ioo (f : ℝ) ((f : ℝ) + 1) ∧ IsUnbiasedRoundingMark I f D r := by
  have hbounds := strict_bounds_avg_integral hD hcont hmono
  set avg : ℝ := (1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), I v
  have hle : (f : ℝ) * D ≤ ((f : ℝ) + 1) * D :=
    mul_le_mul_of_nonneg_right (by linarith) hD.le
  have hivt := intermediate_value_Icc hle hcont ⟨hbounds.1.le, hbounds.2.le⟩
  rcases hivt with ⟨v, hv_mem, hv_eq⟩
  refine ⟨v / D, ⟨?_, ?_⟩, ?_⟩
  · have hv_gt : (f : ℝ) * D < v := by
      by_contra hle'
      have hv_eq_a : v = (f : ℝ) * D := le_antisymm (not_lt.mp hle') hv_mem.1
      rw [hv_eq_a] at hv_eq
      exact hbounds.1.ne hv_eq
    have hv_lt : v < ((f : ℝ) + 1) * D := by
      by_contra hge'
      have hv_eq_b : v = ((f : ℝ) + 1) * D := le_antisymm hv_mem.2 (not_lt.mp hge')
      rw [hv_eq_b] at hv_eq
      exact hbounds.2.ne' hv_eq
    exact ⟨(lt_div_iff₀ hD).mpr hv_gt, (div_lt_iff₀ hD).mpr hv_lt⟩
  · rw [isUnbiasedRoundingMark_iff, div_mul_cancel₀ _ hD.ne']
    exact hv_eq
  · rintro r ⟨hr_mem, hr_unb⟩
    rw [isUnbiasedRoundingMark_iff] at hr_unb
    have hmem_r : r * D ∈ Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D) :=
      ⟨mul_le_mul_of_nonneg_right hr_mem.1.le hD.le,
       mul_le_mul_of_nonneg_right hr_mem.2.le hD.le⟩
    have heq : I (r * D) = I v := by
      rw [hr_unb, hv_eq]
    have hrv : r * D = v := hmono.injOn hmem_r hv_mem heq
    exact (eq_div_iff hD.ne').mpr hrv

/-- The unbiased rounding mark $r(f, D) \in (f, f+1)$ associated to a cumulative distribution
function $I$, defined as the unique solution in $(f, f+1)$ to Eq. (7) when one exists, and
defaulting to $f + 1/2$ otherwise. -/
noncomputable def unbiasedRoundingMark (I : ℝ → ℝ) (f : ℕ) (D : ℝ) : ℝ :=
  @dite ℝ (∃ r ∈ Set.Ioo (f : ℝ) ((f : ℝ) + 1), IsUnbiasedRoundingMark I f D r)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h)
    (fun _ ↦ (f : ℝ) + 1 / 2)

lemma unbiasedRoundingMark_def (I : ℝ → ℝ) (f : ℕ) (D : ℝ) :
    unbiasedRoundingMark I f D =
      @dite ℝ (∃ r ∈ Set.Ioo (f : ℝ) ((f : ℝ) + 1), IsUnbiasedRoundingMark I f D r)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose h)
        (fun _ ↦ (f : ℝ) + 1 / 2) := by rfl

/-- The unbiased rounding mark lies strictly in $(f, f+1)$ whenever a solution in $(f, f+1)$
exists (in particular, whenever $I$ is continuous and strictly increasing on $[fD, (f+1)D]$
and $D > 0$). -/
lemma unbiasedRoundingMark_mem_Ioo {I : ℝ → ℝ} {f : ℕ} {D : ℝ} (hD : 0 < D)
    (hcont : ContinuousOn I (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)))
    (hmono : StrictMonoOn I (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D))) :
    unbiasedRoundingMark I f D ∈ Set.Ioo (f : ℝ) ((f : ℝ) + 1) := by
  classical
  obtain ⟨r, hr, _⟩ := exists_unique_unbiasedRoundingMark hD hcont hmono
  have hex : ∃ r ∈ Set.Ioo (f : ℝ) ((f : ℝ) + 1), IsUnbiasedRoundingMark I f D r := ⟨r, hr⟩
  rw [unbiasedRoundingMark_def]
  split_ifs
  exact (Classical.choose_spec hex).1

/-- The unbiased rounding mark satisfies `IsUnbiasedRoundingMark I f D` whenever $I$ is
continuous and strictly increasing on $[fD, (f+1)D]$ and $D > 0$. -/
lemma unbiasedRoundingMark_spec {I : ℝ → ℝ} {f : ℕ} {D : ℝ} (hD : 0 < D)
    (hcont : ContinuousOn I (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)))
    (hmono : StrictMonoOn I (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D))) :
    IsUnbiasedRoundingMark I f D (unbiasedRoundingMark I f D) := by
  classical
  obtain ⟨r, hr, _⟩ := exists_unique_unbiasedRoundingMark hD hcont hmono
  have hex : ∃ r ∈ Set.Ioo (f : ℝ) ((f : ℝ) + 1), IsUnbiasedRoundingMark I f D r := ⟨r, hr⟩
  rw [unbiasedRoundingMark_def]
  split_ifs
  exact (Classical.choose_spec hex).2

/-- Any $r \in (f, f+1)$ satisfying `IsUnbiasedRoundingMark I f D r` equals
`unbiasedRoundingMark I f D` when $I$ is continuous and strictly increasing on $[fD, (f+1)D]$
and $D > 0$. -/
lemma unbiasedRoundingMark_eq_of_isUnbiased {I : ℝ → ℝ} {f : ℕ} {D r : ℝ} (hD : 0 < D)
    (hcont : ContinuousOn I (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)))
    (hmono : StrictMonoOn I (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)))
    (hr_mem : r ∈ Set.Ioo (f : ℝ) ((f : ℝ) + 1))
    (hr_unb : IsUnbiasedRoundingMark I f D r) :
    unbiasedRoundingMark I f D = r := by
  obtain ⟨r₀, _, hr₀_uniq⟩ := exists_unique_unbiasedRoundingMark hD hcont hmono
  have h1 := hr₀_uniq _
    ⟨unbiasedRoundingMark_mem_Ioo hD hcont hmono, unbiasedRoundingMark_spec hD hcont hmono⟩
  have h2 := hr₀_uniq r ⟨hr_mem, hr_unb⟩
  exact h1.trans h2.symm

/-- For every $D > 0$, `unbiasedRoundingMark I · D` places every rounding mark strictly inside
$(f, f+1)$ (and hence inside $[f, f+1]$). -/
lemma unbiasedRoundingMark_isStrictRoundingRule {I : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
    (hcont : ContinuousOn I (Set.Ici 0)) (hmono : StrictMonoOn I (Set.Ici 0)) :
    ∀ f : ℕ, (f : ℝ) < unbiasedRoundingMark I f D ∧ unbiasedRoundingMark I f D < (f : ℝ) + 1 := by
  intro f
  have hsub : Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D) ⊆ Set.Ici 0 := fun v hv ↦
    le_trans (mul_nonneg (Nat.cast_nonneg f) hD.le) hv.1
  exact unbiasedRoundingMark_mem_Ioo hD (hcont.mono hsub) (hmono.mono hsub)

/-- Inverse-CDF formula for the unbiased rounding mark (Eq. 8):
$r(f, D) = \frac{1}{D} I^{-1}\left(\frac{1}{D} \int_{fD}^{(f+1)D} I(v)\,dv\right)$
whenever $I_{\mathrm{inv}}$ is a left inverse to $I$ on $[fD, (f+1)D]$. -/
theorem unbiasedRoundingMark_eq_inv {I I_inv : ℝ → ℝ} {f : ℕ} {D : ℝ} (hD : 0 < D)
    (hcont : ContinuousOn I (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)))
    (hmono : StrictMonoOn I (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)))
    (hinv : ∀ v ∈ Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D), I_inv (I v) = v) :
    unbiasedRoundingMark I f D =
      (1 / D) * I_inv ((1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), I v) := by
  have hmem := unbiasedRoundingMark_mem_Ioo hD hcont hmono
  have hspec := unbiasedRoundingMark_spec hD hcont hmono
  rw [isUnbiasedRoundingMark_iff] at hspec
  have hmul_mem : unbiasedRoundingMark I f D * D ∈
      Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D) :=
    ⟨mul_le_mul_of_nonneg_right hmem.1.le hD.le,
     mul_le_mul_of_nonneg_right hmem.2.le hD.le⟩
  rw [← hspec, hinv _ hmul_mem]
  field_simp [hD.ne']

/-- Monotonicity of $D \mapsto D \cdot r(f, D)$ (Section 9): if $I$ is continuous and strictly
increasing on $[0, \infty)$ and $0 < D_1 \le D_2$, then
$D_1 \cdot r(f, D_1) \le D_2 \cdot r(f, D_2)$. -/
theorem unbiasedRoundingMark_mul_mono {I : ℝ → ℝ} (f : ℕ)
    (hcont : ContinuousOn I (Set.Ici 0)) (hmono : StrictMonoOn I (Set.Ici 0))
    {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD : D₁ ≤ D₂) :
    D₁ * unbiasedRoundingMark I f D₁ ≤ D₂ * unbiasedRoundingMark I f D₂ := by
  have hD₂ : 0 < D₂ := lt_of_lt_of_le hD₁ hD
  have hsub₁ : Set.Icc ((f : ℝ) * D₁) (((f : ℝ) + 1) * D₁) ⊆ Set.Ici 0 := fun v hv ↦
    le_trans (mul_nonneg (Nat.cast_nonneg f) hD₁.le) hv.1
  have hsub₂ : Set.Icc ((f : ℝ) * D₂) (((f : ℝ) + 1) * D₂) ⊆ Set.Ici 0 := fun v hv ↦
    le_trans (mul_nonneg (Nat.cast_nonneg f) hD₂.le) hv.1
  have hmem₁ := unbiasedRoundingMark_mem_Ioo hD₁ (hcont.mono hsub₁) (hmono.mono hsub₁)
  have hmem₂ := unbiasedRoundingMark_mem_Ioo hD₂ (hcont.mono hsub₂) (hmono.mono hsub₂)
  have hspec₁ := unbiasedRoundingMark_spec hD₁ (hcont.mono hsub₁) (hmono.mono hsub₁)
  have hspec₂ := unbiasedRoundingMark_spec hD₂ (hcont.mono hsub₂) (hmono.mono hsub₂)
  rw [isUnbiasedRoundingMark_iff] at hspec₁ hspec₂
  have hcov₁ : (1 / D₁) * ∫ v in ((f : ℝ) * D₁)..(((f : ℝ) + 1) * D₁), I v =
      ∫ u in (f : ℝ)..((f : ℝ) + 1), I (u * D₁) := by
    rw [← mul_integral_comp_mul_right (a := (f : ℝ)) (b := (f : ℝ) + 1) (c := D₁) (f := I)]
    field_simp [hD₁.ne']
  have hcov₂ : (1 / D₂) * ∫ v in ((f : ℝ) * D₂)..(((f : ℝ) + 1) * D₂), I v =
      ∫ u in (f : ℝ)..((f : ℝ) + 1), I (u * D₂) := by
    rw [← mul_integral_comp_mul_right (a := (f : ℝ)) (b := (f : ℝ) + 1) (c := D₂) (f := I)]
    field_simp [hD₂.ne']
  have hint_le : ∫ u in (f : ℝ)..((f : ℝ) + 1), I (u * D₁) ≤
      ∫ u in (f : ℝ)..((f : ℝ) + 1), I (u * D₂) := by
    have hcont₁ : ContinuousOn (fun u : ℝ ↦ I (u * D₁)) (Set.Icc (f : ℝ) ((f : ℝ) + 1)) :=
      hcont.comp (continuous_id.mul continuous_const).continuousOn
        (fun u hu ↦ mul_nonneg (le_trans (Nat.cast_nonneg f) hu.1) hD₁.le)
    have hcont₂ : ContinuousOn (fun u : ℝ ↦ I (u * D₂)) (Set.Icc (f : ℝ) ((f : ℝ) + 1)) :=
      hcont.comp (continuous_id.mul continuous_const).continuousOn
        (fun u hu ↦ mul_nonneg (le_trans (Nat.cast_nonneg f) hu.1) hD₂.le)
    refine integral_mono_on (by linarith) (hcont₁.intervalIntegrable_of_Icc (by linarith))
      (hcont₂.intervalIntegrable_of_Icc (by linarith)) ?_
    intro u hu
    have hu0 : 0 ≤ u := le_trans (Nat.cast_nonneg f) hu.1
    exact (hmono.monotoneOn (mul_nonneg hu0 hD₁.le) (mul_nonneg hu0 hD₂.le)
      (mul_le_mul_of_nonneg_left hD hu0))
  have hI_le : I (D₁ * unbiasedRoundingMark I f D₁) ≤
      I (D₂ * unbiasedRoundingMark I f D₂) := by
    rw [mul_comm D₁, mul_comm D₂, hspec₁, hspec₂, hcov₁, hcov₂]
    exact hint_le
  have hmemD₁ : D₁ * unbiasedRoundingMark I f D₁ ∈ Set.Ici 0 :=
    mul_nonneg hD₁.le (le_trans (Nat.cast_nonneg f) hmem₁.1.le)
  have hmemD₂ : D₂ * unbiasedRoundingMark I f D₂ ∈ Set.Ici 0 :=
    mul_nonneg hD₂.le (le_trans (Nat.cast_nonneg f) hmem₂.1.le)
  by_contra hgt
  have hlt : D₂ * unbiasedRoundingMark I f D₂ < D₁ * unbiasedRoundingMark I f D₁ :=
    lt_of_not_ge hgt
  exact (hmono hmemD₂ hmemD₁ hlt).not_ge hI_le

/-- **Section 9 Paradox Immunity Theorem**: Any unbiased apportionment method arising from a
continuous strictly increasing cumulative distribution function $I$ on $[0, \infty)$ is immune
to both the New States paradox and the Alabama paradox. -/
theorem unbiasedMethod_immune_to_paradoxes {ι : Type*} {I : ℝ → ℝ}
    (hcont : ContinuousOn I (Set.Ici 0)) (hmono : StrictMonoOn I (Set.Ici 0)) :
    (∀ (S₁ S₂ : Finset ι) (v₁ v₂ : ι → ℝ) (D : ℝ) (c : ι),
      0 < D → c ∈ S₁ → c ∈ S₂ → (∀ d, d ∈ S₁ → d ∈ S₂ → v₁ d = v₂ d) →
        slideRuleMethod (unbiasedRoundingMark I) S₁ v₁ D c =
          slideRuleMethod (unbiasedRoundingMark I) S₂ v₂ D c) ∧
    (∀ (S : Finset ι) (v : ι → ℝ) (D₁ D₂ : ℝ),
      0 < D₁ → D₁ ≤ D₂ → (∀ c ∈ S, 0 < v c) →
        (∀ c ∈ S, slideRuleMethod (unbiasedRoundingMark I) S v D₂ c ≤
          slideRuleMethod (unbiasedRoundingMark I) S v D₁ c) ∧
        ∑ c ∈ S, slideRuleMethod (unbiasedRoundingMark I) S v D₂ c ≤
          ∑ c ∈ S, slideRuleMethod (unbiasedRoundingMark I) S v D₁ c) := by
  refine ⟨?_, ?_⟩
  · intro S₁ S₂ v₁ v₂ D c _ hc₁ hc₂ hv
    have hvc : v₁ c = v₂ c := hv c hc₁ hc₂
    simp [slideRuleMethod_def, quota_def, hvc]
  · intro S v D₁ D₂ hD₁ hD hpos
    have hD₂ : 0 < D₂ := lt_of_lt_of_le hD₁ hD
    have hstate : ∀ c ∈ S, slideRuleMethod (unbiasedRoundingMark I) S v D₂ c ≤
        slideRuleMethod (unbiasedRoundingMark I) S v D₁ c := by
      intro c hc
      have hvc : 0 < v c := hpos c hc
      have hq_le : v c / D₂ ≤ v c / D₁ := div_le_div_of_nonneg_left hvc.le hD₁ hD
      have hn_le : ⌊v c / D₂⌋₊ ≤ ⌊v c / D₁⌋₊ := Nat.floor_mono hq_le
      simp only [slideRuleMethod_def, slideRuleSeats_def, quota_def]
      by_cases hEq : ⌊v c / D₂⌋₊ = ⌊v c / D₁⌋₊
      · rw [hEq]
        split_ifs with h2 h1 h1
        · exact le_rfl
        · exact Nat.le_succ _
        · exfalso
          have h2' : unbiasedRoundingMark I ⌊v c / D₁⌋₊ D₂ ≤ v c / D₂ := not_lt.mp h2
          have h1' : v c / D₁ < unbiasedRoundingMark I ⌊v c / D₁⌋₊ D₁ := h1
          have hmul2 : D₂ * unbiasedRoundingMark I ⌊v c / D₁⌋₊ D₂ ≤ v c := by
            rw [mul_comm]; exact (le_div_iff₀ hD₂).mp h2'
          have hmul1 : v c < D₁ * unbiasedRoundingMark I ⌊v c / D₁⌋₊ D₁ := by
            rw [mul_comm]; exact (div_lt_iff₀ hD₁).mp h1'
          linarith [unbiasedRoundingMark_mul_mono ⌊v c / D₁⌋₊ hcont hmono hD₁ hD]
        · exact le_rfl
      · have hlt_n : ⌊v c / D₂⌋₊ + 1 ≤ ⌊v c / D₁⌋₊ := by omega
        split_ifs <;> omega
    exact ⟨hstate, Finset.sum_le_sum hstate⟩

private lemma strictMonoOn_of_hasDerivAt_pos {I p : ℝ → ℝ}
    (hcont : ContinuousOn I (Set.Ici 0))
    (hderiv : ∀ v ∈ Set.Ioi 0, HasDerivAt I (p v) v)
    (hp_pos : ∀ v ∈ Set.Ioi 0, 0 < p v) :
    StrictMonoOn I (Set.Ici 0) := by
  have hI_diff : ∀ v ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv I v := by
    intro v hv
    rw [interior_Ici] at hv
    rw [(hderiv v hv).deriv]
    exact hp_pos v hv
  exact strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hI_diff

private lemma hasDerivAt_integral_right_I {I : ℝ → ℝ} (hcontI : ContinuousOn I (Set.Ici 0))
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, I v) (I y) y := by
  have hint : IntervalIntegrable I volume 0 y := by
    refine (hcontI.mono ?_).intervalIntegrable_of_Icc hy.le
    exact fun _ hv ↦ hv.1
  have hopen : ContinuousOn I (Set.Ioi 0) := hcontI.mono Set.Ioi_subset_Ici_self
  have hcont_at : ContinuousAt I y := hopen.continuousAt (Ioi_mem_nhds hy)
  have hmeas : StronglyMeasurableAtFilter I (𝓝 y) := by
    have hsm : AEStronglyMeasurable I (volume.restrict (Set.Ioi 0)) :=
      hopen.aestronglyMeasurable measurableSet_Ioi
    exact AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hsm (Ioi_mem_nhds hy)
  exact integral_hasDerivAt_right hint hmeas hcont_at

private lemma hasDerivAt_avg_I {I p : ℝ → ℝ} {f : ℕ} {D : ℝ} (hD : 0 < D)
    (hcontI : ContinuousOn I (Set.Ici 0))
    (hderivI : ∀ v ∈ Set.Ioi 0, HasDerivAt I (p v) v)
    (hp_pos : ∀ v ∈ Set.Ioi 0, 0 < p v) :
    HasDerivAt (fun x : ℝ ↦ (1 / x) * ∫ v in ((f : ℝ) * x)..(((f : ℝ) + 1) * x), I v)
      ((1 / D ^ 2) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), p v * v) D := by
  set F : ℝ → ℝ := fun x ↦ (1 / x) * ∫ v in ((f : ℝ) * x)..(((f : ℝ) + 1) * x), I v
  set G : ℝ → ℝ := fun x ↦ ∫ v in ((f : ℝ) * x)..(((f : ℝ) + 1) * x), I v
  let g₁ : ℝ → ℝ := fun y ↦ ∫ v in (0 : ℝ)..y, I v
  have h_hi : HasDerivAt (fun x ↦ g₁ (((f : ℝ) + 1) * x))
      (((f : ℝ) + 1) * I (((f : ℝ) + 1) * D)) D := by
    have hf1 : (0 : ℝ) < (f : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) f]
    have hpos : 0 < ((f : ℝ) + 1) * D := mul_pos hf1 hD
    have hd1 := hasDerivAt_integral_right_I hcontI hpos
    have hd2 : HasDerivAt (fun x : ℝ ↦ ((f : ℝ) + 1) * x) (((f : ℝ) + 1) * 1) D :=
      (hasDerivAt_id D).const_mul ((f : ℝ) + 1)
    simpa [Function.comp_def, mul_comm] using hd1.comp D hd2
  have h_lo : HasDerivAt (fun x ↦ g₁ ((f : ℝ) * x)) ((f : ℝ) * I ((f : ℝ) * D)) D := by
    rcases Nat.eq_zero_or_pos f with rfl | hf
    · simpa [g₁] using hasDerivAt_const D (0 : ℝ)
    · have hfpos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
      have hpos : 0 < (f : ℝ) * D := mul_pos hfpos hD
      have hd1 := hasDerivAt_integral_right_I hcontI hpos
      have hd2 : HasDerivAt (fun x : ℝ ↦ (f : ℝ) * x) ((f : ℝ) * 1) D :=
        (hasDerivAt_id D).const_mul (f : ℝ)
      simpa [Function.comp_def, mul_comm] using hd1.comp D hd2
  have hG_deriv : HasDerivAt G
      (((f : ℝ) + 1) * I (((f : ℝ) + 1) * D) - (f : ℝ) * I ((f : ℝ) * D)) D := by
    refine (h_hi.sub h_lo).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hD] with x hx
    have hx' : 0 < x := hx
    have h1 : IntervalIntegrable I volume 0 ((f : ℝ) * x) := by
      refine (hcontI.mono ?_).intervalIntegrable_of_Icc
        (mul_nonneg (Nat.cast_nonneg f) hx'.le)
      intro v hv
      exact hv.1
    have h2 : IntervalIntegrable I volume ((f : ℝ) * x) (((f : ℝ) + 1) * x) := by
      refine (hcontI.mono ?_).intervalIntegrable_of_Icc
        (mul_le_mul_of_nonneg_right (by linarith) hx'.le)
      intro v hv
      exact le_trans (mul_nonneg (Nat.cast_nonneg f) hx'.le) hv.1
    dsimp [G, g₁]
    linarith [integral_add_adjacent_intervals h1 h2]
  have hF_deriv : HasDerivAt F
      ((-1 / D ^ 2) * G D +
        D⁻¹ * (((f : ℝ) + 1) * I (((f : ℝ) + 1) * D) - (f : ℝ) * I ((f : ℝ) * D))) D := by
    have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-1 / D ^ 2) D := by
      simpa [div_eq_mul_inv] using hasDerivAt_inv hD.ne'
    have hF_eq : F = (fun x : ℝ ↦ x⁻¹) * G := by
      ext x
      simp [F, one_div, G]
    rw [hF_eq]
    exact hinv.mul hG_deriv
  have ha_lt_b : (f : ℝ) * D < ((f : ℝ) + 1) * D := by nlinarith
  have hint_p : IntervalIntegrable p volume ((f : ℝ) * D) (((f : ℝ) + 1) * D) := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (hcontI.mono ?_)
      (fun v hv ↦ hderivI v ?_)
      (fun v hv ↦ (hp_pos v ?_).le)
    · rw [Set.uIcc_of_le ha_lt_b.le]
      exact fun _ hv ↦ le_trans (by positivity) hv.1
    · rw [min_eq_left ha_lt_b.le] at hv
      exact lt_of_le_of_lt (by positivity) hv.1
    · rw [min_eq_left ha_lt_b.le] at hv
      exact lt_of_le_of_lt (by positivity) hv.1
  have hibp :
      ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), I v * 1 =
        I (((f : ℝ) + 1) * D) * (((f : ℝ) + 1) * D) - I ((f : ℝ) * D) * ((f : ℝ) * D) -
          ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), p v * v := by
    refine integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (hcontI.mono ?_) continuousOn_id
      (fun v hv ↦ hderivI v ?_)
      (fun v _ ↦ hasDerivAt_id v)
      hint_p intervalIntegrable_const
    · rw [Set.uIcc_of_le ha_lt_b.le]
      exact fun _ hv ↦ le_trans (by positivity) hv.1
    · rw [min_eq_left ha_lt_b.le] at hv
      exact lt_of_le_of_lt (by positivity) hv.1
  have hval :
      (-1 / D ^ 2) * G D +
          D⁻¹ * (((f : ℝ) + 1) * I (((f : ℝ) + 1) * D) - (f : ℝ) * I ((f : ℝ) * D)) =
        (1 / D ^ 2) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), p v * v := by
    have hG_eq : G D =
        I (((f : ℝ) + 1) * D) * (((f : ℝ) + 1) * D) - I ((f : ℝ) * D) * ((f : ℝ) * D) -
          ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), p v * v := by
      simpa [G] using hibp
    rw [hG_eq]
    field_simp [hD.ne']
    ring
  rwa [hval] at hF_deriv

private lemma continuousAt_mul_unbiasedRoundingMark {I : ℝ → ℝ} {f : ℕ} {D : ℝ} (hD : 0 < D)
    (hcontI : ContinuousOn I (Set.Ici 0)) (hmonoI : StrictMonoOn I (Set.Ici 0))
    (hF_cont : ContinuousAt
      (fun x : ℝ ↦ (1 / x) * ∫ v in ((f : ℝ) * x)..(((f : ℝ) + 1) * x), I v) D) :
    ContinuousAt (fun x : ℝ ↦ x * unbiasedRoundingMark I f x) D := by
  set φ : ℝ → ℝ := fun x ↦ x * unbiasedRoundingMark I f x
  set F : ℝ → ℝ := fun x ↦ (1 / x) * ∫ v in ((f : ℝ) * x)..(((f : ℝ) + 1) * x), I v
  have hsubD : Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D) ⊆ Set.Ici 0 := fun v hv ↦
    le_trans (by positivity) hv.1
  have hrD := unbiasedRoundingMark_mem_Ioo hD (hcontI.mono hsubD) (hmonoI.mono hsubD)
  have hφD_pos : 0 < φ D := mul_pos hD (lt_of_le_of_lt (Nat.cast_nonneg f) hrD.1)
  have hIφ : ∀ x > 0, I (φ x) = F x := by
    intro x hx
    have hsubx : Set.Icc ((f : ℝ) * x) (((f : ℝ) + 1) * x) ⊆ Set.Ici 0 := fun v hv ↦
      le_trans (by positivity) hv.1
    have hspec := unbiasedRoundingMark_spec hx (hcontI.mono hsubx) (hmonoI.mono hsubx)
    rw [isUnbiasedRoundingMark_iff] at hspec
    simpa [φ, F, mul_comm] using hspec
  rw [Metric.continuousAt_iff]
  intro ε hε
  set δ₀ : ℝ := min (ε / 2) (φ D / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hε) (half_pos hφD_pos)
  have hlo_mem : φ D - δ₀ ∈ Set.Ici 0 := by
    rw [Set.mem_Ici]
    have : δ₀ ≤ φ D / 2 := min_le_right _ _
    linarith
  have hhi_mem : φ D + δ₀ ∈ Set.Ici 0 := by
    rw [Set.mem_Ici]
    linarith
  have hφD_mem : φ D ∈ Set.Ici 0 := hφD_pos.le
  have hI_lo : I (φ D - δ₀) < F D := by
    rw [← hIφ D hD]
    exact hmonoI hlo_mem hφD_mem (by linarith)
  have hI_hi : F D < I (φ D + δ₀) := by
    rw [← hIφ D hD]
    exact hmonoI hφD_mem hhi_mem (by linarith)
  have hev : ∀ᶠ x in 𝓝 D, I (φ D - δ₀) < F x ∧ F x < I (φ D + δ₀) ∧ 0 < x :=
    (hF_cont.tendsto.eventually (Ioo_mem_nhds hI_lo hI_hi)).and (Ioi_mem_nhds hD) |>.mono
      fun x ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨η, hη, hη_prop⟩
  refine ⟨η, hη, fun {x} hx ↦ ?_⟩
  rcases hη_prop hx with ⟨hFx_lo, hFx_hi, hx_pos⟩
  rw [← hIφ x hx_pos] at hFx_lo hFx_hi
  have hsubx : Set.Icc ((f : ℝ) * x) (((f : ℝ) + 1) * x) ⊆ Set.Ici 0 := fun v hv ↦
    le_trans (by positivity) hv.1
  have hrx := unbiasedRoundingMark_mem_Ioo hx_pos (hcontI.mono hsubx) (hmonoI.mono hsubx)
  have hφx_mem : φ x ∈ Set.Ici 0 :=
    mul_nonneg hx_pos.le (le_trans (Nat.cast_nonneg f) hrx.1.le)
  have hlt1 : φ D - δ₀ < φ x := by
    by_contra hle1
    exact (hmonoI.monotoneOn hφx_mem hlo_mem (not_lt.mp hle1)).not_gt hFx_lo
  have hlt2 : φ x < φ D + δ₀ := by
    by_contra hle2
    exact (hmonoI.monotoneOn hhi_mem hφx_mem (not_lt.mp hle2)).not_gt hFx_hi
  rw [Real.dist_eq, abs_lt]
  have : δ₀ ≤ ε / 2 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_of_comp_eq {I φ F : ℝ → ℝ} {D p₀ F' : ℝ}
    (hI : HasDerivAt I p₀ (φ D)) (hp₀ : p₀ ≠ 0)
    (hF : HasDerivAt F F' D) (hφ_cont : ContinuousAt φ D)
    (hcomp : ∀ᶠ y in 𝓝 D, I (φ y) = F y) :
    HasDerivAt φ (p₀⁻¹ * F') D := by
  classical
  have hID : I (φ D) = F D := hcomp.self_of_nhds
  rw [hasDerivAt_iff_tendsto_slope] at hI hF ⊢
  let g : ℝ → ℝ := fun z ↦ if z = φ D then p₀ else slope I (φ D) z
  have hg_cont : ContinuousAt g (φ D) := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hg_eq : ∀ᶠ z in 𝓝[≠] (φ D), g z = slope I (φ D) z :=
      eventually_nhdsWithin_of_forall fun z hz ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hz
    have hlim : Tendsto g (𝓝[≠] (φ D)) (𝓝 p₀) := hI.congr' (hg_eq.mono fun _ hz ↦ hz.symm)
    have hmem := hlim.eventually (Metric.ball_mem_nhds p₀ hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
    rcases hmem with ⟨δ, hδ, hδ_prop⟩
    refine ⟨δ, hδ, fun {z} hz ↦ ?_⟩
    by_cases hzeq : z = φ D
    · simp [g, hzeq, hε]
    · simpa [g] using hδ_prop hz hzeq
  have hg_comp : Tendsto (fun y ↦ g (φ y)) (𝓝[≠] D) (𝓝 p₀) := by
    have hcomp_cont : ContinuousAt (fun y ↦ g (φ y)) D := hg_cont.comp hφ_cont
    simpa [g] using hcomp_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun y ↦ (g (φ y))⁻¹ * slope F D y) (𝓝[≠] D) (𝓝 (p₀⁻¹ * F')) :=
    (hg_comp.inv₀ hp₀).mul hF
  refine hprod.congr' ?_
  have hev_eq : ∀ᶠ y in 𝓝[≠] D, I (φ y) = F y :=
    eventually_nhdsWithin_of_eventually_nhds hcomp
  have hev_ne : ∀ᶠ y in 𝓝[≠] D, y ≠ D := eventually_mem_nhdsWithin
  have hev_g : ∀ᶠ y in 𝓝[≠] D, g (φ y) ≠ 0 :=
    hg_comp.eventually_ne hp₀
  filter_upwards [hev_eq, hev_ne, hev_g] with y hy_eq hy_ne hy_g
  have hrel : g (φ y) * slope φ D y = slope F D y := by
    by_cases hφy : φ y = φ D
    · simp only [slope, hφy, vsub_self, smul_zero, mul_zero]
      rw [← hy_eq, hφy, hID, vsub_self, smul_zero]
    · have hg_val : g (φ y) = slope I (φ D) (φ y) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hφy
      rw [hg_val, slope_def_field, slope_def_field, slope_def_field, hy_eq, hID]
      have hsub_ne : φ y - φ D ≠ 0 := sub_ne_zero.mpr hφy
      have hy_sub_ne : y - D ≠ 0 := sub_ne_zero.mpr hy_ne
      field_simp [hsub_ne, hy_sub_ne]
  rw [← hrel, inv_mul_cancel_left₀ hy_g]

/-- **Section 9 Derivative Identity (Eqs. 9–10)**:
Differentiating Eq. (7) with respect to $D > 0$ gives
$$p(rD)\,D\,\frac{d(rD)}{dD} = \frac{1}{D}\int_{fD}^{(f+1)D} p(v)\,v\,dv \ge 0,$$
and in particular $\frac{d(rD)}{dD} \ge 0$. -/
theorem unbiasedRoundingMark_hasDerivAt_mul {I p : ℝ → ℝ}
    (hI_cont : ContinuousOn I (Set.Ici 0))
    (_hp_cont : ContinuousOn p (Set.Ioi 0))
    (hI_deriv : ∀ v ∈ Set.Ioi 0, HasDerivAt I (p v) v)
    (hp_pos : ∀ v ∈ Set.Ioi 0, 0 < p v)
    (f : ℕ) {D : ℝ} (hD : 0 < D) :
    let r := unbiasedRoundingMark I f D
    let dφ := (p (r * D))⁻¹ *
      ((1 / D ^ 2) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), p v * v)
    HasDerivAt (fun x ↦ x * unbiasedRoundingMark I f x) dφ D ∧
      p (r * D) * D * dφ = (1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), p v * v ∧
      0 ≤ dφ := by
  dsimp only
  have hI_mono : StrictMonoOn I (Set.Ici 0) :=
    strictMonoOn_of_hasDerivAt_pos hI_cont hI_deriv hp_pos
  have hsubD : Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D) ⊆ Set.Ici 0 := fun v hv ↦
    le_trans (by positivity) hv.1
  have hrD_mem := unbiasedRoundingMark_mem_Ioo hD (hI_cont.mono hsubD) (hI_mono.mono hsubD)
  have hrD_pos : 0 < unbiasedRoundingMark I f D * D :=
    mul_pos (lt_of_le_of_lt (Nat.cast_nonneg f) hrD_mem.1) hD
  have hp_rD : 0 < p (unbiasedRoundingMark I f D * D) := hp_pos _ hrD_pos
  have hF_deriv := hasDerivAt_avg_I (f := f) hD hI_cont hI_deriv hp_pos
  have hφ_cont := continuousAt_mul_unbiasedRoundingMark hD hI_cont hI_mono hF_deriv.continuousAt
  have hI_at : HasDerivAt I (p (D * unbiasedRoundingMark I f D))
      (D * unbiasedRoundingMark I f D) := by
    rw [mul_comm]
    exact hI_deriv _ hrD_pos
  have hcomp : ∀ᶠ x in 𝓝 D,
      I (x * unbiasedRoundingMark I f x) =
        (1 / x) * ∫ v in ((f : ℝ) * x)..(((f : ℝ) + 1) * x), I v := by
    filter_upwards [Ioi_mem_nhds hD] with x hx
    have hx' : 0 < x := hx
    have hsubx : Set.Icc ((f : ℝ) * x) (((f : ℝ) + 1) * x) ⊆ Set.Ici 0 := fun v hv ↦
      le_trans (mul_nonneg (Nat.cast_nonneg f) hx'.le) hv.1
    have hspec := unbiasedRoundingMark_spec hx' (hI_cont.mono hsubx) (hI_mono.mono hsubx)
    rw [isUnbiasedRoundingMark_iff] at hspec
    simpa [mul_comm] using hspec
  have hφ_deriv : HasDerivAt (fun x ↦ x * unbiasedRoundingMark I f x)
      ((p (unbiasedRoundingMark I f D * D))⁻¹ *
        ((1 / D ^ 2) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), p v * v)) D := by
    have hd := hasDerivAt_of_comp_eq (I := I)
      (φ := fun x ↦ x * unbiasedRoundingMark I f x)
      (F := fun x ↦ (1 / x) * ∫ v in ((f : ℝ) * x)..(((f : ℝ) + 1) * x), I v)
      hI_at (by rw [mul_comm]; exact hp_rD.ne') hF_deriv hφ_cont hcomp
    simpa [mul_comm D] using hd
  have hinv_D2 : 0 ≤ 1 / D ^ 2 := one_div_nonneg.mpr (sq_nonneg D)
  refine ⟨hφ_deriv, ?_, ?_⟩
  · field_simp [hp_rD.ne', hD.ne']
  · have hint_nonneg :
        0 ≤ ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), p v * v := by
      refine integral_nonneg (mul_le_mul_of_nonneg_right (by linarith) hD.le) ?_
      intro v hv
      have hv_nonneg : 0 ≤ v := le_trans (mul_nonneg (Nat.cast_nonneg f) hD.le) hv.1
      rcases eq_or_lt_of_le hv_nonneg with rfl | hv_pos
      · simp
      · exact mul_nonneg (hp_pos v hv_pos).le hv_pos.le
    exact mul_nonneg (inv_nonneg.mpr hp_rD.le) (mul_nonneg hinv_D2 hint_nonneg)

/-- **Section 9 Log-Derivative Criterion (Eq. 11)**:
For every $f \in \mathbb{N}$ and $D > 0$, $x \mapsto r(f, x)$ is differentiable at $D$ with
derivative $r'$ satisfying $\frac{D}{r(f, D)} r' \ge -1$ (i.e. $\frac{d\log r}{d\log D} \ge -1$).
Combined with `logDeriv_slideRule_immune_to_paradoxes`, this guarantees immunity to the Alabama
paradox. -/
theorem unbiasedRoundingMark_logDeriv_ge_neg_one {I p : ℝ → ℝ}
    (hI_cont : ContinuousOn I (Set.Ici 0))
    (hp_cont : ContinuousOn p (Set.Ioi 0))
    (hI_deriv : ∀ v ∈ Set.Ioi 0, HasDerivAt I (p v) v)
    (hp_pos : ∀ v ∈ Set.Ioi 0, 0 < p v)
    (f : ℕ) {D : ℝ} (hD : 0 < D) :
    DifferentiableAt ℝ (fun x ↦ unbiasedRoundingMark I f x) D ∧
      -1 ≤ D / unbiasedRoundingMark I f D * deriv (fun x ↦ unbiasedRoundingMark I f x) D := by
  have hI_mono : StrictMonoOn I (Set.Ici 0) :=
    strictMonoOn_of_hasDerivAt_pos hI_cont hI_deriv hp_pos
  have hsubD : Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D) ⊆ Set.Ici 0 := fun v hv ↦
    le_trans (by positivity) hv.1
  have hrD_mem := unbiasedRoundingMark_mem_Ioo hD (hI_cont.mono hsubD) (hI_mono.mono hsubD)
  have hrD_pos : 0 < unbiasedRoundingMark I f D :=
    lt_of_le_of_lt (Nat.cast_nonneg f) hrD_mem.1
  obtain ⟨hφ_deriv, _, hdφ_nonneg⟩ :=
    unbiasedRoundingMark_hasDerivAt_mul hI_cont hp_cont hI_deriv hp_pos f hD
  set dφ := (p (unbiasedRoundingMark I f D * D))⁻¹ *
    ((1 / D ^ 2) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), p v * v)
  have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-1 / D ^ 2) D := by
    simpa [div_eq_mul_inv] using hasDerivAt_inv hD.ne'
  have hr_deriv : HasDerivAt (fun x ↦ unbiasedRoundingMark I f x)
      ((-1 / D ^ 2) * (D * unbiasedRoundingMark I f D) + D⁻¹ * dφ) D := by
    have hmul := hinv.mul hφ_deriv
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hD] with x hx
    simp [inv_mul_cancel_left₀ hx.ne']
  refine ⟨hr_deriv.differentiableAt, ?_⟩
  rw [hr_deriv.deriv]
  have hlin : -unbiasedRoundingMark I f D ≤
      D * ((-1 / D ^ 2) * (D * unbiasedRoundingMark I f D) + D⁻¹ * dφ) := by
    have heq : D * ((-1 / D ^ 2) * (D * unbiasedRoundingMark I f D) + D⁻¹ * dφ) =
        dφ - unbiasedRoundingMark I f D := by
      field_simp [hD.ne']
      ring
    linarith
  have hdiv : -1 ≤
      D / unbiasedRoundingMark I f D *
        ((-1 / D ^ 2) * (D * unbiasedRoundingMark I f D) + D⁻¹ * dφ) := by
    have heq : D / unbiasedRoundingMark I f D *
        ((-1 / D ^ 2) * (D * unbiasedRoundingMark I f D) + D⁻¹ * dφ) =
        (D * ((-1 / D ^ 2) * (D * unbiasedRoundingMark I f D) + D⁻¹ * dφ)) /
          unbiasedRoundingMark I f D := by
      ring
    rw [heq, le_div_iff₀ hrD_pos]
    linarith
  exact hdiv

end Papers.arxiv_2201_11787
