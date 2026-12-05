module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suprova Ghosh, Debdas Ghosh, "Generalized
   Hukuhara Weak Subdifferential and its Application on Identifying Optimality Conditions for
   Nonsmooth Interval-valued Functions", arXiv:2210.01387 (v1), https://arxiv.org/abs/2210.01387.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_01387.Preliminaries

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimality Conditions for the Difference of Two IVFs

Formalization of Section 4 of *Generalized Hukuhara Weak Subdifferential and
its Application on Identifying Optimality Conditions for Nonsmooth Interval-valued Functions*
(`arXiv:2210.01387v1`, source `Version9.tex`), together with intended-domain joint non-vacuity
witnesses in dimension two.

## Main declarations

* `Papers.arxiv_2210_01387.ghWeakSubdiff_subset_of_weakEfficient_markovSub_of_eq`:
  subdifferential inclusion at a weak efficient point when the two IVFs agree at the point.
* `Papers.arxiv_2210_01387.ghWeakSubdiff_subset_of_weakEfficient_markovSub_of_width`:
  subdifferential inclusion at a weak efficient point under uniform interval-width ordering.
* `Papers.arxiv_2210_01387.isEfficientPoint_diffEx1`, `not_isWeakEfficientPoint_diffEx1`,
  `not_ghWeakSubdiff_subset_diffEx1`, `isEfficientPoint_diffEx2`,
  `not_ghWeakSubdiff_subset_diffEx2_12`, `not_ghWeakSubdiff_subset_diffEx2_21`:
  counterexamples showing weak efficiency cannot be replaced by efficiency.
* `Papers.arxiv_2210_01387.ghWeakSubdiff_remExPhi2_subset_remExPhi1`,
  `not_ghWeakSubdiff_remExPhi1_subset_remExPhi2`, `not_isWeakEfficientPoint_remEx`,
  `ghWeakSubdiff_remExSwappedPhi1_subset_remExSwappedPhi2`,
  `not_isWeakEfficientPoint_remExSwapped`:
  non-sufficiency counterexample for the subdifferential inclusion.
* `Papers.arxiv_2210_01387.indicatorExt`, `ghWeakSubdiffExt_indicatorExt_eq_augNormalCone`,
  `ghWeakSubdiffExt_add_indicatorExt`, `nonemptyInterval_add_eq_zero_iff`,
  `isWeakEfficientPoint_iff_zero_mem_add_augNormalCone`:
  extended indicator subdifferential identities and necessary and sufficient augmented normal
  cone optimality characterization.
* `Papers.arxiv_2210_01387.exists_nonpure_augNormalCone_decomposition`,
  `exists_nonpure_ghWeakSubdiff_subset_of_width`:
  two-dimensional non-pure intended-domain joint non-vacuity witnesses.

## Source correspondence

* `Version9.tex`:
  * `\label{tyr}` -> `ghWeakSubdiff_subset_of_weakEfficient_markovSub_of_eq`
  * Note after `\label{tyr}` -> `isEfficientPoint_diffEx1`, `not_isWeakEfficientPoint_diffEx1`,
    `not_ghWeakSubdiff_subset_diffEx1`
  * `\label{plk}` -> `ghWeakSubdiff_subset_of_weakEfficient_markovSub_of_width`
  * Note after `\label{plk}` -> `isEfficientPoint_diffEx2`,
    `not_ghWeakSubdiff_subset_diffEx2_12`, `not_ghWeakSubdiff_subset_diffEx2_21`
  * Remark after `\label{plk}` -> `ghWeakSubdiff_remExPhi2_subset_remExPhi1`,
    `not_ghWeakSubdiff_remExPhi1_subset_remExPhi2`, `not_isWeakEfficientPoint_remEx`,
    `ghWeakSubdiff_remExSwappedPhi1_subset_remExSwappedPhi2`,
    `not_isWeakEfficientPoint_remExSwapped`
  * `\label{ybnm}` -> `indicatorExt`, `ghWeakSubdiffExt_indicatorExt_eq_augNormalCone`,
    `ghWeakSubdiffExt_add_indicatorExt`, `isWeakEfficientPoint_iff_zero_mem_add_augNormalCone`
-/

public section

namespace Papers.arxiv_2210_01387

open Filter Set

/-! ### Private one-dimensional coordinate and subgradient evaluation helpers -/

private lemma norm_finOne (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
  have hy : y = EuclideanSpace.single (0 : Fin 1) (y 0) := by
    ext i
    fin_cases i
    simp
  conv_lhs => rw [hy]
  rw [PiLp.norm_single, Real.norm_eq_abs]

private lemma finOne_vec_apply (c : ℝ) : (!₂[c] : EuclideanSpace ℝ (Fin 1)) 0 = c := by
  simp

private lemma subgrad_finOne_endpoints (y : EuclideanSpace ℝ (Fin 1)) {b c : ℝ} (hb : 0 ≤ b) :
    let iv := NonemptyInterval.markovSub
      (ivDot (y - 0) (fun _ : Fin 1 ↦ (⟨(0, b), hb⟩ : NonemptyInterval ℝ)))
      (NonemptyInterval.pure (c * ‖y - 0‖))
    (0 ≤ y 0 → iv.fst = -c * y 0 ∧ iv.snd = (b - c) * y 0) ∧
      (y 0 ≤ 0 → iv.fst = (b + c) * y 0 ∧ iv.snd = c * y 0) := by
  intro iv
  have hiv : iv = NonemptyInterval.markovSub
      (y 0 • (⟨(0, b), hb⟩ : NonemptyInterval ℝ)) (NonemptyInterval.pure (c * |y 0|)) := by
    dsimp only [iv]
    rw [sub_zero, ivDot_finOne, norm_finOne]
  rw [hiv]
  constructor
  · intro hy
    rw [NonemptyInterval.smul_of_nonneg hy, abs_of_nonneg hy, fst_markovSub_pure,
      snd_markovSub_pure]
    dsimp only
    constructor <;> ring
  · intro hy
    rw [NonemptyInterval.smul_of_nonpos hy, abs_of_nonpos hy, fst_markovSub_pure,
      snd_markovSub_pure]
    dsimp only
    constructor <;> ring

/-! ### Subdifferential inclusions for differences of IVFs -/

/-- If `u` is a weak efficient point of `Φ₂ ⊖_{gH} Φ₁` on `Y` and `Φ₁ u = Φ₂ u`, then the
`gH`-weak subdifferential of `Φ₁` at `u` is contained in that of `Φ₂`. -/
theorem ghWeakSubdiff_subset_of_weakEfficient_markovSub_of_eq {n : ℕ}
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)}
    (hweak : IsWeakEfficientPoint (fun y ↦ NonemptyInterval.markovSub (Φ₂ y) (Φ₁ y)) Y u)
    (heq : Φ₁ u = Φ₂ u) :
    ghWeakSubdiff Φ₁ Y u ⊆ ghWeakSubdiff Φ₂ Y u := by
  rw [isWeakEfficientPoint_def] at hweak
  intro p hp
  rw [mem_ghWeakSubdiff] at hp ⊢
  intro y hy
  have h0 : NonemptyInterval.compLe 0 (NonemptyInterval.markovSub (Φ₂ y) (Φ₁ y)) := by
    simpa [heq, NonemptyInterval.markovSub_self] using hweak.2 y hy
  have h12 : NonemptyInterval.compLe (Φ₁ y) (Φ₂ y) :=
    (compLe_iff_zero_compLe_markovSub (Φ₁ y) (Φ₂ y)).mpr h0
  have hsub : NonemptyInterval.compLe (NonemptyInterval.markovSub (Φ₁ y) (Φ₁ u))
      (NonemptyInterval.markovSub (Φ₂ y) (Φ₂ u)) := by
    have h := compLe_markovSub_right (c := Φ₁ u) h12
    rwa [← heq]
  exact NonemptyInterval.compLe_trans (hp y hy) hsub

/-- If `u` is a weak efficient point of `Φ₂ ⊖_{gH} Φ₁` on `Y` and the interval widths of `Φ₁`
and `Φ₂` are uniformly ordered across `Y`, then `∂^w Φ₁(u) ⊆ ∂^w Φ₂(u)`. -/
theorem ghWeakSubdiff_subset_of_weakEfficient_markovSub_of_width {n : ℕ}
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)}
    (hweak : IsWeakEfficientPoint (fun y ↦ NonemptyInterval.markovSub (Φ₂ y) (Φ₁ y)) Y u)
    (hwidth : (∀ y ∈ Y, (Φ₂ y).length ≤ (Φ₁ y).length) ∨
      (∀ y ∈ Y, (Φ₁ y).length ≤ (Φ₂ y).length)) :
    ghWeakSubdiff Φ₁ Y u ⊆ ghWeakSubdiff Φ₂ Y u := by
  rw [isWeakEfficientPoint_def] at hweak
  have hu : u ∈ Y := hweak.1
  intro p hp
  rw [mem_ghWeakSubdiff] at hp ⊢
  intro y hy
  have hdiff : NonemptyInterval.compLe (NonemptyInterval.markovSub (Φ₂ u) (Φ₁ u))
      (NonemptyInterval.markovSub (Φ₂ y) (Φ₁ y)) := hweak.2 y hy
  rw [NonemptyInterval.compLe_def] at hdiff
  have hend : (Φ₁ y).fst - (Φ₁ u).fst ≤ (Φ₂ y).fst - (Φ₂ u).fst ∧
      (Φ₁ y).snd - (Φ₁ u).snd ≤ (Φ₂ y).snd - (Φ₂ u).snd := by
    rcases hwidth with h21 | h12
    · have hu_len : (Φ₂ u).length ≤ (Φ₁ u).length := h21 u hu
      have hy_len : (Φ₂ y).length ≤ (Φ₁ y).length := h21 y hy
      rw [fst_markovSub_of_length_ge hu_len, fst_markovSub_of_length_ge hy_len,
        snd_markovSub_of_length_ge hu_len, snd_markovSub_of_length_ge hy_len] at hdiff
      exact ⟨by linarith [hdiff.2], by linarith [hdiff.1]⟩
    · have hu_len : (Φ₁ u).length ≤ (Φ₂ u).length := h12 u hu
      have hy_len : (Φ₁ y).length ≤ (Φ₂ y).length := h12 y hy
      rw [fst_markovSub_of_length_le hu_len, fst_markovSub_of_length_le hy_len,
        snd_markovSub_of_length_le hu_len, snd_markovSub_of_length_le hy_len] at hdiff
      exact ⟨by linarith [hdiff.1], by linarith [hdiff.2]⟩
  have hsub : NonemptyInterval.compLe (NonemptyInterval.markovSub (Φ₁ y) (Φ₁ u))
      (NonemptyInterval.markovSub (Φ₂ y) (Φ₂ u)) := by
    rw [NonemptyInterval.compLe_def, NonemptyInterval.fst_markovSub,
      NonemptyInterval.fst_markovSub, NonemptyInterval.snd_markovSub,
      NonemptyInterval.snd_markovSub]
    exact ⟨min_le_min hend.1 hend.2, max_le_max hend.1 hend.2⟩
  exact NonemptyInterval.compLe_trans (hp y hy) hsub

/-! ### First efficiency-vs-weak-efficiency counterexample -/

/-- Closed symmetric interval domain `[-1/2, 1/2]` in `ℝ¹`. -/
def diffEx1Domain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {y | y 0 ∈ Icc (-1 / 2 : ℝ) (1 / 2)}

/-- Definitional expansion of `diffEx1Domain`. -/
theorem diffEx1Domain_def :
    diffEx1Domain = {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (-1 / 2 : ℝ) (1 / 2)} := by
  rfl

/-- Membership characterization for `diffEx1Domain`. -/
@[simp]
theorem mem_diffEx1Domain {y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ diffEx1Domain ↔ y 0 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
  rfl

/-- Interval-valued function `y ↦ [2|y|, |y| + 1]` on `ℝ¹`. -/
def diffEx1Phi1 (y : EuclideanSpace ℝ (Fin 1)) : NonemptyInterval ℝ :=
  NonemptyInterval.unordered (2 * |y 0|) (|y 0| + 1)

/-- Definitional expansion of `diffEx1Phi1`. -/
theorem diffEx1Phi1_def :
    diffEx1Phi1 = fun y : EuclideanSpace ℝ (Fin 1) ↦
      NonemptyInterval.unordered (2 * |y 0|) (|y 0| + 1) := by
  rfl

/-- Application formula for `diffEx1Phi1`. -/
@[simp]
theorem diffEx1Phi1_apply (y : EuclideanSpace ℝ (Fin 1)) :
    diffEx1Phi1 y = NonemptyInterval.unordered (2 * |y 0|) (|y 0| + 1) := by
  rfl

/-- Interval-valued function `y ↦ [|y|, 2 y^2 + |y|]` on `ℝ¹`. -/
def diffEx1Phi2 (y : EuclideanSpace ℝ (Fin 1)) : NonemptyInterval ℝ :=
  ⟨(|y 0|, 2 * (y 0) ^ 2 + |y 0|), by dsimp only; linarith [sq_nonneg (y 0)]⟩

/-- Definitional expansion of `diffEx1Phi2`. -/
theorem diffEx1Phi2_def :
    diffEx1Phi2 = fun y : EuclideanSpace ℝ (Fin 1) ↦
      (⟨(|y 0|, 2 * (y 0) ^ 2 + |y 0|),
        by dsimp only; linarith [sq_nonneg (y 0)]⟩ : NonemptyInterval ℝ) := by
  rfl

/-- Application formula for `diffEx1Phi2`. -/
@[simp]
theorem diffEx1Phi2_apply (y : EuclideanSpace ℝ (Fin 1)) :
    diffEx1Phi2 y =
      ⟨(|y 0|, 2 * (y 0) ^ 2 + |y 0|), by dsimp only; linarith [sq_nonneg (y 0)]⟩ := by
  rfl

private lemma diffEx1_markovSub_eq {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ diffEx1Domain) :
    NonemptyInterval.markovSub (diffEx1Phi2 y) (diffEx1Phi1 y) =
      ⟨(2 * (y 0) ^ 2 - 1, -|y 0|), by
        dsimp only
        have habs : |y 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        nlinarith [hy.1, hy.2, habs]⟩ := by
  have habs : |y 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hord1 : 2 * |y 0| ≤ |y 0| + 1 := by linarith
  have hord2 : 2 * (y 0) ^ 2 - 1 ≤ -|y 0| := by nlinarith [hy.1, hy.2, habs]
  have hphi1 : diffEx1Phi1 y = ⟨(2 * |y 0|, |y 0| + 1), hord1⟩ := by
    rw [diffEx1Phi1_apply, NonemptyInterval.unordered_of_le hord1]
  rw [hphi1, diffEx1Phi2_apply]
  ext
  · rw [NonemptyInterval.fst_markovSub]
    dsimp only
    rw [min_eq_right (by linarith)]
    ring
  · rw [NonemptyInterval.snd_markovSub]
    dsimp only
    rw [max_eq_left (by linarith)]
    ring

/-- The origin `0` is an efficient point of `diffEx1Phi2 ⊖_{gH} diffEx1Phi1` on `[-1/2, 1/2]`. -/
theorem isEfficientPoint_diffEx1 :
    IsEfficientPoint
      (fun y ↦ NonemptyInterval.markovSub (diffEx1Phi2 y) (diffEx1Phi1 y)) diffEx1Domain 0 := by
  rw [isEfficientPoint_def]
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ diffEx1Domain := by
    simp only [mem_diffEx1Domain, PiLp.zero_apply, mem_Icc]
    constructor <;> norm_num
  refine ⟨h0, fun y hy hstrict ↦ ?_⟩
  rw [NonemptyInterval.compStrictLe_def] at hstrict
  rw [diffEx1_markovSub_eq hy, diffEx1_markovSub_eq h0] at hstrict
  dsimp only at hstrict
  simp only [PiLp.zero_apply, sq, mul_zero, zero_sub, abs_zero, neg_zero] at hstrict
  have hy0 : y 0 = 0 := by nlinarith [hstrict.1]
  apply hstrict.2.2
  ext <;> simp [hy0]

/-- The origin `0` is not a weak efficient point of `diffEx1Phi2 ⊖_{gH} diffEx1Phi1` on
`[-1/2, 1/2]`. -/
theorem not_isWeakEfficientPoint_diffEx1 :
    ¬ IsWeakEfficientPoint
      (fun y ↦ NonemptyInterval.markovSub (diffEx1Phi2 y) (diffEx1Phi1 y)) diffEx1Domain 0 := by
  intro hweak
  rw [isWeakEfficientPoint_def] at hweak
  let y : EuclideanSpace ℝ (Fin 1) := !₂[(1 / 2 : ℝ)]
  have hy0 : y 0 = 1 / 2 := finOne_vec_apply (1 / 2)
  have hy : y ∈ diffEx1Domain := by
    rw [mem_diffEx1Domain, hy0]
    constructor <;> norm_num
  have hle := hweak.2 y hy
  rw [diffEx1_markovSub_eq hweak.1, diffEx1_markovSub_eq hy, NonemptyInterval.compLe_def] at hle
  have hsnd := hle.2
  dsimp only at hsnd
  rw [PiLp.zero_apply, hy0] at hsnd
  norm_num at hsnd

/-- The subdifferential inclusion fails for `diffEx1Phi1` and `diffEx1Phi2` at `0`. -/
theorem not_ghWeakSubdiff_subset_diffEx1 :
    ¬ (ghWeakSubdiff diffEx1Phi1 diffEx1Domain 0 ⊆
      ghWeakSubdiff diffEx1Phi2 diffEx1Domain 0) := by
  intro hsub
  let p : (Fin 1 → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c} :=
    (fun _ ↦ ⟨(0, 2), by dsimp only; norm_num⟩, ⟨0, le_rfl⟩)
  have hp1 : p ∈ ghWeakSubdiff diffEx1Phi1 diffEx1Domain 0 := by
    rw [mem_ghWeakSubdiff]
    intro y hy
    have habs : |y 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hord1 : 2 * |y 0| ≤ |y 0| + 1 := by linarith
    have hphi1y : diffEx1Phi1 y = ⟨(2 * |y 0|, |y 0| + 1), hord1⟩ := by
      rw [diffEx1Phi1_apply, NonemptyInterval.unordered_of_le hord1]
    have hphi10 : diffEx1Phi1 0 = ⟨(0, 1), by dsimp only; norm_num⟩ := by
      rw [diffEx1Phi1_apply]
      simp only [PiLp.zero_apply, abs_zero, mul_zero, zero_add]
      exact NonemptyInterval.unordered_of_le (by norm_num)
    have hrhs : NonemptyInterval.markovSub (diffEx1Phi1 y) (diffEx1Phi1 0) =
        ⟨(|y 0|, 2 * |y 0|), by dsimp only; linarith [abs_nonneg (y 0)]⟩ := by
      rw [hphi1y, hphi10]
      ext
      · rw [NonemptyInterval.fst_markovSub]
        dsimp only
        rw [min_eq_right (by linarith [abs_nonneg (y 0)])]
        ring
      · rw [NonemptyInterval.snd_markovSub]
        dsimp only
        rw [max_eq_left (by linarith [abs_nonneg (y 0)])]
        ring
    rw [hrhs, NonemptyInterval.compLe_def]
    have hsubg := subgrad_finOne_endpoints y (b := 2) (c := 0) (by norm_num)
    rcases le_total 0 (y 0) with hy0 | hy0
    · obtain ⟨hf, hs⟩ := hsubg.1 hy0
      change _ ≤ |y 0| ∧ _ ≤ 2 * |y 0|
      rw [hf, hs, abs_of_nonneg hy0]
      constructor <;> linarith
    · obtain ⟨hf, hs⟩ := hsubg.2 hy0
      change _ ≤ |y 0| ∧ _ ≤ 2 * |y 0|
      rw [hf, hs, abs_of_nonpos hy0]
      constructor <;> linarith
  have hp2 := hsub hp1
  rw [mem_ghWeakSubdiff] at hp2
  let y : EuclideanSpace ℝ (Fin 1) := !₂[(1 / 4 : ℝ)]
  have hy0 : y 0 = 1 / 4 := finOne_vec_apply (1 / 4)
  have hy : y ∈ diffEx1Domain := by
    rw [mem_diffEx1Domain, hy0]
    constructor <;> norm_num
  have hle := hp2 y hy
  rw [NonemptyInterval.compLe_def] at hle
  have hsubg := (subgrad_finOne_endpoints y (b := 2) (c := 0) (by norm_num)).1
    (by linarith [hy0])
  have hsnd := hle.2
  rw [hsubg.2, diffEx1Phi2_apply, diffEx1Phi2_apply, NonemptyInterval.snd_markovSub] at hsnd
  dsimp only at hsnd
  rw [PiLp.zero_apply, hy0] at hsnd
  norm_num at hsnd

/-! ### Second counterexample: incomparable widths at an efficient point -/

/-- Closed symmetric interval domain `[-1, 1]` in `ℝ¹`. -/
def diffEx2Domain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {y | y 0 ∈ Icc (-1 : ℝ) 1}

/-- Definitional expansion of `diffEx2Domain`. -/
theorem diffEx2Domain_def :
    diffEx2Domain = {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (-1 : ℝ) 1} := by
  rfl

/-- Membership characterization for `diffEx2Domain`. -/
@[simp]
theorem mem_diffEx2Domain {y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ diffEx2Domain ↔ y 0 ∈ Icc (-1 : ℝ) 1 := by
  rfl

private lemma neg_one_mem_diffEx2Domain :
    (!₂[(-1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ diffEx2Domain := by
  rw [mem_diffEx2Domain, finOne_vec_apply]
  constructor <;> norm_num

private lemma pos_one_mem_diffEx2Domain :
    (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ diffEx2Domain := by
  rw [mem_diffEx2Domain, finOne_vec_apply]
  constructor <;> norm_num

/-- Piecewise interval-valued function `[y^3, y]` (for `y ≥ 0`) and `[4y, y]` (for `y < 0`)
on `ℝ¹`. -/
noncomputable def diffEx2Phi1 (y : EuclideanSpace ℝ (Fin 1)) : NonemptyInterval ℝ :=
  if 0 ≤ y 0 then NonemptyInterval.unordered ((y 0) ^ 3) (y 0)
  else NonemptyInterval.unordered (4 * y 0) (y 0)

/-- Definitional expansion of `diffEx2Phi1`. -/
theorem diffEx2Phi1_def :
    diffEx2Phi1 = fun y : EuclideanSpace ℝ (Fin 1) ↦
      if 0 ≤ y 0 then NonemptyInterval.unordered ((y 0) ^ 3) (y 0)
      else NonemptyInterval.unordered (4 * y 0) (y 0) := by
  rfl

/-- Application formula for `diffEx2Phi1`. -/
@[simp]
theorem diffEx2Phi1_apply (y : EuclideanSpace ℝ (Fin 1)) :
    diffEx2Phi1 y =
      if 0 ≤ y 0 then NonemptyInterval.unordered ((y 0) ^ 3) (y 0)
      else NonemptyInterval.unordered (4 * y 0) (y 0) := by
  rfl

/-- Piecewise interval-valued function `[y^3, 5y]` (for `y ≥ 0`) and `[3y, 2y]` (for `y < 0`)
on `ℝ¹`. -/
noncomputable def diffEx2Phi2 (y : EuclideanSpace ℝ (Fin 1)) : NonemptyInterval ℝ :=
  if 0 ≤ y 0 then NonemptyInterval.unordered ((y 0) ^ 3) (5 * y 0)
  else NonemptyInterval.unordered (3 * y 0) (2 * y 0)

/-- Definitional expansion of `diffEx2Phi2`. -/
theorem diffEx2Phi2_def :
    diffEx2Phi2 = fun y : EuclideanSpace ℝ (Fin 1) ↦
      if 0 ≤ y 0 then NonemptyInterval.unordered ((y 0) ^ 3) (5 * y 0)
      else NonemptyInterval.unordered (3 * y 0) (2 * y 0) := by
  rfl

/-- Application formula for `diffEx2Phi2`. -/
@[simp]
theorem diffEx2Phi2_apply (y : EuclideanSpace ℝ (Fin 1)) :
    diffEx2Phi2 y =
      if 0 ≤ y 0 then NonemptyInterval.unordered ((y 0) ^ 3) (5 * y 0)
      else NonemptyInterval.unordered (3 * y 0) (2 * y 0) := by
  rfl

private lemma cube_le_self_of_unit {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 ≤ x := by
  nlinarith [sq_nonneg x]

private lemma diffEx2Phi1_pos {y : EuclideanSpace ℝ (Fin 1)} (h0 : 0 ≤ y 0) (h1 : y 0 ≤ 1) :
    diffEx2Phi1 y = ⟨((y 0) ^ 3, y 0), by dsimp only; exact cube_le_self_of_unit h0 h1⟩ := by
  simp only [diffEx2Phi1_apply, h0, ↓reduceIte]
  exact NonemptyInterval.unordered_of_le (cube_le_self_of_unit h0 h1)

private lemma diffEx2Phi1_neg {y : EuclideanSpace ℝ (Fin 1)} (h0 : y 0 < 0) :
    diffEx2Phi1 y = ⟨(4 * y 0, y 0), by dsimp only; linarith⟩ := by
  simp only [diffEx2Phi1_apply, not_le.mpr h0, ↓reduceIte]
  exact NonemptyInterval.unordered_of_le (by linarith)

private lemma diffEx2Phi2_pos {y : EuclideanSpace ℝ (Fin 1)} (h0 : 0 ≤ y 0) (h1 : y 0 ≤ 1) :
    diffEx2Phi2 y = ⟨((y 0) ^ 3, 5 * y 0), by
      dsimp only; linarith [cube_le_self_of_unit h0 h1]⟩ := by
  simp only [diffEx2Phi2_apply, h0, ↓reduceIte]
  exact NonemptyInterval.unordered_of_le (by linarith [cube_le_self_of_unit h0 h1])

private lemma diffEx2Phi2_neg {y : EuclideanSpace ℝ (Fin 1)} (h0 : y 0 < 0) :
    diffEx2Phi2 y = ⟨(3 * y 0, 2 * y 0), by dsimp only; linarith⟩ := by
  simp only [diffEx2Phi2_apply, not_le.mpr h0, ↓reduceIte]
  exact NonemptyInterval.unordered_of_le (by linarith)

/-- The origin `0` is an efficient point of `diffEx2Phi2 ⊖_{gH} diffEx2Phi1` on `[-1, 1]`. -/
theorem isEfficientPoint_diffEx2 :
    IsEfficientPoint
      (fun y ↦ NonemptyInterval.markovSub (diffEx2Phi2 y) (diffEx2Phi1 y)) diffEx2Domain 0 := by
  rw [isEfficientPoint_def]
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ diffEx2Domain := by
    simp only [mem_diffEx2Domain, PiLp.zero_apply, mem_Icc]
    constructor <;> norm_num
  refine ⟨h0, fun y hy hstrict ↦ ?_⟩
  have hval0 : NonemptyInterval.markovSub (diffEx2Phi2 0) (diffEx2Phi1 0) = 0 := by
    ext <;> simp [diffEx2Phi1_apply, diffEx2Phi2_apply]
  rw [hval0, NonemptyInterval.compStrictLe_def] at hstrict
  rcases le_or_gt 0 (y 0) with hy0 | hy0
  · rw [diffEx2Phi1_pos hy0 hy.2, diffEx2Phi2_pos hy0 hy.2] at hstrict
    have hsnd := hstrict.2.1
    rw [NonemptyInterval.snd_markovSub] at hsnd
    change max ((y 0) ^ 3 - (y 0) ^ 3) (5 * y 0 - y 0) ≤ 0 at hsnd
    have h4y : 4 * y 0 ≤ 0 := by linarith [le_max_right ((y 0) ^ 3 - (y 0) ^ 3) (5 * y 0 - y 0)]
    have hyz : y 0 = 0 := by linarith
    apply hstrict.2.2
    ext <;> simp [hyz]
  · rw [diffEx2Phi1_neg hy0, diffEx2Phi2_neg hy0] at hstrict
    have hsnd := hstrict.2.1
    rw [NonemptyInterval.snd_markovSub] at hsnd
    change max (3 * y 0 - 4 * y 0) (2 * y 0 - y 0) ≤ 0 at hsnd
    have hneg : -y 0 ≤ 0 := by linarith [le_max_left (3 * y 0 - 4 * y 0) (2 * y 0 - y 0)]
    linarith

/-- On `[-1, 1]`, `∂^w diffEx2Phi1(0)` is not contained in `∂^w diffEx2Phi2(0)`. -/
theorem not_ghWeakSubdiff_subset_diffEx2_12 :
    ¬ (ghWeakSubdiff diffEx2Phi1 diffEx2Domain 0 ⊆
      ghWeakSubdiff diffEx2Phi2 diffEx2Domain 0) := by
  intro hsub
  let p : (Fin 1 → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c} :=
    (fun _ ↦ ⟨(0, 2.5), by dsimp only; norm_num⟩, ⟨1.5, by norm_num⟩)
  have hp1 : p ∈ ghWeakSubdiff diffEx2Phi1 diffEx2Domain 0 := by
    rw [mem_ghWeakSubdiff]
    intro y hy
    have hz1 : diffEx2Phi1 0 = 0 := by ext <;> simp [diffEx2Phi1_apply]
    rw [hz1, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def]
    have hsubg := subgrad_finOne_endpoints y (b := 2.5) (c := 1.5) (by norm_num)
    rcases le_or_gt 0 (y 0) with hy0 | hy0
    · obtain ⟨hf, hs⟩ := hsubg.1 hy0
      rw [diffEx2Phi1_pos hy0 hy.2]
      change _ ≤ (y 0) ^ 3 ∧ _ ≤ y 0
      rw [hf, hs]
      exact ⟨by linarith [pow_nonneg hy0 3], by linarith⟩
    · obtain ⟨hf, hs⟩ := hsubg.2 hy0.le
      rw [diffEx2Phi1_neg hy0]
      change _ ≤ 4 * y 0 ∧ _ ≤ y 0
      rw [hf, hs]
      constructor <;> linarith
  have hp2 := hsub hp1
  rw [mem_ghWeakSubdiff] at hp2
  let y : EuclideanSpace ℝ (Fin 1) := !₂[(-1 : ℝ)]
  have hy0 : y 0 = -1 := finOne_vec_apply (-1)
  have hle := hp2 y neg_one_mem_diffEx2Domain
  have hz2 : diffEx2Phi2 0 = 0 := by ext <;> simp [diffEx2Phi2_apply]
  rw [hz2, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def] at hle
  have hsubg := (subgrad_finOne_endpoints y (b := 2.5) (c := 1.5) (by norm_num)).2
    (by linarith [hy0])
  have hsnd := hle.2
  rw [hsubg.2, diffEx2Phi2_neg (by linarith [hy0])] at hsnd
  dsimp only at hsnd
  linarith [hy0, hsnd]

/-- On `[-1, 1]`, `∂^w diffEx2Phi2(0)` is not contained in `∂^w diffEx2Phi1(0)`. -/
theorem not_ghWeakSubdiff_subset_diffEx2_21 :
    ¬ (ghWeakSubdiff diffEx2Phi2 diffEx2Domain 0 ⊆
      ghWeakSubdiff diffEx2Phi1 diffEx2Domain 0) := by
  intro hsub
  let p : (Fin 1 → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c} :=
    (fun _ ↦ ⟨(0, 5), by dsimp only; norm_num⟩, ⟨2, by norm_num⟩)
  have hp2 : p ∈ ghWeakSubdiff diffEx2Phi2 diffEx2Domain 0 := by
    rw [mem_ghWeakSubdiff]
    intro y hy
    have hz2 : diffEx2Phi2 0 = 0 := by ext <;> simp [diffEx2Phi2_apply]
    rw [hz2, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def]
    have hsubg := subgrad_finOne_endpoints y (b := 5) (c := 2) (by norm_num)
    rcases le_or_gt 0 (y 0) with hy0 | hy0
    · obtain ⟨hf, hs⟩ := hsubg.1 hy0
      rw [diffEx2Phi2_pos hy0 hy.2]
      change _ ≤ (y 0) ^ 3 ∧ _ ≤ 5 * y 0
      rw [hf, hs]
      exact ⟨by linarith [pow_nonneg hy0 3], by linarith⟩
    · obtain ⟨hf, hs⟩ := hsubg.2 hy0.le
      rw [diffEx2Phi2_neg hy0]
      change _ ≤ 3 * y 0 ∧ _ ≤ 2 * y 0
      rw [hf, hs]
      constructor <;> linarith
  have hp1 := hsub hp2
  rw [mem_ghWeakSubdiff] at hp1
  let y : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
  have hy0 : y 0 = 1 := finOne_vec_apply 1
  have hle := hp1 y pos_one_mem_diffEx2Domain
  have hz1 : diffEx2Phi1 0 = 0 := by ext <;> simp [diffEx2Phi1_apply]
  rw [hz1, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def] at hle
  have hsubg := (subgrad_finOne_endpoints y (b := 5) (c := 2) (by norm_num)).1
    (by linarith [hy0])
  have hsnd := hle.2
  rw [hsubg.2, diffEx2Phi1_pos (by linarith [hy0]) (by linarith [hy0])] at hsnd
  dsimp only at hsnd
  linarith [hy0, hsnd]

/-! ### Non-sufficiency counterexample and swapped witness -/

/-- Piecewise interval-valued function `[y^3, y]` (for `y ≥ 0`) and `[3y, (3/2)y]` (for `y < 0`)
on `ℝ¹`. -/
noncomputable def remExPhi1 (y : EuclideanSpace ℝ (Fin 1)) : NonemptyInterval ℝ :=
  if 0 ≤ y 0 then NonemptyInterval.unordered ((y 0) ^ 3) (y 0)
  else NonemptyInterval.unordered (3 * y 0) (3 / 2 * y 0)

/-- Definitional expansion of `remExPhi1`. -/
theorem remExPhi1_def :
    remExPhi1 = fun y : EuclideanSpace ℝ (Fin 1) ↦
      if 0 ≤ y 0 then NonemptyInterval.unordered ((y 0) ^ 3) (y 0)
      else NonemptyInterval.unordered (3 * y 0) (3 / 2 * y 0) := by
  rfl

/-- Application formula for `remExPhi1`. -/
@[simp]
theorem remExPhi1_apply (y : EuclideanSpace ℝ (Fin 1)) :
    remExPhi1 y =
      if 0 ≤ y 0 then NonemptyInterval.unordered ((y 0) ^ 3) (y 0)
      else NonemptyInterval.unordered (3 * y 0) (3 / 2 * y 0) := by
  rfl

/-- Piecewise interval-valued function `[y^3 + y^2, 2y^2 + y]` (for `y ≥ 0`) and `[3y, 2y]`
(for `y < 0`) on `ℝ¹`. -/
noncomputable def remExPhi2 (y : EuclideanSpace ℝ (Fin 1)) : NonemptyInterval ℝ :=
  if 0 ≤ y 0 then NonemptyInterval.unordered ((y 0) ^ 3 + (y 0) ^ 2) (2 * (y 0) ^ 2 + y 0)
  else NonemptyInterval.unordered (3 * y 0) (2 * y 0)

/-- Definitional expansion of `remExPhi2`. -/
theorem remExPhi2_def :
    remExPhi2 = fun y : EuclideanSpace ℝ (Fin 1) ↦
      if 0 ≤ y 0 then NonemptyInterval.unordered ((y 0) ^ 3 + (y 0) ^ 2) (2 * (y 0) ^ 2 + y 0)
      else NonemptyInterval.unordered (3 * y 0) (2 * y 0) := by
  rfl

/-- Application formula for `remExPhi2`. -/
@[simp]
theorem remExPhi2_apply (y : EuclideanSpace ℝ (Fin 1)) :
    remExPhi2 y =
      if 0 ≤ y 0 then NonemptyInterval.unordered ((y 0) ^ 3 + (y 0) ^ 2) (2 * (y 0) ^ 2 + y 0)
      else NonemptyInterval.unordered (3 * y 0) (2 * y 0) := by
  rfl

private lemma remExPhi1_pos {y : EuclideanSpace ℝ (Fin 1)} (h0 : 0 ≤ y 0) (h1 : y 0 ≤ 1) :
    remExPhi1 y = ⟨((y 0) ^ 3, y 0), by dsimp only; exact cube_le_self_of_unit h0 h1⟩ := by
  simp only [remExPhi1_apply, h0, ↓reduceIte]
  exact NonemptyInterval.unordered_of_le (cube_le_self_of_unit h0 h1)

private lemma remExPhi1_neg {y : EuclideanSpace ℝ (Fin 1)} (h0 : y 0 < 0) :
    remExPhi1 y = ⟨(3 * y 0, 3 / 2 * y 0), by dsimp only; linarith⟩ := by
  simp only [remExPhi1_apply, not_le.mpr h0, ↓reduceIte]
  exact NonemptyInterval.unordered_of_le (by linarith)

private lemma remExPhi2_pos {y : EuclideanSpace ℝ (Fin 1)} (h0 : 0 ≤ y 0) (h1 : y 0 ≤ 1) :
    remExPhi2 y = ⟨((y 0) ^ 3 + (y 0) ^ 2, 2 * (y 0) ^ 2 + y 0), by
      dsimp only; linarith [cube_le_self_of_unit h0 h1, sq_nonneg (y 0)]⟩ := by
  simp only [remExPhi2_apply, h0, ↓reduceIte]
  exact NonemptyInterval.unordered_of_le
    (by linarith [cube_le_self_of_unit h0 h1, sq_nonneg (y 0)])

private lemma remExPhi2_neg {y : EuclideanSpace ℝ (Fin 1)} (h0 : y 0 < 0) :
    remExPhi2 y = ⟨(3 * y 0, 2 * y 0), by dsimp only; linarith⟩ := by
  simp only [remExPhi2_apply, not_le.mpr h0, ↓reduceIte]
  exact NonemptyInterval.unordered_of_le (by linarith)

/-- On `[-1, 1]`, the `gH`-weak subdifferential `∂^w remExPhi2(0)` is contained in
`∂^w remExPhi1(0)`. -/
theorem ghWeakSubdiff_remExPhi2_subset_remExPhi1 :
    ghWeakSubdiff remExPhi2 diffEx2Domain 0 ⊆ ghWeakSubdiff remExPhi1 diffEx2Domain 0 := by
  intro p hp
  rw [mem_ghWeakSubdiff] at hp ⊢
  have hz1 : remExPhi1 0 = 0 := by ext <;> simp [remExPhi1_apply]
  have hz2 : remExPhi2 0 = 0 := by ext <;> simp [remExPhi2_apply]
  let q : NonemptyInterval ℝ := NonemptyInterval.markovSub (p.1 0) (NonemptyInterval.pure p.2.1)
  have hscale : ∀ {s : ℝ} (hs : 0 ≤ s),
      NonemptyInterval.markovSub (ivDot ((!₂[s] : EuclideanSpace ℝ (Fin 1)) - 0) p.1)
        (NonemptyInterval.pure (p.2.1 * ‖(!₂[s] : EuclideanSpace ℝ (Fin 1)) - 0‖)) = s • q := by
    intro s hs
    rw [sub_zero, ivDot_finOne, norm_finOne, finOne_vec_apply, abs_of_nonneg hs]
    change NonemptyInterval.markovSub (s • p.1 0) (NonemptyInterval.pure (p.2.1 * s)) =
      s • NonemptyInterval.markovSub (p.1 0) (NonemptyInterval.pure p.2.1)
    rw [NonemptyInterval.smul_markovSub, NonemptyInterval.smul_pure, mul_comm s p.2.1]
  have hpos_bound : ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      q.fst ≤ s ^ 2 + s ∧ q.snd ≤ 2 * s + 1 := by
    intro s hs0 hs1
    let z : EuclideanSpace ℝ (Fin 1) := !₂[s]
    have hz0 : z 0 = s := finOne_vec_apply s
    have hzdom : z ∈ diffEx2Domain := by
      rw [mem_diffEx2Domain, hz0]
      exact ⟨by linarith, hs1⟩
    have hle := hp z hzdom
    rw [hz2, NonemptyInterval.markovSub_zero, hscale hs0.le,
      remExPhi2_pos (by linarith [hz0, hs0]) (by linarith [hz0, hs1]),
      NonemptyInterval.compLe_def, NonemptyInterval.smul_of_nonneg hs0.le] at hle
    dsimp only at hle
    rw [hz0] at hle
    exact ⟨le_of_mul_le_mul_left (by nlinarith [hle.1]) hs0,
      le_of_mul_le_mul_left (by nlinarith [hle.2]) hs0⟩
  have hqfst : q.fst ≤ 0 := by
    by_contra hgt
    push Not at hgt
    let s : ℝ := min 1 (q.fst / 3)
    have hs0 : 0 < s := lt_min zero_lt_one (by linarith)
    have hs1 : s ≤ 1 := min_le_left _ _
    have hbd := (hpos_bound hs0 hs1).1
    have hs3 : s ≤ q.fst / 3 := min_le_right _ _
    nlinarith
  have hqsnd : q.snd ≤ 1 := by
    by_contra hgt
    push Not at hgt
    let s : ℝ := min 1 ((q.snd - 1) / 3)
    have hs0 : 0 < s := lt_min zero_lt_one (by linarith)
    have hs1 : s ≤ 1 := min_le_left _ _
    have hbd := (hpos_bound hs0 hs1).2
    have hs3 : s ≤ (q.snd - 1) / 3 := min_le_right _ _
    linarith
  intro y hy
  rw [hz1, NonemptyInterval.markovSub_zero]
  rcases le_or_gt 0 (y 0) with hy0 | hy0
  · have hy_eq : y = (!₂[y 0] : EuclideanSpace ℝ (Fin 1)) := by
      ext i
      fin_cases i
      simp
    have hlhs : NonemptyInterval.markovSub (ivDot (y - 0) p.1)
        (NonemptyInterval.pure (p.2.1 * ‖y - 0‖)) = y 0 • q := by
      conv_lhs => rw [hy_eq]
      exact hscale hy0
    rw [hlhs, remExPhi1_pos hy0 hy.2, NonemptyInterval.compLe_def,
      NonemptyInterval.smul_of_nonneg hy0]
    change y 0 * q.fst ≤ (y 0) ^ 3 ∧ y 0 * q.snd ≤ y 0
    refine ⟨?_, ?_⟩
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hy0 hqfst) (by positivity)
    · nlinarith
  · have hle := hp y hy
    rw [hz2, NonemptyInterval.markovSub_zero] at hle
    have h21 : NonemptyInterval.compLe (remExPhi2 y) (remExPhi1 y) := by
      rw [remExPhi2_neg hy0, remExPhi1_neg hy0, NonemptyInterval.compLe_def]
      exact ⟨le_rfl, by dsimp only; linarith⟩
    exact NonemptyInterval.compLe_trans hle h21

/-- On `[-1, 1]`, the `gH`-weak subdifferential `∂^w remExPhi1(0)` is not contained in
`∂^w remExPhi2(0)`. -/
theorem not_ghWeakSubdiff_remExPhi1_subset_remExPhi2 :
    ¬ (ghWeakSubdiff remExPhi1 diffEx2Domain 0 ⊆
      ghWeakSubdiff remExPhi2 diffEx2Domain 0) := by
  intro hsub
  let p : (Fin 1 → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c} :=
    (fun _ ↦ ⟨(0, 1.5), by dsimp only; norm_num⟩, ⟨1.5, by norm_num⟩)
  have hp1 : p ∈ ghWeakSubdiff remExPhi1 diffEx2Domain 0 := by
    rw [mem_ghWeakSubdiff]
    intro y hy
    have hz1 : remExPhi1 0 = 0 := by ext <;> simp [remExPhi1_apply]
    rw [hz1, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def]
    have hsubg := subgrad_finOne_endpoints y (b := 1.5) (c := 1.5) (by norm_num)
    rcases le_or_gt 0 (y 0) with hy0 | hy0
    · obtain ⟨hf, hs⟩ := hsubg.1 hy0
      rw [remExPhi1_pos hy0 hy.2]
      change _ ≤ (y 0) ^ 3 ∧ _ ≤ y 0
      rw [hf, hs]
      exact ⟨by linarith [pow_nonneg hy0 3], by linarith⟩
    · obtain ⟨hf, hs⟩ := hsubg.2 hy0.le
      rw [remExPhi1_neg hy0]
      change _ ≤ 3 * y 0 ∧ _ ≤ 3 / 2 * y 0
      rw [hf, hs]
      constructor <;> linarith
  have hp2 := hsub hp1
  rw [mem_ghWeakSubdiff] at hp2
  let y : EuclideanSpace ℝ (Fin 1) := !₂[(-1 : ℝ)]
  have hy0 : y 0 = -1 := finOne_vec_apply (-1)
  have hle := hp2 y neg_one_mem_diffEx2Domain
  have hz2 : remExPhi2 0 = 0 := by ext <;> simp [remExPhi2_apply]
  rw [hz2, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def] at hle
  have hsubg := (subgrad_finOne_endpoints y (b := 1.5) (c := 1.5) (by norm_num)).2
    (by linarith [hy0])
  have hsnd := hle.2
  rw [hsubg.2, remExPhi2_neg (by linarith [hy0])] at hsnd
  dsimp only at hsnd
  linarith [hy0, hsnd]

/-- The origin `0` is not a weak efficient point of `remExPhi2 ⊖_{gH} remExPhi1` on `[-1, 1]`. -/
theorem not_isWeakEfficientPoint_remEx :
    ¬ IsWeakEfficientPoint
      (fun y ↦ NonemptyInterval.markovSub (remExPhi2 y) (remExPhi1 y)) diffEx2Domain 0 := by
  intro hweak
  rw [isWeakEfficientPoint_def] at hweak
  let y : EuclideanSpace ℝ (Fin 1) := !₂[(-1 : ℝ)]
  have hy0 : y 0 = -1 := finOne_vec_apply (-1)
  have hle := hweak.2 y neg_one_mem_diffEx2Domain
  have hz : NonemptyInterval.markovSub (remExPhi2 0) (remExPhi1 0) = 0 := by
    ext <;> simp [remExPhi1_apply, remExPhi2_apply]
  rw [hz, NonemptyInterval.compLe_def] at hle
  have hfst := hle.1
  rw [remExPhi1_neg (by linarith [hy0]), remExPhi2_neg (by linarith [hy0]),
    NonemptyInterval.fst_markovSub] at hfst
  dsimp only at hfst
  rw [NonemptyInterval.toProd_zero, Prod.fst_zero, hy0] at hfst
  norm_num at hfst

/-- Interval-valued function equal to `remExPhi2` on `ℝ¹`, serving as the subtracted term in the
non-sufficiency witness. -/
noncomputable def remExSwappedPhi1 (y : EuclideanSpace ℝ (Fin 1)) : NonemptyInterval ℝ :=
  remExPhi2 y

/-- Definitional expansion of `remExSwappedPhi1`. -/
theorem remExSwappedPhi1_def : remExSwappedPhi1 = remExPhi2 := by
  rfl

/-- Application formula for `remExSwappedPhi1`. -/
@[simp]
theorem remExSwappedPhi1_apply (y : EuclideanSpace ℝ (Fin 1)) :
    remExSwappedPhi1 y = remExPhi2 y := by
  rfl

/-- Interval-valued function equal to `remExPhi1` on `ℝ¹`, serving as the minuend in the
non-sufficiency witness. -/
noncomputable def remExSwappedPhi2 (y : EuclideanSpace ℝ (Fin 1)) : NonemptyInterval ℝ :=
  remExPhi1 y

/-- Definitional expansion of `remExSwappedPhi2`. -/
theorem remExSwappedPhi2_def : remExSwappedPhi2 = remExPhi1 := by
  rfl

/-- Application formula for `remExSwappedPhi2`. -/
@[simp]
theorem remExSwappedPhi2_apply (y : EuclideanSpace ℝ (Fin 1)) :
    remExSwappedPhi2 y = remExPhi1 y := by
  rfl

/-- For the swapped pair, the inclusion `∂^w remExSwappedPhi1(0) ⊆ ∂^w remExSwappedPhi2(0)` holds
on `[-1, 1]`. -/
theorem ghWeakSubdiff_remExSwappedPhi1_subset_remExSwappedPhi2 :
    ghWeakSubdiff remExSwappedPhi1 diffEx2Domain 0 ⊆
      ghWeakSubdiff remExSwappedPhi2 diffEx2Domain 0 := by
  simpa [remExSwappedPhi1_def, remExSwappedPhi2_def] using
    ghWeakSubdiff_remExPhi2_subset_remExPhi1

/-- Yet `0` fails to be a weak efficient point of `remExSwappedPhi2 ⊖_{gH} remExSwappedPhi1`,
witnessing that the subdifferential inclusion is not sufficient for weak efficiency. -/
theorem not_isWeakEfficientPoint_remExSwapped :
    ¬ IsWeakEfficientPoint
      (fun y ↦ NonemptyInterval.markovSub (remExSwappedPhi2 y) (remExSwappedPhi1 y))
      diffEx2Domain 0 := by
  intro hweak
  rw [isWeakEfficientPoint_def] at hweak
  let y : EuclideanSpace ℝ (Fin 1) := !₂[(1 / 2 : ℝ)]
  have hy0 : y 0 = 1 / 2 := finOne_vec_apply (1 / 2)
  have hy : y ∈ diffEx2Domain := by
    rw [mem_diffEx2Domain, hy0]
    constructor <;> norm_num
  have hle := hweak.2 y hy
  have hz : NonemptyInterval.markovSub (remExSwappedPhi2 0) (remExSwappedPhi1 0) = 0 := by
    ext <;>
      simp [remExSwappedPhi1_apply, remExSwappedPhi2_apply, remExPhi1_apply, remExPhi2_apply]
  rw [hz, NonemptyInterval.compLe_def] at hle
  have hfst := hle.1
  rw [remExSwappedPhi1_apply, remExSwappedPhi2_apply,
    remExPhi1_pos (by linarith [hy0]) (by linarith [hy0]),
    remExPhi2_pos (by linarith [hy0]) (by linarith [hy0]),
    NonemptyInterval.fst_markovSub] at hfst
  dsimp only at hfst
  rw [NonemptyInterval.toProd_zero, Prod.fst_zero, hy0] at hfst
  norm_num at hfst

/-! ### Augmented normal cone optimality condition -/

section IndicatorExt

attribute [local instance] Classical.propDecidable

/-- Extended-interval indicator function of `Y ⊆ ℝ^n`, taking the zero interval `.finite 0` on `Y`
and `.posInf` outside `Y`. -/
noncomputable def indicatorExt {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ExtendedInterval :=
  if y ∈ Y then .finite 0 else .posInf

/-- Definitional expansion of `indicatorExt`. -/
theorem indicatorExt_def {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n))) :
    indicatorExt Y = fun y ↦ if y ∈ Y then .finite 0 else .posInf := by
  rfl

/-- On `Y`, the extended indicator function `indicatorExt Y` evaluates to `.finite 0`. -/
@[simp]
theorem indicatorExt_of_mem {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y) :
    indicatorExt Y y = .finite 0 := by
  simp [indicatorExt, hy]

/-- Outside `Y`, the extended indicator function `indicatorExt Y` evaluates to `.posInf`. -/
@[simp]
theorem indicatorExt_of_notMem {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ Y) :
    indicatorExt Y y = .posInf := by
  simp [indicatorExt, hy]

/-- The extended `gH`-weak subdifferential on `ℝ^n` of `indicatorExt Y` relative to base value `0`
equals the augmented normal cone `augNormalCone Y u`. -/
theorem ghWeakSubdiffExt_indicatorExt_eq_augNormalCone {n : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    ghWeakSubdiffExt (indicatorExt Y) univ u 0 = augNormalCone Y u := by
  ext p
  simp only [mem_ghWeakSubdiffExt, mem_univ, forall_true_left, mem_augNormalCone]
  constructor
  · intro hp y hy
    simpa [indicatorExt_of_mem hy, NonemptyInterval.markovSub_self] using hp y
  · intro hp y
    by_cases hy : y ∈ Y
    · simpa [indicatorExt_of_mem hy, NonemptyInterval.markovSub_self] using hp y hy
    · simp [indicatorExt_of_notMem hy]

/-- Extending an interval-valued function `Ψ` outside `Y` by `+∞` (representing `Ψ ⊕ δ_Y`) has the
same `gH`-weak subdifferential on `ℝ^n` relative to `Ψ u` as `Ψ` on `Y`. -/
theorem ghWeakSubdiffExt_add_indicatorExt {n : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    ghWeakSubdiffExt (fun y ↦ if y ∈ Y then .finite (Ψ y) else .posInf) univ u (Ψ u) =
      ghWeakSubdiff Ψ Y u := by
  ext p
  simp only [mem_ghWeakSubdiffExt, mem_univ, forall_true_left, mem_ghWeakSubdiff]
  constructor
  · intro hp y hy
    simpa [hy] using hp y
  · intro hp y
    by_cases hy : y ∈ Y
    · simpa [hy] using hp y hy
    · simp [hy]

end IndicatorExt

/-- Two compact real intervals sum to `0` if and only if they are opposite singleton intervals. -/
theorem nonemptyInterval_add_eq_zero_iff (a b : NonemptyInterval ℝ) :
    a + b = 0 ↔ ∃ r : ℝ, a = NonemptyInterval.pure r ∧ b = NonemptyInterval.pure (-r) := by
  constructor
  · intro hab
    have hfst : a.fst + b.fst = 0 := congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) hab
    have hsnd : a.snd + b.snd = 0 := congrArg (fun x : NonemptyInterval ℝ ↦ x.snd) hab
    have ha : a.fst = a.snd := by linarith [a.fst_le_snd, b.fst_le_snd]
    have hb : b.fst = b.snd := by linarith [a.fst_le_snd, b.fst_le_snd]
    refine ⟨a.fst, ?_, ?_⟩
    · ext <;> simp [ha]
    · ext <;> simp <;> linarith
  · rintro ⟨r, rfl, rfl⟩
    ext <;> simp

/-- Optimality condition via the augmented normal cone: for `u ∈ Y`, `u` is a weak efficient
point of `Ψ` on `Y` if and only if `(0, 0) ∈ ∂^w Ψ(u) ⊕ N^c_Y(u)`. -/
theorem isWeakEfficientPoint_iff_zero_mem_add_augNormalCone {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Y) :
    IsWeakEfficientPoint Ψ Y u ↔
      ((0 : Fin n → NonemptyInterval ℝ), (⟨0, le_rfl⟩ : {c : ℝ // 0 ≤ c})) ∈
        weakSubgradSetAdd (ghWeakSubdiff Ψ Y u) (augNormalCone Y u) := by
  rw [isWeakEfficientPoint_def, mem_weakSubgradSetAdd, ← ghWeakSubdiffExt_add_indicatorExt,
    ← ghWeakSubdiffExt_indicatorExt_eq_augNormalCone]
  constructor
  · rintro ⟨_, hle⟩
    refine ⟨((0 : Fin n → NonemptyInterval ℝ), ⟨0, le_rfl⟩), ?_,
      ((0 : Fin n → NonemptyInterval ℝ), ⟨0, le_rfl⟩), ?_, ?_⟩
    · rw [ghWeakSubdiffExt_add_indicatorExt, mem_ghWeakSubdiff]
      intro y hy
      simpa using (compLe_iff_zero_compLe_markovSub (Ψ u) (Ψ y)).mp (hle y hy)
    · rw [ghWeakSubdiffExt_indicatorExt_eq_augNormalCone, mem_augNormalCone]
      intro y _
      simp [NonemptyInterval.compLe_refl]
    · refine Prod.ext ?_ (Subtype.ext ?_)
      · simp
      · simp
  · rintro ⟨p₁, hp₁, p₂, hp₂, hpair⟩
    rw [ghWeakSubdiffExt_add_indicatorExt] at hp₁
    rw [ghWeakSubdiffExt_indicatorExt_eq_augNormalCone] at hp₂
    refine ⟨hu, fun y hy ↦ ?_⟩
    have hc_sum : (0 : ℝ) = p₁.2.1 + p₂.2.1 := by
      simpa [weakSubgradPairAdd_snd_val] using
        congrArg (fun p : (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c} ↦ p.2.1) hpair
    have hc₁ : p₁.2.1 = 0 := by linarith [p₁.2.2, p₂.2.2]
    have hc₂ : p₂.2.1 = 0 := by linarith [p₁.2.2, p₂.2.2]
    have hvec_sum : ∀ i, p₁.1 i + p₂.1 i = 0 := fun i ↦ by
      simpa [weakSubgradPairAdd_fst, ivVecAdd_apply] using
        (congrFun (congrArg Prod.fst hpair) i).symm
    have hdot_sum : ivDot (y - u) p₁.1 + ivDot (y - u) p₂.1 = 0 := by
      rw [ivDot_def, ivDot_def, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← NonemptyInterval.smul_add_real, hvec_sum i, NonemptyInterval.smul_zero]
    obtain ⟨r, hr₁, hr₂⟩ := (nonemptyInterval_add_eq_zero_iff _ _).mp hdot_sum
    rw [mem_augNormalCone] at hp₂
    have hneg_r : NonemptyInterval.compLe (NonemptyInterval.pure (-r)) 0 := by
      simpa [hr₂, hc₂] using hp₂ y hy
    have hr_nonneg : 0 ≤ r := by
      rw [pure_compLe_iff, NonemptyInterval.toProd_zero, Prod.fst_zero] at hneg_r
      linarith
    rw [mem_ghWeakSubdiff] at hp₁
    have hsub := hp₁ y hy
    rw [hr₁, hc₁, zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero] at hsub
    have h0_markov : NonemptyInterval.compLe 0 (NonemptyInterval.markovSub (Ψ y) (Ψ u)) :=
      NonemptyInterval.compLe_trans (pure_compLe_iff.mpr hr_nonneg) hsub
    exact (compLe_iff_zero_compLe_markovSub (Ψ u) (Ψ y)).mpr h0_markov

/-! ### Intended-domain joint non-vacuity witnesses -/

/-- Joint non-vacuity witness on `ℝ²` for `isWeakEfficientPoint_iff_zero_mem_add_augNormalCone`:
a genuinely non-pure IVF `Ψ` on the nonnegative quadrant `Y` attains weak efficiency at `0` with
a non-zero pure decomposition `(G₁, 0) ∈ ∂^w Ψ(0)` and `(G₂, 0) ∈ N^c_Y(0)` summing to
`(0, 0)`. -/
theorem exists_nonpure_augNormalCone_decomposition :
    ∃ (Y : Set (EuclideanSpace ℝ (Fin 2)))
      (Ψ : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (G₁ G₂ : Fin 2 → NonemptyInterval ℝ) (c₁ c₂ : {c : ℝ // 0 ≤ c}),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Y ∧
      (Ψ 0).fst < (Ψ 0).snd ∧
      G₁ ≠ 0 ∧ G₂ ≠ 0 ∧
      (G₁, c₁) ∈ ghWeakSubdiff Ψ Y 0 ∧
      (G₂, c₂) ∈ augNormalCone Y 0 ∧
      weakSubgradPairAdd (G₁, c₁) (G₂, c₂) =
        ((0 : Fin 2 → NonemptyInterval ℝ), ⟨0, le_rfl⟩) ∧
      IsWeakEfficientPoint Ψ Y 0 := by
  let Y : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ y 0 ∧ 0 ≤ y 1}
  let Ψ : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
    fun y ↦ NonemptyInterval.unordered (y 0 + y 1) (2 * (y 0 + y 1) + 1)
  let G₁ : Fin 2 → NonemptyInterval ℝ := fun _ ↦ NonemptyInterval.pure 1
  let G₂ : Fin 2 → NonemptyInterval ℝ := fun _ ↦ NonemptyInterval.pure (-1)
  let c₀ : {c : ℝ // 0 ≤ c} := ⟨0, le_rfl⟩
  have h0Y : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Y := ⟨le_rfl, le_rfl⟩
  have hnonpure : (Ψ 0).fst < (Ψ 0).snd := by
    simp only [Ψ, PiLp.zero_apply, add_zero, mul_zero, zero_add]
    rw [NonemptyInterval.unordered_of_le (by norm_num)]
    norm_num
  have hG₁_ne : G₁ ≠ 0 := by
    intro h
    have h0 := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) (congrFun h 0)
    simp only [G₁, Pi.zero_apply, NonemptyInterval.pure_fst, NonemptyInterval.toProd_zero,
      Prod.fst_zero] at h0
    norm_num at h0
  have hG₂_ne : G₂ ≠ 0 := by
    intro h
    have h0 := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) (congrFun h 0)
    simp only [G₂, Pi.zero_apply, NonemptyInterval.pure_fst, NonemptyInterval.toProd_zero,
      Prod.fst_zero] at h0
    norm_num at h0
  have hG₁_mem : (G₁, c₀) ∈ ghWeakSubdiff Ψ Y 0 := by
    rw [mem_ghWeakSubdiff]
    intro y hy
    have hs : 0 ≤ y 0 + y 1 := add_nonneg hy.1 hy.2
    have hPsi0 : Ψ 0 = ⟨(0, 1), by dsimp only; norm_num⟩ := by
      simp only [Ψ, PiLp.zero_apply, add_zero, mul_zero, zero_add]
      exact NonemptyInterval.unordered_of_le (by norm_num)
    have hPsiy : Ψ y = ⟨(y 0 + y 1, 2 * (y 0 + y 1) + 1), by dsimp only; linarith⟩ :=
      NonemptyInterval.unordered_of_le (by linarith)
    have hdot : ivDot (y - 0) G₁ = NonemptyInterval.pure (y 0 + y 1) := by
      rw [sub_zero, ivDot_def, Fin.sum_univ_two]
      dsimp only [G₁]
      rw [NonemptyInterval.smul_pure, NonemptyInterval.smul_pure, mul_one, mul_one]
      ext <;> simp
    rw [hdot, hPsiy, hPsi0, NonemptyInterval.compLe_def]
    simp only [c₀, zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero,
      NonemptyInterval.pure_fst, NonemptyInterval.pure_snd, NonemptyInterval.fst_markovSub,
      NonemptyInterval.snd_markovSub]
    refine ⟨le_min (by linarith) (by linarith), le_max_of_le_right (by linarith)⟩
  have hG₂_mem : (G₂, c₀) ∈ augNormalCone Y 0 := by
    rw [mem_augNormalCone]
    intro y hy
    have hs : 0 ≤ y 0 + y 1 := add_nonneg hy.1 hy.2
    have hdot : ivDot (y - 0) G₂ = NonemptyInterval.pure (-(y 0 + y 1)) := by
      rw [sub_zero, ivDot_def, Fin.sum_univ_two]
      dsimp only [G₂]
      rw [NonemptyInterval.smul_pure, NonemptyInterval.smul_pure]
      ext <;> simp <;> ring
    rw [hdot]
    simp only [c₀, zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero,
      NonemptyInterval.compLe_def, NonemptyInterval.pure_fst, NonemptyInterval.pure_snd,
      NonemptyInterval.toProd_zero, Prod.fst_zero, Prod.snd_zero]
    exact ⟨by linarith, by linarith⟩
  have hpair : weakSubgradPairAdd (G₁, c₀) (G₂, c₀) =
      ((0 : Fin 2 → NonemptyInterval ℝ), c₀) := by
    refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext ?_)
    · rw [weakSubgradPairAdd_fst, ivVecAdd_apply]
      ext <;> simp [G₁, G₂]
    · simp [c₀]
  have hweak : IsWeakEfficientPoint Ψ Y 0 :=
    (isWeakEfficientPoint_iff_zero_mem_add_augNormalCone h0Y).mpr
      (mem_weakSubgradSetAdd.mpr ⟨(G₁, c₀), hG₁_mem, (G₂, c₀), hG₂_mem, hpair.symm⟩)
  exact ⟨Y, Ψ, G₁, G₂, c₀, c₀, h0Y, hnonpure, hG₁_ne, hG₂_ne, hG₁_mem, hG₂_mem, hpair, hweak⟩

/-- Joint non-vacuity witness on `ℝ²` for
`ghWeakSubdiff_subset_of_weakEfficient_markovSub_of_width`: two distinct non-pure IVFs on the
nonnegative quadrant with ordered widths and a non-pure weak subgradient transported from `Φ₁`
to `Φ₂`. -/
theorem exists_nonpure_ghWeakSubdiff_subset_of_width :
    ∃ (Y : Set (EuclideanSpace ℝ (Fin 2)))
      (Φ₁ Φ₂ : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (G : Fin 2 → NonemptyInterval ℝ) (c : {c : ℝ // 0 ≤ c}),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Y ∧
      (Φ₁ 0).fst < (Φ₁ 0).snd ∧
      (Φ₂ 0).fst < (Φ₂ 0).snd ∧
      Φ₁ 0 ≠ Φ₂ 0 ∧
      (G 0).fst < (G 0).snd ∧
      IsWeakEfficientPoint (fun y ↦ NonemptyInterval.markovSub (Φ₂ y) (Φ₁ y)) Y 0 ∧
      (∀ y ∈ Y, (Φ₁ y).length ≤ (Φ₂ y).length) ∧
      (G, c) ∈ ghWeakSubdiff Φ₁ Y 0 ∧
      (G, c) ∈ ghWeakSubdiff Φ₂ Y 0 := by
  let Y : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ y 0 ∧ 0 ≤ y 1}
  let Φ₁ : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
    fun y ↦ NonemptyInterval.unordered (y 0 + y 1) (2 * (y 0 + y 1) + 1)
  let Φ₂ : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
    fun y ↦ NonemptyInterval.unordered (2 * (y 0 + y 1)) (4 * (y 0 + y 1) + 3)
  let G : Fin 2 → NonemptyInterval ℝ := fun _ ↦ ⟨(1, 2), by dsimp only; norm_num⟩
  let c₀ : {c : ℝ // 0 ≤ c} := ⟨0, le_rfl⟩
  have h0Y : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Y := ⟨le_rfl, le_rfl⟩
  have hΦ₁_val : ∀ (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ Y),
      Φ₁ y = ⟨(y 0 + y 1, 2 * (y 0 + y 1) + 1), by
        dsimp only; linarith [add_nonneg hy.1 hy.2]⟩ := fun y hy ↦
    NonemptyInterval.unordered_of_le (by linarith [add_nonneg hy.1 hy.2])
  have hΦ₂_val : ∀ (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ Y),
      Φ₂ y = ⟨(2 * (y 0 + y 1), 4 * (y 0 + y 1) + 3), by
        dsimp only; linarith [add_nonneg hy.1 hy.2]⟩ := fun y hy ↦
    NonemptyInterval.unordered_of_le (by linarith [add_nonneg hy.1 hy.2])
  have hnp1 : (Φ₁ 0).fst < (Φ₁ 0).snd := by
    rw [hΦ₁_val 0 h0Y]
    norm_num
  have hnp2 : (Φ₂ 0).fst < (Φ₂ 0).snd := by
    rw [hΦ₂_val 0 h0Y]
    norm_num
  have hne : Φ₁ 0 ≠ Φ₂ 0 := by
    intro h
    have hsnd := congrArg (fun a : NonemptyInterval ℝ ↦ a.snd) h
    rw [hΦ₁_val 0 h0Y, hΦ₂_val 0 h0Y] at hsnd
    dsimp only at hsnd
    norm_num [PiLp.zero_apply] at hsnd
  have hnpG : (G 0).fst < (G 0).snd := by
    dsimp only [G]
    norm_num
  have hlen : ∀ y ∈ Y, (Φ₁ y).length ≤ (Φ₂ y).length := by
    intro y hy
    rw [hΦ₁_val y hy, hΦ₂_val y hy, NonemptyInterval.length, NonemptyInterval.length]
    dsimp only
    linarith [add_nonneg hy.1 hy.2]
  have hweak : IsWeakEfficientPoint (fun y ↦ NonemptyInterval.markovSub (Φ₂ y) (Φ₁ y)) Y 0 := by
    rw [isWeakEfficientPoint_def]
    refine ⟨h0Y, fun y hy ↦ ?_⟩
    rw [fst_markovSub_of_length_le (hlen 0 h0Y) |> fun _ ↦ NonemptyInterval.compLe_def,
      fst_markovSub_of_length_le (hlen 0 h0Y),
      snd_markovSub_of_length_le (hlen 0 h0Y),
      fst_markovSub_of_length_le (hlen y hy),
      snd_markovSub_of_length_le (hlen y hy),
      hΦ₁_val 0 h0Y, hΦ₂_val 0 h0Y, hΦ₁_val y hy, hΦ₂_val y hy]
    dsimp only
    simp only [PiLp.zero_apply]
    constructor <;> linarith [add_nonneg hy.1 hy.2]
  have hG₁ : (G, c₀) ∈ ghWeakSubdiff Φ₁ Y 0 := by
    rw [mem_ghWeakSubdiff]
    intro y hy
    have hdot : ivDot (y - 0) G = ⟨(y 0 + y 1, 2 * (y 0 + y 1)), by
        dsimp only; linarith [add_nonneg hy.1 hy.2]⟩ := by
      rw [sub_zero, ivDot_def, Fin.sum_univ_two]
      rw [NonemptyInterval.smul_of_nonneg hy.1, NonemptyInterval.smul_of_nonneg hy.2]
      ext
      · simp [G]
      · simp [G]
        ring
    rw [hdot, hΦ₁_val 0 h0Y, hΦ₁_val y hy, NonemptyInterval.compLe_def]
    simp only [c₀, zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero,
      NonemptyInterval.fst_markovSub, NonemptyInterval.snd_markovSub, PiLp.zero_apply]
    refine ⟨le_min (by linarith [add_nonneg hy.1 hy.2]) (by linarith [add_nonneg hy.1 hy.2]),
      le_max_of_le_right (by linarith [add_nonneg hy.1 hy.2])⟩
  have hG₂ : (G, c₀) ∈ ghWeakSubdiff Φ₂ Y 0 :=
    ghWeakSubdiff_subset_of_weakEfficient_markovSub_of_width hweak (.inr hlen) hG₁
  exact ⟨Y, Φ₁, Φ₂, G, c₀, h0Y, hnp1, hnp2, hne, hnpG, hweak, hlen, hG₁, hG₂⟩

end Papers.arxiv_2210_01387
