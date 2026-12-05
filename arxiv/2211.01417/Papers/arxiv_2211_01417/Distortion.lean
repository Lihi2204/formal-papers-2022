module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Balister, Béla Bollobás, Robert Morris,
   Julian Sahasrabudhe, and Marius Tiba, "Erdős covering systems", arXiv:2211.01417v1
   (Acta Math. Hungar. 161 (2020), 540-549), https://arxiv.org/abs/2211.01417. Original paper
   copyright (c) 2020-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_01417.Hyperplanes

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Distortion Method (Section 3)

Formalization of Section 3 (`\label{sec:distortion}`) from Balister, Bollobás, Morris,
Sahasrabudhe, and Tiba, *Erdős covering systems* (`arXiv:2211.01417v1`), including both the constant
distortion parameter `δ ∈ [0, 1/2]` and the round-dependent schedule `δ : Fin n → ℝ` (used for
the quantitative minimum-modulus bound `\label{thm:Hough}`):

- Round partition `roundHyperplanes` (`𝒜_k = {A ∈ 𝒜 : max F(A) = k}`), round covered sets
  `roundCoveredPrefix` (`B_k ⊆ Q_k`), and covered-proportion functions `alphaRound` (`α_k(x)`).
- Prefix probability measures `distortionMeasure` (`Pr_k` on `Q_k`) and uniform extensions
  `distortionMeasureFull` (`Pr_k` on `Q`), supporting an arbitrary round schedule `δ : Fin n → ℝ`
  as well as constant `δ : ℝ` (`fun _ ↦ δ`).
- Measure-preservation (`distortionMeasureFull_succ_eq_of_isPrefixMeasurable`, `\label{obs:Qmeas}`),
  fiber-growth domination (`distortionMeasureFull_succ_le`, `\label{e:dom}`), and the
  round-`k` measure bound (`distortionMeasure_roundCoveredPrefix_le`, `\label{eq:bound:on:Bk}`).
- Quantitative union bound (`not_coversBox_of_distortion_lt_one`, `\label{thm:general}`) with
  explicit nonemptiness guard `∀ A ∈ 𝒜, A.fixedCoords.Nonempty` (i.e. `univ S ∉ 𝒜`), and
  constant-`δ` specialization `not_coversBox_of_const_distortion_lt_one`.
- Formal disproof of the literal `thm:general` statement lacking `F(A) ≠ ∅`:
  `errata_lemma32_literal_false_of_univ_mem`.

## Main declarations

- `Papers.«arxiv-2211.01417».BoxCover.roundHyperplanes`, `BoxCover.roundCoveredPrefix`,
  `BoxCover.alphaRound`, `BoxCover.distortionFactor`, `BoxCover.distortionMeasure`,
  `BoxCover.distortionMeasureFull`, `BoxCover.distortionExpectation`
- `BoxCover.sum_distortionMeasure_snoc_eq`, `BoxCover.distortionMeasure_sum_eq_one`,
  `BoxCover.distortionMeasureFull_sum_eq_one`, `BoxCover.distortionMeasureFull_nonneg`
- `BoxCover.distortionMeasureFull_succ_eq_of_isPrefixMeasurable` (`\label{obs:Qmeas}`),
  `BoxCover.distortionMeasureFull_succ_le` (`\label{e:dom}`),
  `BoxCover.distortionMeasure_roundCoveredPrefix_le` (`\label{eq:bound:on:Bk}`)
- `BoxCover.not_coversBox_of_distortion_lt_one` (`\label{thm:general}`, generalized schedule),
  `BoxCover.not_coversBox_of_const_distortion_lt_one` (`\label{thm:general}`, constant `δ`),
  `BoxCover.errata_lemma32_literal_false_of_univ_mem`

## Source correspondence

- `main.tex` (`arXiv:2211.01417v1`, Section 3, lines 136–208;
  Section 4 lines 237–244).
-/

@[expose] public section

namespace Papers.arxiv_2211_01417

namespace BoxCover

/-! ### 1. Round Partition, Covered Sets, and Fiber Proportions -/

section RoundSets

variable {n : ℕ} {S : Fin n → Type*}

/-- The hyperplanes in `𝒜` revealed at round `k` (`0 ≤ k < n`), i.e., those with nonempty
`fixedCoords` whose maximum element is `k`: `𝒜_k = { A ∈ 𝒜 : max(F(A)) = k }`. -/
def roundHyperplanes (𝒜 : Finset (Hyperplane S)) (k : ℕ) : Finset (Hyperplane S) :=
  𝒜.filter fun A ↦ (∃ hk : k < n, ⟨k, hk⟩ ∈ A.fixedCoords) ∧
    ∀ i ∈ A.fixedCoords, i.1 ≤ k

/-- Definitional unfolding of `BoxCover.roundHyperplanes`. -/
lemma roundHyperplanes_def (𝒜 : Finset (Hyperplane S)) (k : ℕ) :
    roundHyperplanes 𝒜 k = 𝒜.filter fun A ↦ (∃ hk : k < n, ⟨k, hk⟩ ∈ A.fixedCoords) ∧
      ∀ i ∈ A.fixedCoords, i.1 ≤ k := rfl

@[simp, grind =]
lemma mem_roundHyperplanes_iff {𝒜 : Finset (Hyperplane S)} {k : ℕ} {A : Hyperplane S} :
    A ∈ roundHyperplanes 𝒜 k ↔
      A ∈ 𝒜 ∧ (∃ hk : k < n, ⟨k, hk⟩ ∈ A.fixedCoords) ∧ ∀ i ∈ A.fixedCoords, i.1 ≤ k := by
  simp [roundHyperplanes]

lemma mem_roundHyperplanes_fixedCoords_subset {𝒜 : Finset (Hyperplane S)} {k : ℕ}
    {A : Hyperplane S} (hA : A ∈ roundHyperplanes 𝒜 k) :
    A.fixedCoords ⊆ Hyperplane.prefixCoords n (k + 1) := by
  intro i hi
  rw [Hyperplane.mem_prefixCoords_iff]
  have hle := ((mem_roundHyperplanes_iff.mp hA).2.2 i hi)
  omega

lemma roundHyperplanes_mem_fixedCoords {𝒜 : Finset (Hyperplane S)} {k : ℕ} (hk : k < n)
    {A : Hyperplane S} (hA : A ∈ roundHyperplanes 𝒜 k) :
    ⟨k, hk⟩ ∈ A.fixedCoords := by
  obtain ⟨_, ⟨_, hmem⟩, _⟩ := mem_roundHyperplanes_iff.mp hA
  exact hmem

lemma roundHyperplanes_pairwiseDisjoint (𝒜 : Finset (Hyperplane S)) {k₁ k₂ : ℕ}
    (hne : k₁ ≠ k₂) : Disjoint (roundHyperplanes 𝒜 k₁) (roundHyperplanes 𝒜 k₂) := by
  rw [Finset.disjoint_left]
  intro A h1 h2
  obtain ⟨_, ⟨hk₁, hm₁⟩, hle₁⟩ := mem_roundHyperplanes_iff.mp h1
  obtain ⟨_, ⟨hk₂, hm₂⟩, hle₂⟩ := mem_roundHyperplanes_iff.mp h2
  exact hne (Nat.le_antisymm (hle₂ ⟨k₁, hk₁⟩ hm₁) (hle₁ ⟨k₂, hk₂⟩ hm₂))

lemma mem_roundHyperplanes_of_nonempty {𝒜 : Finset (Hyperplane S)} {A : Hyperplane S}
    (hA : A ∈ 𝒜) (hne : A.fixedCoords.Nonempty) :
    ∃ k : ℕ, k < n ∧ A ∈ roundHyperplanes 𝒜 k := by
  let Sval := A.fixedCoords.image Fin.val
  have hSne : Sval.Nonempty := hne.image Fin.val
  let k := Sval.max' hSne
  have hk_mem : k ∈ Sval := Finset.max'_mem Sval hSne
  rcases Finset.mem_image.mp hk_mem with ⟨i, hi, hik⟩
  have hk_lt : k < n := hik ▸ i.2
  refine ⟨k, hk_lt, mem_roundHyperplanes_iff.mpr ⟨hA, ⟨hk_lt, ?_⟩, ?_⟩⟩
  · have : (⟨k, hk_lt⟩ : Fin n) = i := Fin.ext hik.symm
    exact this ▸ hi
  · intro j hj
    exact Finset.le_max' Sval j.1 (Finset.mem_image_of_mem Fin.val hj)

/-- Subset of `Q_{k+1}` covered by hyperplanes revealed in round `k`
(`B_k` as a `Finset Q_{k+1}`). -/
def roundCoveredPrefix [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) {k : ℕ} (hk : k < n) : Finset (PrefixBox S (k + 1) hk) :=
  Finset.univ.filter fun x ↦ ∃ A ∈ roundHyperplanes 𝒜 k, x ∈ A.toPrefix (k + 1) hk

/-- Definitional unfolding of `BoxCover.roundCoveredPrefix`. -/
lemma roundCoveredPrefix_def [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) {k : ℕ} (hk : k < n) :
    roundCoveredPrefix 𝒜 hk =
      Finset.univ.filter fun x ↦ ∃ A ∈ roundHyperplanes 𝒜 k, x ∈ A.toPrefix (k + 1) hk := rfl

@[simp, grind =]
lemma mem_roundCoveredPrefix_iff [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {𝒜 : Finset (Hyperplane S)} {k : ℕ} (hk : k < n) {x : PrefixBox S (k + 1) hk} :
    x ∈ roundCoveredPrefix 𝒜 hk ↔ ∃ A ∈ roundHyperplanes 𝒜 k, x ∈ A.toPrefix (k + 1) hk := by
  simp [roundCoveredPrefix]

lemma projPrefix_mem_roundCoveredPrefix_iff [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {𝒜 : Finset (Hyperplane S)} {k : ℕ} (hk : k < n) {x : (i : Fin n) → S i} :
    projPrefix (k + 1) hk x ∈ roundCoveredPrefix 𝒜 hk ↔
      ∃ A ∈ roundHyperplanes 𝒜 k, x ∈ A := by
  rw [mem_roundCoveredPrefix_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA, hx⟩
    exact ⟨A, hA, (Hyperplane.mem_toPrefix_iff_of_subset hk
      (mem_roundHyperplanes_fixedCoords_subset hA) x).mp hx⟩
  · rintro ⟨A, hA, hx⟩
    exact ⟨A, hA, (Hyperplane.mem_toPrefix_iff_of_subset hk
      (mem_roundHyperplanes_fixedCoords_subset hA) x).mpr hx⟩

/-- The fiber of elements `y ∈ S_k` such that `(x, y) ∈ B_k`. -/
def roundFiber [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) {k : ℕ} (hk : k < n) (x : PrefixBox S k (Nat.le_of_lt hk)) :
    Finset (S ⟨k, hk⟩) :=
  Finset.univ.filter fun y ↦ prefixSnoc hk x y ∈ roundCoveredPrefix 𝒜 hk

/-- Definitional unfolding of `BoxCover.roundFiber`. -/
lemma roundFiber_def [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) {k : ℕ} (hk : k < n) (x : PrefixBox S k (Nat.le_of_lt hk)) :
    roundFiber 𝒜 hk x =
      Finset.univ.filter fun y ↦ prefixSnoc hk x y ∈ roundCoveredPrefix 𝒜 hk := rfl

@[simp, grind =]
lemma mem_roundFiber_iff [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {𝒜 : Finset (Hyperplane S)} {k : ℕ} (hk : k < n) {x : PrefixBox S k (Nat.le_of_lt hk)}
    {y : S ⟨k, hk⟩} :
    y ∈ roundFiber 𝒜 hk x ↔ prefixSnoc hk x y ∈ roundCoveredPrefix 𝒜 hk := by
  simp [roundFiber]

/-- The covered proportion `α_k(x) = |{y ∈ S_k : (x, y) ∈ B_k}| / |S_k|` on the fiber over `x`. -/
noncomputable def alphaRound [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) {k : ℕ} (hk : k < n) (x : PrefixBox S k (Nat.le_of_lt hk)) : ℝ :=
  ((roundFiber 𝒜 hk x).card : ℝ) / (Fintype.card (S ⟨k, hk⟩) : ℝ)

/-- Definitional unfolding of `BoxCover.alphaRound`. -/
lemma alphaRound_def [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) {k : ℕ} (hk : k < n) (x : PrefixBox S k (Nat.le_of_lt hk)) :
    alphaRound 𝒜 hk x =
      ((roundFiber 𝒜 hk x).card : ℝ) / (Fintype.card (S ⟨k, hk⟩) : ℝ) := rfl

lemma alphaRound_nonneg [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) {k : ℕ} (hk : k < n) (x : PrefixBox S k (Nat.le_of_lt hk)) :
    0 ≤ alphaRound 𝒜 hk x := by
  rw [alphaRound_def]; positivity

lemma alphaRound_le_one [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) {k : ℕ} (hk : k < n) (x : PrefixBox S k (Nat.le_of_lt hk)) :
    alphaRound 𝒜 hk x ≤ 1 := by
  rw [alphaRound_def]
  have hle : (roundFiber 𝒜 hk x).card ≤ Fintype.card (S ⟨k, hk⟩) :=
    (Finset.card_le_univ _).trans_eq rfl
  by_cases h0 : Fintype.card (S ⟨k, hk⟩) = 0
  · have : (roundFiber 𝒜 hk x).card = 0 := by omega
    simp [this, h0]
  · have hpos : (0 : ℝ) < Fintype.card (S ⟨k, hk⟩) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast hle

lemma alphaRound_eq_zero_of_empty [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {𝒜 : Finset (Hyperplane S)} {k : ℕ} (hk : k < n) (hmt : roundHyperplanes 𝒜 k = ∅)
    (x : PrefixBox S k (Nat.le_of_lt hk)) : alphaRound 𝒜 hk x = 0 := by
  have hfb : roundFiber 𝒜 hk x = ∅ := by
    ext y
    simp [hmt]
  simp [alphaRound_def, hfb]

end RoundSets

/-! ### 2. The Distortion Measures `Pr_k` on `Q_k` and `Q` -/

section Measures

variable {n : ℕ} {S : Fin n → Type*}

/-- One-step fiber distortion multiplier:
- on `(x, y) ∈ B_k`: `max(0, (α - δ) / (α (1 - δ)))` (taking value `0` when `α = 0` or `δ = 1`),
- on `(x, y) ∉ B_k`: `min(1 / (1 - α), 1 / (1 - δ))` (matching `1 / (1 - δ)` when `α = 1`).
When `δ ∈ [0, 1)` and `α ∈ [0, 1]`, the weighted fiber average equals `1`. -/
noncomputable def distortionFactor (δ α : ℝ) (mem : Bool) : ℝ :=
  if α ≤ δ then
    if mem then 0 else (1 - α)⁻¹
  else
    if mem then (α - δ) / (α * (1 - δ)) else (1 - δ)⁻¹

/-- Definitional unfolding of `BoxCover.distortionFactor`. -/
lemma distortionFactor_def (δ α : ℝ) (mem : Bool) :
    distortionFactor δ α mem =
      (if α ≤ δ then
        if mem then 0 else (1 - α)⁻¹
      else
        if mem then (α - δ) / (α * (1 - δ)) else (1 - δ)⁻¹) := rfl

lemma distortionFactor_nonneg {δ α : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hα1 : α ≤ 1) (mem : Bool) : 0 ≤ distortionFactor δ α mem := by
  rw [distortionFactor_def]
  split_ifs with hle hm
  · exact le_rfl
  · exact inv_nonneg.mpr (sub_nonneg.mpr hα1)
  · have hα_pos : 0 < α := lt_of_le_of_lt hδ0 (lt_of_not_ge hle)
    exact div_nonneg (sub_nonneg.mpr (le_of_not_ge hle)) (mul_pos hα_pos (sub_pos.mpr hδ1)).le
  · exact inv_nonneg.mpr (sub_pos.mpr hδ1).le

lemma distortionFactor_le_inv_one_sub {δ α : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (mem : Bool) : distortionFactor δ α mem ≤ (1 - δ)⁻¹ := by
  rw [distortionFactor_def]
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  split_ifs with hle hm
  · exact inv_nonneg.mpr h1δ.le
  · have hα_lt1 : α < 1 := lt_of_le_of_lt hle hδ1
    rw [inv_le_inv₀ (sub_pos.mpr hα_lt1) h1δ]
    linarith
  · have hα_pos : 0 < α := lt_of_le_of_lt hδ0 (lt_of_not_ge hle)
    have hnum : (α - δ) / α ≤ 1 := by
      rw [div_le_one hα_pos]; linarith
    calc (α - δ) / (α * (1 - δ))
        = ((α - δ) / α) / (1 - δ) := by rw [div_div, mul_comm α (1 - δ)]
      _ ≤ 1 / (1 - δ) := div_le_div_of_nonneg_right hnum h1δ.le
      _ = (1 - δ)⁻¹ := one_div _
  · exact le_rfl

lemma distortionFactor_true_eq_max {δ α : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) :
    distortionFactor δ α true = max 0 ((α - δ) / (α * (1 - δ))) := by
  rw [distortionFactor_def]
  by_cases hle : α ≤ δ
  · simp only [hle, ↓reduceIte]
    exact (max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
      (mul_nonneg hα0 (sub_pos.mpr hδ1).le))).symm
  · have hα_pos : 0 < α := lt_of_le_of_lt hδ0 (lt_of_not_ge hle)
    simp only [hle, ↓reduceIte]
    exact (max_eq_right (div_nonneg (sub_nonneg.mpr (le_of_not_ge hle))
      (mul_pos hα_pos (sub_pos.mpr hδ1)).le)).symm

lemma distortionFactor_true_eq_div_zero_if_le {δ α : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    α * distortionFactor δ α true = max 0 (α - δ) / (1 - δ) := by
  rw [distortionFactor_def]
  by_cases hle : α ≤ δ
  · simp only [hle, ↓reduceIte, mul_zero, max_eq_left (sub_nonpos.mpr hle), zero_div]
  · have hα_pos : 0 < α := lt_of_le_of_lt hδ0 (lt_of_not_ge hle)
    simp only [hle, ↓reduceIte, max_eq_right (sub_nonneg.mpr (le_of_not_ge hle))]
    field_simp [hα_pos.ne', (sub_pos.mpr hδ1).ne']

lemma distortionFactor_false_eq_min {δ α : ℝ} (hδ1 : δ < 1) (hα1 : α < 1) :
    distortionFactor δ α false = min (1 - α)⁻¹ (1 - δ)⁻¹ := by
  rw [distortionFactor_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  by_cases hle : α ≤ δ
  · simp only [hle, ↓reduceIte, Bool.false_eq_true]
    exact (min_eq_left (inv_anti₀ h1δ (by linarith))).symm
  · simp only [hle, ↓reduceIte, Bool.false_eq_true]
    exact (min_eq_right (inv_anti₀ h1α (by linarith))).symm

lemma distortionFactor_fiber_balance {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {s : ℕ} {m : ℕ} (hs : 0 < s) (hm : m ≤ s) :
    let α : ℝ := (m : ℝ) / (s : ℝ)
    ((m : ℝ) * distortionFactor δ α true +
      ((s - m : ℕ) : ℝ) * distortionFactor δ α false) / (s : ℝ) = 1 := by
  intro α
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hcast : ((s - m : ℕ) : ℝ) = (s : ℝ) - (m : ℝ) := Nat.cast_sub hm
  rw [hcast, distortionFactor_def, distortionFactor_def]
  by_cases hle : α ≤ δ
  · have hα_lt1 : α < 1 := lt_of_le_of_lt hle hδ1
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
    have hsm : (s : ℝ) - (m : ℝ) = (s : ℝ) * (1 - α) := by
      dsimp only [α]; field_simp [hs_pos.ne']
    simp only [hle, ↓reduceIte, Bool.false_eq_true, mul_zero, zero_add, hsm]
    field_simp [hs_pos.ne', h1α_pos.ne']
  · have hα_pos : 0 < α := lt_of_le_of_lt hδ0 (lt_of_not_ge hle)
    have hm_eq : (m : ℝ) = α * (s : ℝ) := by
      dsimp only [α]; field_simp [hs_pos.ne']
    have hsm_eq : (s : ℝ) - (m : ℝ) = (1 - α) * (s : ℝ) := by
      dsimp only [α]; field_simp [hs_pos.ne']
    rw [hm_eq] at hsm_eq
    simp only [hle, ↓reduceIte, Bool.false_eq_true]
    rw [hm_eq, hsm_eq]
    field_simp [hs_pos.ne', hα_pos.ne', h1δ.ne']
    ring

/-- The prefix probability measure `Pr_k` on `PrefixBox S k hk` (`0 ≤ k ≤ n`) with round distortion
schedule `δ : Fin n → ℝ`.
At step `k + 1`, multiplies `Pr_k(x) / |S_k|` by `distortionFactor (δ k) (α_k(x)) mem`. -/
noncomputable def distortionMeasure [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) (δ : Fin n → ℝ) :
    (k : ℕ) → (hk : k ≤ n) → PrefixBox S k hk → ℝ
  | 0, _, _ => 1
  | k + 1, hk, z =>
      let hk_lt : k < n := hk
      let x := prefixInit hk_lt z
      let mem : Bool := decide (z ∈ roundCoveredPrefix 𝒜 hk_lt)
      distortionFactor (δ ⟨k, hk_lt⟩) (alphaRound 𝒜 hk_lt x) mem *
        (distortionMeasure 𝒜 δ k (Nat.le_of_lt hk_lt) x / (Fintype.card (S ⟨k, hk_lt⟩) : ℝ))

@[simp]
lemma distortionMeasure_zero [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) (δ : Fin n → ℝ) (h0 : 0 ≤ n)
    (z : PrefixBox S 0 h0) : distortionMeasure 𝒜 δ 0 h0 z = 1 := by
  simp [distortionMeasure]

lemma distortionMeasure_succ [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) (δ : Fin n → ℝ) {k : ℕ} (hk : k < n)
    (z : PrefixBox S (k + 1) hk) :
    distortionMeasure 𝒜 δ (k + 1) hk z =
      distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk (prefixInit hk z))
        (decide (z ∈ roundCoveredPrefix 𝒜 hk)) *
        (distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) (prefixInit hk z) /
          (Fintype.card (S ⟨k, hk⟩) : ℝ)) := by
  rfl

lemma distortionMeasure_snoc [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) (δ : Fin n → ℝ) {k : ℕ} (hk : k < n)
    (x : PrefixBox S k (Nat.le_of_lt hk)) (y : S ⟨k, hk⟩) :
    distortionMeasure 𝒜 δ (k + 1) hk (prefixSnoc hk x y) =
      distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk x)
        (decide (prefixSnoc hk x y ∈ roundCoveredPrefix 𝒜 hk)) *
        (distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x /
          (Fintype.card (S ⟨k, hk⟩) : ℝ)) := by
  rw [distortionMeasure_succ, prefixInit_prefixSnoc]

lemma distortionMeasure_nonneg [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) :
    ∀ k : ℕ, ∀ (hk : k ≤ n) (z : PrefixBox S k hk),
      0 ≤ distortionMeasure 𝒜 δ k hk z
  | 0, _, _ => by simp
  | k + 1, hk, z => by
      have ih := distortionMeasure_nonneg 𝒜 hδ k (Nat.le_of_lt hk) (prefixInit hk z)
      have hfac := distortionFactor_nonneg (hδ ⟨k, hk⟩).1 (hδ ⟨k, hk⟩).2
        (alphaRound_le_one 𝒜 hk (prefixInit hk z))
        (decide (z ∈ roundCoveredPrefix 𝒜 hk))
      rw [distortionMeasure_succ]
      exact mul_nonneg hfac (div_nonneg ih (Nat.cast_nonneg _))

/-- Fiber marginal identity: summing `Pr_{k+1}(x, y)` over `y ∈ S_k` recovers `Pr_k(x)`. -/
theorem sum_distortionMeasure_snoc_eq [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k : ℕ} (hk : k < n)
    (x : PrefixBox S k (Nat.le_of_lt hk)) :
    (∑ y : S ⟨k, hk⟩, distortionMeasure 𝒜 δ (k + 1) hk (prefixSnoc hk x y)) =
      distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x := by
  have hs_pos : 0 < Fintype.card (S ⟨k, hk⟩) := by have := hS ⟨k, hk⟩; omega
  simp_rw [distortionMeasure_snoc]
  have hsplit :
      (∑ y : S ⟨k, hk⟩, distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk x)
          (decide (prefixSnoc hk x y ∈ roundCoveredPrefix 𝒜 hk)) *
        (distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x / (Fintype.card (S ⟨k, hk⟩) : ℝ))) =
        (∑ _ ∈ roundFiber 𝒜 hk x,
          distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk x) true *
            (distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x / (Fintype.card (S ⟨k, hk⟩) : ℝ))) +
        (∑ _ ∈ Finset.univ \ roundFiber 𝒜 hk x,
          distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk x) false *
            (distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x / (Fintype.card (S ⟨k, hk⟩) : ℝ))) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (roundFiber 𝒜 hk x)), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hmem : prefixSnoc hk x y ∈ roundCoveredPrefix 𝒜 hk :=
        (@mem_roundFiber_iff _ _ _ _ _ _ hk x y).mp hy
      simp [hmem]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hnot : prefixSnoc hk x y ∉ roundCoveredPrefix 𝒜 hk := by
        rw [Finset.mem_sdiff] at hy
        exact mt (@mem_roundFiber_iff _ _ _ _ _ _ hk x y).mpr hy.2
      simp [hnot]
  rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcard_sdiff : (Finset.univ \ roundFiber 𝒜 hk x).card =
      Fintype.card (S ⟨k, hk⟩) - (roundFiber 𝒜 hk x).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  rw [hcard_sdiff]
  have hbal := distortionFactor_fiber_balance (hδ ⟨k, hk⟩).1 (hδ ⟨k, hk⟩).2 hs_pos
    ((Finset.card_le_univ (roundFiber 𝒜 hk x)).trans_eq rfl)
  change (((roundFiber 𝒜 hk x).card : ℝ) * distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk x) true +
      ((Fintype.card (S ⟨k, hk⟩) - (roundFiber 𝒜 hk x).card : ℕ) : ℝ) *
        distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk x) false) /
      (Fintype.card (S ⟨k, hk⟩) : ℝ) = 1 at hbal
  calc ((roundFiber 𝒜 hk x).card : ℝ) *
          (distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk x) true *
            (distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x / (Fintype.card (S ⟨k, hk⟩) : ℝ))) +
        ((Fintype.card (S ⟨k, hk⟩) - (roundFiber 𝒜 hk x).card : ℕ) : ℝ) *
          (distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk x) false *
            (distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x / (Fintype.card (S ⟨k, hk⟩) : ℝ)))
      = (((roundFiber 𝒜 hk x).card : ℝ) * distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk x) true +
          ((Fintype.card (S ⟨k, hk⟩) - (roundFiber 𝒜 hk x).card : ℕ) : ℝ) *
            distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk x) false) /
          (Fintype.card (S ⟨k, hk⟩) : ℝ) * distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x := by
          ring
    _ = 1 * distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x := by rw [hbal]
    _ = distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x := one_mul _

/-- Total mass identity on `PrefixBox S k hk`: `∑_{z : Q_k} Pr_k(z) = 1`. -/
theorem distortionMeasure_sum_eq_one [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) :
    ∀ k : ℕ, ∀ (hk : k ≤ n),
      (∑ z : PrefixBox S k hk, distortionMeasure 𝒜 δ k hk z) = 1
  | 0, hk => by
      have hsub : Subsingleton (PrefixBox S 0 hk) :=
        ⟨fun f g ↦ funext fun i ↦ Fin.elim0 i⟩
      have huniq : Unique (PrefixBox S 0 hk) :=
        ⟨⟨fun i ↦ Fin.elim0 i⟩, fun f ↦ funext fun i ↦ Fin.elim0 i⟩
      simp
  | k + 1, hk => by
      rw [← Equiv.sum_comp (prefixSplitEquiv S hk).symm
        (fun z ↦ distortionMeasure 𝒜 δ (k + 1) hk z),
        Fintype.sum_prod_type]
      simp_rw [prefixSplitEquiv_symm_apply, sum_distortionMeasure_snoc_eq hS 𝒜 hδ hk]
      exact distortionMeasure_sum_eq_one hS 𝒜 hδ k (Nat.le_of_lt hk)

/-- Uniform extension of `Pr_k` on `PrefixBox S k hk` to `Q = (i : Fin n) → S i`:
`Pr_k(x) = Pr_k(projPrefix k hk x) / ∏_{i ≥ k} |S_i|`. -/
noncomputable def distortionMeasureFull [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) (δ : Fin n → ℝ) (k : ℕ) (hk : k ≤ n)
    (x : (i : Fin n) → S i) : ℝ :=
  distortionMeasure 𝒜 δ k hk (projPrefix k hk x) /
    (∏ j : Fin (n - k), (Fintype.card (S ⟨k + j.1, by omega⟩) : ℝ))

/-- Definitional unfolding of `BoxCover.distortionMeasureFull`. -/
lemma distortionMeasureFull_def [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) (δ : Fin n → ℝ) (k : ℕ) (hk : k ≤ n)
    (x : (i : Fin n) → S i) :
    distortionMeasureFull 𝒜 δ k hk x =
      distortionMeasure 𝒜 δ k hk (projPrefix k hk x) /
        (∏ j : Fin (n - k), (Fintype.card (S ⟨k + j.1, by omega⟩) : ℝ)) := rfl

lemma distortionMeasureFull_nonneg [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) (k : ℕ) (hk : k ≤ n)
    (x : (i : Fin n) → S i) : 0 ≤ distortionMeasureFull 𝒜 δ k hk x := by
  rw [distortionMeasureFull_def]
  exact div_nonneg (distortionMeasure_nonneg 𝒜 hδ k hk _)
    (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Total mass identity on `Q`: `∑_{x : Q} Pr_k(x) = 1`. -/
theorem distortionMeasureFull_sum_eq_one [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) (k : ℕ) (hk : k ≤ n) :
    (∑ x : (i : Fin n) → S i, distortionMeasureFull 𝒜 δ k hk x) = 1 := by
  have hprod_pos : 0 < ∏ j : Fin (n - k), (Fintype.card (S ⟨k + j.1, by omega⟩) : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (by have := hS ⟨k + j.1, by omega⟩; omega)
  rw [← Equiv.sum_comp (prefixTailEquiv S k hk).symm
    (fun x ↦ distortionMeasureFull 𝒜 δ k hk x), Fintype.sum_prod_type]
  have hterm : ∀ (p : PrefixBox S k hk) (q : (j : Fin (n - k)) → S ⟨k + j.1, by omega⟩),
      distortionMeasureFull 𝒜 δ k hk ((prefixTailEquiv S k hk).symm (p, q)) =
        distortionMeasure 𝒜 δ k hk p /
          (∏ j : Fin (n - k), (Fintype.card (S ⟨k + j.1, by omega⟩) : ℝ)) := by
    intro p q
    rw [distortionMeasureFull_def]
    have hproj : projPrefix k hk ((prefixTailEquiv S k hk).symm (p, q)) = p := by
      have h := (prefixTailEquiv S k hk).apply_symm_apply (p, q)
      exact congrArg Prod.fst h
    rw [hproj]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi, Nat.cast_prod]
  have hsum : (∑ x : PrefixBox S k hk,
      (∏ i : Fin (n - k), (Fintype.card (S ⟨k + i.1, by omega⟩) : ℝ)) *
        (distortionMeasure 𝒜 δ k hk x /
          ∏ j : Fin (n - k), (Fintype.card (S ⟨k + j.1, by omega⟩) : ℝ))) =
      ∑ x : PrefixBox S k hk, distortionMeasure 𝒜 δ k hk x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_div_cancel₀ _ hprod_pos.ne'
  rw [hsum, distortionMeasure_sum_eq_one hS 𝒜 hδ k hk]

lemma distortionMeasureFull_n_eq [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) (δ : Fin n → ℝ) (x : (i : Fin n) → S i) :
    distortionMeasureFull 𝒜 δ n le_rfl x =
      distortionMeasure 𝒜 δ n le_rfl (projPrefix n le_rfl x) := by
  rw [distortionMeasureFull_def]
  have hprod1 : (∏ j : Fin (n - n), (Fintype.card (S ⟨n + j.1, by omega⟩) : ℝ)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ False.elim (by have := j.2; omega)
  rw [hprod1, div_one]

/-- Marginalizing `Pr_k` on `Q` against a `Q_k`-measurable predicate `P : Q_k → Prop` agrees with
the prefix measure of `P`. -/
theorem sum_filter_distortionMeasureFull_eq_prefix [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) (δ : Fin n → ℝ)
    (k : ℕ) (hk : k ≤ n) (P : PrefixBox S k hk → Prop) [DecidablePred P] :
    (∑ x ∈ Finset.univ.filter (fun x ↦ P (projPrefix k hk x)),
      distortionMeasureFull 𝒜 δ k hk x) =
      ∑ p ∈ Finset.univ.filter P, distortionMeasure 𝒜 δ k hk p := by
  have hprod_pos : 0 < ∏ j : Fin (n - k), (Fintype.card (S ⟨k + j.1, by omega⟩) : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (by have := hS ⟨k + j.1, by omega⟩; omega)
  rw [Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp (prefixTailEquiv S k hk).symm
      (fun x ↦ if P (projPrefix k hk x) then distortionMeasureFull 𝒜 δ k hk x else 0),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hproj : ∀ q : (j : Fin (n - k)) → S ⟨k + j.1, by omega⟩,
      projPrefix k hk ((prefixTailEquiv S k hk).symm (p, q)) = p := fun q ↦
    congrArg Prod.fst ((prefixTailEquiv S k hk).apply_symm_apply (p, q))
  by_cases hP : P p
  · simp_rw [hproj, ite_eq_left hP, distortionMeasureFull_def, hproj]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi, Nat.cast_prod,
      mul_div_cancel₀ _ hprod_pos.ne']
  · simp_rw [hproj, ite_eq_right hP, Finset.sum_const_zero]

/-- Probability of a finite subset `X : Finset Q` under `Pr_k`. -/
noncomputable def distortionProb [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) (δ : Fin n → ℝ) (k : ℕ) (hk : k ≤ n)
    (X : Finset ((i : Fin n) → S i)) : ℝ :=
  ∑ x ∈ X, distortionMeasureFull 𝒜 δ k hk x

/-- Definitional unfolding of `BoxCover.distortionProb`. -/
lemma distortionProb_def [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) (δ : Fin n → ℝ) (k : ℕ) (hk : k ≤ n)
    (X : Finset ((i : Fin n) → S i)) :
    distortionProb 𝒜 δ k hk X = ∑ x ∈ X, distortionMeasureFull 𝒜 δ k hk x := rfl

/-- Expectation `E_k[f]` of a function `f : Q_k → ℝ` under `Pr_k`. -/
noncomputable def distortionExpectation [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) (δ : Fin n → ℝ) (k : ℕ) (hk : k ≤ n)
    (f : PrefixBox S k hk → ℝ) : ℝ :=
  ∑ x : PrefixBox S k hk, distortionMeasure 𝒜 δ k hk x * f x

/-- Definitional unfolding of `BoxCover.distortionExpectation`. -/
lemma distortionExpectation_def [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) (δ : Fin n → ℝ) (k : ℕ) (hk : k ≤ n)
    (f : PrefixBox S k hk → ℝ) :
    distortionExpectation 𝒜 δ k hk f =
      ∑ x : PrefixBox S k hk, distortionMeasure 𝒜 δ k hk x * f x := rfl

end Measures

/-! ### 3. Measure Preservation (`\label{obs:Qmeas}`), Domination (`\label{e:dom}`),
and Lemma 3.2 (`\label{thm:general}`) -/

section KeyProperties

variable {n : ℕ} {S : Fin n → Type*}

private lemma prod_tail_succ [∀ i, Fintype (S i)] {k : ℕ} (hk : k < n) :
    (∏ j : Fin (n - k), (Fintype.card (S ⟨k + j.1, by omega⟩) : ℝ)) =
      (Fintype.card (S ⟨k, hk⟩) : ℝ) *
        ∏ j : Fin (n - (k + 1)), (Fintype.card (S ⟨k + 1 + j.1, by omega⟩) : ℝ) := by
  let e : Fin (n - k) ≃ Option (Fin (n - (k + 1))) :=
    { toFun j := if hj : j.1 = 0 then none else some ⟨j.1 - 1, by omega⟩
      invFun o := match o with
        | none => ⟨0, by omega⟩
        | some j => ⟨j.1 + 1, by omega⟩
      left_inv j := by
        dsimp only
        by_cases hj : j.1 = 0
        · simp [hj, Fin.ext_iff]
        · simp [hj, Fin.ext_iff]; omega
      right_inv o := by
        cases o with
        | none => simp
        | some j => simp }
  rw [← Equiv.prod_comp e.symm, Fintype.prod_option]
  have hrest : (∏ i : Fin (n - (k + 1)),
      (Fintype.card (S ⟨k + (e.symm (some i)).1, by omega⟩) : ℝ)) =
      ∏ j : Fin (n - (k + 1)), (Fintype.card (S ⟨k + 1 + j.1, by omega⟩) : ℝ) := by
    refine Fintype.prod_congr _ _ fun j ↦ ?_
    have hidx : (⟨k + (e.symm (some j)).1, by omega⟩ : Fin n) = ⟨k + 1 + j.1, by omega⟩ :=
      Fin.ext (by simp [e]; omega)
    rw [hidx]
  change (Fintype.card (S ⟨k + (e.symm none).1, by omega⟩) : ℝ) *
      (∏ i : Fin (n - (k + 1)), (Fintype.card (S ⟨k + (e.symm (some i)).1, by omega⟩) : ℝ)) = _
  rw [hrest]
  have hidx0 : (⟨k + (e.symm none).1, by omega⟩ : Fin n) = ⟨k, hk⟩ :=
    Fin.ext (by simp [e])
  rw [hidx0]

/-- One-step prefix-marginal identity (`\label{obs:Qmeas}`, lines 183, 238):
`Pr_{k+1}(X) = Pr_k(X)` for any `Q_k`-measurable set `X`. -/
theorem distortionMeasureFull_succ_eq_of_isPrefixMeasurable
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k : ℕ} (hk : k < n)
    {X : Finset ((i : Fin n) → S i)}
    (hX : IsPrefixMeasurable k (Nat.le_of_lt hk) (X : Set ((i : Fin n) → S i))) :
    distortionProb 𝒜 δ (k + 1) hk X = distortionProb 𝒜 δ k (Nat.le_of_lt hk) X := by
  classical
  have hne : ∀ i : Fin n, Nonempty (S i) :=
    fun i ↦ Fintype.card_pos_iff.mp (by have := hS i; omega)
  let P : PrefixBox S k (Nat.le_of_lt hk) → Prop :=
    fun p ↦ (prefixTailEquiv S k (Nat.le_of_lt hk)).symm
      (p, fun j ↦ Classical.arbitrary (S ⟨k + j.1, by omega⟩)) ∈ X
  have hmem_iff : ∀ x : (i : Fin n) → S i, x ∈ X ↔ P (projPrefix k (Nat.le_of_lt hk) x) := by
    intro x
    have hproj : projPrefix k (Nat.le_of_lt hk) x =
        projPrefix k (Nat.le_of_lt hk)
          ((prefixTailEquiv S k (Nat.le_of_lt hk)).symm
            (projPrefix k (Nat.le_of_lt hk) x,
              fun j ↦ Classical.arbitrary (S ⟨k + j.1, by omega⟩))) := by
      have happ := congrArg Prod.fst ((prefixTailEquiv S k (Nat.le_of_lt hk)).apply_symm_apply
        (projPrefix k (Nat.le_of_lt hk) x,
          fun j ↦ Classical.arbitrary (S ⟨k + j.1, by omega⟩)))
      exact happ.symm
    exact hX x _ hproj
  have hX_eq : X = Finset.univ.filter (fun x ↦ P (projPrefix k (Nat.le_of_lt hk) x)) := by
    ext x; simp [hmem_iff]
  let P1 : PrefixBox S (k + 1) hk → Prop := fun q ↦ P (prefixInit hk q)
  have hX_eq1 : X = Finset.univ.filter (fun x ↦ P1 (projPrefix (k + 1) hk x)) := by
    ext x
    simp [P1, hmem_iff]
  rw [distortionProb_def, distortionProb_def]
  have hLHS : ∑ x ∈ X, distortionMeasureFull 𝒜 δ (k + 1) hk x =
      ∑ q ∈ Finset.univ.filter P1, distortionMeasure 𝒜 δ (k + 1) hk q := by
    conv_lhs => rw [hX_eq1]
    exact sum_filter_distortionMeasureFull_eq_prefix hS 𝒜 δ (k + 1) hk P1
  have hRHS : ∑ x ∈ X, distortionMeasureFull 𝒜 δ k (Nat.le_of_lt hk) x =
      ∑ p ∈ Finset.univ.filter P, distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) p := by
    conv_lhs => rw [hX_eq]
    exact sum_filter_distortionMeasureFull_eq_prefix hS 𝒜 δ k (Nat.le_of_lt hk) P
  rw [hLHS, hRHS, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp (prefixSplitEquiv S hk).symm
      (fun q ↦ if P1 q then distortionMeasure 𝒜 δ (k + 1) hk q else 0),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : P p
  · simp_rw [prefixSplitEquiv_symm_apply]
    have hP1 : ∀ y : S ⟨k, hk⟩, P1 (prefixSnoc hk p y) := fun y ↦ by
      dsimp only [P1]; rw [prefixInit_prefixSnoc]; exact hp
    have hlhs_p : (∑ y : S ⟨k, hk⟩,
        if P1 (prefixSnoc hk p y) then distortionMeasure 𝒜 δ (k + 1) hk (prefixSnoc hk p y)
        else 0) =
        ∑ y : S ⟨k, hk⟩, distortionMeasure 𝒜 δ (k + 1) hk (prefixSnoc hk p y) :=
      Finset.sum_congr rfl fun y _ ↦ ite_eq_left (hP1 y)
    have hrhs_p : (if P p then distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) p else 0) =
        distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) p := ite_eq_left hp
    calc (∑ y : S ⟨k, hk⟩,
          if P1 (prefixSnoc hk p y) then distortionMeasure 𝒜 δ (k + 1) hk (prefixSnoc hk p y)
          else 0)
        = ∑ y : S ⟨k, hk⟩, distortionMeasure 𝒜 δ (k + 1) hk (prefixSnoc hk p y) := hlhs_p
      _ = distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) p :=
          sum_distortionMeasure_snoc_eq hS 𝒜 hδ hk p
      _ = (if P p then distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) p else 0) := hrhs_p.symm
  · simp_rw [prefixSplitEquiv_symm_apply]
    have hP1 : ∀ y : S ⟨k, hk⟩, ¬ P1 (prefixSnoc hk p y) := fun y ↦ by
      dsimp only [P1]; rw [prefixInit_prefixSnoc]; exact hp
    have hlhs_p : (∑ y : S ⟨k, hk⟩,
        if P1 (prefixSnoc hk p y) then distortionMeasure 𝒜 δ (k + 1) hk (prefixSnoc hk p y)
        else 0) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ ite_eq_right (hP1 y)
    have hrhs_p : (if P p then distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) p else 0) = 0 :=
      ite_eq_right hp
    exact hlhs_p.trans hrhs_p.symm

/-- Tower preservation: for any `k ≤ m ≤ n`, `Pr_m(X) = Pr_k(X)` whenever `X` is
`Q_k`-measurable. -/
theorem distortionProb_eq_of_le_of_isPrefixMeasurable
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n)
    {X : Finset ((i : Fin n) → S i)}
    (hX : IsPrefixMeasurable k (hkm.trans hm) (X : Set ((i : Fin n) → S i))) :
    distortionProb 𝒜 δ m hm X = distortionProb 𝒜 δ k (hkm.trans hm) X := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    by_cases hle : k ≤ m
    · have hk_lt : m < n := hm
      have hXm : IsPrefixMeasurable m (Nat.le_of_lt hk_lt) (X : Set ((i : Fin n) → S i)) := by
        intro x y hxy
        exact hX x y (by
          ext i
          exact congrFun hxy (Fin.castLE hle i))
      calc distortionProb 𝒜 δ (m + 1) hm X
          = distortionProb 𝒜 δ m (Nat.le_of_lt hk_lt) X :=
              distortionMeasureFull_succ_eq_of_isPrefixMeasurable hS 𝒜 hδ hk_lt hXm
        _ = distortionProb 𝒜 δ k (hle.trans (Nat.le_of_lt hk_lt)) X :=
              ih hle (Nat.le_of_lt hk_lt) hX
    · have hkm_eq : k = m + 1 := by omega
      subst hkm_eq; rfl

/-- Pointwise domination (`\label{e:dom}`, line 242):
`Pr_{k+1}(x) ≤ (1 / (1 - δ_k)) * Pr_k(x)` for every `x : Q`. -/
theorem distortionMeasureFull_succ_le [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k : ℕ} (hk : k < n) (x : (i : Fin n) → S i) :
    distortionMeasureFull 𝒜 δ (k + 1) hk x ≤
      (1 - δ ⟨k, hk⟩)⁻¹ * distortionMeasureFull 𝒜 δ k (Nat.le_of_lt hk) x := by
  have hs_pos : (0 : ℝ) < Fintype.card (S ⟨k, hk⟩) :=
    Nat.cast_pos.mpr (by have := hS ⟨k, hk⟩; omega)
  have htail_pos :
      0 < ∏ j : Fin (n - (k + 1)), (Fintype.card (S ⟨k + 1 + j.1, by omega⟩) : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (by have := hS ⟨k + 1 + j.1, by omega⟩; omega)
  rw [distortionMeasureFull_def, distortionMeasureFull_def, distortionMeasure_succ,
    prefixInit_projPrefix, prod_tail_succ hk]
  have hfac := distortionFactor_le_inv_one_sub (hδ ⟨k, hk⟩).1 (hδ ⟨k, hk⟩).2
    (α := alphaRound 𝒜 hk (projPrefix k (Nat.le_of_lt hk) x))
    (decide (projPrefix (k + 1) hk x ∈ roundCoveredPrefix 𝒜 hk))
  have hPk_nn := distortionMeasure_nonneg 𝒜 hδ k (Nat.le_of_lt hk)
    (projPrefix k (Nat.le_of_lt hk) x)
  have hdiv :
      distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk (projPrefix k (Nat.le_of_lt hk) x))
          (decide (projPrefix (k + 1) hk x ∈ roundCoveredPrefix 𝒜 hk)) *
        (distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) (projPrefix k (Nat.le_of_lt hk) x) /
          (Fintype.card (S ⟨k, hk⟩) : ℝ)) /
        ∏ j : Fin (n - (k + 1)), (Fintype.card (S ⟨k + 1 + j.1, by omega⟩) : ℝ) ≤
      (1 - δ ⟨k, hk⟩)⁻¹ *
        (distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) (projPrefix k (Nat.le_of_lt hk) x) /
          (Fintype.card (S ⟨k, hk⟩) : ℝ)) /
        ∏ j : Fin (n - (k + 1)), (Fintype.card (S ⟨k + 1 + j.1, by omega⟩) : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfac (div_nonneg hPk_nn hs_pos.le))
      htail_pos.le
  refine hdiv.trans_eq ?_
  field_simp [hs_pos.ne', htail_pos.ne']

/-- Set domination (`\label{e:dom}`, line 242):
`Pr_{k+1}(X) ≤ (1 - δ_k)⁻¹ * Pr_k(X)` for all `X ⊆ Q`. -/
theorem distortionProb_succ_le [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k : ℕ} (hk : k < n)
    (X : Finset ((i : Fin n) → S i)) :
    distortionProb 𝒜 δ (k + 1) hk X ≤
      (1 - δ ⟨k, hk⟩)⁻¹ * distortionProb 𝒜 δ k (Nat.le_of_lt hk) X := by
  rw [distortionProb_def, distortionProb_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ ↦ distortionMeasureFull_succ_le hS 𝒜 hδ hk x

/-- Exact round-`k` identity (`\label{eq:bound:on:Bk}`, line 199):
`Pr_{k+1}(B_k) = (1 - δ_k)⁻¹ * E_k[max(0, α_k(x) - δ_k)]`. -/
theorem distortionMeasure_roundCoveredPrefix_eq [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k : ℕ} (hk : k < n) :
    (∑ z ∈ roundCoveredPrefix 𝒜 hk, distortionMeasure 𝒜 δ (k + 1) hk z) =
      (1 - δ ⟨k, hk⟩)⁻¹ *
        distortionExpectation 𝒜 δ k (Nat.le_of_lt hk)
          fun x ↦ max 0 (alphaRound 𝒜 hk x - δ ⟨k, hk⟩) := by
  classical
  have hs_pos : (0 : ℝ) < Fintype.card (S ⟨k, hk⟩) :=
    Nat.cast_pos.mpr (by have := hS ⟨k, hk⟩; omega)
  rw [show ∑ z ∈ roundCoveredPrefix 𝒜 hk, distortionMeasure 𝒜 δ (k + 1) hk z =
        ∑ z : PrefixBox S (k + 1) hk,
          if z ∈ roundCoveredPrefix 𝒜 hk then distortionMeasure 𝒜 δ (k + 1) hk z else 0 from by
      rw [← Finset.sum_filter]; congr 1; ext z; simp,
    ← Equiv.sum_comp (prefixSplitEquiv S hk).symm
      (fun z ↦ if z ∈ roundCoveredPrefix 𝒜 hk then distortionMeasure 𝒜 δ (k + 1) hk z else 0),
    Fintype.sum_prod_type]
  have hfiber : ∀ x : PrefixBox S k (Nat.le_of_lt hk),
      (∑ y : S ⟨k, hk⟩,
        if (prefixSplitEquiv S hk).symm (x, y) ∈ roundCoveredPrefix 𝒜 hk then
          distortionMeasure 𝒜 δ (k + 1) hk ((prefixSplitEquiv S hk).symm (x, y))
        else 0) =
        (1 - δ ⟨k, hk⟩)⁻¹ *
          (distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x *
            max 0 (alphaRound 𝒜 hk x - δ ⟨k, hk⟩)) := by
    intro x
    have hcongr_ite : (∑ y : S ⟨k, hk⟩,
        if (prefixSplitEquiv S hk).symm (x, y) ∈ roundCoveredPrefix 𝒜 hk then
          distortionMeasure 𝒜 δ (k + 1) hk ((prefixSplitEquiv S hk).symm (x, y))
        else 0) =
        ∑ y ∈ roundFiber 𝒜 hk x,
          distortionMeasure 𝒜 δ (k + 1) hk (prefixSnoc hk x y) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun y _ ↦ y) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
      · intro y hy
        rw [Finset.mem_filter] at hy
        exact (@mem_roundFiber_iff _ _ _ _ _ _ hk x y).mpr
          (by simpa [prefixSplitEquiv_symm_apply] using hy.2)
      · intro y hy
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa [prefixSplitEquiv_symm_apply] using (@mem_roundFiber_iff _ _ _ _ _ _ hk x y).mp hy
      · intro y _; rfl
    rw [hcongr_ite]
    have hcongr : (∑ y ∈ roundFiber 𝒜 hk x,
        distortionMeasure 𝒜 δ (k + 1) hk (prefixSnoc hk x y)) =
        ∑ _ ∈ roundFiber 𝒜 hk x,
          distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk x) true *
            (distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x / (Fintype.card (S ⟨k, hk⟩) : ℝ)) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [distortionMeasure_snoc, decide_eq_true ((@mem_roundFiber_iff _ _ _ _ _ _ hk x y).mp hy)]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hbal := distortionFactor_true_eq_div_zero_if_le (hδ ⟨k, hk⟩).1 (hδ ⟨k, hk⟩).2
      (α := alphaRound 𝒜 hk x)
    calc ((roundFiber 𝒜 hk x).card : ℝ) *
            (distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk x) true *
              (distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x / (Fintype.card (S ⟨k, hk⟩) : ℝ)))
        = (alphaRound 𝒜 hk x * distortionFactor (δ ⟨k, hk⟩) (alphaRound 𝒜 hk x) true) *
            distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x := by
          rw [alphaRound_def]; ring
      _ = (max 0 (alphaRound 𝒜 hk x - δ ⟨k, hk⟩) / (1 - δ ⟨k, hk⟩)) *
            distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x := by rw [hbal]
      _ = (1 - δ ⟨k, hk⟩)⁻¹ *
            (distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x *
              max 0 (alphaRound 𝒜 hk x - δ ⟨k, hk⟩)) := by ring
  simp_rw [hfiber, ← Finset.mul_sum, distortionExpectation_def]

/-- Quadratic bound on round `k` when `0 < δ_k < 1` (`\label{eq:bound:on:Bk}`, line 201):
`Pr_{k+1}(B_k) ≤ E_k[α_k(x)^2] / (4 * δ_k * (1 - δ_k))`. -/
theorem distortionMeasure_roundCoveredPrefix_le [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k : ℕ} (hk : k < n) (hδk_pos : 0 < δ ⟨k, hk⟩) :
    (∑ z ∈ roundCoveredPrefix 𝒜 hk, distortionMeasure 𝒜 δ (k + 1) hk z) ≤
      distortionExpectation 𝒜 δ k (Nat.le_of_lt hk) (fun x ↦ (alphaRound 𝒜 hk x) ^ 2) /
        (4 * δ ⟨k, hk⟩ * (1 - δ ⟨k, hk⟩)) := by
  rw [distortionMeasure_roundCoveredPrefix_eq hS 𝒜 hδ hk]
  have h1δ_pos : 0 < 1 - δ ⟨k, hk⟩ := sub_pos.mpr (hδ ⟨k, hk⟩).2
  have hpt : ∀ x : PrefixBox S k (Nat.le_of_lt hk),
      max 0 (alphaRound 𝒜 hk x - δ ⟨k, hk⟩) ≤ (alphaRound 𝒜 hk x) ^ 2 / (4 * δ ⟨k, hk⟩) := by
    intro x
    apply max_le
    · positivity
    · have hsq : 0 ≤ (alphaRound 𝒜 hk x - 2 * δ ⟨k, hk⟩) ^ 2 := sq_nonneg _
      rw [le_div_iff₀ (by positivity)]
      linarith
  have hexp : distortionExpectation 𝒜 δ k (Nat.le_of_lt hk)
        (fun x ↦ max 0 (alphaRound 𝒜 hk x - δ ⟨k, hk⟩)) ≤
      distortionExpectation 𝒜 δ k (Nat.le_of_lt hk)
        (fun x ↦ (alphaRound 𝒜 hk x) ^ 2 / (4 * δ ⟨k, hk⟩)) := by
    rw [distortionExpectation_def, distortionExpectation_def]
    exact Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (hpt x) (distortionMeasure_nonneg 𝒜 hδ k (Nat.le_of_lt hk) x)
  have hfact : distortionExpectation 𝒜 δ k (Nat.le_of_lt hk)
        (fun x ↦ (alphaRound 𝒜 hk x) ^ 2 / (4 * δ ⟨k, hk⟩)) =
      distortionExpectation 𝒜 δ k (Nat.le_of_lt hk) (fun x ↦ (alphaRound 𝒜 hk x) ^ 2) /
        (4 * δ ⟨k, hk⟩) := by
    rw [distortionExpectation_def, distortionExpectation_def, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  calc (1 - δ ⟨k, hk⟩)⁻¹ *
          distortionExpectation 𝒜 δ k (Nat.le_of_lt hk)
            (fun x ↦ max 0 (alphaRound 𝒜 hk x - δ ⟨k, hk⟩))
      ≤ (1 - δ ⟨k, hk⟩)⁻¹ *
          (distortionExpectation 𝒜 δ k (Nat.le_of_lt hk) (fun x ↦ (alphaRound 𝒜 hk x) ^ 2) /
            (4 * δ ⟨k, hk⟩)) :=
          mul_le_mul_of_nonneg_left (hexp.trans_eq hfact) (inv_nonneg.mpr h1δ_pos.le)
    _ = distortionExpectation 𝒜 δ k (Nat.le_of_lt hk) (fun x ↦ (alphaRound 𝒜 hk x) ^ 2) /
          (4 * δ ⟨k, hk⟩ * (1 - δ ⟨k, hk⟩)) := by
          field_simp [hδk_pos.ne', h1δ_pos.ne']

/-- Exact first-moment formula when `δ_k = 0`: `Pr_{k+1}(B_k) = E_k[α_k(x)]`. -/
theorem distortionMeasure_roundCoveredPrefix_eq_of_zero
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k : ℕ} (hk : k < n) (hδk0 : δ ⟨k, hk⟩ = 0) :
    (∑ z ∈ roundCoveredPrefix 𝒜 hk, distortionMeasure 𝒜 δ (k + 1) hk z) =
      distortionExpectation 𝒜 δ k (Nat.le_of_lt hk) (alphaRound 𝒜 hk) := by
  rw [distortionMeasure_roundCoveredPrefix_eq hS 𝒜 hδ hk, hδk0, sub_zero, inv_one, one_mul,
    distortionExpectation_def, distortionExpectation_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sub_zero, max_eq_right (alphaRound_nonneg 𝒜 hk x)]

/-- Round `k` covered cylinder `B_k^full ⊆ Q`. -/
def roundCoveredFull [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) {k : ℕ} (hk : k < n) : Finset ((i : Fin n) → S i) :=
  Finset.univ.filter fun x ↦ projPrefix (k + 1) hk x ∈ roundCoveredPrefix 𝒜 hk

/-- Definitional unfolding of `BoxCover.roundCoveredFull`. -/
lemma roundCoveredFull_def [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) {k : ℕ} (hk : k < n) :
    roundCoveredFull 𝒜 hk =
      Finset.univ.filter fun x ↦ projPrefix (k + 1) hk x ∈ roundCoveredPrefix 𝒜 hk := rfl

lemma distortionProb_n_roundCoveredFull_eq [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k : ℕ} (hk : k < n) :
    distortionProb 𝒜 δ n le_rfl (roundCoveredFull 𝒜 hk) =
      ∑ z ∈ roundCoveredPrefix 𝒜 hk, distortionMeasure 𝒜 δ (k + 1) hk z := by
  have hmeas : IsPrefixMeasurable (k + 1) hk
      ((roundCoveredFull 𝒜 hk : Finset ((i : Fin n) → S i)) : Set ((i : Fin n) → S i)) := by
    intro x y hxy
    simp only [Finset.mem_coe, roundCoveredFull_def, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hxy]
  rw [distortionProb_eq_of_le_of_isPrefixMeasurable hS 𝒜 hδ hk le_rfl hmeas, distortionProb_def,
    roundCoveredFull_def]
  have hsum := sum_filter_distortionMeasureFull_eq_prefix hS 𝒜 δ (k + 1) hk
    (· ∈ roundCoveredPrefix 𝒜 hk)
  refine hsum.trans (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext z; simp

/-- **Key Distortion Lemma (`\label{thm:general}`, repaired generalized schedule version)**:
if every hyperplane `A ∈ 𝒜` fixes at least one coordinate (`A.fixedCoords.Nonempty`, i.e.,
`Q ∉ 𝒜`) and the round distortion measures of `B_k` sum strictly below `1`, then `𝒜` does not
cover `Q`. -/
theorem not_coversBox_of_sum_roundCoveredPrefix_lt_one [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S))
    (hne : ∀ A ∈ 𝒜, A.fixedCoords.Nonempty) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1)
    (hlt : (∑ k : Fin n, ∑ z ∈ roundCoveredPrefix 𝒜 k.2,
      distortionMeasure 𝒜 δ (k.1 + 1) k.2 z) < 1) :
    ¬ CoversBox 𝒜 := by
  intro hcov
  let allCovered := (Finset.univ : Finset (Fin n)).biUnion fun k ↦ roundCoveredFull 𝒜 k.2
  have hsub : Finset.univ ⊆ allCovered := by
    intro x _
    obtain ⟨A, hA, hxA⟩ := hcov x
    obtain ⟨k, hk, hAk⟩ := mem_roundHyperplanes_of_nonempty hA (hne A hA)
    refine Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, ?_⟩
    rw [roundCoveredFull_def, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (projPrefix_mem_roundCoveredPrefix_iff hk).mpr ⟨A, hAk, hxA⟩⟩
  have hle_one : (1 : ℝ) ≤ distortionProb 𝒜 δ n le_rfl allCovered := by
    rw [← distortionMeasureFull_sum_eq_one hS 𝒜 hδ n le_rfl]
    rw [distortionProb_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
      distortionMeasureFull_nonneg 𝒜 hδ n le_rfl x
  have hunion_le : distortionProb 𝒜 δ n le_rfl allCovered ≤
      ∑ k : Fin n, distortionProb 𝒜 δ n le_rfl (roundCoveredFull 𝒜 k.2) := by
    rw [distortionProb_def]
    have hsum_nonneg : ∀ x : (i : Fin n) → S i, 0 ≤ distortionMeasureFull 𝒜 δ n le_rfl x :=
      distortionMeasureFull_nonneg 𝒜 hδ n le_rfl
    have hbi : ∀ s : Finset (Fin n),
        (∑ x ∈ s.biUnion (fun k ↦ roundCoveredFull 𝒜 k.2),
          distortionMeasureFull 𝒜 δ n le_rfl x) ≤
          ∑ k ∈ s, ∑ x ∈ roundCoveredFull 𝒜 k.2, distortionMeasureFull 𝒜 δ n le_rfl x := by
      classical
      intro s
      refine Finset.induction_on s (by simp) fun k s hks ih ↦ ?_
      rw [Finset.biUnion_insert, Finset.sum_insert hks]
      let A := roundCoveredFull 𝒜 k.2
      let B := s.biUnion fun j ↦ roundCoveredFull 𝒜 j.2
      have hunion : (∑ x ∈ A ∪ B, distortionMeasureFull 𝒜 δ n le_rfl x) ≤
          (∑ x ∈ A, distortionMeasureFull 𝒜 δ n le_rfl x) +
            ∑ x ∈ B, distortionMeasureFull 𝒜 δ n le_rfl x := by
        have hsplit := Finset.sum_sdiff (Finset.subset_union_left : A ⊆ A ∪ B)
          (f := fun x ↦ distortionMeasureFull 𝒜 δ n le_rfl x)
        have hsdiff : (A ∪ B) \ A ⊆ B := fun x hx ↦ by
          rw [Finset.mem_sdiff, Finset.mem_union] at hx
          exact hx.1.resolve_left hx.2
        have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg hsdiff
          (fun x _ _ ↦ hsum_nonneg x)
        linarith
      exact hunion.trans (add_le_add_right ih _)
    exact hbi Finset.univ
  have hsum_eq : (∑ k : Fin n, distortionProb 𝒜 δ n le_rfl (roundCoveredFull 𝒜 k.2)) =
      ∑ k : Fin n, ∑ z ∈ roundCoveredPrefix 𝒜 k.2, distortionMeasure 𝒜 δ (k.1 + 1) k.2 z :=
    Finset.sum_congr rfl fun k _ ↦ distortionProb_n_roundCoveredFull_eq hS 𝒜 hδ k.2
  linarith

/-- **Round-dependent quadratic distortion non-covering criterion**:
if every `A ∈ 𝒜` satisfies `F(A) ≠ ∅`, `0 < δ_k < 1` on every coordinate `k`, and
`∑_{k : Fin n} E_k[α_k(x)^2] / (4 δ_k (1 - δ_k)) < 1`, then `𝒜` does not cover `Q`. -/
theorem not_coversBox_of_distortion_lt_one [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S))
    (hne : ∀ A ∈ 𝒜, A.fixedCoords.Nonempty) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 < δ i ∧ δ i < 1)
    (hlt : (∑ k : Fin n,
      distortionExpectation 𝒜 δ k.1 (Nat.le_of_lt k.2) (fun x ↦ (alphaRound 𝒜 k.2 x) ^ 2) /
        (4 * δ k * (1 - δ k))) < 1) :
    ¬ CoversBox 𝒜 := by
  have hδ0 : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1 := fun i ↦ ⟨(hδ i).1.le, (hδ i).2⟩
  refine not_coversBox_of_sum_roundCoveredPrefix_lt_one hS 𝒜 hne hδ0 ?_
  have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    distortionMeasure_roundCoveredPrefix_le hS 𝒜 hδ0 k.2 (hδ k).1
  exact hsum_le.trans_lt hlt

/-- **Constant-parameter quadratic distortion non-covering criterion**:
for constant `δ ∈ (0, 1/2]` and `𝒜` with `F(A) ≠ ∅` for all `A ∈ 𝒜`, if
`(1 / (4 δ (1 - δ))) * ∑_{k : Fin n} E_k[α_k(x)^2] < 1`, then `𝒜` does not cover `Q`. -/
theorem not_coversBox_of_const_distortion_lt_one [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S))
    (hne : ∀ A ∈ 𝒜, A.fixedCoords.Nonempty) {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hlt : (1 / (4 * δ * (1 - δ))) * ∑ k : Fin n,
      distortionExpectation 𝒜 (fun _ ↦ δ) k.1 (Nat.le_of_lt k.2)
        (fun x ↦ (alphaRound 𝒜 k.2 x) ^ 2) < 1) :
    ¬ CoversBox 𝒜 := by
  have hδ : ∀ _ : Fin n, 0 < δ ∧ δ < 1 := fun _ ↦ ⟨hδ0, by linarith⟩
  refine not_coversBox_of_distortion_lt_one hS 𝒜 hne hδ ?_
  calc (∑ k : Fin n, distortionExpectation 𝒜 (fun _ ↦ δ) k.1 (Nat.le_of_lt k.2)
          (fun x ↦ (alphaRound 𝒜 k.2 x) ^ 2) / (4 * δ * (1 - δ)))
      = (1 / (4 * δ * (1 - δ))) * ∑ k : Fin n,
          distortionExpectation 𝒜 (fun _ ↦ δ) k.1 (Nat.le_of_lt k.2)
            (fun x ↦ (alphaRound 𝒜 k.2 x) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ < 1 := hlt

/-- **Counterexample without the nonemptiness hypothesis `F(A) ≠ ∅`**:
without `∀ A ∈ 𝒜, A.fixedCoords.Nonempty` (i.e., `Q ∉ 𝒜`), the universal hyperplane
`𝒜 = {Hyperplane.univ S}` covers `Q` on every non-degenerate product box (`2 ≤ |S_i|`),
while `𝒜_k = ∅` for every round `k`, so `0 < 4 * δ * (1 - δ)` and the quadratic distortion sum
is `0 < 1` for every `δ ∈ (0, 1/2]`. -/
theorem errata_lemma32_literal_false_of_univ_mem [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (δ : ℝ) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    let 𝒜 : Finset (Hyperplane S) := {Hyperplane.univ S}
    0 < 4 * δ * (1 - δ) ∧
      (1 / (4 * δ * (1 - δ))) * ∑ k : Fin n,
        distortionExpectation 𝒜 (fun _ ↦ δ) k.1 (Nat.le_of_lt k.2)
          (fun x ↦ (alphaRound 𝒜 k.2 x) ^ 2) < 1 ∧ CoversBox 𝒜 := by
  intro 𝒜
  have hden : 0 < 4 * δ * (1 - δ) := mul_pos (mul_pos (by norm_num) hδ0) (by linarith)
  have hcov : CoversBox 𝒜 :=
    fun x ↦ ⟨Hyperplane.univ S, Finset.mem_singleton_self _, Hyperplane.mem_univ x⟩
  have hmt : ∀ k : ℕ, roundHyperplanes 𝒜 k = ∅ := by
    intro k
    ext A
    simp only [𝒜, mem_roundHyperplanes_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_and]
    rintro rfl ⟨hk, hmem⟩
    simp at hmem
  have halpha : ∀ k : Fin n, ∀ x, alphaRound 𝒜 k.2 x = 0 :=
    fun k x ↦ alphaRound_eq_zero_of_empty k.2 (hmt k.1) x
  have hsum0 : ∑ k : Fin n, distortionExpectation 𝒜 (fun _ ↦ δ) k.1 (Nat.le_of_lt k.2)
      (fun x ↦ (alphaRound 𝒜 k.2 x) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [distortionExpectation_def]
    exact Finset.sum_eq_zero fun x _ ↦ by simp [halpha k x]
  refine ⟨hden, ?_, hcov⟩
  rw [hsum0, mul_zero]
  norm_num

/-- Concrete non-degenerate standing-hypothesis witness (`2 ≤ |S_i|`) for the Lemma 3.2
counterexample on `Fin 2 → Fin 2` with `δ = 1 / 4`. -/
theorem errata_lemma32_witness_finTwo :
    let S : Fin 2 → Type := fun _ ↦ Fin 2
    let 𝒜 : Finset (Hyperplane S) := {Hyperplane.univ S}
    let δ : ℝ := 1 / 4
    (∀ i : Fin 2, 2 ≤ Fintype.card (S i)) ∧
      0 < 4 * δ * (1 - δ) ∧
      (1 / (4 * δ * (1 - δ))) * ∑ k : Fin 2,
        distortionExpectation 𝒜 (fun _ ↦ δ) k.1 (Nat.le_of_lt k.2)
          (fun x ↦ (alphaRound 𝒜 k.2 x) ^ 2) < 1 ∧ CoversBox 𝒜 := by
  refine ⟨fun _ ↦ by simp, ?_⟩
  exact errata_lemma32_literal_false_of_univ_mem (1 / 4) (by norm_num) (by norm_num)

/-- Non-degenerate witness that all hypotheses of `not_coversBox_of_const_distortion_lt_one`
hold simultaneously with non-zero fiber cover proportion (`α_0 = 1/2 > δ = 1/4`) on
`Fin 2 → Fin 2` for `𝒜 = {hpFinTwoA}`. -/
theorem distortion_finTwo_single_witness :
    let S : Fin 2 → Type := fun _ ↦ Fin 2
    let 𝒜 : Finset (Hyperplane S) := {hpFinTwoA}
    let δ : ℝ := 1 / 4
    (∀ i : Fin 2, 2 ≤ Fintype.card (S i)) ∧
      (∀ A ∈ 𝒜, A.fixedCoords.Nonempty) ∧
      0 < δ ∧ δ ≤ 1 / 2 ∧
      (1 / (4 * δ * (1 - δ))) * ∑ k : Fin 2,
        distortionExpectation 𝒜 (fun _ ↦ δ) k.1 (Nat.le_of_lt k.2)
          (fun x ↦ (alphaRound 𝒜 k.2 x) ^ 2) < 1 ∧
      ¬ CoversBox 𝒜 := by
  intro S 𝒜 δ
  have hS : ∀ i : Fin 2, 2 ≤ Fintype.card (S i) := fun _ ↦ by simp [S]
  have hne : ∀ A ∈ 𝒜, A.fixedCoords.Nonempty := by
    intro A hA
    rw [Finset.mem_singleton] at hA
    subst hA
    exact ⟨0, Hyperplane.mem_fixedCoords_iff.mpr (by decide)⟩
  have hmt1 : roundHyperplanes 𝒜 1 = ∅ := by
    ext A
    simp only [𝒜, mem_roundHyperplanes_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_and]
    rintro rfl ⟨_, h1⟩ _
    exact notMem_fixedCoords_hpFinTwoA_one h1
  have hsum1 : distortionExpectation 𝒜 (fun _ ↦ δ) 1 (Nat.le_of_lt (by omega : 1 < 2))
      (fun x ↦ (alphaRound 𝒜 (by omega : 1 < 2) x) ^ 2) = 0 := by
    rw [distortionExpectation_def]
    exact Finset.sum_eq_zero fun x _ ↦ by
      simp [alphaRound_eq_zero_of_empty (by omega : 1 < 2) hmt1 x]
  have hsum0 : distortionExpectation 𝒜 (fun _ ↦ δ) 0 (Nat.le_of_lt (by omega : 0 < 2))
      (fun x ↦ (alphaRound 𝒜 (by omega : 0 < 2) x) ^ 2) ≤ 1 / 4 := by
    rw [distortionExpectation_def]
    have huniq : Unique (PrefixBox S 0 (Nat.le_of_lt (by omega : 0 < 2))) :=
      ⟨⟨fun i ↦ Fin.elim0 i⟩, fun f ↦ funext fun i ↦ Fin.elim0 i⟩
    have hsum_eq : (∑ x : PrefixBox S 0 (Nat.le_of_lt (by omega : 0 < 2)),
        distortionMeasure 𝒜 (fun _ ↦ δ) 0 (Nat.le_of_lt (by omega : 0 < 2)) x *
          (alphaRound 𝒜 (by omega : 0 < 2) x) ^ 2) =
        (alphaRound 𝒜 (by omega : 0 < 2) default) ^ 2 := by
      rw [Finset.univ_unique, Finset.sum_singleton, distortionMeasure_zero, one_mul]
      exact congrArg
        (fun x : PrefixBox S 0 (Nat.le_of_lt (by omega : 0 < 2)) ↦
          (alphaRound 𝒜 (by omega : 0 < 2) x) ^ 2)
        (Subsingleton.elim _ _)
    rw [hsum_eq, alphaRound_def]
    have hcard_le : (roundFiber 𝒜 (by omega : 0 < 2) default).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
      rw [mem_roundFiber_iff, mem_roundCoveredPrefix_iff] at hy₁ hy₂
      rcases hy₁ with ⟨A₁, hA₁, hy₁⟩
      rcases hy₂ with ⟨A₂, hA₂, hy₂⟩
      have hA₁' : A₁ = hpFinTwoA := Finset.mem_singleton.mp (Finset.mem_filter.mp hA₁).1
      have hA₂' : A₂ = hpFinTwoA := Finset.mem_singleton.mp (Finset.mem_filter.mp hA₂).1
      subst hA₁' hA₂'
      have hy₁0 : y₁ = 0 := by
        have := hy₁ (Fin.last 0) 0 rfl
        rwa [prefixSnoc_last] at this
      have hy₂0 : y₂ = 0 := by
        have := hy₂ (Fin.last 0) 0 rfl
        rwa [prefixSnoc_last] at this
      exact hy₁0.trans hy₂0.symm
    have hcard_r : ((roundFiber 𝒜 (by omega : 0 < 2) default).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard_le
    have hS0 : (Fintype.card (S ⟨0, by omega⟩) : ℝ) = 2 := by simp [S]
    rw [hS0]
    have hnn : 0 ≤ ((roundFiber 𝒜 (by omega : 0 < 2) default).card : ℝ) / 2 := by positivity
    nlinarith
  have hsum2 : (∑ k : Fin 2,
      distortionExpectation 𝒜 (fun _ ↦ δ) k.1 (Nat.le_of_lt k.2)
        (fun x ↦ (alphaRound 𝒜 k.2 x) ^ 2)) =
      distortionExpectation 𝒜 (fun _ ↦ δ) 0 (Nat.le_of_lt (by omega : 0 < 2))
        (fun x ↦ (alphaRound 𝒜 (by omega : 0 < 2) x) ^ 2) +
      distortionExpectation 𝒜 (fun _ ↦ δ) 1 (Nat.le_of_lt (by omega : 1 < 2))
        (fun x ↦ (alphaRound 𝒜 (by omega : 1 < 2) x) ^ 2) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 2)),
      show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.sum_singleton]; rfl
  have hlt : (1 / (4 * δ * (1 - δ))) * ∑ k : Fin 2,
      distortionExpectation 𝒜 (fun _ ↦ δ) k.1 (Nat.le_of_lt k.2)
        (fun x ↦ (alphaRound 𝒜 k.2 x) ^ 2) < 1 := by
    rw [hsum2, hsum1, add_zero]
    dsimp [δ]
    linarith
  exact ⟨hS, hne, by norm_num, by norm_num, hlt,
    not_coversBox_of_const_distortion_lt_one hS 𝒜 hne (by norm_num) (by norm_num) hlt⟩

end KeyProperties

end BoxCover

end Papers.arxiv_2211_01417
