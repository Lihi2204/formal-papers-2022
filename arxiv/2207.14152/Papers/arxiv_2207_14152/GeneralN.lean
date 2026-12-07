module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Papers.arxiv_2207_14152.OverlapMeasure
public import Papers.arxiv_2207_14152.IntervalQuantization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2207_14152.Basic

/-!
# General-$n$ Optimal Quantizers and Distortion Formulas ($n \ge 5$)

This module formalizes Propositions 4.1, 4.2, and 4.3 from Section 4 of `arXiv:2207.14152v2`: for
any symmetric centroidal codebook
$\alpha$ for `overlapUniformMeasure (1 / 2)` with $k$ left sites in $(0, 1/2]$ and $m$ sites in
$(1/2, 3/4)$ (with $3/4 \in \alpha$ when $n$ is odd), every uniform block reduces to
`uniformIntervalCodebook` or `rightEndpointUniformCodebook` and the exact distortion error equals
`V1Even` / `V1Odd` when $(a_k + b_1)/2 \le 1/2$ and `V2Even` / `V2Odd` when
$1/2 \le (a_k + b_1)/2$.

## Main declarations

- `IsSymmSplitEven`, `IsSymmSplitOdd`: symmetric codebook partitions into left points
  $a_1 < \cdots < a_k \le 1/2 < b_1 < \cdots < b_m < 3/4$ (even vs. odd with $3/4 \in \alpha$).
- `V1Even`, `V1Odd`, `V2Even`, `V2Odd` and `V1Even_eq_poly`, `V1Odd_eq_poly`, `V2Even_eq_poly`,
  `V2Odd_eq_poly`: exact Section 4 distortion formulas and closed-form polynomial evaluations.
- `condExp_overlapHalf_Icc_left`, `condExp_overlapHalf_Icc_right`, `condExp_overlapHalf_Icc`:
  exact conditional expectations of `overlapUniformMeasure (1 / 2)` on subintervals of $[0, 3/4]$.
- `critEqV1Even`, `critEqV1Odd`, `critEqV2Even`, `critEqV2Odd`: critical-point boundary equations.
- `prop71_even`, `prop71_odd`: Proposition 4.1 (lines 720–761, $k \ge 2$, $m = 1$).
- `prop72_even`, `prop72_odd`: Proposition 4.2 (lines 762–803, $k = 1$, $m \ge 2$).
- `prop73_even`, `prop73_odd`: Proposition 4.3 (lines 805–846, $k \ge 2$, $m \ge 2$).

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Section 4 (Proposition 4.1, lines 720–761): `prop71_even`, `prop71_odd`.
  - Section 4 (Proposition 4.2, lines 762–803): `prop72_even`, `prop72_odd`.
  - Section 4 (Proposition 4.3, lines 805–846): `prop73_even`, `prop73_odd`.

## Formalization Notes

None for the Voronoi-centroid derivations of Propositions 4.1–4.3 (the reflection symmetry
assumption of Remark 3.1 is made explicit via `IsSymmSplitEven` / `IsSymmSplitOdd`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Symmetric Codebook Partition Predicates -/

/-- A codebook `α` is evenly split symmetrically about $3/4$ with left sites
$0 < a_1 < \cdots < a_k \le 1/2 < b_1 < \cdots < b_m < 3/4$ and $3/4 \notin \alpha$. -/
@[expose] def IsSymmSplitEven {k m : ℕ} (α : Finset ℝ) (a : Fin k → ℝ) (b : Fin m → ℝ) : Prop :=
  (∀ x, x ∈ α ↔ 3 / 2 - x ∈ α) ∧ (∀ x ∈ α, x ∈ Ioo (0 : ℝ) (3 / 2)) ∧
  StrictMono a ∧ (∀ i, a i ∈ Ioc (0 : ℝ) (1 / 2)) ∧ (∀ i, a i ∈ α) ∧
  StrictMono b ∧ (∀ j, b j ∈ Ioo (1 / 2 : ℝ) (3 / 4)) ∧ (∀ j, b j ∈ α) ∧
  (∀ x ∈ α, x ≤ 3 / 4 → x ∈ Set.range a ∨ x ∈ Set.range b)

/-- Definitional equation for `IsSymmSplitEven`. -/
theorem IsSymmSplitEven_def {k m : ℕ} (α : Finset ℝ) (a : Fin k → ℝ) (b : Fin m → ℝ) :
    IsSymmSplitEven α a b ↔
      (∀ x, x ∈ α ↔ 3 / 2 - x ∈ α) ∧ (∀ x ∈ α, x ∈ Ioo (0 : ℝ) (3 / 2)) ∧
      StrictMono a ∧ (∀ i, a i ∈ Ioc (0 : ℝ) (1 / 2)) ∧ (∀ i, a i ∈ α) ∧
      StrictMono b ∧ (∀ j, b j ∈ Ioo (1 / 2 : ℝ) (3 / 4)) ∧ (∀ j, b j ∈ α) ∧
      (∀ x ∈ α, x ≤ 3 / 4 → x ∈ Set.range a ∨ x ∈ Set.range b) := Iff.rfl

/-- A codebook `α` is oddly split symmetrically about $3/4$ with $3/4 \in \alpha$ and left sites
$0 < a_1 < \cdots < a_k \le 1/2 < b_1 < \cdots < b_m < 3/4$. -/
@[expose] def IsSymmSplitOdd {k m : ℕ} (α : Finset ℝ) (a : Fin k → ℝ) (b : Fin m → ℝ) : Prop :=
  (∀ x, x ∈ α ↔ 3 / 2 - x ∈ α) ∧ (∀ x ∈ α, x ∈ Ioo (0 : ℝ) (3 / 2)) ∧ (3 / 4 : ℝ) ∈ α ∧
  StrictMono a ∧ (∀ i, a i ∈ Ioc (0 : ℝ) (1 / 2)) ∧ (∀ i, a i ∈ α) ∧
  StrictMono b ∧ (∀ j, b j ∈ Ioo (1 / 2 : ℝ) (3 / 4)) ∧ (∀ j, b j ∈ α) ∧
  (∀ x ∈ α, x < 3 / 4 → x ∈ Set.range a ∨ x ∈ Set.range b)

/-- Definitional equation for `IsSymmSplitOdd`. -/
theorem IsSymmSplitOdd_def {k m : ℕ} (α : Finset ℝ) (a : Fin k → ℝ) (b : Fin m → ℝ) :
    IsSymmSplitOdd α a b ↔
      (∀ x, x ∈ α ↔ 3 / 2 - x ∈ α) ∧ (∀ x ∈ α, x ∈ Ioo (0 : ℝ) (3 / 2)) ∧ (3 / 4 : ℝ) ∈ α ∧
      StrictMono a ∧ (∀ i, a i ∈ Ioc (0 : ℝ) (1 / 2)) ∧ (∀ i, a i ∈ α) ∧
      StrictMono b ∧ (∀ j, b j ∈ Ioo (1 / 2 : ℝ) (3 / 4)) ∧ (∀ j, b j ∈ α) ∧
      (∀ x ∈ α, x < 3 / 4 → x ∈ Set.range a ∨ x ∈ Set.range b) := Iff.rfl

/-- An evenly split symmetric codebook has cardinality $2(k + m)$. -/
theorem IsSymmSplitEven.card_eq {k m : ℕ} {α : Finset ℝ} {a : Fin k → ℝ} {b : Fin m → ℝ}
    (h : IsSymmSplitEven α a b) : α.card = 2 * (k + m) := by
  rcases h with ⟨hsym, -, ha_m, ha_r, ha_in, hb_m, hb_r, hb_in, hleft⟩
  let L : Finset ℝ := Finset.univ.image a ∪ Finset.univ.image b
  let R : Finset ℝ := L.image (fun x ↦ 3 / 2 - x)
  have hα : α = L ∪ R := by
    ext x; simp only [L, R, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · by_cases hle : x ≤ 3 / 4
      · exact Or.inl (hleft x hx hle)
      · exact Or.inr ⟨3 / 2 - x, hleft (3 / 2 - x) ((hsym x).mp hx) (by linarith), by ring⟩
    · rcases hx with (⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨_, (⟨i, rfl⟩ | ⟨j, rfl⟩), rfl⟩
      exacts [ha_in i, hb_in j, (hsym _).mp (ha_in i), (hsym _).mp (hb_in j)]
  have hdisj_ab : Disjoint (Finset.univ.image a) (Finset.univ.image b) :=
    Finset.disjoint_left.mpr fun _ hxa hxb ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxa; obtain ⟨j, -, hij⟩ := Finset.mem_image.mp hxb
      linarith [(ha_r i).2, (hb_r j).1]
  have hL_lt : ∀ x ∈ L, x < 3 / 4 := fun _ hx ↦ by
    rcases Finset.mem_union.mp hx with hxa | hxb
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxa; linarith [(ha_r i).2]
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxb; exact (hb_r j).2
  have hdisj_LR : Disjoint L R := Finset.disjoint_left.mpr fun _ hxL hxR ↦ by
    obtain ⟨y, hyL, rfl⟩ := Finset.mem_image.mp hxR; linarith [hL_lt _ hxL, hL_lt y hyL]
  rw [hα, Finset.card_union_of_disjoint hdisj_LR,
    Finset.card_image_of_injective _ fun _ _ hxy ↦ by linarith,
    Finset.card_union_of_disjoint hdisj_ab, Finset.card_image_of_injective _ ha_m.injective,
    Finset.card_image_of_injective _ hb_m.injective, Finset.card_fin, Finset.card_fin]; omega

/-- An oddly split symmetric codebook has cardinality $2(k + m) + 1$. -/
theorem IsSymmSplitOdd.card_eq {k m : ℕ} {α : Finset ℝ} {a : Fin k → ℝ} {b : Fin m → ℝ}
    (h : IsSymmSplitOdd α a b) : α.card = 2 * (k + m) + 1 := by
  rcases h with ⟨hsym, hIoo, h34, ha_m, ha_r, ha_in, hb_m, hb_r, hb_in, hleft⟩
  have heven : IsSymmSplitEven (α.erase (3 / 4)) a b :=
    ⟨fun x ↦ by simp only [Finset.mem_erase, ne_eq]
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h' ↦ h1 (by linarith), (hsym x).mp h2⟩,
                       fun ⟨h1, h2⟩ ↦ ⟨fun h' ↦ h1 (by linarith), (hsym x).mpr h2⟩⟩,
    fun x hx ↦ hIoo x (Finset.mem_of_mem_erase hx),
    ha_m, ha_r, fun i ↦ Finset.mem_erase.mpr ⟨by linarith [(ha_r i).2], ha_in i⟩,
    hb_m, hb_r, fun j ↦ Finset.mem_erase.mpr ⟨by linarith [(hb_r j).2], hb_in j⟩,
    fun x hx hle ↦ hleft x (Finset.mem_of_mem_erase hx)
      (lt_of_le_of_ne hle (Finset.ne_of_mem_erase hx))⟩
  have hc := heven.card_eq; rw [Finset.card_erase_of_mem h34] at hc
  have hpos : 1 ≤ α.card := Finset.one_le_card.mpr ⟨3 / 4, h34⟩; omega

/-! ### Exact Section 4 Distortion Formulas and Polynomial Evaluations -/

/-- Section 4 distortion error $V1(k, m)$ when $n$ is even and $(a_k + b_1)/2 \le 1/2$
(Propositions 4.1–4.3; for $m \le 1$, the right boundary of $b_1$'s cell is $3/4$). -/
@[expose] noncomputable def V1Even (k m : ℕ) (aₖ b₁ b₂ : ℝ) : ℝ :=
  if m ≤ 1 then
    2 * ((aₖ + b₁) ^ 3 / (192 * (k : ℝ) ^ 2) +
      (1 / 2) * (∫ x in ((aₖ + b₁) / 2)..(1 / 2), (x - b₁) ^ 2) +
      (∫ x in (1 / 2 : ℝ)..(3 / 4), (x - b₁) ^ 2))
  else
    2 * ((aₖ + b₁) ^ 3 / (192 * (k : ℝ) ^ 2) +
      (1 / 2) * (∫ x in ((aₖ + b₁) / 2)..(1 / 2), (x - b₁) ^ 2) +
      (∫ x in (1 / 2 : ℝ)..((b₁ + b₂) / 2), (x - b₁) ^ 2) +
      (3 - 2 * (b₁ + b₂)) ^ 3 / (768 * ((m : ℝ) - 1) ^ 2))

/-- Definitional equation for `V1Even`. -/
theorem V1Even_def (k m : ℕ) (aₖ b₁ b₂ : ℝ) :
    V1Even k m aₖ b₁ b₂ =
      if m ≤ 1 then
        2 * ((aₖ + b₁) ^ 3 / (192 * (k : ℝ) ^ 2) +
          (1 / 2) * (∫ x in ((aₖ + b₁) / 2)..(1 / 2), (x - b₁) ^ 2) +
          (∫ x in (1 / 2 : ℝ)..(3 / 4), (x - b₁) ^ 2))
      else
        2 * ((aₖ + b₁) ^ 3 / (192 * (k : ℝ) ^ 2) +
          (1 / 2) * (∫ x in ((aₖ + b₁) / 2)..(1 / 2), (x - b₁) ^ 2) +
          (∫ x in (1 / 2 : ℝ)..((b₁ + b₂) / 2), (x - b₁) ^ 2) +
          (3 - 2 * (b₁ + b₂)) ^ 3 / (768 * ((m : ℝ) - 1) ^ 2)) := rfl

/-- Section 4 distortion error $V1(k, m)$ when $n$ is odd ($3/4 \in \alpha$) and
$(a_k + b_1)/2 \le 1/2$ (Propositions 4.1–4.3). -/
@[expose] noncomputable def V1Odd (k m : ℕ) (aₖ b₁ b₂ : ℝ) : ℝ :=
  if m ≤ 1 then
    2 * ((aₖ + b₁) ^ 3 / (192 * (k : ℝ) ^ 2) +
      (1 / 2) * (∫ x in ((aₖ + b₁) / 2)..(1 / 2), (x - b₁) ^ 2) +
      (∫ x in (1 / 2 : ℝ)..((b₁ + 3 / 4) / 2), (x - b₁) ^ 2) +
      (∫ x in ((b₁ + 3 / 4) / 2)..(3 / 4), (x - 3 / 4) ^ 2))
  else
    2 * ((aₖ + b₁) ^ 3 / (192 * (k : ℝ) ^ 2) +
      (1 / 2) * (∫ x in ((aₖ + b₁) / 2)..(1 / 2), (x - b₁) ^ 2) +
      (∫ x in (1 / 2 : ℝ)..((b₁ + b₂) / 2), (x - b₁) ^ 2) +
      (3 - 4 * b₂) ^ 3 / (768 * ((m : ℝ) - 1) ^ 2) + (1 / 24) * (b₂ - b₁) ^ 3)

/-- Definitional equation for `V1Odd`. -/
theorem V1Odd_def (k m : ℕ) (aₖ b₁ b₂ : ℝ) :
    V1Odd k m aₖ b₁ b₂ =
      if m ≤ 1 then
        2 * ((aₖ + b₁) ^ 3 / (192 * (k : ℝ) ^ 2) +
          (1 / 2) * (∫ x in ((aₖ + b₁) / 2)..(1 / 2), (x - b₁) ^ 2) +
          (∫ x in (1 / 2 : ℝ)..((b₁ + 3 / 4) / 2), (x - b₁) ^ 2) +
          (∫ x in ((b₁ + 3 / 4) / 2)..(3 / 4), (x - 3 / 4) ^ 2))
      else
        2 * ((aₖ + b₁) ^ 3 / (192 * (k : ℝ) ^ 2) +
          (1 / 2) * (∫ x in ((aₖ + b₁) / 2)..(1 / 2), (x - b₁) ^ 2) +
          (∫ x in (1 / 2 : ℝ)..((b₁ + b₂) / 2), (x - b₁) ^ 2) +
          (3 - 4 * b₂) ^ 3 / (768 * ((m : ℝ) - 1) ^ 2) + (1 / 24) * (b₂ - b₁) ^ 3) := rfl

/-- Section 4 distortion error $V2(k, m)$ when $n$ is even and $1/2 \le (a_k + b_1)/2$
(Propositions 4.1–4.3; for $k \le 1$, $a_1$'s cell starts at $0$). -/
@[expose] noncomputable def V2Even (k m : ℕ) (aPrev aₖ b₁ : ℝ) : ℝ :=
  if k ≤ 1 then
    2 * ((1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), (x - aₖ) ^ 2) +
      (∫ x in (1 / 2 : ℝ)..((aₖ + b₁) / 2), (x - aₖ) ^ 2) +
      (3 - 2 * (aₖ + b₁)) ^ 3 / (768 * (m : ℝ) ^ 2))
  else
    2 * ((aPrev + aₖ) ^ 3 / (192 * ((k : ℝ) - 1) ^ 2) +
      (1 / 2) * (∫ x in ((aPrev + aₖ) / 2)..(1 / 2), (x - aₖ) ^ 2) +
      (∫ x in (1 / 2 : ℝ)..((aₖ + b₁) / 2), (x - aₖ) ^ 2) +
      (3 - 2 * (aₖ + b₁)) ^ 3 / (768 * (m : ℝ) ^ 2))

/-- Definitional equation for `V2Even`. -/
theorem V2Even_def (k m : ℕ) (aPrev aₖ b₁ : ℝ) :
    V2Even k m aPrev aₖ b₁ =
      if k ≤ 1 then
        2 * ((1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), (x - aₖ) ^ 2) +
          (∫ x in (1 / 2 : ℝ)..((aₖ + b₁) / 2), (x - aₖ) ^ 2) +
          (3 - 2 * (aₖ + b₁)) ^ 3 / (768 * (m : ℝ) ^ 2))
      else
        2 * ((aPrev + aₖ) ^ 3 / (192 * ((k : ℝ) - 1) ^ 2) +
          (1 / 2) * (∫ x in ((aPrev + aₖ) / 2)..(1 / 2), (x - aₖ) ^ 2) +
          (∫ x in (1 / 2 : ℝ)..((aₖ + b₁) / 2), (x - aₖ) ^ 2) +
          (3 - 2 * (aₖ + b₁)) ^ 3 / (768 * (m : ℝ) ^ 2)) := rfl

/-- Section 4 distortion error $V2(k, m)$ when $n$ is odd ($3/4 \in \alpha$) and
$1/2 \le (a_k + b_1)/2$ (Propositions 4.1–4.3). -/
@[expose] noncomputable def V2Odd (k m : ℕ) (aPrev aₖ b₁ : ℝ) : ℝ :=
  if k ≤ 1 then
    2 * ((1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), (x - aₖ) ^ 2) +
      (∫ x in (1 / 2 : ℝ)..((aₖ + b₁) / 2), (x - aₖ) ^ 2) +
      (3 - 4 * b₁) ^ 3 / (768 * (m : ℝ) ^ 2) + (1 / 24) * (b₁ - aₖ) ^ 3)
  else
    2 * ((aPrev + aₖ) ^ 3 / (192 * ((k : ℝ) - 1) ^ 2) +
      (1 / 2) * (∫ x in ((aPrev + aₖ) / 2)..(1 / 2), (x - aₖ) ^ 2) +
      (∫ x in (1 / 2 : ℝ)..((aₖ + b₁) / 2), (x - aₖ) ^ 2) +
      (3 - 4 * b₁) ^ 3 / (768 * (m : ℝ) ^ 2) + (1 / 24) * (b₁ - aₖ) ^ 3)

/-- Definitional equation for `V2Odd`. -/
theorem V2Odd_def (k m : ℕ) (aPrev aₖ b₁ : ℝ) :
    V2Odd k m aPrev aₖ b₁ =
      if k ≤ 1 then
        2 * ((1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), (x - aₖ) ^ 2) +
          (∫ x in (1 / 2 : ℝ)..((aₖ + b₁) / 2), (x - aₖ) ^ 2) +
          (3 - 4 * b₁) ^ 3 / (768 * (m : ℝ) ^ 2) + (1 / 24) * (b₁ - aₖ) ^ 3)
      else
        2 * ((aPrev + aₖ) ^ 3 / (192 * ((k : ℝ) - 1) ^ 2) +
          (1 / 2) * (∫ x in ((aPrev + aₖ) / 2)..(1 / 2), (x - aₖ) ^ 2) +
          (∫ x in (1 / 2 : ℝ)..((aₖ + b₁) / 2), (x - aₖ) ^ 2) +
          (3 - 4 * b₁) ^ 3 / (768 * (m : ℝ) ^ 2) + (1 / 24) * (b₁ - aₖ) ^ 3) := rfl

/-- Closed-form polynomial evaluation of `V1Even`. -/
theorem V1Even_eq_poly (k m : ℕ) (aₖ b₁ b₂ : ℝ) :
    V1Even k m aₖ b₁ b₂ =
      if m ≤ 1 then
        2 * ((aₖ + b₁) ^ 3 / (192 * (k : ℝ) ^ 2) + (b₁ - aₖ) ^ 3 / 48 +
          (b₁ - 1 / 2) ^ 3 / 6 + (3 / 4 - b₁) ^ 3 / 3)
      else
        2 * ((aₖ + b₁) ^ 3 / (192 * (k : ℝ) ^ 2) + (b₁ - aₖ) ^ 3 / 48 +
          (b₁ - 1 / 2) ^ 3 / 6 + (b₂ - b₁) ^ 3 / 24 +
          (3 - 2 * (b₁ + b₂)) ^ 3 / (768 * ((m : ℝ) - 1) ^ 2)) := by
  rw [V1Even_def]; split_ifs <;> simp only [intervalIntegral_sub_sq_eq] <;> ring

/-- Closed-form polynomial evaluation of `V1Odd`. -/
theorem V1Odd_eq_poly (k m : ℕ) (aₖ b₁ b₂ : ℝ) :
    V1Odd k m aₖ b₁ b₂ =
      if m ≤ 1 then
        2 * ((aₖ + b₁) ^ 3 / (192 * (k : ℝ) ^ 2) + (b₁ - aₖ) ^ 3 / 48 +
          (b₁ - 1 / 2) ^ 3 / 6 + (3 / 4 - b₁) ^ 3 / 12)
      else
        2 * ((aₖ + b₁) ^ 3 / (192 * (k : ℝ) ^ 2) + (b₁ - aₖ) ^ 3 / 48 +
          (b₁ - 1 / 2) ^ 3 / 6 + (b₂ - b₁) ^ 3 / 12 +
          (3 - 4 * b₂) ^ 3 / (768 * ((m : ℝ) - 1) ^ 2)) := by
  rw [V1Odd_def]; split_ifs <;> simp only [intervalIntegral_sub_sq_eq] <;> ring

/-- Closed-form polynomial evaluation of `V2Even`. -/
theorem V2Even_eq_poly (k m : ℕ) (aPrev aₖ b₁ : ℝ) :
    V2Even k m aPrev aₖ b₁ =
      if k ≤ 1 then
        2 * (aₖ ^ 3 / 6 - (1 / 2 - aₖ) ^ 3 / 6 + (b₁ - aₖ) ^ 3 / 24 +
          (3 - 2 * (aₖ + b₁)) ^ 3 / (768 * (m : ℝ) ^ 2))
      else
        2 * ((aPrev + aₖ) ^ 3 / (192 * ((k : ℝ) - 1) ^ 2) + (aₖ - aPrev) ^ 3 / 48 -
          (1 / 2 - aₖ) ^ 3 / 6 + (b₁ - aₖ) ^ 3 / 24 +
          (3 - 2 * (aₖ + b₁)) ^ 3 / (768 * (m : ℝ) ^ 2)) := by
  rw [V2Even_def]; split_ifs <;> simp only [intervalIntegral_sub_sq_eq] <;> ring

/-- Closed-form polynomial evaluation of `V2Odd`. -/
theorem V2Odd_eq_poly (k m : ℕ) (aPrev aₖ b₁ : ℝ) :
    V2Odd k m aPrev aₖ b₁ =
      if k ≤ 1 then
        2 * (aₖ ^ 3 / 6 - (1 / 2 - aₖ) ^ 3 / 6 + (b₁ - aₖ) ^ 3 / 12 +
          (3 - 4 * b₁) ^ 3 / (768 * (m : ℝ) ^ 2))
      else
        2 * ((aPrev + aₖ) ^ 3 / (192 * ((k : ℝ) - 1) ^ 2) + (aₖ - aPrev) ^ 3 / 48 -
          (1 / 2 - aₖ) ^ 3 / 6 + (b₁ - aₖ) ^ 3 / 12 +
          (3 - 4 * b₁) ^ 3 / (768 * (m : ℝ) ^ 2)) := by
  rw [V2Odd_def]; split_ifs <;> simp only [intervalIntegral_sub_sq_eq] <;> ring

/-! ### Critical-Point Boundary Equations -/

/-- Critical-point boundary system for `V1Even` ($(a_k + b_1)/2 \le 1/2$, $n$ even). -/
@[expose] def critEqV1Even (k m : ℕ) (aₖ b₁ b₂ : ℝ) : Prop :=
  aₖ = (2 * (k : ℝ) - 1) * (aₖ + b₁) / (4 * (k : ℝ)) ∧
  if m ≤ 1 then b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) (3 / 4)])
  else b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
    b₂ = (b₁ + b₂) / 2 + (3 / 4 - (b₁ + b₂) / 2) / (2 * ((m : ℝ) - 1))

/-- Definitional equation for `critEqV1Even`. -/
theorem critEqV1Even_def (k m : ℕ) (aₖ b₁ b₂ : ℝ) :
    critEqV1Even k m aₖ b₁ b₂ ↔
      aₖ = (2 * (k : ℝ) - 1) * (aₖ + b₁) / (4 * (k : ℝ)) ∧
      if m ≤ 1 then b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) (3 / 4)])
      else b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
        b₂ = (b₁ + b₂) / 2 + (3 / 4 - (b₁ + b₂) / 2) / (2 * ((m : ℝ) - 1)) := Iff.rfl

/-- Critical-point boundary system for `V1Odd` ($(a_k + b_1)/2 \le 1/2$, $n$ odd). -/
@[expose] def critEqV1Odd (k m : ℕ) (aₖ b₁ b₂ : ℝ) : Prop :=
  aₖ = (2 * (k : ℝ) - 1) * (aₖ + b₁) / (4 * (k : ℝ)) ∧
  if m ≤ 1 then
    b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) ((b₁ + 3 / 4) / 2)])
  else b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
    b₂ = (b₁ + b₂) / 2 + (3 / 4 - b₂) / (2 * ((m : ℝ) - 1))

/-- Definitional equation for `critEqV1Odd`. -/
theorem critEqV1Odd_def (k m : ℕ) (aₖ b₁ b₂ : ℝ) :
    critEqV1Odd k m aₖ b₁ b₂ ↔
      aₖ = (2 * (k : ℝ) - 1) * (aₖ + b₁) / (4 * (k : ℝ)) ∧
      if m ≤ 1 then
        b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) ((b₁ + 3 / 4) / 2)])
      else b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
        b₂ = (b₁ + b₂) / 2 + (3 / 4 - b₂) / (2 * ((m : ℝ) - 1)) := Iff.rfl

/-- Critical-point boundary system for `V2Even` ($1/2 \le (a_k + b_1)/2$, $n$ even). -/
@[expose] def critEqV2Even (k m : ℕ) (aPrev aₖ b₁ : ℝ) : Prop :=
  (if k ≤ 1 then aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc (0 : ℝ) ((aₖ + b₁) / 2)])
  else aPrev = (2 * ((k : ℝ) - 1) - 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1)) ∧
    aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)])) ∧
  b₁ = (aₖ + b₁) / 2 + (3 / 4 - (aₖ + b₁) / 2) / (2 * (m : ℝ))

/-- Definitional equation for `critEqV2Even`. -/
theorem critEqV2Even_def (k m : ℕ) (aPrev aₖ b₁ : ℝ) :
    critEqV2Even k m aPrev aₖ b₁ ↔
      (if k ≤ 1 then aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc (0 : ℝ) ((aₖ + b₁) / 2)])
      else aPrev = (2 * ((k : ℝ) - 1) - 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1)) ∧
        aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)])) ∧
      b₁ = (aₖ + b₁) / 2 + (3 / 4 - (aₖ + b₁) / 2) / (2 * (m : ℝ)) := Iff.rfl

/-- Critical-point boundary system for `V2Odd` ($1/2 \le (a_k + b_1)/2$, $n$ odd). -/
@[expose] def critEqV2Odd (k m : ℕ) (aPrev aₖ b₁ : ℝ) : Prop :=
  (if k ≤ 1 then aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc (0 : ℝ) ((aₖ + b₁) / 2)])
  else aPrev = (2 * ((k : ℝ) - 1) - 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1)) ∧
    aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)])) ∧
  b₁ = (aₖ + b₁) / 2 + (3 / 4 - b₁) / (2 * (m : ℝ))

/-- Definitional equation for `critEqV2Odd`. -/
theorem critEqV2Odd_def (k m : ℕ) (aPrev aₖ b₁ : ℝ) :
    critEqV2Odd k m aPrev aₖ b₁ ↔
      (if k ≤ 1 then aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc (0 : ℝ) ((aₖ + b₁) / 2)])
      else aPrev = (2 * ((k : ℝ) - 1) - 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1)) ∧
        aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)])) ∧
      b₁ = (aₖ + b₁) / 2 + (3 / 4 - b₁) / (2 * (m : ℝ)) := Iff.rfl

/-! ### Conditional Expectations and Symmetry of `overlapUniformMeasure (1 / 2)` -/

private abbrev IsCentroidal (α : Finset ℝ) : Prop :=
  ∀ c ∈ α, c = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Metric.voronoiCell (α : Set ℝ) c])

private lemma intervalIntegral_id_eq (u v : ℝ) : ∫ x in u..v, x = (v ^ 2 - u ^ 2) / 2 := by
  have h := integral_pow (a := u) (b := v) (n := 1)
  simp only [pow_one, Nat.cast_one] at h; linarith

private lemma overlapHalf_restrict_Icc_left {u v : ℝ} (hu0 : 0 ≤ u) (hv : v ≤ 1 / 2) :
    (overlapUniformMeasure (1 / 2)).restrict (Icc u v) =
      ENNReal.ofReal (1 / 2) • volume.restrict (Icc u v) := by
  ext s hs
  rw [Measure.restrict_apply hs, overlapUniformMeasure_def,
    withDensity_apply _ (hs.inter measurableSet_Icc), smul_apply, Measure.restrict_apply hs,
    smul_eq_mul, setLIntegral_congr_fun (g := fun _ ↦ ENNReal.ofReal (1 / 2))
      (hs.inter measurableSet_Icc) (fun x hx ↦ by
        have hx' : x ∈ Icc (0 : ℝ) (1 / 2) := ⟨hu0.trans hx.2.1, hx.2.2.trans hv⟩
        simp only [overlapUniformDensity_def, hx', ↓reduceIte]), setLIntegral_const]

private lemma overlapHalf_restrict_Ioc_right {u v : ℝ} (hu : 1 / 2 ≤ u) (hv : v ≤ 3 / 4) :
    (overlapUniformMeasure (1 / 2)).restrict (Ioc u v) = volume.restrict (Ioc u v) := by
  ext s hs
  rw [Measure.restrict_apply hs, overlapUniformMeasure_def,
    withDensity_apply _ (hs.inter measurableSet_Ioc), Measure.restrict_apply hs,
    setLIntegral_congr_fun (g := fun _ ↦ 1) (hs.inter measurableSet_Ioc) (fun x hx ↦ by
      have hx1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ not_lt.mpr h.2 (hu.trans_lt hx.2.1)
      have hx2 : x ∈ Ioc (1 / 2 : ℝ) 1 := ⟨hu.trans_lt hx.2.1, hx.2.2.trans (by linarith)⟩
      simp only [overlapUniformDensity_def, hx1, hx2, ↓reduceIte, ENNReal.ofReal_one]),
    setLIntegral_const, one_mul]

private lemma overlapHalf_restrict_Icc_right {u v : ℝ} (hu : 1 / 2 ≤ u) (hv : v ≤ 3 / 4) :
    (overlapUniformMeasure (1 / 2)).restrict (Icc u v) = volume.restrict (Icc u v) := by
  have hae : (Ioc u v : Set ℝ) =ᵐ[overlapUniformMeasure (1 / 2)] Icc u v := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ absurd ⟨hx.1.1.le, hx.1.2⟩ hx.2) measure_empty,
      measure_mono_null (fun x hx ↦ by
        simp only [mem_sdiff, mem_Icc, mem_Ioc, not_and, mem_singleton_iff] at hx ⊢
        exact le_antisymm (not_lt.mp fun hlt ↦ hx.2 hlt hx.1.2) hx.1.1)
        ((nullSingletonClass_overlapUniformMeasure (1 / 2)).measure_singleton u)⟩
  rw [← Measure.restrict_congr_set hae, overlapHalf_restrict_Ioc_right hu hv,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma cond_overlapHalf_Iic_eq_Icc (v : ℝ) :
    (overlapUniformMeasure (1 / 2))[|Iic v] = (overlapUniformMeasure (1 / 2))[|Icc 0 v] := by
  have hae : (Iic v : Set ℝ) =ᵐ[overlapUniformMeasure (1 / 2)] Icc 0 v := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun x hx ↦ show x ∉ Icc (0 : ℝ) (3 / 2) from
        fun hxIcc ↦ hx.2 ⟨hxIcc.1, hx.1⟩) (overlapUniformMeasure_compl_Icc_eq_zero (1 / 2)),
      measure_mono_null (fun x hx ↦ absurd hx.1.2 hx.2) measure_empty⟩
  simp only [ProbabilityTheory.cond, measure_congr hae, Measure.restrict_congr_set hae]

/-- Conditional expectation of `overlapUniformMeasure (1 / 2)` on $[u, v] \subseteq [0, 1/2]$. -/
theorem condExp_overlapHalf_Icc_left {u v : ℝ} (hu0 : 0 ≤ u) (huv : u < v) (hv : v ≤ 1 / 2) :
    ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc u v]) = (u + v) / 2 := by
  have hres := overlapHalf_restrict_Icc_left hu0 hv
  have hm : overlapUniformMeasure (1 / 2) (Icc u v) = ENNReal.ofReal ((v - u) / 2) := by
    have h := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hres
    simp only [Measure.restrict_apply_univ, smul_apply, smul_eq_mul, Real.volume_Icc] at h
    rw [h, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rw [hm, hres, integral_smul_measure, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul,
    setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le huv.le,
    intervalIntegral_id_eq]
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
  field_simp [hvu]; ring

/-- Conditional expectation of `overlapUniformMeasure (1 / 2)` on $[u, v] \subseteq [1/2, 3/4]$. -/
theorem condExp_overlapHalf_Icc_right {u v : ℝ} (hu : 1 / 2 ≤ u) (huv : u < v) (hv : v ≤ 3 / 4) :
    ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc u v]) = (u + v) / 2 := by
  have hres := overlapHalf_restrict_Icc_right hu hv
  have hm : overlapUniformMeasure (1 / 2) (Icc u v) = ENNReal.ofReal (v - u) := by
    simpa [Measure.restrict_apply_univ, Real.volume_Icc] using
      congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hres
  simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rw [hm, hres, ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le),
    setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le huv.le,
    intervalIntegral_id_eq]
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
  field_simp [hvu]; ring

/-- Closed-form conditional expectation of `overlapUniformMeasure (1 / 2)` on $[u, v]$ straddling
$1/2$ ($0 \le u \le 1/2 \le v \le 3/4$, $u < v$). -/
theorem condExp_overlapHalf_Icc {u v : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    (hv : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4) (huv : u < v) :
    ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc u v]) =
      (8 * v ^ 2 - 4 * u ^ 2 - 1) / (16 * v - 8 * u - 4) := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have hresL := overlapHalf_restrict_Icc_left hu0 le_rfl
  have hresR := overlapHalf_restrict_Ioc_right le_rfl hv34
  have hunion : Icc u v = Icc u (1 / 2) ∪ Ioc (1 / 2) v := (Icc_union_Ioc_eq_Icc hu hv).symm
  have hdisj : Disjoint (Icc u (1 / 2)) (Ioc (1 / 2) v) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  have hmL : overlapUniformMeasure (1 / 2) (Icc u (1 / 2)) = ENNReal.ofReal ((1 / 2 - u) / 2) := by
    have h := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hresL
    simp only [Measure.restrict_apply_univ, smul_apply, smul_eq_mul, Real.volume_Icc] at h
    rw [h, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hmR : overlapUniformMeasure (1 / 2) (Ioc (1 / 2) v) = ENNReal.ofReal (v - 1 / 2) := by
    simpa [Measure.restrict_apply_univ, Real.volume_Ioc] using
      congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hresR
  have hmeas : overlapUniformMeasure (1 / 2) (Icc u v) =
      ENNReal.ofReal ((16 * v - 8 * u - 4) / 16) := by
    rw [hunion, measure_union hdisj measurableSet_Ioc, hmL, hmR,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  have hmem : Integrable (fun x : ℝ ↦ x) (overlapUniformMeasure (1 / 2)) :=
    (memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)).integrable
      one_le_two
  have hint_id : ∫ x in Icc u v, x ∂(overlapUniformMeasure (1 / 2)) =
      (1 / 2) * (∫ x in u..(1 / 2 : ℝ), x) + (∫ x in (1 / 2 : ℝ)..v, x) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hmem.integrableOn hmem.integrableOn,
      hresL, hresR, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      smul_eq_mul, setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hu,
      ← intervalIntegral.integral_of_le hv]
  simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rw [hmeas, hint_id, intervalIntegral_id_eq, intervalIntegral_id_eq,
    ENNReal.toReal_ofReal (by linarith)]
  have hden : 16 * v - 8 * u - 4 ≠ 0 := by linarith
  field_simp [hden]; ring

private lemma minSqDist_reflect {α : Finset ℝ} (hsym : ∀ x, x ∈ α ↔ 3 / 2 - x ∈ α) (x : ℝ) :
    minSqDist α (3 / 2 - x) = minSqDist α x := by
  by_cases hα : α.Nonempty
  · rw [minSqDist_of_nonempty hα, minSqDist_of_nonempty hα]; congr 1; ext v
    simp only [Finset.mem_image]
    constructor <;> rintro ⟨a, ha, rfl⟩ <;>
      exact ⟨3 / 2 - a, (hsym a).mp ha, by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hα, minSqDist_empty, minSqDist_empty]

private lemma integral_split_minSqDist (α : Finset ℝ) (u w v : ℝ) :
    ∫ x in u..v, minSqDist α x =
      (∫ x in u..w, minSqDist α x) + (∫ x in w..v, minSqDist α x) :=
  (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_minSqDist α).intervalIntegrable _ _)
    ((continuous_minSqDist α).intervalIntegrable _ _)).symm

private lemma distortionError_overlapHalf_of_symm {α : Finset ℝ}
    (hsym : ∀ x, x ∈ α ↔ 3 / 2 - x ∈ α) :
    distortionError (overlapUniformMeasure (1 / 2)) α =
      2 * ((1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), minSqDist α x) +
        (∫ x in (1 / 2 : ℝ)..(3 / 4), minSqDist α x)) := by
  rw [distortionError_eq_integral_minSqDist,
    integral_overlapUniformMeasure (by norm_num) (by norm_num) (continuous_minSqDist α),
    integral_split_minSqDist α (1 / 2) (3 / 4) 1]
  have href (u v : ℝ) : ∫ x in (3 / 2 - v)..(3 / 2 - u), minSqDist α x =
      ∫ x in u..v, minSqDist α x := by
    have h := intervalIntegral.integral_comp_sub_left (a := u) (b := v) (f := minSqDist α) (3 / 2)
    simpa only [minSqDist_reflect hsym] using h.symm
  have h1 := href (1 / 2) (3 / 4); norm_num at h1
  have h2 := href 0 (1 / 2); norm_num at h2
  rw [h1, h2]; ring

/-! ### 1D Voronoi Cells, Subcodebook Restriction, and Centroid Chains -/

private lemma voronoiCell_eq_Iic_of_min {α : Finset ℝ} {c c_next : ℝ}
    (hnext : c_next ∈ α) (hlt : c < c_next) (hmin : ∀ y ∈ α, y = c ∨ c_next ≤ y) :
    Metric.voronoiCell (α : Set ℝ) c = Iic ((c + c_next) / 2) := by
  ext x; simp only [Metric.mem_voronoiCell_iff, Finset.mem_coe, Real.dist_eq, mem_Iic]
  refine ⟨fun h ↦ by have h1 := h c_next hnext; rw [← sq_le_sq] at h1; nlinarith,
    fun hx y hy ↦ ?_⟩
  rcases hmin y hy with rfl | hge; · exact le_rfl
  · rw [← sq_le_sq]; nlinarith

private lemma voronoiCell_eq_Icc_of_neighbors {α : Finset ℝ} {c_prev c c_next : ℝ}
    (hprev : c_prev ∈ α) (hnext : c_next ∈ α) (h1 : c_prev < c) (h2 : c < c_next)
    (hmid : ∀ y ∈ α, y ≤ c_prev ∨ y = c ∨ c_next ≤ y) :
    Metric.voronoiCell (α : Set ℝ) c = Icc ((c_prev + c) / 2) ((c + c_next) / 2) := by
  ext x; simp only [Metric.mem_voronoiCell_iff, Finset.mem_coe, Real.dist_eq, mem_Icc]
  refine ⟨fun h ↦ by
    have hl := h c_prev hprev; have hr := h c_next hnext
    rw [← sq_le_sq] at hl hr; exact ⟨by nlinarith, by nlinarith⟩, fun ⟨hx1, hx2⟩ y hy ↦ ?_⟩
  rcases hmid y hy with hle | rfl | hge
  · rw [← sq_le_sq]; nlinarith
  · exact le_rfl
  · rw [← sq_le_sq]; nlinarith

private lemma eqOn_minSqDist_subcodebook {α β : Finset ℝ} (hβα : β ⊆ α) (hβ : β.Nonempty)
    {L R : ℝ}
    (hguard : ∀ y ∈ α, y ∉ β →
      (∃ c ∈ β, y < c ∧ (y + c) / 2 ≤ L) ∨ (∃ c ∈ β, c < y ∧ R ≤ (c + y) / 2)) :
    EqOn (minSqDist α) (minSqDist β) (Icc L R) := fun x hx ↦ le_antisymm
  (by obtain ⟨c, hcβ, hmin⟩ := exists_mem_minSqDist_eq hβ x
      rw [hmin]; exact minSqDist_le (hβα hcβ) x)
  (by
    obtain ⟨y, hyα, hmin⟩ := exists_mem_minSqDist_eq (hβ.mono hβα) x; rw [hmin]
    by_cases hyβ : y ∈ β; · exact minSqDist_le hyβ x
    · rcases hguard y hyα hyβ with ⟨c, hcβ, hlt, hle⟩ | ⟨c, hcβ, hlt, hge⟩
      · exact (minSqDist_le hcβ x).trans (by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; nlinarith [hx.1])
      · exact (minSqDist_le hcβ x).trans (by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; nlinarith [hx.2]))

private lemma intervalIntegral_minSqDist_eq_of_eqOn {α β : Finset ℝ} {L R : ℝ} (hLR : L ≤ R)
    (heq : EqOn (minSqDist α) (minSqDist β) (Icc L R)) :
    ∫ x in L..R, minSqDist α x = ∫ x in L..R, minSqDist β x := by
  rw [intervalIntegral.integral_of_le hLR, intervalIntegral.integral_of_le hLR,
    setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
  exact setIntegral_congr_fun measurableSet_Icc heq

private lemma intervalIntegral_minSqDist_eq_cell {α : Finset ℝ} {c u v : ℝ} (hc : c ∈ α)
    (huv : u ≤ v) (hsub : Icc u v ⊆ Metric.voronoiCell (α : Set ℝ) c) :
    ∫ x in u..v, minSqDist α x = ∫ x in u..v, (x - c) ^ 2 := by
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
    setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  rw [minSqDist_eq_of_mem_voronoiCell hc (hsub hx), Real.norm_eq_abs, sq_abs]

private lemma integral_minSqDist_uniform_eq {L R t : ℝ} (hLR : L < R) (ht : 0 < t)
    {r : ℕ} (hr : 1 ≤ r) :
    t * (∫ x in L..R, minSqDist (uniformIntervalCodebook L R r) x) =
      (R - L) ^ 3 * t / (12 * (r : ℝ) ^ 2) := by
  have h1 := (prop55_unnormalized hLR ht hr).1
  rwa [distortionError_eq_integral_minSqDist, integral_smul_measure, ENNReal.toReal_ofReal ht.le,
    smul_eq_mul, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le hLR.le] at h1

private lemma integral_minSqDist_rightEndpoint_eq {L R : ℝ} (hLR : L < R)
    {r : ℕ} (hr : 1 ≤ r) :
    ∫ x in L..R, minSqDist (rightEndpointUniformCodebook L R r) x =
      (R - (L + (R - L) / (2 * (r : ℝ) + 1))) ^ 3 / (12 * (r : ℝ) ^ 2) +
        (1 / 3) * ((L + (R - L) / (2 * (r : ℝ) + 1)) - L) ^ 3 := by
  have h := prop56_unnormalized hLR zero_lt_one r; have h1 := h.1
  rw [distortionError_eq_integral_minSqDist, integral_smul_measure,
    ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul,
    setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hLR.le] at h1
  rw [h1, h.2.1 hr]; ring

private lemma chain_progression {r : ℕ} (hr : 1 ≤ r) (L : ℝ) (c : Fin r → ℝ)
    (hstep : ∀ i : Fin r, (hi : i.1 + 1 < r) →
      c i = ((if h : 0 < i.1 then (c ⟨i.1 - 1, by omega⟩ + c i) / 2 else L) +
             (c i + c ⟨i.1 + 1, hi⟩) / 2) / 2) :
    ∀ n (hn : n < r), c ⟨n, hn⟩ = L + (2 * (n : ℝ) + 1) * (c ⟨0, hr⟩ - L) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; match n with
    | 0 => simp
    | 1 =>
      have h0 := hstep ⟨0, hr⟩ hn
      simp only [lt_self_iff_false, ↓reduceDIte, zero_add] at h0; push_cast; linarith
    | m + 2 =>
      have hmid := hstep ⟨m + 1, by omega⟩ hn
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at hmid
      have ih0 := ih m (by omega) (by omega); have ih1 := ih (m + 1) (by omega) (by omega)
      push_cast at ih1 ⊢; linarith

private lemma chain_right_cut_eq {r : ℕ} (hr : 1 ≤ r) (L Rlast : ℝ) (c : Fin r → ℝ)
    (hprog : ∀ n (hn : n < r), c ⟨n, hn⟩ = L + (2 * (n : ℝ) + 1) * (c ⟨0, hr⟩ - L))
    (hlast : c ⟨r - 1, by omega⟩ =
      ((if h : 0 < r - 1 then (c ⟨r - 1 - 1, by omega⟩ + c ⟨r - 1, by omega⟩) / 2 else L) +
        Rlast) / 2) :
    Rlast - L = 2 * (r : ℝ) * (c ⟨0, hr⟩ - L) := by
  by_cases hr1 : r = 1
  · subst hr1; simp only [Nat.sub_self, lt_self_iff_false, ↓reduceDIte, Nat.cast_one] at hlast ⊢
    linarith
  · have hpos : 0 < r - 1 := by omega
    simp only [hpos, ↓reduceDIte] at hlast
    have hidx : (⟨r - 1 - 1, by omega⟩ : Fin r) = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    have h1 := hprog (r - 1) (by omega); have h2 := hprog (r - 2) (by omega)
    have hc1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
    have hc2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat]
    rw [hidx, h1, h2, hc1, hc2] at hlast; linarith

private lemma uniform_chain_eq {r : ℕ} (hr : 1 ≤ r) (L R : ℝ) (c : Fin r → ℝ)
    (hchain : ∀ i : Fin r,
      c i = ((if h : 0 < i.1 then (c ⟨i.1 - 1, by omega⟩ + c i) / 2 else L) +
             (if h : i.1 + 1 < r then (c i + c ⟨i.1 + 1, h⟩) / 2 else R)) / 2) :
    (∀ i : Fin r, c i = L + (2 * (i.1 : ℝ) + 1) * (R - L) / (2 * (r : ℝ))) ∧
      Finset.univ.image c = uniformIntervalCodebook L R r := by
  have hprog := chain_progression hr L c fun i hi ↦ by simpa [hi] using hchain i
  have hlast := hchain ⟨r - 1, by omega⟩
  simp only [show ¬ (r - 1) + 1 < r by omega, ↓reduceDIte] at hlast
  have hR := chain_right_cut_eq hr L R c hprog hlast
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : ∀ i : Fin r, c i = L + (2 * (i.1 : ℝ) + 1) * (R - L) / (2 * (r : ℝ)) := fun i ↦ by
    rw [hprog i.1 i.2, hR]; field_simp [hr_ne]
  refine ⟨hval, ?_⟩
  ext x; rw [Finset.mem_image, uniformIntervalCodebook_def, Finset.mem_image]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i.1, Finset.mem_range.mpr i.2, hi ▸ (hval i).symm⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, hx ▸ hval _⟩⟩

private lemma rightEndpoint_chain_eq {r : ℕ} (hr : 1 ≤ r) (L R : ℝ) (c : Fin r → ℝ)
    (hchain : ∀ i : Fin r,
      c i = ((if h : 0 < i.1 then (c ⟨i.1 - 1, by omega⟩ + c i) / 2 else L) +
             (if h : i.1 + 1 < r then (c i + c ⟨i.1 + 1, h⟩) / 2 else (c i + R) / 2)) / 2) :
    (∀ i : Fin r, c i = L + (2 * (i.1 : ℝ) + 1) * (R - L) / (2 * (r : ℝ) + 1)) ∧
      c ⟨0, hr⟩ = L + (R - L) / (2 * (r : ℝ) + 1) ∧
      (∀ i : Fin r, c i = L + (2 * (i.1 : ℝ) + 1) / (2 * (r : ℝ)) * (R - c ⟨0, hr⟩)) ∧
      insert R (Finset.univ.image c) = rightEndpointUniformCodebook L R r := by
  have hprog := chain_progression hr L c fun i hi ↦ by simpa [hi] using hchain i
  have hlast := hchain ⟨r - 1, by omega⟩
  simp only [show ¬ (r - 1) + 1 < r by omega, ↓reduceDIte] at hlast
  have hcut := chain_right_cut_eq hr L ((c ⟨r - 1, by omega⟩ + R) / 2) c hprog hlast
  have hc1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
  rw [hprog (r - 1) (by omega), hc1] at hcut
  have hR : R - L = (2 * (r : ℝ) + 1) * (c ⟨0, hr⟩ - L) := by linarith
  have hden : 2 * (r : ℝ) + 1 ≠ 0 := by positivity
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : ∀ i : Fin r, c i = L + (2 * (i.1 : ℝ) + 1) * (R - L) / (2 * (r : ℝ) + 1) := fun i ↦ by
    rw [hprog i.1 i.2, hR]; field_simp [hden]
  have hc0 : c ⟨0, hr⟩ = L + (R - L) / (2 * (r : ℝ) + 1) := by simpa using hval ⟨0, hr⟩
  refine ⟨hval, hc0, fun i ↦ by rw [hval i, hc0]; field_simp [hden, hr_ne]; ring, ?_⟩
  ext x; rw [Finset.mem_insert, Finset.mem_image, rightEndpointUniformCodebook_def,
    Finset.mem_insert, Finset.mem_image]
  exact or_congr_right
    ⟨fun ⟨i, _, hi⟩ ↦ ⟨i.1, Finset.mem_range.mpr i.2, hi ▸ (hval i).symm⟩,
     fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, hx ▸ hval _⟩⟩

/-! ### Unified Left-Prefix and Right-Tail Block Reductions -/

private structure LeftSplit {k m : ℕ} (α : Finset ℝ) (a : Fin k → ℝ) (b : Fin m → ℝ) : Prop where
  ha_m : StrictMono a
  ha_r : ∀ i, a i ∈ Ioc (0 : ℝ) (1 / 2)
  ha_in : ∀ i, a i ∈ α
  hb_m : StrictMono b
  hb_r : ∀ j, b j ∈ Ioo (1 / 2 : ℝ) (3 / 4)
  hb_in : ∀ j, b j ∈ α
  hleft : ∀ x ∈ α, x < 3 / 4 → x ∈ Set.range a ∨ x ∈ Set.range b

private lemma IsSymmSplitEven.toLeft {k m : ℕ} {α : Finset ℝ} {a : Fin k → ℝ} {b : Fin m → ℝ}
    (h : IsSymmSplitEven α a b) : LeftSplit α a b :=
  let ⟨_, _, ha_m, ha_r, ha_in, hb_m, hb_r, hb_in, hleft⟩ := h
  ⟨ha_m, ha_r, ha_in, hb_m, hb_r, hb_in, fun x hx hlt ↦ hleft x hx hlt.le⟩

private lemma IsSymmSplitEven.notMem_three_fourths {k m : ℕ} {α : Finset ℝ} {a : Fin k → ℝ}
    {b : Fin m → ℝ} (h : IsSymmSplitEven α a b) : (3 / 4 : ℝ) ∉ α := fun h34 ↦ by
  rcases h.2.2.2.2.2.2.2.2 (3 / 4) h34 le_rfl with ⟨i, hi⟩ | ⟨j, hj⟩
  · linarith [(h.2.2.2.1 i).2]
  · linarith [(h.2.2.2.2.2.2.1 j).2]

private lemma IsSymmSplitOdd.toLeft {k m : ℕ} {α : Finset ℝ} {a : Fin k → ℝ} {b : Fin m → ℝ}
    (h : IsSymmSplitOdd α a b) : LeftSplit α a b :=
  let ⟨_, _, _, ha_m, ha_r, ha_in, hb_m, hb_r, hb_in, hleft⟩ := h
  ⟨ha_m, ha_r, ha_in, hb_m, hb_r, hb_in, hleft⟩

private lemma LeftSplit.a_lt_b {k m : ℕ} {α : Finset ℝ} {a : Fin k → ℝ} {b : Fin m → ℝ}
    (hs : LeftSplit α a b) (i : Fin k) (j : Fin m) : a i < b j :=
  lt_of_le_of_lt (hs.ha_r i).2 (hs.hb_r j).1

private lemma LeftSplit.ge_b0_of_ne_a {k m : ℕ} {α : Finset ℝ} {a : Fin k → ℝ} {b : Fin m → ℝ}
    (hs : LeftSplit α a b) (hm : 1 ≤ m) {y : ℝ} (hy : y ∈ α) (hne : ∀ i : Fin k, y ≠ a i) :
    b ⟨0, hm⟩ ≤ y := by
  by_cases hy34 : y < 3 / 4
  · rcases hs.hleft y hy hy34 with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact absurd rfl (hne i)
    · exact hs.hb_m.monotone (Fin.le_def.mpr (Nat.zero_le _))
  · linarith [(hs.hb_r ⟨0, hm⟩).2]

private lemma LeftSplit.le_ak_of_ne_b {k m : ℕ} (hk : 1 ≤ k) {α : Finset ℝ} {a : Fin k → ℝ}
    {b : Fin m → ℝ} (hs : LeftSplit α a b) {y : ℝ} (hy : y ∈ α) (hy34 : y < 3 / 4)
    (hne : ∀ j : Fin m, y ≠ b j) : y ≤ a ⟨k - 1, by omega⟩ := by
  rcases hs.hleft y hy hy34 with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact hs.ha_m.monotone (Fin.le_def.mpr (by dsimp; omega))
  · exact absurd rfl (hne j)

private lemma left_uniform_prefix {r : ℕ} (hr : 1 ≤ r) {α : Finset ℝ} (c : Fin r → ℝ)
    {c_next : ℝ} (hc_m : StrictMono c) (hc_r : ∀ i, c i ∈ Ioc (0 : ℝ) (1 / 2))
    (hc_in : ∀ i, c i ∈ α) (hnext_in : c_next ∈ α) (hnext_gt : c ⟨r - 1, by omega⟩ < c_next)
    (hR_le : (c ⟨r - 1, by omega⟩ + c_next) / 2 ≤ 1 / 2)
    (hcut : ∀ y ∈ α, (∀ i : Fin r, y ≠ c i) → c_next ≤ y) (hcent : IsCentroidal α) :
    let R := (c ⟨r - 1, by omega⟩ + c_next) / 2
    (∀ i : Fin r, c i = (2 * (i.1 : ℝ) + 1) * (c ⟨r - 1, by omega⟩ + c_next) / (4 * (r : ℝ))) ∧
      Finset.univ.image c = uniformIntervalCodebook 0 R r ∧
      (1 / 2) * (∫ x in (0 : ℝ)..R, minSqDist α x) =
        (c ⟨r - 1, by omega⟩ + c_next) ^ 3 / (192 * (r : ℝ) ^ 2) := by
  intro R
  have hR_pos : 0 < R := by dsimp only [R]; linarith [(hc_r ⟨r - 1, by omega⟩).1, hnext_gt]
  have hchain : ∀ i : Fin r,
      c i = ((if h : 0 < i.1 then (c ⟨i.1 - 1, by omega⟩ + c i) / 2 else 0) +
             (if h : i.1 + 1 < r then (c i + c ⟨i.1 + 1, h⟩) / 2 else R)) / 2 := by
    intro i; have hci := hcent (c i) (hc_in i)
    let cR : ℝ := if h : i.1 + 1 < r then c ⟨i.1 + 1, h⟩ else c_next
    have hcR_in : cR ∈ α := by dsimp only [cR]; split_ifs <;> [exact hc_in _; exact hnext_in]
    have hcR_gt : c i < cR := by
      dsimp only [cR]; split_ifs with h
      · exact hc_m (Fin.lt_def.mpr (by dsimp; omega))
      · rw [show i = ⟨r - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hnext_gt
    have hR_eq : (c i + cR) / 2 = if h : i.1 + 1 < r then (c i + c ⟨i.1 + 1, h⟩) / 2 else R := by
      dsimp only [cR]; split_ifs with h; · rfl
      · rw [show i = ⟨r - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    have hR_half : (c i + cR) / 2 ≤ 1 / 2 := by
      rw [hR_eq]; split_ifs with h; · linarith [(hc_r i).2, (hc_r ⟨i.1 + 1, h⟩).2]
      · exact hR_le
    have hge_cR : ∀ y ∈ α, (∀ j : Fin r, j.1 ≤ i.1 → y ≠ c j) → cR ≤ y := fun y hy hne ↦ by
      by_cases hyc : ∃ j : Fin r, y = c j
      · obtain ⟨j, rfl⟩ := hyc
        have hgt : i.1 + 1 ≤ j.1 := by by_contra hle; exact hne j (by omega) rfl
        have hi1 : i.1 + 1 < r := by omega
        simp only [cR, hi1, ↓reduceDIte]; exact hc_m.monotone (Fin.le_def.mpr hgt)
      · push Not at hyc; have hy_next := hcut y hy hyc
        dsimp only [cR]; split_ifs with h
        · exact ((hc_m.monotone (Fin.le_def.mpr (show i.1 + 1 ≤ r - 1 by omega))).trans
            hnext_gt.le).trans hy_next
        · exact hy_next
    by_cases hi0 : 0 < i.1
    · have hlt_prev : c ⟨i.1 - 1, by omega⟩ < c i := hc_m (Fin.lt_def.mpr (by dsimp; omega))
      have hcell : Metric.voronoiCell (α : Set ℝ) (c i) =
          Icc ((c ⟨i.1 - 1, by omega⟩ + c i) / 2) ((c i + cR) / 2) := by
        refine voronoiCell_eq_Icc_of_neighbors (hc_in _) hcR_in hlt_prev hcR_gt fun y hy ↦ ?_
        by_cases hyc : ∃ j : Fin r, y = c j
        · obtain ⟨j, rfl⟩ := hyc
          rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
          · exact Or.inl (hc_m.monotone (Fin.le_def.mpr (by dsimp; omega)))
          · exact Or.inr (Or.inl (congrArg c (Fin.ext heq)))
          · exact Or.inr (Or.inr (hge_cR _ hy fun _ _ h ↦ by have := hc_m.injective h; omega))
        · push Not at hyc; exact Or.inr (Or.inr (hge_cR y hy fun j _ ↦ hyc j))
      rw [hcell, condExp_overlapHalf_Icc_left
        (by linarith [(hc_r ⟨i.1 - 1, by omega⟩).1, (hc_r i).1]) (by linarith) hR_half, hR_eq]
        at hci
      simpa [hi0] using hci
    · have hcell : Metric.voronoiCell (α : Set ℝ) (c i) = Iic ((c i + cR) / 2) := by
        refine voronoiCell_eq_Iic_of_min hcR_in hcR_gt fun y hy ↦ ?_
        by_cases heq : y = c i
        · exact Or.inl heq
        · exact Or.inr (hge_cR y hy fun j hj ↦ (Fin.ext (by omega) : j = i) ▸ heq)
      rw [hcell, cond_overlapHalf_Iic_eq_Icc,
        condExp_overlapHalf_Icc_left le_rfl (by linarith [(hc_r i).1, hcR_gt]) hR_half, hR_eq]
        at hci
      simpa [hi0] using hci
  obtain ⟨hval, himg⟩ := uniform_chain_eq hr 0 R c hchain
  have heq : EqOn (minSqDist α) (minSqDist (Finset.univ.image c)) (Icc 0 R) := by
    refine eqOn_minSqDist_subcodebook
      (fun x hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hc_in i)
      ⟨c ⟨0, hr⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ fun y hy hyc ↦ ?_
    have hne : ∀ i : Fin r, y ≠ c i := fun i hi ↦
      hyc (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact Or.inr ⟨c ⟨r - 1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      lt_of_lt_of_le hnext_gt (hcut y hy hne), by dsimp only [R]; linarith [hcut y hy hne]⟩
  have hint : (1 / 2) * (∫ x in (0 : ℝ)..R, minSqDist α x) =
      (c ⟨r - 1, by omega⟩ + c_next) ^ 3 / (192 * (r : ℝ) ^ 2) := by
    rw [intervalIntegral_minSqDist_eq_of_eqOn hR_pos.le heq, himg,
      integral_minSqDist_uniform_eq hR_pos (by norm_num) hr]; dsimp only [R]; ring
  exact ⟨fun i ↦ by rw [hval i]; dsimp only [R]; ring, himg, hint⟩

private lemma right_uniform_chain {r : ℕ} (hr : 1 ≤ r) {α : Finset ℝ} (c : Fin r → ℝ)
    {c_prev c_top : ℝ} (hc_m : StrictMono c) (hc_r : ∀ j, c j ∈ Ioo (1 / 2 : ℝ) (3 / 4))
    (hc_in : ∀ j, c j ∈ α) (hprev_in : c_prev ∈ α) (htop_in : c_top ∈ α)
    (hprev_lt : c_prev < c ⟨0, hr⟩) (htop_gt : c ⟨r - 1, by omega⟩ < c_top)
    (hL_ge : 1 / 2 ≤ (c_prev + c ⟨0, hr⟩) / 2)
    (htop_mid : (c ⟨r - 1, by omega⟩ + c_top) / 2 ≤ 3 / 4)
    (hcut : ∀ y ∈ α, y < 3 / 4 → (∀ j : Fin r, y ≠ c j) → y ≤ c_prev)
    (htop_cut : ∀ y ∈ α, 3 / 4 ≤ y → c_top ≤ y) (hcent : IsCentroidal α) :
    let L := (c_prev + c ⟨0, hr⟩) / 2
    ∀ j : Fin r,
      c j = ((if h : 0 < j.1 then (c ⟨j.1 - 1, by omega⟩ + c j) / 2 else L) +
        (if h : j.1 + 1 < r then (c j + c ⟨j.1 + 1, h⟩) / 2 else (c j + c_top) / 2)) / 2 := by
  intro L j
  let cL := if h : 0 < j.1 then c ⟨j.1 - 1, by omega⟩ else c_prev
  let cR := if h : j.1 + 1 < r then c ⟨j.1 + 1, h⟩ else c_top
  have hcL_in : cL ∈ α := by dsimp only [cL]; split_ifs <;> [exact hc_in _; exact hprev_in]
  have hcR_in : cR ∈ α := by dsimp only [cR]; split_ifs <;> [exact hc_in _; exact htop_in]
  have hcL_lt : cL < c j := by
    dsimp only [cL]; split_ifs with h; · exact hc_m (Fin.lt_def.mpr (by dsimp; omega))
    · rw [show j = ⟨0, hr⟩ from Fin.ext (by dsimp; omega)]; exact hprev_lt
  have hcR_gt : c j < cR := by
    dsimp only [cR]; split_ifs with h; · exact hc_m (Fin.lt_def.mpr (by dsimp; omega))
    · exact (hc_m.monotone (Fin.le_def.mpr (by dsimp; omega))).trans_lt htop_gt
  have hcell : Metric.voronoiCell (α : Set ℝ) (c j) = Icc ((cL + c j) / 2) ((c j + cR) / 2) := by
    refine voronoiCell_eq_Icc_of_neighbors hcL_in hcR_in hcL_lt hcR_gt fun y hy ↦ ?_
    by_cases hy34 : y < 3 / 4
    · by_cases hyc : ∃ j' : Fin r, y = c j'
      · obtain ⟨j', rfl⟩ := hyc
        rcases lt_trichotomy j'.1 j.1 with hlt | heq | hgt
        · left; have hj0 : 0 < j.1 := by omega
          simp only [cL, hj0, ↓reduceDIte]; exact hc_m.monotone (Fin.le_def.mpr (by dsimp; omega))
        · exact Or.inr (Or.inl (congrArg c (Fin.ext heq)))
        · right; right; have hj1 : j.1 + 1 < r := by omega
          simp only [cR, hj1, ↓reduceDIte]; exact hc_m.monotone (Fin.le_def.mpr (by dsimp; omega))
      · push Not at hyc; left; have hyle := hcut y hy hy34 hyc
        dsimp only [cL]; split_ifs with h
        · exact hyle.trans (hprev_lt.le.trans (hc_m.monotone (Fin.le_def.mpr (Nat.zero_le _))))
        · exact hyle
    · right; right; have hyge := htop_cut y hy (not_lt.mp hy34)
      dsimp only [cR]; split_ifs with h
      · exact ((hc_m.monotone (Fin.le_def.mpr (by dsimp; omega))).trans htop_gt.le).trans hyge
      · exact hyge
  have hL_eq : (cL + c j) / 2 = if h : 0 < j.1 then (c ⟨j.1 - 1, by omega⟩ + c j) / 2 else L := by
    dsimp only [cL]; split_ifs with h; · rfl
    · rw [show j = ⟨0, hr⟩ from Fin.ext (by dsimp; omega)]
  have hR_eq : (c j + cR) / 2 =
      if h : j.1 + 1 < r then (c j + c ⟨j.1 + 1, h⟩) / 2 else (c j + c_top) / 2 := by
    dsimp only [cR]; split_ifs <;> rfl
  have hlo : 1 / 2 ≤ (cL + c j) / 2 := by
    rw [hL_eq]; split_ifs; · linarith [(hc_r ⟨j.1 - 1, by omega⟩).1, (hc_r j).1]
    · exact hL_ge
  have hhi : (c j + cR) / 2 ≤ 3 / 4 := by
    rw [hR_eq]; split_ifs with h; · linarith [(hc_r j).2, (hc_r ⟨j.1 + 1, h⟩).2]
    · rw [show j = ⟨r - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact htop_mid
  have hcj := hcent (c j) (hc_in j)
  rw [hcell, condExp_overlapHalf_Icc_right hlo (by linarith) hhi, hL_eq, hR_eq] at hcj; exact hcj

private lemma right_block_even {r : ℕ} (hr : 1 ≤ r) {α : Finset ℝ} (c : Fin r → ℝ) {c_prev : ℝ}
    (hsym : ∀ x, x ∈ α ↔ 3 / 2 - x ∈ α) (hno34 : (3 / 4 : ℝ) ∉ α)
    (hc_m : StrictMono c) (hc_r : ∀ j, c j ∈ Ioo (1 / 2 : ℝ) (3 / 4)) (hc_in : ∀ j, c j ∈ α)
    (hprev_in : c_prev ∈ α) (hprev_lt : c_prev < c ⟨0, hr⟩)
    (hL_ge : 1 / 2 ≤ (c_prev + c ⟨0, hr⟩) / 2)
    (hcut : ∀ y ∈ α, y < 3 / 4 → (∀ j : Fin r, y ≠ c j) → y ≤ c_prev) (hcent : IsCentroidal α) :
    let L := (c_prev + c ⟨0, hr⟩) / 2
    (∀ j : Fin r, c j = L + (2 * (j.1 : ℝ) + 1) / (2 * (r : ℝ)) * (3 / 4 - L)) ∧
      Finset.univ.image c = uniformIntervalCodebook L (3 / 4) r ∧
      c ⟨0, hr⟩ = L + (3 / 4 - L) / (2 * (r : ℝ)) ∧
      ∫ x in L..(3 / 4), minSqDist α x =
        (3 - 2 * (c_prev + c ⟨0, hr⟩)) ^ 3 / (768 * (r : ℝ) ^ 2) := by
  intro L
  have htop_in : 3 / 2 - c ⟨r - 1, by omega⟩ ∈ α := (hsym _).mp (hc_in _)
  have htop_cut : ∀ y ∈ α, 3 / 4 ≤ y → 3 / 2 - c ⟨r - 1, by omega⟩ ≤ y := fun y hy hge ↦ by
    have hgt : 3 / 4 < y := lt_of_le_of_ne hge fun h ↦ hno34 (h ▸ hy)
    by_cases hyc : ∃ j : Fin r, 3 / 2 - y = c j
    · obtain ⟨j, hj⟩ := hyc
      have hle : c j ≤ c ⟨r - 1, by omega⟩ := hc_m.monotone (Fin.le_def.mpr (by dsimp; omega))
      linarith
    · push Not at hyc
      have hle := hcut (3 / 2 - y) ((hsym y).mp hy) (by linarith) hyc
      have hc0 : c ⟨0, hr⟩ ≤ c ⟨r - 1, by omega⟩ := hc_m.monotone (Fin.le_def.mpr (Nat.zero_le _))
      linarith
  have hchain0 := right_uniform_chain hr c hc_m hc_r hc_in hprev_in htop_in hprev_lt
    (by linarith [(hc_r ⟨r - 1, by omega⟩).2]) hL_ge (by linarith) hcut htop_cut hcent
  have hchain : ∀ j : Fin r,
      c j = ((if h : 0 < j.1 then (c ⟨j.1 - 1, by omega⟩ + c j) / 2 else L) +
        (if h : j.1 + 1 < r then (c j + c ⟨j.1 + 1, h⟩) / 2 else 3 / 4)) / 2 := fun j ↦ by
    have hR : (if h : j.1 + 1 < r then (c j + c ⟨j.1 + 1, h⟩) / 2
          else (c j + (3 / 2 - c ⟨r - 1, by omega⟩)) / 2) =
        (if h : j.1 + 1 < r then (c j + c ⟨j.1 + 1, h⟩) / 2 else 3 / 4) := by
      split_ifs with h; · rfl
      · rw [show c j = c ⟨r - 1, by omega⟩ from congrArg c (Fin.ext (by dsimp; omega))]; ring
    simpa only [hR] using hchain0 j
  obtain ⟨hval, himg⟩ := uniform_chain_eq hr L (3 / 4) c hchain
  have hL_lt : L < 3 / 4 := by dsimp only [L]; linarith [hprev_lt, (hc_r ⟨0, hr⟩).2]
  have heq : EqOn (minSqDist α) (minSqDist (Finset.univ.image c)) (Icc L (3 / 4)) := by
    refine eqOn_minSqDist_subcodebook
      (fun x hx ↦ by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact hc_in j)
      ⟨c ⟨0, hr⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ fun y hy hyc ↦ ?_
    by_cases hy34 : y < 3 / 4
    · have hle := hcut y hy hy34 fun j hj ↦ hyc (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      exact Or.inl ⟨c ⟨0, hr⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        hle.trans_lt hprev_lt, by dsimp only [L]; linarith⟩
    · exact Or.inr ⟨c ⟨r - 1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        by linarith [(hc_r ⟨r - 1, by omega⟩).2, htop_cut y hy (not_lt.mp hy34)],
        by linarith [htop_cut y hy (not_lt.mp hy34)]⟩
  have hint : ∫ x in L..(3 / 4), minSqDist α x =
      (3 - 2 * (c_prev + c ⟨0, hr⟩)) ^ 3 / (768 * (r : ℝ) ^ 2) := by
    rw [intervalIntegral_minSqDist_eq_of_eqOn hL_lt.le heq, himg]
    have h1 := integral_minSqDist_uniform_eq hL_lt zero_lt_one hr
    rw [one_mul] at h1; rw [h1]; dsimp only [L]; ring
  have hc0 : c ⟨0, hr⟩ = L + (3 / 4 - L) / (2 * (r : ℝ)) := by
    have h0 := hval ⟨0, hr⟩; dsimp only at h0; rw [Nat.cast_zero] at h0; exact h0.trans (by ring)
  exact ⟨fun j ↦ by rw [hval j]; ring, himg, hc0, hint⟩

private lemma right_block_odd {r : ℕ} (hr : 1 ≤ r) {α : Finset ℝ} (c : Fin r → ℝ) {c_prev : ℝ}
    (h34 : (3 / 4 : ℝ) ∈ α)
    (hc_m : StrictMono c) (hc_r : ∀ j, c j ∈ Ioo (1 / 2 : ℝ) (3 / 4)) (hc_in : ∀ j, c j ∈ α)
    (hprev_in : c_prev ∈ α) (hprev_lt : c_prev < c ⟨0, hr⟩)
    (hL_ge : 1 / 2 ≤ (c_prev + c ⟨0, hr⟩) / 2)
    (hcut : ∀ y ∈ α, y < 3 / 4 → (∀ j : Fin r, y ≠ c j) → y ≤ c_prev) (hcent : IsCentroidal α) :
    let L := (c_prev + c ⟨0, hr⟩) / 2
    (∀ j : Fin r, c j = L + (2 * (j.1 : ℝ) + 1) / (2 * (r : ℝ)) * (3 / 4 - c ⟨0, hr⟩)) ∧
      insert (3 / 4 : ℝ) (Finset.univ.image c) = rightEndpointUniformCodebook L (3 / 4) r ∧
      c ⟨0, hr⟩ = L + (3 / 4 - c ⟨0, hr⟩) / (2 * (r : ℝ)) ∧
      ∫ x in L..(3 / 4), minSqDist α x =
        (3 - 4 * c ⟨0, hr⟩) ^ 3 / (768 * (r : ℝ) ^ 2) + (1 / 24) * (c ⟨0, hr⟩ - c_prev) ^ 3 := by
  intro L
  have hchain := right_uniform_chain hr c hc_m hc_r hc_in hprev_in h34 hprev_lt
    (hc_r ⟨r - 1, by omega⟩).2 hL_ge (by linarith [(hc_r ⟨r - 1, by omega⟩).2]) hcut
    (fun _ _ h ↦ h) hcent
  obtain ⟨-, hc0_raw, hparam, himg⟩ := rightEndpoint_chain_eq hr L (3 / 4) c hchain
  have hL_lt : L < 3 / 4 := by dsimp only [L]; linarith [hprev_lt, (hc_r ⟨0, hr⟩).2]
  have heq : EqOn (minSqDist α) (minSqDist (insert (3 / 4 : ℝ) (Finset.univ.image c)))
      (Icc L (3 / 4)) := by
    refine eqOn_minSqDist_subcodebook
      (Finset.insert_subset h34
        (fun x hx ↦ by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact hc_in j))
      ⟨3 / 4, Finset.mem_insert_self _ _⟩ fun y hy hyb ↦ ?_
    by_cases hy34 : y < 3 / 4
    · have hle := hcut y hy hy34 fun j hj ↦
        hyb (Finset.mem_insert_of_mem (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      exact Or.inl ⟨c ⟨0, hr⟩,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        hle.trans_lt hprev_lt, by dsimp only [L]; linarith⟩
    · have hygt : 3 / 4 < y :=
        lt_of_le_of_ne (not_lt.mp hy34) fun h ↦ hyb (h ▸ Finset.mem_insert_self _ _)
      exact Or.inr ⟨3 / 4, Finset.mem_insert_self _ _, hygt, by linarith⟩
  have hint : ∫ x in L..(3 / 4), minSqDist α x =
      (3 - 4 * c ⟨0, hr⟩) ^ 3 / (768 * (r : ℝ) ^ 2) + (1 / 24) * (c ⟨0, hr⟩ - c_prev) ^ 3 := by
    rw [intervalIntegral_minSqDist_eq_of_eqOn hL_lt.le heq, himg,
      integral_minSqDist_rightEndpoint_eq hL_lt hr, ← hc0_raw]; dsimp only [L]; ring
  have hc0 : c ⟨0, hr⟩ = L + (3 / 4 - c ⟨0, hr⟩) / (2 * (r : ℝ)) := by
    have h0 := hparam ⟨0, hr⟩; dsimp only at h0; rw [Nat.cast_zero] at h0; exact h0.trans (by ring)
  exact ⟨hparam, himg, hc0, hint⟩

/-! ### Left-Side and Right-Side Assembly Helpers -/

private lemma left_V1_assembly {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {α : Finset ℝ}
    {a : Fin k → ℝ} {b : Fin m → ℝ} (hs : LeftSplit α a b) (hcent : IsCentroidal α)
    (hV1 : (a ⟨k - 1, by omega⟩ + b ⟨0, hm⟩) / 2 ≤ 1 / 2) :
    let aₖ := a ⟨k - 1, by omega⟩
    let b₁ := b ⟨0, hm⟩
    (∀ i : Fin k, a i = (2 * (i.1 : ℝ) + 1) * (aₖ + b₁) / (4 * (k : ℝ))) ∧
      Finset.univ.image a = uniformIntervalCodebook 0 ((aₖ + b₁) / 2) k ∧
      aₖ = (2 * (k : ℝ) - 1) * (aₖ + b₁) / (4 * (k : ℝ)) ∧
      (1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), minSqDist α x) =
        (aₖ + b₁) ^ 3 / (192 * (k : ℝ) ^ 2) +
          (1 / 2) * (∫ x in ((aₖ + b₁) / 2)..(1 / 2), (x - b₁) ^ 2) := by
  intro aₖ b₁
  obtain ⟨hval, himg, hintL⟩ := left_uniform_prefix hk a hs.ha_m hs.ha_r hs.ha_in
    (hs.hb_in ⟨0, hm⟩) (hs.a_lt_b _ _) hV1 (fun _ hy hne ↦ hs.ge_b0_of_ne_a hm hy hne) hcent
  have hmid : ∫ x in ((aₖ + b₁) / 2)..(1 / 2), minSqDist α x =
      ∫ x in ((aₖ + b₁) / 2)..(1 / 2), (x - b₁) ^ 2 := by
    refine intervalIntegral_minSqDist_eq_cell (hs.hb_in ⟨0, hm⟩) hV1 fun x hx ↦ ?_
    rw [Metric.mem_voronoiCell_iff]
    intro y hy; rw [Real.dist_eq, Real.dist_eq, ← sq_le_sq]
    by_cases hya : ∃ i : Fin k, y = a i
    · obtain ⟨i, rfl⟩ := hya
      have hle : a i ≤ aₖ := hs.ha_m.monotone (Fin.le_def.mpr (by dsimp; omega))
      nlinarith [hx.1, hs.a_lt_b ⟨k - 1, by omega⟩ ⟨0, hm⟩]
    · push Not at hya
      nlinarith [hx.2, (hs.hb_r ⟨0, hm⟩).1, hs.ge_b0_of_ne_a hm hy hya]
  have hlast_eq : aₖ = (2 * (k : ℝ) - 1) * (aₖ + b₁) / (4 * (k : ℝ)) := by
    have h := hval ⟨k - 1, by omega⟩
    have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
    dsimp only at h; rw [hc] at h; exact h.trans (by ring)
  exact ⟨hval, himg, hlast_eq,
    by rw [integral_split_minSqDist α 0 ((aₖ + b₁) / 2) (1 / 2), mul_add, hintL, hmid]⟩

private lemma left_V2_assembly_ge_two {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {α : Finset ℝ}
    {a : Fin k → ℝ} {b : Fin m → ℝ} (hs : LeftSplit α a b) (hcent : IsCentroidal α)
    (hV2 : 1 / 2 ≤ (a ⟨k - 1, by omega⟩ + b ⟨0, hm⟩) / 2) :
    let aPrev := a ⟨k - 2, by omega⟩
    let aₖ := a ⟨k - 1, by omega⟩
    let b₁ := b ⟨0, hm⟩
    (∀ i : Fin (k - 1),
        a ⟨i.1, by omega⟩ = (2 * (i.1 : ℝ) + 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1))) ∧
      aPrev = (2 * ((k : ℝ) - 1) - 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1)) ∧
      aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)]) ∧
      (1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), minSqDist α x) =
        (aPrev + aₖ) ^ 3 / (192 * ((k : ℝ) - 1) ^ 2) +
          (1 / 2) * (∫ x in ((aPrev + aₖ) / 2)..(1 / 2), (x - aₖ) ^ 2) ∧
      ∫ x in (1 / 2 : ℝ)..((aₖ + b₁) / 2), minSqDist α x =
        ∫ x in (1 / 2 : ℝ)..((aₖ + b₁) / 2), (x - aₖ) ^ 2 := by
  intro aPrev aₖ b₁
  have hlt_a : aPrev < aₖ := hs.ha_m (Fin.lt_def.mpr (by dsimp; omega))
  have hlt_ab : aₖ < b₁ := hs.a_lt_b _ _
  have hu_lt : (aPrev + aₖ) / 2 < 1 / 2 := by linarith [(hs.ha_r ⟨k - 1, by omega⟩).2]
  let c : Fin (k - 1) → ℝ := fun i ↦ a ⟨i.1, by omega⟩
  have hcut_ak : ∀ y ∈ α, (∀ i : Fin (k - 1), y ≠ c i) → aₖ ≤ y := fun y hy hne ↦ by
    by_cases hya : ∃ i : Fin k, y = a i
    · obtain ⟨i, rfl⟩ := hya
      by_cases hil : i.1 < k - 1
      · exact absurd rfl (hne ⟨i.1, hil⟩)
      · exact le_of_eq (congrArg a (Fin.ext (by dsimp; omega)))
    · push Not at hya; exact hlt_ab.le.trans (hs.ge_b0_of_ne_a hm hy hya)
  have hc_last : c ⟨k - 1 - 1, by omega⟩ = aPrev := congrArg a (Fin.ext (by dsimp; omega))
  obtain ⟨hval, -, hintL⟩ := left_uniform_prefix (by omega : 1 ≤ k - 1) c
    (fun _ _ hij ↦ hs.ha_m (Fin.lt_def.mpr hij)) (fun _ ↦ hs.ha_r _) (fun _ ↦ hs.ha_in _)
    (hs.ha_in ⟨k - 1, by omega⟩) (hc_last.symm ▸ hlt_a) (hc_last.symm ▸ hu_lt.le) hcut_ak hcent
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc_last, hcast] at hval hintL
  have hprev_eq : aPrev = (2 * ((k : ℝ) - 1) - 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1)) := by
    have h := hval ⟨k - 2, by omega⟩
    have hc2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk, Nat.cast_ofNat]
    dsimp only [c] at h; rw [hc2] at h; exact h.trans (by ring)
  have hcell_ak : Metric.voronoiCell (α : Set ℝ) aₖ = Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2) := by
    refine voronoiCell_eq_Icc_of_neighbors (hs.ha_in _) (hs.hb_in _) hlt_a hlt_ab fun y hy ↦ ?_
    by_cases hya : ∃ i : Fin k, y = a i
    · obtain ⟨i, rfl⟩ := hya
      rcases lt_or_eq_of_le (show i.1 ≤ k - 1 by omega) with hlt | heq
      · exact Or.inl (hs.ha_m.monotone (Fin.le_def.mpr (by dsimp; omega)))
      · exact Or.inr (Or.inl (congrArg a (Fin.ext heq)))
    · push Not at hya; exact Or.inr (Or.inr (hs.ge_b0_of_ne_a hm hy hya))
  have hak_cent : aₖ =
      ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)]) := by
    have h := hcent aₖ (hs.ha_in _); rwa [hcell_ak] at h
  have hmid1 : ∫ x in ((aPrev + aₖ) / 2)..(1 / 2), minSqDist α x =
      ∫ x in ((aPrev + aₖ) / 2)..(1 / 2), (x - aₖ) ^ 2 :=
    intervalIntegral_minSqDist_eq_cell (hs.ha_in _) hu_lt.le fun _ hx ↦
      hcell_ak.symm ▸ ⟨hx.1, hx.2.trans hV2⟩
  have hmid2 : ∫ x in (1 / 2 : ℝ)..((aₖ + b₁) / 2), minSqDist α x =
      ∫ x in (1 / 2 : ℝ)..((aₖ + b₁) / 2), (x - aₖ) ^ 2 :=
    intervalIntegral_minSqDist_eq_cell (hs.ha_in _) hV2 fun _ hx ↦
      hcell_ak.symm ▸ ⟨hu_lt.le.trans hx.1, hx.2⟩
  exact ⟨hval, hprev_eq, hak_cent,
    by rw [integral_split_minSqDist α 0 ((aPrev + aₖ) / 2) (1 / 2), mul_add, hintL, hmid1], hmid2⟩

private lemma left_V2_assembly_one {m : ℕ} (hm : 1 ≤ m) {α : Finset ℝ}
    {a₁ : ℝ} {b : Fin m → ℝ} (hs : LeftSplit α (fun _ : Fin 1 ↦ a₁) b) (hcent : IsCentroidal α)
    (hV2 : 1 / 2 ≤ (a₁ + b ⟨0, hm⟩) / 2) :
    let b₁ := b ⟨0, hm⟩
    a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) ∧
      (1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), minSqDist α x) =
        (1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), (x - a₁) ^ 2) ∧
      ∫ x in (1 / 2 : ℝ)..((a₁ + b₁) / 2), minSqDist α x =
        ∫ x in (1 / 2 : ℝ)..((a₁ + b₁) / 2), (x - a₁) ^ 2 := by
  intro b₁
  have hcell : Metric.voronoiCell (α : Set ℝ) a₁ = Iic ((a₁ + b₁) / 2) := by
    refine voronoiCell_eq_Iic_of_min (hs.hb_in ⟨0, hm⟩) (hs.a_lt_b 0 _) fun y hy ↦ ?_
    by_cases heq : y = a₁; · exact Or.inl heq
    · exact Or.inr (hs.ge_b0_of_ne_a hm hy fun _ ↦ heq)
  exact ⟨by have h := hcent a₁ (hs.ha_in 0); rwa [hcell, cond_overlapHalf_Iic_eq_Icc] at h,
    by rw [intervalIntegral_minSqDist_eq_cell (hs.ha_in 0) (by norm_num) fun _ hx ↦
        hcell.symm ▸ hx.2.trans hV2],
    intervalIntegral_minSqDist_eq_cell (hs.ha_in 0) hV2 fun _ hx ↦ hcell.symm ▸ hx.2⟩

private lemma b1_V1_ge_two_setup {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) {α : Finset ℝ}
    {a : Fin k → ℝ} {b : Fin m → ℝ} (hs : LeftSplit α a b) (hcent : IsCentroidal α)
    (hV1 : (a ⟨k - 1, by omega⟩ + b ⟨0, by omega⟩) / 2 ≤ 1 / 2) :
    let aₖ := a ⟨k - 1, by omega⟩
    let b₁ := b ⟨0, by omega⟩
    let b₂ := b ⟨1, by omega⟩
    b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
      ∫ x in (1 / 2 : ℝ)..((b₁ + b₂) / 2), minSqDist α x =
        ∫ x in (1 / 2 : ℝ)..((b₁ + b₂) / 2), (x - b₁) ^ 2 ∧
      (∀ y ∈ α, y < 3 / 4 → (∀ j : Fin (m - 1), y ≠ b ⟨j.1 + 1, by omega⟩) → y ≤ b₁) := by
  intro aₖ b₁ b₂
  have hcell : Metric.voronoiCell (α : Set ℝ) b₁ = Icc ((aₖ + b₁) / 2) ((b₁ + b₂) / 2) := by
    refine voronoiCell_eq_Icc_of_neighbors (hs.ha_in ⟨k - 1, by omega⟩) (hs.hb_in ⟨1, by omega⟩)
      (hs.a_lt_b _ _) (hs.hb_m (Fin.lt_def.mpr Nat.zero_lt_one)) fun y hy ↦ ?_
    by_cases hy34 : y < 3 / 4
    · rcases hs.hleft y hy hy34 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl (hs.ha_m.monotone (Fin.le_def.mpr (by dsimp; omega)))
      · by_cases hj0 : j.1 = 0
        · exact Or.inr (Or.inl (congrArg b (Fin.ext hj0)))
        · exact Or.inr (Or.inr (hs.hb_m.monotone (Fin.le_def.mpr (by dsimp; omega))))
    · exact Or.inr (Or.inr (by linarith [(hs.hb_r ⟨1, by omega⟩).2]))
  refine ⟨by have h := hcent b₁ (hs.hb_in _); rwa [hcell] at h,
    intervalIntegral_minSqDist_eq_cell (hs.hb_in ⟨0, by omega⟩)
      (by linarith [(hs.hb_r ⟨0, by omega⟩).1, (hs.hb_r ⟨1, by omega⟩).1]) fun _ hx ↦
        hcell.symm ▸ ⟨hV1.trans hx.1, hx.2⟩,
    fun y hy hy34 hne ↦ by
      rcases hs.hleft y hy hy34 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact (hs.a_lt_b i _).le
      · by_cases hj0 : j.1 = 0
        · exact le_of_eq (congrArg b (Fin.ext hj0))
        · exact absurd (congrArg b (Fin.ext (show j.1 = j.1 - 1 + 1 by omega)))
            (hne ⟨j.1 - 1, by omega⟩)⟩

private lemma right_V1_ge_two_even {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) {α : Finset ℝ}
    {a : Fin k → ℝ} {b : Fin m → ℝ} (hsplit : IsSymmSplitEven α a b) (hcent : IsCentroidal α)
    (hV1 : (a ⟨k - 1, by omega⟩ + b ⟨0, by omega⟩) / 2 ≤ 1 / 2) :
    let aₖ := a ⟨k - 1, by omega⟩
    let b₁ := b ⟨0, by omega⟩
    let b₂ := b ⟨1, by omega⟩
    b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
      (∀ j : Fin (m - 1), b ⟨j.1 + 1, by omega⟩ =
        (b₁ + b₂) / 2 + (2 * (j.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) * (3 / 4 - (b₁ + b₂) / 2)) ∧
      b₂ = (b₁ + b₂) / 2 + (3 / 4 - (b₁ + b₂) / 2) / (2 * ((m : ℝ) - 1)) ∧
      ∫ x in (1 / 2 : ℝ)..(3 / 4), minSqDist α x =
        (∫ x in (1 / 2 : ℝ)..((b₁ + b₂) / 2), (x - b₁) ^ 2) +
          (3 - 2 * (b₁ + b₂)) ^ 3 / (768 * ((m : ℝ) - 1) ^ 2) := by
  intro aₖ b₁ b₂
  have hs := hsplit.toLeft
  obtain ⟨hb1_cent, hintR1, hcut⟩ := b1_V1_ge_two_setup hk hm hs hcent hV1
  obtain ⟨hb_val, -, hb2_eq, hintR2⟩ := right_block_even (by omega : 1 ≤ m - 1)
    (fun j : Fin (m - 1) ↦ b ⟨j.1 + 1, by omega⟩) hsplit.1 hsplit.notMem_three_fourths
    (fun _ _ h ↦ hs.hb_m (Fin.lt_def.mpr (Nat.succ_lt_succ h))) (fun _ ↦ hs.hb_r _)
    (fun _ ↦ hs.hb_in _) (hs.hb_in ⟨0, by omega⟩) (hs.hb_m (Fin.lt_def.mpr Nat.zero_lt_one))
    (by linarith [(hs.hb_r ⟨0, by omega⟩).1, (hs.hb_r ⟨1, by omega⟩).1]) hcut hcent
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hb_val hb2_eq hintR2
  exact ⟨hb1_cent, hb_val, hb2_eq,
    by rw [integral_split_minSqDist α (1 / 2) ((b₁ + b₂) / 2) (3 / 4), hintR1, hintR2]⟩

private lemma right_V1_ge_two_odd {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) {α : Finset ℝ}
    {a : Fin k → ℝ} {b : Fin m → ℝ} (hsplit : IsSymmSplitOdd α a b) (hcent : IsCentroidal α)
    (hV1 : (a ⟨k - 1, by omega⟩ + b ⟨0, by omega⟩) / 2 ≤ 1 / 2) :
    let aₖ := a ⟨k - 1, by omega⟩
    let b₁ := b ⟨0, by omega⟩
    let b₂ := b ⟨1, by omega⟩
    b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
      (∀ j : Fin (m - 1), b ⟨j.1 + 1, by omega⟩ =
        (b₁ + b₂) / 2 + (2 * (j.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) * (3 / 4 - b₂)) ∧
      b₂ = (b₁ + b₂) / 2 + (3 / 4 - b₂) / (2 * ((m : ℝ) - 1)) ∧
      ∫ x in (1 / 2 : ℝ)..(3 / 4), minSqDist α x =
        (∫ x in (1 / 2 : ℝ)..((b₁ + b₂) / 2), (x - b₁) ^ 2) +
          (3 - 4 * b₂) ^ 3 / (768 * ((m : ℝ) - 1) ^ 2) + (1 / 24) * (b₂ - b₁) ^ 3 := by
  intro aₖ b₁ b₂
  have hs := hsplit.toLeft
  obtain ⟨hb1_cent, hintR1, hcut⟩ := b1_V1_ge_two_setup hk hm hs hcent hV1
  obtain ⟨hb_val, -, hb2_eq, hintR2⟩ := right_block_odd (by omega : 1 ≤ m - 1)
    (fun j : Fin (m - 1) ↦ b ⟨j.1 + 1, by omega⟩) hsplit.2.2.1
    (fun _ _ h ↦ hs.hb_m (Fin.lt_def.mpr (Nat.succ_lt_succ h))) (fun _ ↦ hs.hb_r _)
    (fun _ ↦ hs.hb_in _) (hs.hb_in ⟨0, by omega⟩) (hs.hb_m (Fin.lt_def.mpr Nat.zero_lt_one))
    (by linarith [(hs.hb_r ⟨0, by omega⟩).1, (hs.hb_r ⟨1, by omega⟩).1]) hcut hcent
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hb_val hb2_eq hintR2
  exact ⟨hb1_cent, hb_val, hb2_eq,
    by rw [integral_split_minSqDist α (1 / 2) ((b₁ + b₂) / 2) (3 / 4), hintR1, hintR2]; ring⟩

/-! ### Proposition 4.1: $k \ge 2$ and $m = 1$ -/

/-- **Proposition 4.1 (`08.02.2025.Overlap_mixed_distribution.tex:720-761`, even $n = 2k + 2$)**:
For a symmetric centroidal codebook with $k \ge 2$ sites in $(0, 1/2]$ and $m = 1$ site
$b_1 \in (1/2, 3/4)$ ($3/4 \notin \alpha$), both cases $(a_k + b_1)/2 \le 1/2$ and
$1/2 \le (a_k + b_1)/2$ yield the exact site formulas, centroid equations, and quantization errors
`V1Even k 1 aₖ b₁ (3/4)`, `V2Even k 1 aPrev aₖ b₁`. -/
theorem prop71_even {k : ℕ} (hk : 2 ≤ k) {α : Finset ℝ} {a : Fin k → ℝ} {b₁ : ℝ}
    (hsplit : IsSymmSplitEven α a (fun _ : Fin 1 ↦ b₁))
    (hcent : ∀ c ∈ α,
      c = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Metric.voronoiCell (α : Set ℝ) c])) :
    let aPrev := a ⟨k - 2, by omega⟩
    let aₖ := a ⟨k - 1, by omega⟩
    ((aₖ + b₁) / 2 ≤ 1 / 2 →
      (∀ i : Fin k, a i = (2 * (i.1 : ℝ) + 1) * (aₖ + b₁) / (4 * (k : ℝ))) ∧
      Finset.univ.image a = uniformIntervalCodebook 0 ((aₖ + b₁) / 2) k ∧
      b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) (3 / 4)]) ∧
      critEqV1Even k 1 aₖ b₁ (3 / 4) ∧
      distortionError (overlapUniformMeasure (1 / 2)) α = V1Even k 1 aₖ b₁ (3 / 4)) ∧
    (1 / 2 ≤ (aₖ + b₁) / 2 →
      (∀ i : Fin (k - 1),
        a ⟨i.1, by omega⟩ = (2 * (i.1 : ℝ) + 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1))) ∧
      aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)]) ∧
      b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) (3 / 4)]) ∧
      critEqV2Even k 1 aPrev aₖ b₁ ∧
      distortionError (overlapUniformMeasure (1 / 2)) α = V2Even k 1 aPrev aₖ b₁) := by
  intro aPrev aₖ
  have hs := hsplit.toLeft; have hsym := hsplit.1; have hleft := hsplit.2.2.2.2.2.2.2.2
  have hcell_b1 : Metric.voronoiCell (α : Set ℝ) b₁ = Icc ((aₖ + b₁) / 2) (3 / 4) := by
    have h := voronoiCell_eq_Icc_of_neighbors (hs.ha_in ⟨k - 1, by omega⟩)
      ((hsym b₁).mp (hs.hb_in 0)) (hs.a_lt_b _ 0) (by linarith [(hs.hb_r 0).2]) fun y hy ↦ by
        by_cases hy34 : y ≤ 3 / 4
        · rcases hleft y hy hy34 with ⟨i, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inl (hs.ha_m.monotone (Fin.le_def.mpr (by dsimp; omega)))
          · exact Or.inr (Or.inl rfl)
        · right; right
          rcases hleft (3 / 2 - y) ((hsym y).mp hy) (by linarith) with ⟨i, hi⟩ | ⟨_, hj⟩
          · linarith [(hs.ha_r i).2, (hs.hb_r 0).1]
          · dsimp at hj; linarith
    convert h using 2; ring
  have hb1_cent : b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) (3 / 4)]) := by
    have h := hcent b₁ (hs.hb_in 0); rwa [hcell_b1] at h
  have hnotk : ¬ k ≤ 1 := by omega
  refine ⟨fun hV1 ↦ ?_, fun hV2 ↦ ?_⟩
  · obtain ⟨ha_val, ha_img, hak_eq, hintL⟩ := left_V1_assembly (by omega) le_rfl hs hcent hV1
    have hintR : ∫ x in (1 / 2 : ℝ)..(3 / 4), minSqDist α x =
        ∫ x in (1 / 2 : ℝ)..(3 / 4), (x - b₁) ^ 2 :=
      intervalIntegral_minSqDist_eq_cell (hs.hb_in 0) (by norm_num) fun _ hx ↦
        hcell_b1.symm ▸ ⟨hV1.trans hx.1, hx.2⟩
    refine ⟨ha_val, ha_img, hb1_cent, ?_, ?_⟩
    · rw [critEqV1Even_def]; simp only [le_refl, ↓reduceIte]; exact ⟨hak_eq, hb1_cent⟩
    · rw [distortionError_overlapHalf_of_symm hsym, hintL, hintR, V1Even_def]
      simp only [le_refl, ↓reduceIte]; ring
  · obtain ⟨ha_val, haprev_eq, hak_cent, hintL1, hintL2⟩ :=
      left_V2_assembly_ge_two hk le_rfl hs hcent hV2
    obtain ⟨-, -, hb1_eq, hintR⟩ := right_block_even le_rfl (fun _ : Fin 1 ↦ b₁) hsym
      hsplit.notMem_three_fourths hs.hb_m hs.hb_r hs.hb_in (hs.ha_in ⟨k - 1, by omega⟩)
      (hs.a_lt_b _ 0) hV2 (fun _ hy h34 hne ↦ hs.le_ak_of_ne_b (by omega) hy h34 hne) hcent
    refine ⟨ha_val, hak_cent, hb1_cent, ?_, ?_⟩
    · rw [critEqV2Even_def]; simp only [hnotk, ↓reduceIte]; exact ⟨⟨haprev_eq, hak_cent⟩, hb1_eq⟩
    · rw [distortionError_overlapHalf_of_symm hsym, hintL1,
        integral_split_minSqDist α (1 / 2) ((aₖ + b₁) / 2) (3 / 4), hintL2, hintR, V2Even_def]
      simp only [hnotk, ↓reduceIte]; ring

/-- **Proposition 4.1 (`08.02.2025.Overlap_mixed_distribution.tex:720-761`, odd $n = 2k + 3$)**:
For a symmetric centroidal codebook with $k \ge 2$ sites in $(0, 1/2]$, $m = 1$ site
$b_1 \in (1/2, 3/4)$, and $3/4 \in \alpha$, both cases yield the exact site formulas, centroid
equations, and quantization errors `V1Odd k 1 aₖ b₁ (3/4)` and `V2Odd k 1 aPrev aₖ b₁`. -/
theorem prop71_odd {k : ℕ} (hk : 2 ≤ k) {α : Finset ℝ} {a : Fin k → ℝ} {b₁ : ℝ}
    (hsplit : IsSymmSplitOdd α a (fun _ : Fin 1 ↦ b₁))
    (hcent : ∀ c ∈ α,
      c = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Metric.voronoiCell (α : Set ℝ) c])) :
    let aPrev := a ⟨k - 2, by omega⟩
    let aₖ := a ⟨k - 1, by omega⟩
    ((aₖ + b₁) / 2 ≤ 1 / 2 →
      (∀ i : Fin k, a i = (2 * (i.1 : ℝ) + 1) * (aₖ + b₁) / (4 * (k : ℝ))) ∧
      Finset.univ.image a = uniformIntervalCodebook 0 ((aₖ + b₁) / 2) k ∧
      b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) ((b₁ + 3 / 4) / 2)]) ∧
      critEqV1Odd k 1 aₖ b₁ (3 / 4) ∧
      distortionError (overlapUniformMeasure (1 / 2)) α = V1Odd k 1 aₖ b₁ (3 / 4)) ∧
    (1 / 2 ≤ (aₖ + b₁) / 2 →
      (∀ i : Fin (k - 1),
        a ⟨i.1, by omega⟩ = (2 * (i.1 : ℝ) + 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1))) ∧
      aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)]) ∧
      b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) ((b₁ + 3 / 4) / 2)]) ∧
      critEqV2Odd k 1 aPrev aₖ b₁ ∧
      distortionError (overlapUniformMeasure (1 / 2)) α = V2Odd k 1 aPrev aₖ b₁) := by
  intro aPrev aₖ
  have hs := hsplit.toLeft; have hsym := hsplit.1; have h34 := hsplit.2.2.1
  have hcell_b1 : Metric.voronoiCell (α : Set ℝ) b₁ =
      Icc ((aₖ + b₁) / 2) ((b₁ + 3 / 4) / 2) :=
    voronoiCell_eq_Icc_of_neighbors (hs.ha_in ⟨k - 1, by omega⟩) h34
      (hs.a_lt_b _ 0) (hs.hb_r 0).2 fun y hy ↦ by
        by_cases hy34 : y < 3 / 4
        · rcases hs.hleft y hy hy34 with ⟨i, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inl (hs.ha_m.monotone (Fin.le_def.mpr (by dsimp; omega)))
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (not_lt.mp hy34))
  have hb1_cent : b₁ =
      ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) ((b₁ + 3 / 4) / 2)]) := by
    have h := hcent b₁ (hs.hb_in 0); rwa [hcell_b1] at h
  have hnotk : ¬ k ≤ 1 := by omega
  refine ⟨fun hV1 ↦ ?_, fun hV2 ↦ ?_⟩
  · obtain ⟨ha_val, ha_img, hak_eq, hintL⟩ := left_V1_assembly (by omega) le_rfl hs hcent hV1
    have hintR1 : ∫ x in (1 / 2 : ℝ)..((b₁ + 3 / 4) / 2), minSqDist α x =
        ∫ x in (1 / 2 : ℝ)..((b₁ + 3 / 4) / 2), (x - b₁) ^ 2 :=
      intervalIntegral_minSqDist_eq_cell (hs.hb_in 0) (by linarith [(hs.hb_r 0).1]) fun _ hx ↦
        hcell_b1.symm ▸ ⟨hV1.trans hx.1, hx.2⟩
    have hintR2 : ∫ x in ((b₁ + 3 / 4) / 2)..(3 / 4), minSqDist α x =
        ∫ x in ((b₁ + 3 / 4) / 2)..(3 / 4), (x - 3 / 4) ^ 2 := by
      refine intervalIntegral_minSqDist_eq_cell h34 (by linarith [(hs.hb_r 0).2]) fun x hx ↦ ?_
      rw [Metric.mem_voronoiCell_iff]; intro y hy; rw [Real.dist_eq, Real.dist_eq, ← sq_le_sq]
      by_cases hy34 : y < 3 / 4
      · have hyle : y ≤ b₁ := by
          rcases hs.hleft y hy hy34 with ⟨i, rfl⟩ | ⟨_, rfl⟩
          · exact (hs.a_lt_b i 0).le
          · exact le_rfl
        nlinarith [hx.1, (hs.hb_r 0).2]
      · nlinarith [hx.2]
    refine ⟨ha_val, ha_img, hb1_cent, ?_, ?_⟩
    · rw [critEqV1Odd_def]; simp only [le_refl, ↓reduceIte]; exact ⟨hak_eq, hb1_cent⟩
    · rw [distortionError_overlapHalf_of_symm hsym, hintL,
        integral_split_minSqDist α (1 / 2) ((b₁ + 3 / 4) / 2) (3 / 4), hintR1, hintR2, V1Odd_def]
      simp only [le_refl, ↓reduceIte]; ring
  · obtain ⟨ha_val, haprev_eq, hak_cent, hintL1, hintL2⟩ :=
      left_V2_assembly_ge_two hk le_rfl hs hcent hV2
    obtain ⟨-, -, hb1_eq, hintR⟩ := right_block_odd le_rfl (fun _ : Fin 1 ↦ b₁) h34
      hs.hb_m hs.hb_r hs.hb_in (hs.ha_in ⟨k - 1, by omega⟩) (hs.a_lt_b _ 0) hV2
      (fun _ hy h34 hne ↦ hs.le_ak_of_ne_b (by omega) hy h34 hne) hcent
    refine ⟨ha_val, hak_cent, hb1_cent, ?_, ?_⟩
    · rw [critEqV2Odd_def]; simp only [hnotk, ↓reduceIte]; exact ⟨⟨haprev_eq, hak_cent⟩, hb1_eq⟩
    · rw [distortionError_overlapHalf_of_symm hsym, hintL1,
        integral_split_minSqDist α (1 / 2) ((aₖ + b₁) / 2) (3 / 4), hintL2, hintR, V2Odd_def]
      simp only [hnotk, ↓reduceIte]; ring

/-! ### Proposition 4.2: $k = 1$ and $m \ge 2$ -/

/-- **Proposition 4.2 (`08.02.2025.Overlap_mixed_distribution.tex:762-803`, even $n = 2m + 2$)**:
For a symmetric centroidal codebook with $k = 1$ site $a_1 \in (0, 1/2]$ and $m \ge 2$ sites in
$(1/2, 3/4)$ ($3/4 \notin \alpha$), both cases yield the exact site formulas, centroid equations,
and quantization errors `V1Even 1 m a₁ b₁ b₂` and `V2Even 1 m 0 a₁ b₁`. -/
theorem prop72_even {m : ℕ} (hm : 2 ≤ m) {α : Finset ℝ} {a₁ : ℝ} {b : Fin m → ℝ}
    (hsplit : IsSymmSplitEven α (fun _ : Fin 1 ↦ a₁) b)
    (hcent : ∀ c ∈ α,
      c = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Metric.voronoiCell (α : Set ℝ) c])) :
    let b₁ := b ⟨0, by omega⟩
    let b₂ := b ⟨1, by omega⟩
    ((a₁ + b₁) / 2 ≤ 1 / 2 →
      a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) ∧
      b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((a₁ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
      (∀ j : Fin (m - 1), b ⟨j.1 + 1, by omega⟩ =
        (b₁ + b₂) / 2 + (2 * (j.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) * (3 / 4 - (b₁ + b₂) / 2)) ∧
      critEqV1Even 1 m a₁ b₁ b₂ ∧
      distortionError (overlapUniformMeasure (1 / 2)) α = V1Even 1 m a₁ b₁ b₂) ∧
    (1 / 2 ≤ (a₁ + b₁) / 2 →
      a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) ∧
      (∀ j : Fin m,
        b j = (a₁ + b₁) / 2 + (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ)) * (3 / 4 - (a₁ + b₁) / 2)) ∧
      Finset.univ.image b = uniformIntervalCodebook ((a₁ + b₁) / 2) (3 / 4) m ∧
      critEqV2Even 1 m 0 a₁ b₁ ∧
      distortionError (overlapUniformMeasure (1 / 2)) α = V2Even 1 m 0 a₁ b₁) := by
  intro b₁ b₂
  have hs := hsplit.toLeft; have hsym := hsplit.1; have hnotm : ¬ m ≤ 1 := by omega
  refine ⟨fun hV1 ↦ ?_, fun hV2 ↦ ?_⟩
  · obtain ⟨-, -, ha1_eq, hintL⟩ := left_V1_assembly le_rfl (by omega) hs hcent hV1
    obtain ⟨hb1_cent, hb_val, hb2_eq, hintR⟩ := right_V1_ge_two_even le_rfl hm hsplit hcent hV1
    have hpos : 0 < (a₁ + b₁) / 2 := by linarith [(hs.ha_r 0).1, (hs.hb_r ⟨0, by omega⟩).1]
    have ha1_cent : a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) := by
      rw [condExp_overlapHalf_Icc_left le_rfl hpos hV1]; rw [Nat.cast_one] at ha1_eq; linarith
    refine ⟨ha1_cent, hb1_cent, hb_val, ?_, ?_⟩
    · rw [critEqV1Even_def]; simp only [hnotm, ↓reduceIte]; exact ⟨ha1_eq, hb1_cent, hb2_eq⟩
    · rw [distortionError_overlapHalf_of_symm hsym, hintL, hintR, V1Even_def]
      simp only [hnotm, ↓reduceIte]; ring
  · obtain ⟨ha1_cent, hintL1, hintL2⟩ := left_V2_assembly_one (by omega) hs hcent hV2
    obtain ⟨hbv, hbi, hb1_eq, hintR⟩ := right_block_even (by omega) b hsym
      hsplit.notMem_three_fourths hs.hb_m hs.hb_r hs.hb_in (hs.ha_in 0) (hs.a_lt_b 0 _) hV2
      (fun _ hy h34 hne ↦ hs.le_ak_of_ne_b le_rfl hy h34 hne) hcent
    refine ⟨ha1_cent, hbv, hbi, ?_, ?_⟩
    · rw [critEqV2Even_def]; simp only [le_refl, ↓reduceIte]; exact ⟨ha1_cent, hb1_eq⟩
    · rw [distortionError_overlapHalf_of_symm hsym, hintL1,
        integral_split_minSqDist α (1 / 2) ((a₁ + b₁) / 2) (3 / 4), hintL2, hintR, V2Even_def]
      simp only [le_refl, ↓reduceIte]; ring

/-- **Proposition 4.2 (`08.02.2025.Overlap_mixed_distribution.tex:762-803`, odd $n = 2m + 3$)**:
For a symmetric centroidal codebook with $k = 1$ site $a_1 \in (0, 1/2]$, $m \ge 2$ sites in
$(1/2, 3/4)$, and $3/4 \in \alpha$, both cases yield the exact site formulas, centroid equations,
and quantization errors `V1Odd 1 m a₁ b₁ b₂` and `V2Odd 1 m 0 a₁ b₁`. -/
theorem prop72_odd {m : ℕ} (hm : 2 ≤ m) {α : Finset ℝ} {a₁ : ℝ} {b : Fin m → ℝ}
    (hsplit : IsSymmSplitOdd α (fun _ : Fin 1 ↦ a₁) b)
    (hcent : ∀ c ∈ α,
      c = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Metric.voronoiCell (α : Set ℝ) c])) :
    let b₁ := b ⟨0, by omega⟩
    let b₂ := b ⟨1, by omega⟩
    ((a₁ + b₁) / 2 ≤ 1 / 2 →
      a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) ∧
      b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((a₁ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
      (∀ j : Fin (m - 1), b ⟨j.1 + 1, by omega⟩ =
        (b₁ + b₂) / 2 + (2 * (j.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) * (3 / 4 - b₂)) ∧
      critEqV1Odd 1 m a₁ b₁ b₂ ∧
      distortionError (overlapUniformMeasure (1 / 2)) α = V1Odd 1 m a₁ b₁ b₂) ∧
    (1 / 2 ≤ (a₁ + b₁) / 2 →
      a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) ∧
      (∀ j : Fin m,
        b j = (a₁ + b₁) / 2 + (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ)) * (3 / 4 - b₁)) ∧
      insert (3 / 4 : ℝ) (Finset.univ.image b) =
        rightEndpointUniformCodebook ((a₁ + b₁) / 2) (3 / 4) m ∧
      critEqV2Odd 1 m 0 a₁ b₁ ∧
      distortionError (overlapUniformMeasure (1 / 2)) α = V2Odd 1 m 0 a₁ b₁) := by
  intro b₁ b₂
  have hs := hsplit.toLeft; have hsym := hsplit.1; have hnotm : ¬ m ≤ 1 := by omega
  refine ⟨fun hV1 ↦ ?_, fun hV2 ↦ ?_⟩
  · obtain ⟨-, -, ha1_eq, hintL⟩ := left_V1_assembly le_rfl (by omega) hs hcent hV1
    obtain ⟨hb1_cent, hb_val, hb2_eq, hintR⟩ := right_V1_ge_two_odd le_rfl hm hsplit hcent hV1
    have hpos : 0 < (a₁ + b₁) / 2 := by linarith [(hs.ha_r 0).1, (hs.hb_r ⟨0, by omega⟩).1]
    have ha1_cent : a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) := by
      rw [condExp_overlapHalf_Icc_left le_rfl hpos hV1]; rw [Nat.cast_one] at ha1_eq; linarith
    refine ⟨ha1_cent, hb1_cent, hb_val, ?_, ?_⟩
    · rw [critEqV1Odd_def]; simp only [hnotm, ↓reduceIte]; exact ⟨ha1_eq, hb1_cent, hb2_eq⟩
    · rw [distortionError_overlapHalf_of_symm hsym, hintL, hintR, V1Odd_def]
      simp only [hnotm, ↓reduceIte]; ring
  · obtain ⟨ha1_cent, hintL1, hintL2⟩ := left_V2_assembly_one (by omega) hs hcent hV2
    obtain ⟨hbv, hbi, hb1_eq, hintR⟩ := right_block_odd (by omega) b hsplit.2.2.1
      hs.hb_m hs.hb_r hs.hb_in (hs.ha_in 0) (hs.a_lt_b 0 _) hV2
      (fun _ hy h34 hne ↦ hs.le_ak_of_ne_b le_rfl hy h34 hne) hcent
    refine ⟨ha1_cent, hbv, hbi, ?_, ?_⟩
    · rw [critEqV2Odd_def]; simp only [le_refl, ↓reduceIte]; exact ⟨ha1_cent, hb1_eq⟩
    · rw [distortionError_overlapHalf_of_symm hsym, hintL1,
        integral_split_minSqDist α (1 / 2) ((a₁ + b₁) / 2) (3 / 4), hintL2, hintR, V2Odd_def]
      simp only [le_refl, ↓reduceIte]; ring

/-! ### Proposition 4.3: $k \ge 2$ and $m \ge 2$ -/

/-- **Proposition 4.3 (`08.02.2025.Overlap_mixed_distribution.tex:805-846`, even $n = 2(k + m)$)**:
For a symmetric centroidal codebook with $k \ge 2$ sites in $(0, 1/2]$, $m \ge 2$ sites in
$(1/2, 3/4)$ ($3/4 \notin \alpha$), both cases yield the exact site formulas, centroid equations,
and quantization errors `V1Even k m aₖ b₁ b₂` and `V2Even k m aPrev aₖ b₁`. -/
theorem prop73_even {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) {α : Finset ℝ}
    {a : Fin k → ℝ} {b : Fin m → ℝ} (hsplit : IsSymmSplitEven α a b)
    (hcent : ∀ c ∈ α,
      c = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Metric.voronoiCell (α : Set ℝ) c])) :
    let aPrev := a ⟨k - 2, by omega⟩
    let aₖ := a ⟨k - 1, by omega⟩
    let b₁ := b ⟨0, by omega⟩
    let b₂ := b ⟨1, by omega⟩
    ((aₖ + b₁) / 2 ≤ 1 / 2 →
      (∀ i : Fin k, a i = (2 * (i.1 : ℝ) + 1) * (aₖ + b₁) / (4 * (k : ℝ))) ∧
      Finset.univ.image a = uniformIntervalCodebook 0 ((aₖ + b₁) / 2) k ∧
      b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
      (∀ j : Fin (m - 1), b ⟨j.1 + 1, by omega⟩ =
        (b₁ + b₂) / 2 + (2 * (j.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) * (3 / 4 - (b₁ + b₂) / 2)) ∧
      critEqV1Even k m aₖ b₁ b₂ ∧
      distortionError (overlapUniformMeasure (1 / 2)) α = V1Even k m aₖ b₁ b₂) ∧
    (1 / 2 ≤ (aₖ + b₁) / 2 →
      (∀ i : Fin (k - 1),
        a ⟨i.1, by omega⟩ = (2 * (i.1 : ℝ) + 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1))) ∧
      aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)]) ∧
      (∀ j : Fin m,
        b j = (aₖ + b₁) / 2 + (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ)) * (3 / 4 - (aₖ + b₁) / 2)) ∧
      Finset.univ.image b = uniformIntervalCodebook ((aₖ + b₁) / 2) (3 / 4) m ∧
      critEqV2Even k m aPrev aₖ b₁ ∧
      distortionError (overlapUniformMeasure (1 / 2)) α = V2Even k m aPrev aₖ b₁) := by
  intro aPrev aₖ b₁ b₂
  have hs := hsplit.toLeft; have hsym := hsplit.1
  have hnotk : ¬ k ≤ 1 := Nat.not_le.mpr hk; have hnotm : ¬ m ≤ 1 := Nat.not_le.mpr hm
  refine ⟨fun hV1 ↦ ?_, fun hV2 ↦ ?_⟩
  · obtain ⟨ha_val, ha_img, hak_eq, hintL⟩ := left_V1_assembly (by omega) (by omega) hs hcent hV1
    obtain ⟨hb1_cent, hb_val, hb2_eq, hintR⟩ := right_V1_ge_two_even (by omega) hm hsplit hcent hV1
    refine ⟨ha_val, ha_img, hb1_cent, hb_val, ?_, ?_⟩
    · rw [critEqV1Even_def]; simp only [hnotm, ↓reduceIte]; exact ⟨hak_eq, hb1_cent, hb2_eq⟩
    · rw [distortionError_overlapHalf_of_symm hsym, hintL, hintR, V1Even_def]
      simp only [hnotm, ↓reduceIte]; ring
  · obtain ⟨ha_val, haprev_eq, hak_cent, hintL1, hintL2⟩ :=
      left_V2_assembly_ge_two hk (by omega) hs hcent hV2
    obtain ⟨hbv, hbi, hb1_eq, hintR⟩ := right_block_even (by omega) b hsym
      hsplit.notMem_three_fourths hs.hb_m hs.hb_r hs.hb_in (hs.ha_in ⟨k - 1, by omega⟩)
      (hs.a_lt_b _ _) hV2 (fun _ hy h34 hne ↦ hs.le_ak_of_ne_b (by omega) hy h34 hne) hcent
    refine ⟨ha_val, hak_cent, hbv, hbi, ?_, ?_⟩
    · rw [critEqV2Even_def]; simp only [hnotk, ↓reduceIte]; exact ⟨⟨haprev_eq, hak_cent⟩, hb1_eq⟩
    · rw [distortionError_overlapHalf_of_symm hsym, hintL1,
        integral_split_minSqDist α (1 / 2) ((aₖ + b₁) / 2) (3 / 4), hintL2, hintR, V2Even_def]
      simp only [hnotk, ↓reduceIte]; ring

/-- **Proposition 4.3 (`08.02.2025.Overlap_mixed_distribution.tex:805-846`, odd
$n = 2(k + m) + 1$)**: For a symmetric centroidal codebook with $k \ge 2$ sites in $(0, 1/2]$,
$m \ge 2$ sites in $(1/2, 3/4)$, and $3/4 \in \alpha$, both cases yield the exact site formulas,
centroid equations, and quantization errors `V1Odd k m aₖ b₁ b₂` and `V2Odd k m aPrev aₖ b₁`. -/
theorem prop73_odd {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) {α : Finset ℝ}
    {a : Fin k → ℝ} {b : Fin m → ℝ} (hsplit : IsSymmSplitOdd α a b)
    (hcent : ∀ c ∈ α,
      c = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Metric.voronoiCell (α : Set ℝ) c])) :
    let aPrev := a ⟨k - 2, by omega⟩
    let aₖ := a ⟨k - 1, by omega⟩
    let b₁ := b ⟨0, by omega⟩
    let b₂ := b ⟨1, by omega⟩
    ((aₖ + b₁) / 2 ≤ 1 / 2 →
      (∀ i : Fin k, a i = (2 * (i.1 : ℝ) + 1) * (aₖ + b₁) / (4 * (k : ℝ))) ∧
      Finset.univ.image a = uniformIntervalCodebook 0 ((aₖ + b₁) / 2) k ∧
      b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
      (∀ j : Fin (m - 1), b ⟨j.1 + 1, by omega⟩ =
        (b₁ + b₂) / 2 + (2 * (j.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) * (3 / 4 - b₂)) ∧
      critEqV1Odd k m aₖ b₁ b₂ ∧
      distortionError (overlapUniformMeasure (1 / 2)) α = V1Odd k m aₖ b₁ b₂) ∧
    (1 / 2 ≤ (aₖ + b₁) / 2 →
      (∀ i : Fin (k - 1),
        a ⟨i.1, by omega⟩ = (2 * (i.1 : ℝ) + 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1))) ∧
      aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)]) ∧
      (∀ j : Fin m,
        b j = (aₖ + b₁) / 2 + (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ)) * (3 / 4 - b₁)) ∧
      insert (3 / 4 : ℝ) (Finset.univ.image b) =
        rightEndpointUniformCodebook ((aₖ + b₁) / 2) (3 / 4) m ∧
      critEqV2Odd k m aPrev aₖ b₁ ∧
      distortionError (overlapUniformMeasure (1 / 2)) α = V2Odd k m aPrev aₖ b₁) := by
  intro aPrev aₖ b₁ b₂
  have hs := hsplit.toLeft; have hsym := hsplit.1
  have hnotk : ¬ k ≤ 1 := Nat.not_le.mpr hk; have hnotm : ¬ m ≤ 1 := Nat.not_le.mpr hm
  refine ⟨fun hV1 ↦ ?_, fun hV2 ↦ ?_⟩
  · obtain ⟨ha_val, ha_img, hak_eq, hintL⟩ := left_V1_assembly (by omega) (by omega) hs hcent hV1
    obtain ⟨hb1_cent, hb_val, hb2_eq, hintR⟩ := right_V1_ge_two_odd (by omega) hm hsplit hcent hV1
    refine ⟨ha_val, ha_img, hb1_cent, hb_val, ?_, ?_⟩
    · rw [critEqV1Odd_def]; simp only [hnotm, ↓reduceIte]; exact ⟨hak_eq, hb1_cent, hb2_eq⟩
    · rw [distortionError_overlapHalf_of_symm hsym, hintL, hintR, V1Odd_def]
      simp only [hnotm, ↓reduceIte]; ring
  · obtain ⟨ha_val, haprev_eq, hak_cent, hintL1, hintL2⟩ :=
      left_V2_assembly_ge_two hk (by omega) hs hcent hV2
    obtain ⟨hbv, hbi, hb1_eq, hintR⟩ := right_block_odd (by omega) b hsplit.2.2.1
      hs.hb_m hs.hb_r hs.hb_in (hs.ha_in ⟨k - 1, by omega⟩) (hs.a_lt_b _ _) hV2
      (fun _ hy h34 hne ↦ hs.le_ak_of_ne_b (by omega) hy h34 hne) hcent
    refine ⟨ha_val, hak_cent, hbv, hbi, ?_, ?_⟩
    · rw [critEqV2Odd_def]; simp only [hnotk, ↓reduceIte]; exact ⟨⟨haprev_eq, hak_cent⟩, hb1_eq⟩
    · rw [distortionError_overlapHalf_of_symm hsym, hintL1,
        integral_split_minSqDist α (1 / 2) ((aₖ + b₁) / 2) (3 / 4), hintL2, hintR, V2Odd_def]
      simp only [hnotk, ↓reduceIte]; ring

end Papers.arxiv_2207_14152
