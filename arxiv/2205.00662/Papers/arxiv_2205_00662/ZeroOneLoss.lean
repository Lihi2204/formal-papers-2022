module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonatan Carlos Carranza Alarcón, Sébastien
   Destercke, "Skeptical binary inferences in multi-label problems with sets of probabilities",
   arXiv:2205.00662 (v1), https://arxiv.org/abs/2205.00662. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00662.Defs

import Mathlib.Data.Fin.VecNotation

/-!
# Subset Zero-One Loss and Separation of E-Admissibility from Maximality

This module formalizes the subset zero-one loss $\ell_{0/1}$ and the two-label comparison example
(`ML_BR_optimal.tex`, Table 1, `\label{tbl:exaadmissiblemax}`) of `arXiv:2205.00662v1` under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.00662».zeroOneLoss`,
  `Papers.«arxiv-2205.00662».expectedLoss_zeroOneLoss`,
  `Papers.«arxiv-2205.00662».mem_optimalPredictions_zeroOneLoss_iff`: subset zero-one loss, expected
  loss formula $1 - P(\hat{\bm{y}})$, and mode characterization of optimal predictions.
- `Papers.«arxiv-2205.00662».example2Credal`,
  `Papers.«arxiv-2205.00662».lowerExp_example2_table`,
  `Papers.«arxiv-2205.00662».eAdmissible_example2Credal`,
  `Papers.«arxiv-2205.00662».maximality_example2Credal`,
  `Papers.«arxiv-2205.00662».eAdmissible_ssubset_maximality_example2`: the four-distribution family
  of Table 1(a), all twelve pairwise lower-expectation entries of Table 1(b), and strict inclusion
  $\hat{\mathbb{Y}}^E_{\ell_{0/1},\hat{\mathcal{P}}_Y} \subsetneq
  \hat{\mathbb{Y}}^M_{\ell_{0/1},\hat{\mathcal{P}}_Y}$ on the four-element set.
- `Papers.«arxiv-2205.00662».eAdmissible_convexHull_example2Credal`,
  `Papers.«arxiv-2205.00662».example2ConvexRepaired`,
  `Papers.«arxiv-2205.00662».convex_example2ConvexRepaired`,
  `Papers.«arxiv-2205.00662».eAdmissible_example2ConvexRepaired`,
  `Papers.«arxiv-2205.00662».maximality_example2ConvexRepaired`,
  `Papers.«arxiv-2205.00662».eAdmissible_ssubset_maximality_example2ConvexRepaired`: convex-hull
  analysis showing that on `convexHull ℝ example2Credal` the midpoint
  $\frac{1}{2}\hat{P}^1 + \frac{1}{2}\hat{P}^4 = (\frac{1}{4}, \frac{1}{4}, \frac{1}{4},
  \frac{1}{4})$ makes $(0, 1)$ optimal, together with a repaired convex credal set realizing
  $\hat{\mathbb{Y}}^E_{\ell_{0/1},\mathcal{P}} = \{(0, 0), (1, 0), (1, 1)\} \subsetneq
  \{(0, 0), (0, 1), (1, 0), (1, 1)\} = \hat{\mathbb{Y}}^M_{\ell_{0/1},\mathcal{P}}$.

## Source correspondence

- `ML_BR_optimal.tex`, `\label{tbl:exaadmissiblemax}` (lines 235–269): `zeroOneLoss`,
  `expectedLoss_zeroOneLoss`, `mem_optimalPredictions_zeroOneLoss_iff`, `example2P1`,
  `example2P2`, `example2P3`, `example2P4`, `example2Credal`, `lowerExp_example2_table`,
  `eAdmissible_example2Credal`, `maximality_example2Credal`,
  `eAdmissible_ssubset_maximality_example2`, `eAdmissible_convexHull_example2Credal`,
  `example2ConvexRepaired`, `eAdmissible_ssubset_maximality_example2ConvexRepaired`.
-/

@[expose] public section

namespace Papers.arxiv_2205_00662

open ProbabilityTheory Set
open scoped BigOperators

/-! ### Subset zero-one loss -/

noncomputable section ZeroOneLoss

/-- Subset zero-one loss $\ell_{0/1}(\hat{\bm{y}}, \bm{y}) = \mathbf{1}_{\hat{\bm{y}} \neq \bm{y}}$.
-/
def zeroOneLoss {α : Type*} (yHat y : α) : ℝ :=
  @ite ℝ (yHat ≠ y) (Classical.propDecidable _) 1 0

lemma zeroOneLoss_def {α : Type*} (yHat y : α) :
    zeroOneLoss yHat y = @ite ℝ (yHat ≠ y) (Classical.propDecidable _) 1 0 := rfl

@[simp]
lemma zeroOneLoss_self {α : Type*} (y : α) : zeroOneLoss y y = 0 := by
  simp [zeroOneLoss_def]

lemma zeroOneLoss_of_ne {α : Type*} {yHat y : α} (h : yHat ≠ y) : zeroOneLoss yHat y = 1 := by
  simp [zeroOneLoss_def, h]

/-- Under a probability distribution $P$, expected zero-one loss equals $1 - P(\hat{\bm{y}})$. -/
theorem expectedLoss_zeroOneLoss {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProbDist P)
    (yHat : α) :
    expectedLoss zeroOneLoss P yHat = 1 - P yHat := by
  classical
  have hsplit : expectedLoss zeroOneLoss P yHat + P yHat = ∑ y : α, P y := by
    rw [expectedLoss_def]
    have h1 : P yHat = ∑ y : α, if y = yHat then P y else 0 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y = yHat
    · subst hy; simp
    · have hne : yHat ≠ y := Ne.symm hy
      simp [zeroOneLoss_of_ne hne, hy]
  linarith [hP.sum_eq_one]

/-- Under a probability distribution $P$, expected zero-one loss difference equals probability
difference: $\sum_z P(z)(\ell_{0/1}(y', z) - \ell_{0/1}(y, z)) = P(y) - P(y')$. -/
theorem expectedLoss_zeroOneLoss_sub {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProbDist P)
    (y' y : α) :
    (∑ z : α, P z * (zeroOneLoss y' z - zeroOneLoss y z)) = P y - P y' := by
  have hlin : (∑ z : α, P z * (zeroOneLoss y' z - zeroOneLoss y z)) =
      expectedLoss zeroOneLoss P y' - expectedLoss zeroOneLoss P y := by
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [hlin, expectedLoss_zeroOneLoss hP, expectedLoss_zeroOneLoss hP]
  ring

/-- Under a probability distribution $P$, $\hat{\bm{y}}$ minimizes expected zero-one loss if and
only if $P(\bm{y}') \le P(\hat{\bm{y}})$ for every $\bm{y}'$. -/
theorem mem_optimalPredictions_zeroOneLoss_iff {α : Type*} [Fintype α] {P : α → ℝ}
    (hP : IsProbDist P) {yHat : α} :
    yHat ∈ optimalPredictions zeroOneLoss P ↔ ∀ y', P y' ≤ P yHat := by
  simp only [mem_optimalPredictions_iff, expectedLoss_zeroOneLoss hP]
  exact ⟨fun h y' ↦ by linarith [h y'], fun h y' ↦ by linarith [h y']⟩

/-! ### Example 2 (`\label{tbl:exaadmissiblemax}`) and convex-hull analysis -/

/-- First estimated distribution $\hat{P}^1 = (0.4, 0.3, 0.1, 0.2)$ on $\{0, 1\}^2$. -/
def example2P1 (y : Fin 2 → Bool) : ℝ :=
  match y 0, y 1 with
  | false, false => 2 / 5
  | false, true => 3 / 10
  | true, false => 1 / 10
  | true, true => 1 / 5

/-- Second estimated distribution $\hat{P}^2 = (0.4, 0.3, 0.0, 0.3)$ on $\{0, 1\}^2$. -/
def example2P2 (y : Fin 2 → Bool) : ℝ :=
  match y 0, y 1 with
  | false, false => 2 / 5
  | false, true => 3 / 10
  | true, false => 0
  | true, true => 3 / 10

/-- Third estimated distribution $\hat{P}^3 = (0.3, 0.1, 0.1, 0.5)$ on $\{0, 1\}^2$. -/
def example2P3 (y : Fin 2 → Bool) : ℝ :=
  match y 0, y 1 with
  | false, false => 3 / 10
  | false, true => 1 / 10
  | true, false => 1 / 10
  | true, true => 1 / 2

/-- Fourth estimated distribution $\hat{P}^4 = (0.1, 0.2, 0.4, 0.3)$ on $\{0, 1\}^2$. -/
def example2P4 (y : Fin 2 → Bool) : ℝ :=
  match y 0, y 1 with
  | false, false => 1 / 10
  | false, true => 1 / 5
  | true, false => 2 / 5
  | true, true => 3 / 10

/-- The four-distribution family $\hat{\mathcal{P}}_Y = \{\hat{P}^1, \hat{P}^2, \hat{P}^3,
\hat{P}^4\}$ of Table 1(a) on $\{0, 1\}^2$. -/
def example2Credal : Set ((Fin 2 → Bool) → ℝ) :=
  {example2P1, example2P2, example2P3, example2P4}

lemma example2Credal_def :
    example2Credal = {example2P1, example2P2, example2P3, example2P4} := rfl

private lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    (∑ y : Fin 2 → Bool, f y) =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun y ↦ (y 0, y 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have heq : (∑ y : Fin 2 → Bool, f y) = ∑ p : Bool × Bool, f ![p.1, p.2] := by
    refine Fintype.sum_equiv e f (fun p ↦ f ![p.1, p.2]) fun y ↦ ?_
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [heq, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring

private lemma eq_fin2_bool (y : Fin 2 → Bool) :
    y = ![false, false] ∨ y = ![false, true] ∨ y = ![true, false] ∨ y = ![true, true] := by
  cases h0 : y 0 <;> cases h1 : y 1
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]

/-- Every member of `example2Credal` is a valid probability distribution on `{false, true} ^ 2`. -/
theorem isProbDist_of_mem_example2Credal {P : (Fin 2 → Bool) → ℝ} (hP : P ∈ example2Credal) :
    IsProbDist P := by
  rcases hP with rfl | rfl | rfl | rfl
  · refine ⟨fun y ↦ ?_, ?_⟩
    · rcases eq_fin2_bool y with rfl | rfl | rfl | rfl <;> norm_num [example2P1]
    · rw [sum_fin2_bool]; norm_num [example2P1]
  · refine ⟨fun y ↦ ?_, ?_⟩
    · rcases eq_fin2_bool y with rfl | rfl | rfl | rfl <;> norm_num [example2P2]
    · rw [sum_fin2_bool]; norm_num [example2P2]
  · refine ⟨fun y ↦ ?_, ?_⟩
    · rcases eq_fin2_bool y with rfl | rfl | rfl | rfl <;> norm_num [example2P3]
    · rw [sum_fin2_bool]; norm_num [example2P3]
  · refine ⟨fun y ↦ ?_, ?_⟩
    · rcases eq_fin2_bool y with rfl | rfl | rfl | rfl <;> norm_num [example2P4]
    · rw [sum_fin2_bool]; norm_num [example2P4]

private lemma lowerExp_example2_pair (y y₀ : Fin 2 → Bool) :
    lowerExp example2Credal (fun z ↦ zeroOneLoss y z - zeroOneLoss y₀ z) =
      min (min (example2P1 y₀ - example2P1 y) (example2P2 y₀ - example2P2 y))
        (min (example2P3 y₀ - example2P3 y) (example2P4 y₀ - example2P4 y)) := by
  have hne : example2Credal.Nonempty := ⟨example2P1, by simp [example2Credal_def]⟩
  apply le_antisymm
  · rcases le_total (min (example2P1 y₀ - example2P1 y) (example2P2 y₀ - example2P2 y))
        (min (example2P3 y₀ - example2P3 y) (example2P4 y₀ - example2P4 y)) with h12 | h34
    · rw [min_eq_left h12]
      rcases le_total (example2P1 y₀ - example2P1 y) (example2P2 y₀ - example2P2 y) with h1 | h2
      · rw [min_eq_left h1]
        have h := lowerExp_le_of_mem (fun _ hp ↦ isProbDist_of_mem_example2Credal hp)
          (P := example2P1) (by simp [example2Credal_def])
          (fun z ↦ zeroOneLoss y z - zeroOneLoss y₀ z)
        rwa [expectedLoss_zeroOneLoss_sub (isProbDist_of_mem_example2Credal
          (by simp [example2Credal_def]))] at h
      · rw [min_eq_right h2]
        have h := lowerExp_le_of_mem (fun _ hp ↦ isProbDist_of_mem_example2Credal hp)
          (P := example2P2) (by simp [example2Credal_def])
          (fun z ↦ zeroOneLoss y z - zeroOneLoss y₀ z)
        rwa [expectedLoss_zeroOneLoss_sub (isProbDist_of_mem_example2Credal
          (by simp [example2Credal_def]))] at h
    · rw [min_eq_right h34]
      rcases le_total (example2P3 y₀ - example2P3 y) (example2P4 y₀ - example2P4 y) with h3 | h4
      · rw [min_eq_left h3]
        have h := lowerExp_le_of_mem (fun _ hp ↦ isProbDist_of_mem_example2Credal hp)
          (P := example2P3) (by simp [example2Credal_def])
          (fun z ↦ zeroOneLoss y z - zeroOneLoss y₀ z)
        rwa [expectedLoss_zeroOneLoss_sub (isProbDist_of_mem_example2Credal
          (by simp [example2Credal_def]))] at h
      · rw [min_eq_right h4]
        have h := lowerExp_le_of_mem (fun _ hp ↦ isProbDist_of_mem_example2Credal hp)
          (P := example2P4) (by simp [example2Credal_def])
          (fun z ↦ zeroOneLoss y z - zeroOneLoss y₀ z)
        rwa [expectedLoss_zeroOneLoss_sub (isProbDist_of_mem_example2Credal
          (by simp [example2Credal_def]))] at h
  · rw [lowerExp_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    rw [expectedLoss_zeroOneLoss_sub (isProbDist_of_mem_example2Credal hP)]
    rcases hP with rfl | rfl | rfl | rfl
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

/-- Exact verification of all twelve off-diagonal lower-expectation entries of Table 1(b)
(`\label{tbl:exaadmissiblemax}`). -/
theorem lowerExp_example2_table :
    lowerExp example2Credal (fun z ↦ zeroOneLoss ![false, true] z - zeroOneLoss ![false, false] z)
      = -(1 / 10) ∧
    lowerExp example2Credal (fun z ↦ zeroOneLoss ![true, false] z - zeroOneLoss ![false, false] z)
      = -(3 / 10) ∧
    lowerExp example2Credal (fun z ↦ zeroOneLoss ![true, true] z - zeroOneLoss ![false, false] z)
      = -(1 / 5) ∧
    lowerExp example2Credal (fun z ↦ zeroOneLoss ![false, false] z - zeroOneLoss ![false, true] z)
      = -(1 / 5) ∧
    lowerExp example2Credal (fun z ↦ zeroOneLoss ![true, false] z - zeroOneLoss ![false, true] z)
      = -(1 / 5) ∧
    lowerExp example2Credal (fun z ↦ zeroOneLoss ![true, true] z - zeroOneLoss ![false, true] z)
      = -(2 / 5) ∧
    lowerExp example2Credal (fun z ↦ zeroOneLoss ![false, false] z - zeroOneLoss ![true, false] z)
      = -(2 / 5) ∧
    lowerExp example2Credal (fun z ↦ zeroOneLoss ![false, true] z - zeroOneLoss ![true, false] z)
      = -(3 / 10) ∧
    lowerExp example2Credal (fun z ↦ zeroOneLoss ![true, true] z - zeroOneLoss ![true, false] z)
      = -(2 / 5) ∧
    lowerExp example2Credal (fun z ↦ zeroOneLoss ![false, false] z - zeroOneLoss ![true, true] z)
      = -(1 / 5) ∧
    lowerExp example2Credal (fun z ↦ zeroOneLoss ![false, true] z - zeroOneLoss ![true, true] z)
      = -(1 / 10) ∧
    lowerExp example2Credal (fun z ↦ zeroOneLoss ![true, false] z - zeroOneLoss ![true, true] z)
      = -(1 / 10) := by
  simp only [lowerExp_example2_pair]
  norm_num [example2P1, example2P2, example2P3, example2P4]

/-- Under subset zero-one loss, the E-admissible prediction set of the four-element family
`example2Credal` is $\{(0, 0), (1, 0), (1, 1)\}$, excluding $(0, 1)$. -/
theorem eAdmissible_example2Credal :
    eAdmissible zeroOneLoss example2Credal =
      {![false, false], ![true, false], ![true, true]} := by
  ext y
  rw [mem_eAdmissible_iff]
  constructor
  · rintro ⟨P, hP, hopt⟩
    have hPdist := isProbDist_of_mem_example2Credal hP
    rw [mem_optimalPredictions_zeroOneLoss_iff hPdist] at hopt
    rcases eq_fin2_bool y with rfl | rfl | rfl | rfl
    · simp
    · exfalso
      rcases hP with rfl | rfl | rfl | rfl
      · have h := hopt ![false, false]; norm_num [example2P1] at h
      · have h := hopt ![false, false]; norm_num [example2P2] at h
      · have h := hopt ![true, true]; norm_num [example2P3] at h
      · have h := hopt ![true, false]; norm_num [example2P4] at h
    · simp
    · simp
  · intro hy
    rcases hy with rfl | rfl | rfl
    · refine ⟨example2P1, by simp [example2Credal_def], ?_⟩
      rw [mem_optimalPredictions_zeroOneLoss_iff
        (isProbDist_of_mem_example2Credal (by simp [example2Credal_def]))]
      intro y'
      rcases eq_fin2_bool y' with rfl | rfl | rfl | rfl <;> norm_num [example2P1]
    · refine ⟨example2P4, by simp [example2Credal_def], ?_⟩
      rw [mem_optimalPredictions_zeroOneLoss_iff
        (isProbDist_of_mem_example2Credal (by simp [example2Credal_def]))]
      intro y'
      rcases eq_fin2_bool y' with rfl | rfl | rfl | rfl <;> norm_num [example2P4]
    · refine ⟨example2P3, by simp [example2Credal_def], ?_⟩
      rw [mem_optimalPredictions_zeroOneLoss_iff
        (isProbDist_of_mem_example2Credal (by simp [example2Credal_def]))]
      intro y'
      rcases eq_fin2_bool y' with rfl | rfl | rfl | rfl <;> norm_num [example2P3]

/-- Under subset zero-one loss, the maximality prediction set of `example2Credal` is the entire
space $\{(0, 0), (0, 1), (1, 0), (1, 1)\}$. -/
theorem maximality_example2Credal :
    maximality zeroOneLoss example2Credal = univ := by
  ext y
  simp only [mem_univ, iff_true]
  rcases eq_fin2_bool y with rfl | rfl | rfl | rfl
  · exact eAdmissible_subset_maximality zeroOneLoss (fun _ h ↦ isProbDist_of_mem_example2Credal h)
      (by rw [eAdmissible_example2Credal]; simp)
  · rintro ⟨y', hy'⟩
    rw [credalDominates_iff] at hy'
    have htab := lowerExp_example2_table
    rcases eq_fin2_bool y' with rfl | rfl | rfl | rfl
    · linarith [htab.2.2.2.1]
    · exact credalDominates_irrefl zeroOneLoss ⟨example2P1, by simp [example2Credal_def]⟩
        (fun _ h ↦ isProbDist_of_mem_example2Credal h) ![false, true] hy'
    · linarith [htab.2.2.2.2.1]
    · linarith [htab.2.2.2.2.2.1]
  · exact eAdmissible_subset_maximality zeroOneLoss (fun _ h ↦ isProbDist_of_mem_example2Credal h)
      (by rw [eAdmissible_example2Credal]; simp)
  · exact eAdmissible_subset_maximality zeroOneLoss (fun _ h ↦ isProbDist_of_mem_example2Credal h)
      (by rw [eAdmissible_example2Credal]; simp)

/-- On the four-element family `example2Credal`, E-admissibility is a strict subset of maximality
under zero-one loss. -/
theorem eAdmissible_ssubset_maximality_example2 :
    eAdmissible zeroOneLoss example2Credal ⊂ maximality zeroOneLoss example2Credal := by
  rw [ssubset_iff_subset_ne]
  refine ⟨eAdmissible_subset_maximality zeroOneLoss
    (fun _ h ↦ isProbDist_of_mem_example2Credal h), fun h ↦ ?_⟩
  have hmem : (![false, true] : Fin 2 → Bool) ∈ maximality zeroOneLoss example2Credal := by
    rw [maximality_example2Credal]; trivial
  rw [← h, eAdmissible_example2Credal] at hmem
  rcases hmem with h1 | h1 | h1
  · have := congrFun h1 1; simp at this
  · have := congrFun h1 0; simp at this
  · have := congrFun h1 0; simp at this

/-- On the convex hull `convexHull ℝ example2Credal`, the midpoint distribution
$\frac{1}{2}\hat{P}^1 + \frac{1}{2}\hat{P}^4 = (\frac{1}{4}, \frac{1}{4}, \frac{1}{4},
\frac{1}{4})$ makes every binary vector (including $(0, 1)$) optimal under $\ell_{0/1}$, so
$\hat{\mathbb{Y}}^E_{\ell_{0/1}, \mathrm{conv}(\hat{\mathcal{P}}_Y)} = \{0, 1\}^2$. -/
theorem eAdmissible_convexHull_example2Credal :
    eAdmissible zeroOneLoss (convexHull ℝ example2Credal) = univ := by
  ext y
  simp only [mem_univ, iff_true, mem_eAdmissible_iff]
  let Q : (Fin 2 → Bool) → ℝ := (1 / 2 : ℝ) • example2P1 + (1 / 2 : ℝ) • example2P4
  have hQmem : Q ∈ convexHull ℝ example2Credal := by
    refine convex_convexHull ℝ example2Credal
      (subset_convexHull ℝ example2Credal (by simp [example2Credal_def]))
      (subset_convexHull ℝ example2Credal (by simp [example2Credal_def]))
      (by norm_num) (by norm_num) (by norm_num)
  have hQeq : ∀ z : Fin 2 → Bool, Q z = 1 / 4 := by
    intro z
    rcases eq_fin2_bool z with rfl | rfl | rfl | rfl <;>
      simp [Q, example2P1, example2P4] <;> norm_num
  have hQprob : IsProbDist Q := by
    refine ⟨fun z ↦ by rw [hQeq z]; norm_num, ?_⟩
    rw [sum_fin2_bool, hQeq, hQeq, hQeq, hQeq]
    norm_num
  refine ⟨Q, hQmem, ?_⟩
  rw [mem_optimalPredictions_zeroOneLoss_iff hQprob]
  intro y'
  rw [hQeq y', hQeq y]

/-- Modified first distribution $\tilde{P}^1 = (0.5, 0.2, 0.1, 0.2)$ on $\{0, 1\}^2$ keeping the
$(0, 1)$ coordinate strictly below $1 / 4$ across all extreme points. -/
def example2RepairedP1 (y : Fin 2 → Bool) : ℝ :=
  match y 0, y 1 with
  | false, false => 1 / 2
  | false, true => 1 / 5
  | true, false => 1 / 10
  | true, true => 1 / 5

/-- Modified second distribution $\tilde{P}^2 = (0.5, 0.2, 0.0, 0.3)$ on $\{0, 1\}^2$. -/
def example2RepairedP2 (y : Fin 2 → Bool) : ℝ :=
  match y 0, y 1 with
  | false, false => 1 / 2
  | false, true => 1 / 5
  | true, false => 0
  | true, true => 3 / 10

/-- Convex credal set $\mathrm{conv}\{\tilde{P}^1, \tilde{P}^2, \hat{P}^3, \hat{P}^4\}$ on
$\{0, 1\}^2$ satisfying convexity while preserving strict separation
$\hat{\mathbb{Y}}^E_{\ell_{0/1},\mathcal{P}} = \{(0, 0), (1, 0), (1, 1)\} \subsetneq \{0, 1\}^2 =
\hat{\mathbb{Y}}^M_{\ell_{0/1},\mathcal{P}}$. -/
def example2ConvexRepaired : Set ((Fin 2 → Bool) → ℝ) :=
  convexHull ℝ {example2RepairedP1, example2RepairedP2, example2P3, example2P4}

/-- `example2ConvexRepaired` is a convex credal set of probability distributions on $\{0, 1\}^2$. -/
theorem convex_example2ConvexRepaired :
    Convex ℝ example2ConvexRepaired ∧
      ∀ P ∈ example2ConvexRepaired, IsProbDist P := by
  refine ⟨convex_convexHull ℝ _, ?_⟩
  have hconv : Convex ℝ {P : (Fin 2 → Bool) → ℝ | IsProbDist P} := by
    intro P₁ hP₁ P₂ hP₂ a b ha hb hab
    rw [Set.mem_ofPred_eq, isProbDist_iff] at *
    refine ⟨fun y ↦ add_nonneg (mul_nonneg ha (hP₁.1 y)) (mul_nonneg hb (hP₂.1 y)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP₁.2, hP₂.2, mul_one, hab]
  refine convexHull_min ?_ hconv
  rintro P (rfl | rfl | rfl | rfl)
  · refine ⟨fun y ↦ ?_, ?_⟩
    · rcases eq_fin2_bool y with rfl | rfl | rfl | rfl <;> norm_num [example2RepairedP1]
    · rw [sum_fin2_bool]; norm_num [example2RepairedP1]
  · refine ⟨fun y ↦ ?_, ?_⟩
    · rcases eq_fin2_bool y with rfl | rfl | rfl | rfl <;> norm_num [example2RepairedP2]
    · rw [sum_fin2_bool]; norm_num [example2RepairedP2]
  · exact isProbDist_of_mem_example2Credal (by simp [example2Credal_def])
  · exact isProbDist_of_mem_example2Credal (by simp [example2Credal_def])

/-- On the convex credal set `example2ConvexRepaired`, $\hat{\mathbb{Y}}^E_{\ell_{0/1}} =
\{(0, 0), (1, 0), (1, 1)\}$. -/
theorem eAdmissible_example2ConvexRepaired :
    eAdmissible zeroOneLoss example2ConvexRepaired =
      {![false, false], ![true, false], ![true, true]} := by
  have hprob := convex_example2ConvexRepaired.2
  have h01_le : ∀ P ∈ example2ConvexRepaired, P ![false, true] ≤ 1 / 5 := by
    let S : Set ((Fin 2 → Bool) → ℝ) := {P | P ![false, true] ≤ 1 / 5}
    have hconvS : Convex ℝ S := by
      intro P₁ hP₁ P₂ hP₂ a b ha hb hab
      change P₁ ![false, true] ≤ 1 / 5 at hP₁
      change P₂ ![false, true] ≤ 1 / 5 at hP₂
      change a * P₁ ![false, true] + b * P₂ ![false, true] ≤ 1 / 5
      nlinarith
    refine convexHull_min ?_ hconvS
    intro P hP
    change P ![false, true] ≤ 1 / 5
    rcases hP with rfl | rfl | rfl | rfl <;>
      norm_num [example2RepairedP1, example2RepairedP2, example2P3, example2P4]
  ext y
  rw [mem_eAdmissible_iff]
  constructor
  · rintro ⟨P, hP, hopt⟩
    rw [mem_optimalPredictions_zeroOneLoss_iff (hprob P hP)] at hopt
    rcases eq_fin2_bool y with rfl | rfl | rfl | rfl
    · simp
    · exfalso
      have hsum := (hprob P hP).sum_eq_one
      rw [sum_fin2_bool] at hsum
      linarith [h01_le P hP, hopt ![false, false], hopt ![true, false], hopt ![true, true]]
    · simp
    · simp
  · intro hy
    rcases hy with rfl | rfl | rfl
    · have hmem : example2RepairedP1 ∈ example2ConvexRepaired :=
        subset_convexHull ℝ _ (by simp)
      refine ⟨example2RepairedP1, hmem, ?_⟩
      rw [mem_optimalPredictions_zeroOneLoss_iff (hprob _ hmem)]
      intro y'
      rcases eq_fin2_bool y' with rfl | rfl | rfl | rfl <;> norm_num [example2RepairedP1]
    · have hmem : example2P4 ∈ example2ConvexRepaired :=
        subset_convexHull ℝ _ (by simp)
      refine ⟨example2P4, hmem, ?_⟩
      rw [mem_optimalPredictions_zeroOneLoss_iff (hprob _ hmem)]
      intro y'
      rcases eq_fin2_bool y' with rfl | rfl | rfl | rfl <;> norm_num [example2P4]
    · have hmem : example2P3 ∈ example2ConvexRepaired :=
        subset_convexHull ℝ _ (by simp)
      refine ⟨example2P3, hmem, ?_⟩
      rw [mem_optimalPredictions_zeroOneLoss_iff (hprob _ hmem)]
      intro y'
      rcases eq_fin2_bool y' with rfl | rfl | rfl | rfl <;> norm_num [example2P3]

/-- On the convex credal set `example2ConvexRepaired`, $\hat{\mathbb{Y}}^M_{\ell_{0/1}} =
\{0, 1\}^2$. -/
theorem maximality_example2ConvexRepaired :
    maximality zeroOneLoss example2ConvexRepaired = univ := by
  have hprob := convex_example2ConvexRepaired.2
  have hP1 : example2RepairedP1 ∈ example2ConvexRepaired := subset_convexHull ℝ _ (by simp)
  have hP4 : example2P4 ∈ example2ConvexRepaired := subset_convexHull ℝ _ (by simp)
  ext y
  simp only [mem_univ, iff_true]
  rcases eq_fin2_bool y with rfl | rfl | rfl | rfl
  · exact eAdmissible_subset_maximality zeroOneLoss hprob
      (by rw [eAdmissible_example2ConvexRepaired]; simp)
  · rintro ⟨y', hy'⟩
    rcases eq_fin2_bool y' with rfl | rfl | rfl | rfl
    · rw [credalDominates_iff] at hy'
      have h := lowerExp_le_of_mem hprob hP4
        (fun z ↦ zeroOneLoss ![false, true] z - zeroOneLoss ![false, false] z)
      rw [expectedLoss_zeroOneLoss_sub (hprob _ hP4)] at h
      norm_num [example2P4] at h; linarith
    · exact credalDominates_irrefl zeroOneLoss ⟨example2RepairedP1, hP1⟩ hprob ![false, true] hy'
    · rw [credalDominates_iff] at hy'
      have h := lowerExp_le_of_mem hprob hP1
        (fun z ↦ zeroOneLoss ![false, true] z - zeroOneLoss ![true, false] z)
      rw [expectedLoss_zeroOneLoss_sub (hprob _ hP1)] at h
      norm_num [example2RepairedP1] at h; linarith
    · rw [credalDominates_iff] at hy'
      have h := lowerExp_le_of_mem hprob hP1
        (fun z ↦ zeroOneLoss ![false, true] z - zeroOneLoss ![true, true] z)
      rw [expectedLoss_zeroOneLoss_sub (hprob _ hP1)] at h
      norm_num [example2RepairedP1] at h; linarith
  · exact eAdmissible_subset_maximality zeroOneLoss hprob
      (by rw [eAdmissible_example2ConvexRepaired]; simp)
  · exact eAdmissible_subset_maximality zeroOneLoss hprob
      (by rw [eAdmissible_example2ConvexRepaired]; simp)

/-- On the convex credal set `example2ConvexRepaired`, E-admissibility is a strict subset of
maximality under zero-one loss. -/
theorem eAdmissible_ssubset_maximality_example2ConvexRepaired :
    eAdmissible zeroOneLoss example2ConvexRepaired ⊂
      maximality zeroOneLoss example2ConvexRepaired := by
  rw [eAdmissible_example2ConvexRepaired, maximality_example2ConvexRepaired, ssubset_iff_subset_ne]
  refine ⟨subset_univ _, fun h ↦ ?_⟩
  have hmem : (![false, true] : Fin 2 → Bool) ∈ (univ : Set (Fin 2 → Bool)) := trivial
  rw [← h] at hmem
  rcases hmem with h1 | h1 | h1
  · have := congrFun h1 1; simp at this
  · have := congrFun h1 0; simp at this
  · have := congrFun h1 0; simp at this

end ZeroOneLoss

end Papers.arxiv_2205_00662
