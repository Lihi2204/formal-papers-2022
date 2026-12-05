module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxing Wu, Zhiyi Zhu, Chuan Chen, Guanrong
   Chen, Peide Liu, "A Monotonous Intuitionistic Fuzzy TOPSIS Method under General Linear Orders
   via Admissible Distance Measures", arXiv:2206.02567 (v1), https://arxiv.org/abs/2206.02567,
   DOI: https://doi.org/10.1109/TFUZZ.2022.3205435. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02567.SimilarityDrawbacks

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Monotonicity Limitations of Classical Intuitionistic Fuzzy TOPSIS Methods

This module formalizes Section 5 of Wu, Zhu, Chen, Chen, and Liu (`arXiv:2206.02567v1`), proving
under standard Lean axioms that two classical intuitionistic fuzzy (IF) TOPSIS methods fail
monotonicity with respect to Atanassov's partial order `≤` or Xu–Yager's linear order `leXY`:

1. **Li's (2014) IF TOPSIS method** (`liWeightedMatrixIFV`, `liWeightedMatrixReal`, `liIdealPos`,
   `liIdealNeg`, `liDistPos`, `liDistNeg`, `liCloseness`):
   - **Example 6** (`exm1Matrix`, `exm1_weighted_eq`, `exm1_ideals`, `exm1_chain`,
     `exm1_distances`, `exm1_closeness_inversion`, `liTopsis_not_monotone_IFV_weights`):
     with IFV weights `ω = (⊤, ⊤)`, `A₁ ≤ A₂ ≤ A₃ ≤ A₄` on both attributes, yet
     `0 = C₁ < C₃ < C₂ < C₄ = 1` (`A₄ ≻ A₂ ≻ A₃ ≻ A₁`).
   - **Example 7** (`liExm2Matrix`, `liExm2_chain`, `liExm2_weighted_eq_exm1`,
     `liExm2_closeness_inversion`, `liTopsis_not_monotone_real_weights`):
     with normalized positive real weights `ω = (1/2, 1/2)`, `IFV.smul` maps `liExm2Matrix`
     identically to `exm1Matrix`, showing monotonicity still fails for normalized real weights.
2. **Chen et al.'s (2016a) IF TOPSIS method** (`chenIdealPos`, `chenIdealNeg`, `chenEntrySim`,
   `chenSimPos`, `chenSimNeg`, `chenWeightedSimPos`, `chenWeightedSimNeg`, `chenCloseness`):
   - **Example 8** (`chenExm3Matrix`, `chenExm3_xy_order`, `chenExm3_ideals`, `chenExm3_simPos`,
     `chenExm3_simNeg`, `chenExm3_weightedSim`, `chenExm3_closeness`,
     `chenTopsis_not_monotone_leXY`):
     with benefit attributes and weights `(1/2, 1/2)`, `A₁ ≤_XY A₃ ≤_XY A₂ ≤_XY A₄`, yet
     `T(A₁) = 0 < T(A₂) = 0.615 < T(A₃) = 0.64 < T(A₄) = 1` (`A₄ ≻ A₃ ≻ A₂ ≻ A₁`).

## Source correspondence

All references correspond to `TFS-2022-0555R2.tex`
(`arXiv:2206.02567v1`, Section 5, lines 928–1316):

- Section 5.1, Steps 1–8 (lines 936–980): `liWeightedMatrixIFV`, `liWeightedMatrixReal`,
  `liIdealPos`, `liIdealNeg`, `liDistPos`, `liDistNeg`, `liCloseness`.
- Section 5.1, Example 6 (`\label{Exm-1}`), Tables `Tab-2a` and `Tab-2b` (lines 982–1079):
  `exm1Matrix`, `exm1_weighted_eq`, `exm1_ideals`, `exm1_chain`, `exm1_distances`,
  `exm1_closeness_inversion`, `liTopsis_not_monotone_IFV_weights`.
- Section 5.1, Example 7 (`\label{Exm-2}`), Tables `Tab-1c` and `Tab-2d` (lines 1081–1134) and
  Remark 2(1) (lines 1136–1141): `liExm2Matrix`, `liExm2_chain`, `liExm2_weighted_eq_exm1`,
  `liExm2_closeness_inversion`, `liTopsis_not_monotone_real_weights`.
- Section 5.2, Steps 1–8 (lines 1159–1231): `chenIdealPos`, `chenIdealNeg`, `chenEntrySim`,
  `chenSimPos`, `chenSimNeg`, `chenWeightedSimPos`, `chenWeightedSimNeg`, `chenCloseness`.
- Section 5.2, Example 8 (`\label{Exm-3}`), Table `Tab-2e` (lines 1233–1311): `chenExm3Matrix`,
  `chenExm3_xy_order`, `chenExm3_ideals`, `chenExm3_simPos`, `chenExm3_simNeg`,
  `chenExm3_weightedSim`, `chenExm3_closeness`, `chenTopsis_not_monotone_leXY` (note that line
  1298 prints $S_2^+, S_3^+$ as a typographical slip for the negative weighted scores
  $S_2^- = 0.385, S_3^- = 0.36$, whereas line 1304 uses the true negative scores).
-/

public section

namespace Papers.arxiv_2206_02567

open IntuitionisticFuzzy

/-! ### Li (2014) IF TOPSIS method -/

/-- Weighted IF decision matrix formed with IFV weights via `r̄_{ij} = ω_j ⊗ r_{ij}`. -/
def liWeightedMatrixIFV {α ι : Type*} (R : α → ι → IFV) (ω : ι → IFV) (i : α) (j : ι) : IFV :=
  (ω j).otimes (R i j)

/-- Evaluation of `liWeightedMatrixIFV`. -/
@[simp, grind =] lemma liWeightedMatrixIFV_apply {α ι : Type*} (R : α → ι → IFV) (ω : ι → IFV)
    (i : α) (j : ι) : liWeightedMatrixIFV R ω i j = (ω j).otimes (R i j) := by rfl

/-- Weighted IF decision matrix formed with positive real weights via `r̄_{ij} = ω_j · r_{ij}`. -/
noncomputable def liWeightedMatrixReal {α ι : Type*} (R : α → ι → IFV) (ω : ι → ℝ)
    (hω : ∀ j, 0 < ω j) (i : α) (j : ι) : IFV :=
  IFV.smul (ω j) (hω j) (R i j)

/-- Evaluation of `liWeightedMatrixReal`. -/
@[simp, grind =] lemma liWeightedMatrixReal_apply {α ι : Type*} (R : α → ι → IFV) (ω : ι → ℝ)
    (hω : ∀ j, 0 < ω j) (i : α) (j : ι) :
    liWeightedMatrixReal R ω hω i j = IFV.smul (ω j) (hω j) (R i j) := by rfl

/-- Positive ideal point `A⁺` in Li's IF TOPSIS method: `(max_i μ_{ij}, min_i ν_{ij})`. -/
noncomputable def liIdealPos {α ι : Type*} [Fintype α] [Nonempty α]
    (Rbar : α → ι → IFV) (j : ι) : IFV where
  mem := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Rbar i j).mem)
  nonMem := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (Rbar i j).nonMem)
  mem_nonneg := by
    obtain ⟨i₀⟩ := ‹Nonempty α›
    exact le_trans (Rbar i₀ j).mem_nonneg
      (Finset.le_sup' (f := fun i ↦ (Rbar i j).mem) (Finset.mem_univ i₀))
  nonMem_nonneg :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (Rbar i j).nonMem_nonneg
  mem_add_nonMem_le_one := by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ (Rbar i j).mem)
    rw [hi₀]
    have hinf := Finset.inf'_le (f := fun i ↦ (Rbar i j).nonMem) (Finset.mem_univ i₀)
    linarith [(Rbar i₀ j).mem_add_nonMem_le_one]

/-- Membership degree of `liIdealPos Rbar j`. -/
@[simp, grind =] lemma liIdealPos_mem {α ι : Type*} [Fintype α] [Nonempty α]
    (Rbar : α → ι → IFV) (j : ι) :
    (liIdealPos Rbar j).mem = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Rbar i j).mem) := by
  rfl

/-- Non-membership degree of `liIdealPos Rbar j`. -/
@[simp, grind =] lemma liIdealPos_nonMem {α ι : Type*} [Fintype α] [Nonempty α]
    (Rbar : α → ι → IFV) (j : ι) :
    (liIdealPos Rbar j).nonMem =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (Rbar i j).nonMem) := by rfl

/-- Negative ideal point `A⁻` in Li's IF TOPSIS method: `(min_i μ_{ij}, max_i ν_{ij})`. -/
noncomputable def liIdealNeg {α ι : Type*} [Fintype α] [Nonempty α]
    (Rbar : α → ι → IFV) (j : ι) : IFV where
  mem := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (Rbar i j).mem)
  nonMem := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Rbar i j).nonMem)
  mem_nonneg :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (Rbar i j).mem_nonneg
  nonMem_nonneg := by
    obtain ⟨i₀⟩ := ‹Nonempty α›
    exact le_trans (Rbar i₀ j).nonMem_nonneg
      (Finset.le_sup' (f := fun i ↦ (Rbar i j).nonMem) (Finset.mem_univ i₀))
  mem_add_nonMem_le_one := by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ (Rbar i j).nonMem)
    rw [hi₀]
    have hinf := Finset.inf'_le (f := fun i ↦ (Rbar i j).mem) (Finset.mem_univ i₀)
    linarith [(Rbar i₀ j).mem_add_nonMem_le_one]

/-- Membership degree of `liIdealNeg Rbar j`. -/
@[simp, grind =] lemma liIdealNeg_mem {α ι : Type*} [Fintype α] [Nonempty α]
    (Rbar : α → ι → IFV) (j : ι) :
    (liIdealNeg Rbar j).mem = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (Rbar i j).mem) := by
  rfl

/-- Non-membership degree of `liIdealNeg Rbar j`. -/
@[simp, grind =] lemma liIdealNeg_nonMem {α ι : Type*} [Fintype α] [Nonempty α]
    (Rbar : α → ι → IFV) (j : ι) :
    (liIdealNeg Rbar j).nonMem =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Rbar i j).nonMem) := by rfl

/-- Every alternative entry is bounded above by `liIdealPos` in Atanassov's partial order. -/
theorem le_liIdealPos {α ι : Type*} [Fintype α] [Nonempty α]
    (Rbar : α → ι → IFV) (i : α) (j : ι) : Rbar i j ≤ liIdealPos Rbar j := by
  rw [IFV.le_iff, liIdealPos_mem, liIdealPos_nonMem]
  exact ⟨Finset.le_sup' (f := fun k ↦ (Rbar k j).mem) (Finset.mem_univ i),
    Finset.inf'_le (f := fun k ↦ (Rbar k j).nonMem) (Finset.mem_univ i)⟩

/-- `liIdealPos` is the least upper bound of column `j` in Atanassov's partial order. -/
theorem liIdealPos_le {α ι : Type*} [Fintype α] [Nonempty α]
    {Rbar : α → ι → IFV} {j : ι} {v : IFV} (hv : ∀ i, Rbar i j ≤ v) : liIdealPos Rbar j ≤ v := by
  rw [IFV.le_iff, liIdealPos_mem, liIdealPos_nonMem]
  exact ⟨Finset.sup'_le _ _ fun i _ ↦ (hv i).1, Finset.le_inf' _ _ fun i _ ↦ (hv i).2⟩

/-- `liIdealPos Rbar j` coincides with the lattice supremum `⨆ i, Rbar i j` in `IFV`. -/
theorem liIdealPos_eq_iSup {α ι : Type*} [Fintype α] [Nonempty α]
    (Rbar : α → ι → IFV) (j : ι) : liIdealPos Rbar j = ⨆ i, Rbar i j :=
  le_antisymm (liIdealPos_le fun i ↦ le_iSup (fun k ↦ Rbar k j) i)
    (iSup_le fun i ↦ le_liIdealPos Rbar i j)

/-- Every alternative entry is bounded below by `liIdealNeg` in Atanassov's partial order. -/
theorem liIdealNeg_le {α ι : Type*} [Fintype α] [Nonempty α]
    (Rbar : α → ι → IFV) (i : α) (j : ι) : liIdealNeg Rbar j ≤ Rbar i j := by
  rw [IFV.le_iff, liIdealNeg_mem, liIdealNeg_nonMem]
  exact ⟨Finset.inf'_le (f := fun k ↦ (Rbar k j).mem) (Finset.mem_univ i),
    Finset.le_sup' (f := fun k ↦ (Rbar k j).nonMem) (Finset.mem_univ i)⟩

/-- `liIdealNeg` is the greatest lower bound of column `j` in Atanassov's partial order. -/
theorem le_liIdealNeg {α ι : Type*} [Fintype α] [Nonempty α]
    {Rbar : α → ι → IFV} {j : ι} {v : IFV} (hv : ∀ i, v ≤ Rbar i j) : v ≤ liIdealNeg Rbar j := by
  rw [IFV.le_iff, liIdealNeg_mem, liIdealNeg_nonMem]
  exact ⟨Finset.le_inf' _ _ fun i _ ↦ (hv i).1, Finset.sup'_le _ _ fun i _ ↦ (hv i).2⟩

/-- `liIdealNeg Rbar j` coincides with the lattice infimum `⨅ i, Rbar i j` in `IFV`. -/
theorem liIdealNeg_eq_iInf {α ι : Type*} [Fintype α] [Nonempty α]
    (Rbar : α → ι → IFV) (j : ι) : liIdealNeg Rbar j = ⨅ i, Rbar i j :=
  le_antisymm (le_iInf fun i ↦ liIdealNeg_le Rbar i j)
    (le_liIdealNeg fun i ↦ iInf_le (fun k ↦ Rbar k j) i)

/-- If some alternative attains `⊤ = ⟨1, 0⟩` at attribute `j`, then `liIdealPos Rbar j = ⊤`. -/
theorem liIdealPos_eq_top_of_exists {α ι : Type*} [Fintype α] [Nonempty α]
    {Rbar : α → ι → IFV} {j : ι} (h : ∃ i, Rbar i j = ⊤) : liIdealPos Rbar j = ⊤ :=
  let ⟨i, hi⟩ := h; le_antisymm le_top (hi ▸ le_liIdealPos Rbar i j)

/-- If some alternative attains `⊥ = ⟨0, 1⟩` at attribute `j`, then `liIdealNeg Rbar j = ⊥`. -/
theorem liIdealNeg_eq_bot_of_exists {α ι : Type*} [Fintype α] [Nonempty α]
    {Rbar : α → ι → IFV} {j : ι} (h : ∃ i, Rbar i j = ⊥) : liIdealNeg Rbar j = ⊥ :=
  let ⟨i, hi⟩ := h; le_antisymm (hi ▸ liIdealNeg_le Rbar i j) bot_le

/-- Normalized Euclidean distance from alternative `i` to `liIdealPos Rbar`. -/
noncomputable def liDistPos {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (Rbar : α → ι → IFV) (i : α) : ℝ :=
  normEuclideanDist (IFV.toAIFS (Rbar i)) (IFV.toAIFS (liIdealPos Rbar))

/-- Evaluation of `liDistPos`. -/
@[simp, grind =] lemma liDistPos_apply {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (Rbar : α → ι → IFV) (i : α) :
    liDistPos Rbar i =
      normEuclideanDist (IFV.toAIFS (Rbar i)) (IFV.toAIFS (liIdealPos Rbar)) := by rfl

/-- Normalized Euclidean distance from alternative `i` to `liIdealNeg Rbar`. -/
noncomputable def liDistNeg {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (Rbar : α → ι → IFV) (i : α) : ℝ :=
  normEuclideanDist (IFV.toAIFS (Rbar i)) (IFV.toAIFS (liIdealNeg Rbar))

/-- Evaluation of `liDistNeg`. -/
@[simp, grind =] lemma liDistNeg_apply {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (Rbar : α → ι → IFV) (i : α) :
    liDistNeg Rbar i =
      normEuclideanDist (IFV.toAIFS (Rbar i)) (IFV.toAIFS (liIdealNeg Rbar)) := by rfl

/-- Relative closeness degree `d_Eu(A_i, A⁻) / (d_Eu(A_i, A⁺) + d_Eu(A_i, A⁻))` in Li's method. -/
noncomputable def liCloseness {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (Rbar : α → ι → IFV) (i : α) : ℝ :=
  liDistNeg Rbar i / (liDistPos Rbar i + liDistNeg Rbar i)

/-- Evaluation of `liCloseness`. -/
@[simp, grind =] lemma liCloseness_apply {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (Rbar : α → ι → IFV) (i : α) :
    liCloseness Rbar i = liDistNeg Rbar i / (liDistPos Rbar i + liDistNeg Rbar i) := by rfl

/-- `liCloseness` always lies in `[0, 1]`. -/
theorem liCloseness_mem_Icc {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (Rbar : α → ι → IFV) (i : α) : liCloseness Rbar i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [liCloseness_apply]
  have hp : 0 ≤ liDistPos Rbar i := normEuclideanDist_nonneg _ _
  have hn : 0 ≤ liDistNeg Rbar i := normEuclideanDist_nonneg _ _
  refine ⟨div_nonneg hn (add_nonneg hp hn), ?_⟩
  rcases eq_or_lt_of_le (add_nonneg hp hn) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (by linarith)

/-! ### Counterexample to Atanassov monotonicity for Li's method with IFV weights -/

private lemma normEuclideanDist_toAIFS_const {ι : Type*} [Fintype ι] [Nonempty ι] (a b : IFV) :
    normEuclideanDist (IFV.toAIFS (fun _ : ι ↦ a)) (IFV.toAIFS (fun _ : ι ↦ b)) =
      Real.sqrt (((a.mem - b.mem) ^ 2 + (a.nonMem - b.nonMem) ^ 2 +
        (a.hesitancy - b.hesitancy) ^ 2) / 2) := by
  rw [normEuclideanDist_apply]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  congr 1
  simp only [AIFS.hesitancy_apply, IFV.mem_toAIFS, IFV.nonMem_toAIFS, sq_abs,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, IFV.hesitancy_apply]
  have hring :
      (1 - (a.mem + a.nonMem) - (1 - (b.mem + b.nonMem))) ^ 2 =
        (1 - a.mem - a.nonMem - (1 - b.mem - b.nonMem)) ^ 2 := by ring
  rw [hring]
  field_simp [hcard]

/-- Four-alternative, two-attribute IF decision matrix for the IFV-weight counterexample against
Li's TOPSIS method: rows `⟨0, 1⟩`, `⟨9/10, 1/100⟩`, `⟨901/1000, 7/1000⟩`, and `⟨1, 0⟩`. -/
noncomputable def exm1Matrix (i : Fin 4) (_ : Fin 2) : IFV :=
  match i with
  | ⟨0, _⟩ => ⊥
  | ⟨1, _⟩ => ⟨9 / 10, 1 / 100, by norm_num, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨901 / 1000, 7 / 1000, by norm_num, by norm_num, by norm_num⟩
  | ⟨3, _⟩ => ⊤

/-- Row `0` of `exm1Matrix` is `⊥ = ⟨0, 1⟩`. -/
@[simp, grind =] lemma exm1Matrix_zero (j : Fin 2) : exm1Matrix 0 j = ⊥ := by rfl

/-- Membership degree of row `1` of `exm1Matrix`. -/
@[simp, grind =] lemma exm1Matrix_one_mem (j : Fin 2) : (exm1Matrix 1 j).mem = 9 / 10 := by rfl

/-- Non-membership degree of row `1` of `exm1Matrix`. -/
@[simp, grind =] lemma exm1Matrix_one_nonMem (j : Fin 2) :
    (exm1Matrix 1 j).nonMem = 1 / 100 := by rfl

/-- Membership degree of row `2` of `exm1Matrix`. -/
@[simp, grind =] lemma exm1Matrix_two_mem (j : Fin 2) :
    (exm1Matrix 2 j).mem = 901 / 1000 := by rfl

/-- Non-membership degree of row `2` of `exm1Matrix`. -/
@[simp, grind =] lemma exm1Matrix_two_nonMem (j : Fin 2) :
    (exm1Matrix 2 j).nonMem = 7 / 1000 := by rfl

/-- Row `3` of `exm1Matrix` is `⊤ = ⟨1, 0⟩`. -/
@[simp, grind =] lemma exm1Matrix_three (j : Fin 2) : exm1Matrix 3 j = ⊤ := by rfl

private lemma exm1Matrix_const_row (i : Fin 4) : exm1Matrix i = fun _ ↦ exm1Matrix i 0 := by
  funext j; fin_cases i <;> rfl

/-- Weighting `exm1Matrix` by the IFV weight vector `(⊤, ⊤)` leaves the matrix unchanged. -/
theorem exm1_weighted_eq : liWeightedMatrixIFV exm1Matrix (fun _ ↦ ⊤) = exm1Matrix := by
  funext i j; rw [liWeightedMatrixIFV_apply, IFV.top_otimes]

/-- The positive and negative ideal points of `exm1Matrix` are `(⊤, ⊤)` and `(⊥, ⊥)`. -/
theorem exm1_ideals :
    liIdealPos exm1Matrix = (fun _ ↦ ⊤) ∧ liIdealNeg exm1Matrix = (fun _ ↦ ⊥) :=
  ⟨funext fun j ↦ liIdealPos_eq_top_of_exists ⟨3, exm1Matrix_three j⟩,
    funext fun j ↦ liIdealNeg_eq_bot_of_exists ⟨0, exm1Matrix_zero j⟩⟩

/-- On every attribute, the four rows of `exm1Matrix` form an ascending chain under Atanassov's
partial order `≤`. -/
theorem exm1_chain :
    ∀ j : Fin 2,
      exm1Matrix 0 j ≤ exm1Matrix 1 j ∧
      exm1Matrix 1 j ≤ exm1Matrix 2 j ∧
      exm1Matrix 2 j ≤ exm1Matrix 3 j := fun j ↦
  ⟨by rw [exm1Matrix_zero]; exact bot_le,
    by rw [IFV.le_iff]; simp only [exm1Matrix_one_mem, exm1Matrix_one_nonMem,
      exm1Matrix_two_mem, exm1Matrix_two_nonMem]; norm_num,
    by rw [exm1Matrix_three]; exact le_top⟩

/-- Exact Euclidean distances from each alternative of `exm1Matrix` to the ideal points. -/
theorem exm1_distances :
    liDistPos exm1Matrix 0 = 1 ∧ liDistNeg exm1Matrix 0 = 0 ∧
    liDistPos exm1Matrix 1 = Real.sqrt (91 / 10000) ∧
    liDistNeg exm1Matrix 1 = Real.sqrt (8991 / 10000) ∧
    liDistPos exm1Matrix 2 = Real.sqrt (9157 / 1000000) ∧
    liDistNeg exm1Matrix 2 = Real.sqrt (903157 / 1000000) ∧
    liDistPos exm1Matrix 3 = 0 ∧ liDistNeg exm1Matrix 3 = 1 := by
  obtain ⟨hpos, hneg⟩ := exm1_ideals
  have hdp (i : Fin 4) : liDistPos exm1Matrix i = Real.sqrt
      ((((exm1Matrix i 0).mem - 1) ^ 2 + ((exm1Matrix i 0).nonMem - 0) ^ 2 +
        ((exm1Matrix i 0).hesitancy - 0) ^ 2) / 2) := by
    rw [liDistPos_apply, hpos, exm1Matrix_const_row i, normEuclideanDist_toAIFS_const]
    simp [IFV.hesitancy_apply]
  have hdn (i : Fin 4) : liDistNeg exm1Matrix i = Real.sqrt
      ((((exm1Matrix i 0).mem - 0) ^ 2 + ((exm1Matrix i 0).nonMem - 1) ^ 2 +
        ((exm1Matrix i 0).hesitancy - 0) ^ 2) / 2) := by
    rw [liDistNeg_apply, hneg, exm1Matrix_const_row i, normEuclideanDist_toAIFS_const]
    simp [IFV.hesitancy_apply]
  refine ⟨by rw [hdp 0]; simp [IFV.hesitancy_apply], by rw [hdn 0]; simp [IFV.hesitancy_apply],
    by rw [hdp 1]; congr 1; simp [IFV.hesitancy_apply]; norm_num,
    by rw [hdn 1]; congr 1; simp [IFV.hesitancy_apply]; norm_num,
    by rw [hdp 2]; congr 1; simp [IFV.hesitancy_apply]; norm_num,
    by rw [hdn 2]; congr 1; simp [IFV.hesitancy_apply]; norm_num,
    by rw [hdp 3]; simp [IFV.hesitancy_apply], by rw [hdn 3]; simp [IFV.hesitancy_apply]⟩

/-- Relative closeness inversion on `exm1Matrix`: `C₀ = 0`, `C₃ = 1`, and `0 < C₂ < C₁ < 1`,
yielding `A₄ ≻ A₂ ≻ A₃ ≻ A₁` despite `A₁ ≤ A₂ ≤ A₃ ≤ A₄`. -/
theorem exm1_closeness_inversion :
    liCloseness exm1Matrix 0 = 0 ∧
    liCloseness exm1Matrix 3 = 1 ∧
    0 < liCloseness exm1Matrix 2 ∧
    liCloseness exm1Matrix 2 < liCloseness exm1Matrix 1 ∧
    liCloseness exm1Matrix 1 < 1 := by
  obtain ⟨hp0, hn0, hp1, hn1, hp2, hn2, hp3, hn3⟩ := exm1_distances
  have ha : 0 < Real.sqrt (91 / 10000 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hb : 0 < Real.sqrt (8991 / 10000 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hc : 0 < Real.sqrt (9157 / 1000000 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hd : 0 < Real.sqrt (903157 / 1000000 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by rw [liCloseness_apply, hp0, hn0]; norm_num,
    by rw [liCloseness_apply, hp3, hn3]; norm_num,
    by rw [liCloseness_apply, hp2, hn2]; exact div_pos hd (add_pos hc hd), ?_,
    by rw [liCloseness_apply, hp1, hn1, div_lt_one (add_pos ha hb)]; linarith⟩
  rw [liCloseness_apply, liCloseness_apply, hp1, hn1, hp2, hn2,
    div_lt_div_iff₀ (add_pos hc hd) (add_pos ha hb)]
  have hsq :
      (Real.sqrt (903157 / 1000000 : ℝ) * Real.sqrt (91 / 10000 : ℝ)) ^ 2 <
      (Real.sqrt (8991 / 10000 : ℝ) * Real.sqrt (9157 / 1000000 : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hcross := lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hb.le hc.le) hsq
  linarith

/-- Li's IF TOPSIS method with IFV weights is not monotone under Atanassov's partial order `≤`. -/
theorem liTopsis_not_monotone_IFV_weights :
    ¬ ∀ (R : Fin 4 → Fin 2 → IFV) (ω : Fin 2 → IFV) (i₁ i₂ : Fin 4),
      (∀ j, R i₁ j ≤ R i₂ j) →
      liCloseness (liWeightedMatrixIFV R ω) i₁ ≤ liCloseness (liWeightedMatrixIFV R ω) i₂ := by
  intro hmono
  have hle := hmono exm1Matrix (fun _ ↦ ⊤) 1 2 (fun j ↦ (exm1_chain j).2.1)
  rw [exm1_weighted_eq] at hle
  exact not_lt_of_ge hle exm1_closeness_inversion.2.2.2.1

/-! ### Counterexample to Atanassov monotonicity for Li's method with normalized real weights -/

private lemma rpow_half_eq_of_sq {x y : ℝ} (hy : 0 ≤ y) (hsq : y ^ 2 = x) :
    x ^ (1 / 2 : ℝ) = y := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_eq_sq (by nlinarith) hy]
  exact hsq.symm

/-- Four-alternative, two-attribute IF decision matrix for the real-weight counterexample against
Li's TOPSIS method: rows `⟨0, 1⟩`, `⟨99/100, 1/10000⟩`, `⟨990199/1000000, 49/1000000⟩`, and
`⟨1, 0⟩`. -/
noncomputable def liExm2Matrix (i : Fin 4) (_ : Fin 2) : IFV :=
  match i with
  | ⟨0, _⟩ => ⊥
  | ⟨1, _⟩ => ⟨99 / 100, 1 / 10000, by norm_num, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨990199 / 1000000, 49 / 1000000, by norm_num, by norm_num, by norm_num⟩
  | ⟨3, _⟩ => ⊤

/-- Row `0` of `liExm2Matrix` is `⊥ = ⟨0, 1⟩`. -/
@[simp, grind =] lemma liExm2Matrix_zero (j : Fin 2) : liExm2Matrix 0 j = ⊥ := by rfl

/-- Membership degree of row `1` of `liExm2Matrix`. -/
@[simp, grind =] lemma liExm2Matrix_one_mem (j : Fin 2) :
    (liExm2Matrix 1 j).mem = 99 / 100 := by rfl

/-- Non-membership degree of row `1` of `liExm2Matrix`. -/
@[simp, grind =] lemma liExm2Matrix_one_nonMem (j : Fin 2) :
    (liExm2Matrix 1 j).nonMem = 1 / 10000 := by rfl

/-- Membership degree of row `2` of `liExm2Matrix`. -/
@[simp, grind =] lemma liExm2Matrix_two_mem (j : Fin 2) :
    (liExm2Matrix 2 j).mem = 990199 / 1000000 := by rfl

/-- Non-membership degree of row `2` of `liExm2Matrix`. -/
@[simp, grind =] lemma liExm2Matrix_two_nonMem (j : Fin 2) :
    (liExm2Matrix 2 j).nonMem = 49 / 1000000 := by rfl

/-- Row `3` of `liExm2Matrix` is `⊤ = ⟨1, 0⟩`. -/
@[simp, grind =] lemma liExm2Matrix_three (j : Fin 2) : liExm2Matrix 3 j = ⊤ := by rfl

/-- On every attribute, the four rows of `liExm2Matrix` form an ascending chain under `≤`. -/
theorem liExm2_chain :
    ∀ j : Fin 2,
      liExm2Matrix 0 j ≤ liExm2Matrix 1 j ∧
      liExm2Matrix 1 j ≤ liExm2Matrix 2 j ∧
      liExm2Matrix 2 j ≤ liExm2Matrix 3 j := fun j ↦
  ⟨by rw [liExm2Matrix_zero]; exact bot_le,
    by rw [IFV.le_iff]; simp only [liExm2Matrix_one_mem, liExm2Matrix_one_nonMem,
      liExm2Matrix_two_mem, liExm2Matrix_two_nonMem]; norm_num,
    by rw [liExm2Matrix_three]; exact le_top⟩

/-- Weighting `liExm2Matrix` by the normalized real weight vector `(1/2, 1/2)` recovers
`exm1Matrix` identically. -/
theorem liExm2_weighted_eq_exm1 :
    liWeightedMatrixReal liExm2Matrix (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) = exm1Matrix := by
  funext i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · ext <;> simp [liWeightedMatrixReal_apply]
  · ext
    · simp only [liWeightedMatrixReal_apply, IFV.mem_smul, liExm2Matrix_one_mem,
        exm1Matrix_one_mem]
      have h : (1 - (99 / 100 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 10 :=
        rpow_half_eq_of_sq (by norm_num) (by norm_num)
      linarith
    · simp only [liWeightedMatrixReal_apply, IFV.nonMem_smul, liExm2Matrix_one_nonMem,
        exm1Matrix_one_nonMem]
      exact rpow_half_eq_of_sq (by norm_num) (by norm_num)
  · ext
    · simp only [liWeightedMatrixReal_apply, IFV.mem_smul, liExm2Matrix_two_mem,
        exm1Matrix_two_mem]
      have h : (1 - (990199 / 1000000 : ℝ)) ^ (1 / 2 : ℝ) = 99 / 1000 :=
        rpow_half_eq_of_sq (by norm_num) (by norm_num)
      linarith
    · simp only [liWeightedMatrixReal_apply, IFV.nonMem_smul, liExm2Matrix_two_nonMem,
        exm1Matrix_two_nonMem]
      exact rpow_half_eq_of_sq (by norm_num) (by norm_num)
  · ext <;> simp [liWeightedMatrixReal_apply]

/-- Relative closeness inversion on `liExm2Matrix` with normalized positive real weights
`(1/2, 1/2)`. -/
theorem liExm2_closeness_inversion :
    let Rbar := liWeightedMatrixReal liExm2Matrix (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)
    liCloseness Rbar 0 = 0 ∧
    liCloseness Rbar 3 = 1 ∧
    0 < liCloseness Rbar 2 ∧
    liCloseness Rbar 2 < liCloseness Rbar 1 ∧
    liCloseness Rbar 1 < 1 := by
  dsimp only
  rw [liExm2_weighted_eq_exm1]
  exact exm1_closeness_inversion

/-- Li's IF TOPSIS method fails Atanassov monotonicity even when restricted to normalized positive
real weight vectors (`0 < ω j ≤ 1`, `∑ j, ω j = 1`). -/
theorem liTopsis_not_monotone_real_weights :
    ¬ ∀ (R : Fin 4 → Fin 2 → IFV) (ω : Fin 2 → ℝ) (hω : ∀ j, 0 < ω j),
      (∀ j, ω j ≤ 1) → (∑ j, ω j = 1) →
      ∀ (i₁ i₂ : Fin 4), (∀ j, R i₁ j ≤ R i₂ j) →
        liCloseness (liWeightedMatrixReal R ω hω) i₁ ≤
          liCloseness (liWeightedMatrixReal R ω hω) i₂ := by
  intro hmono
  have hle := hmono liExm2Matrix (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (by simp) 1 2 (fun j ↦ (liExm2_chain j).2.1)
  rw [liExm2_weighted_eq_exm1] at hle
  exact not_lt_of_ge hle exm1_closeness_inversion.2.2.2.1

/-! ### Chen et al. (2016a) IF TOPSIS method -/

/-- Positive ideal point in Chen et al.'s IF TOPSIS method: `liIdealPos` on benefit attributes
(`isBenefit j = true`) and `liIdealNeg` on cost attributes (`isBenefit j = false`). -/
noncomputable def chenIdealPos {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (isBenefit : ι → Bool) (j : ι) : IFV :=
  if isBenefit j then liIdealPos R j else liIdealNeg R j

/-- Evaluation of `chenIdealPos`. -/
@[simp, grind =] lemma chenIdealPos_apply {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (isBenefit : ι → Bool) (j : ι) :
    chenIdealPos R isBenefit j = if isBenefit j then liIdealPos R j else liIdealNeg R j := by rfl

/-- Negative ideal point in Chen et al.'s IF TOPSIS method: `liIdealNeg` on benefit attributes
(`isBenefit j = true`) and `liIdealPos` on cost attributes (`isBenefit j = false`). -/
noncomputable def chenIdealNeg {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (isBenefit : ι → Bool) (j : ι) : IFV :=
  if isBenefit j then liIdealNeg R j else liIdealPos R j

/-- Evaluation of `chenIdealNeg`. -/
@[simp, grind =] lemma chenIdealNeg_apply {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (isBenefit : ι → Bool) (j : ι) :
    chenIdealNeg R isBenefit j = if isBenefit j then liIdealNeg R j else liIdealPos R j := by rfl

/-- Entrywise IFV similarity degree used by Chen et al.'s TOPSIS method:
`1 - |2 (μ_b - μ_a) - (ν_b - ν_a)| / 3 * (1 - (π_b + π_a) / 2)
   - |2 (ν_b - ν_a) - (μ_b - μ_a)| / 3 * ((π_b + π_a) / 2)`. -/
noncomputable def chenEntrySim (a b : IFV) : ℝ :=
  1 - |2 * (b.mem - a.mem) - (b.nonMem - a.nonMem)| / 3 * (1 - (b.hesitancy + a.hesitancy) / 2) -
    |2 * (b.nonMem - a.nonMem) - (b.mem - a.mem)| / 3 * ((b.hesitancy + a.hesitancy) / 2)

/-- Evaluation of `chenEntrySim`. -/
@[simp, grind =] lemma chenEntrySim_apply (a b : IFV) :
    chenEntrySim a b =
      1 - |2 * (b.mem - a.mem) - (b.nonMem - a.nonMem)| / 3 *
          (1 - (b.hesitancy + a.hesitancy) / 2) -
        |2 * (b.nonMem - a.nonMem) - (b.mem - a.mem)| / 3 *
          ((b.hesitancy + a.hesitancy) / 2) := by rfl

/-- `chenEntrySim` equals `1` on identical IFVs. -/
theorem chenEntrySim_self (a : IFV) : chenEntrySim a a = 1 := by
  simp [chenEntrySim_apply]

/-- `chenEntrySim` is symmetric. -/
theorem chenEntrySim_symm (a b : IFV) : chenEntrySim a b = chenEntrySim b a := by
  simp only [chenEntrySim_apply, add_comm b.hesitancy a.hesitancy]
  have h1 : |2 * (b.mem - a.mem) - (b.nonMem - a.nonMem)| =
      |2 * (a.mem - b.mem) - (a.nonMem - b.nonMem)| := by rw [← abs_neg]; congr 1; ring
  have h2 : |2 * (b.nonMem - a.nonMem) - (b.mem - a.mem)| =
      |2 * (a.nonMem - b.nonMem) - (a.mem - b.mem)| := by rw [← abs_neg]; congr 1; ring
  rw [h1, h2]

/-- Positive similarity matrix entry `g⁺_{ij}` in Chen et al.'s TOPSIS method. -/
noncomputable def chenSimPos {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (isBenefit : ι → Bool) (i : α) (j : ι) : ℝ :=
  chenEntrySim (R i j) (chenIdealPos R isBenefit j)

/-- Evaluation of `chenSimPos`. -/
@[simp, grind =] lemma chenSimPos_apply {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (isBenefit : ι → Bool) (i : α) (j : ι) :
    chenSimPos R isBenefit i j = chenEntrySim (R i j) (chenIdealPos R isBenefit j) := by rfl

/-- Negative similarity matrix entry `g⁻_{ij}` in Chen et al.'s TOPSIS method. -/
noncomputable def chenSimNeg {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (isBenefit : ι → Bool) (i : α) (j : ι) : ℝ :=
  chenEntrySim (R i j) (chenIdealNeg R isBenefit j)

/-- Evaluation of `chenSimNeg`. -/
@[simp, grind =] lemma chenSimNeg_apply {α ι : Type*} [Fintype α] [Nonempty α]
    (R : α → ι → IFV) (isBenefit : ι → Bool) (i : α) (j : ι) :
    chenSimNeg R isBenefit i j = chenEntrySim (R i j) (chenIdealNeg R isBenefit j) := by rfl

/-- Weighted positive similarity score `S⁺_i = ∑ j, w_j g⁺_{ij}` in Chen et al.'s method. -/
noncomputable def chenWeightedSimPos {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (R : α → ι → IFV) (isBenefit : ι → Bool) (w : ι → ℝ) (i : α) : ℝ :=
  ∑ j : ι, w j * chenSimPos R isBenefit i j

/-- Evaluation of `chenWeightedSimPos`. -/
@[simp, grind =] lemma chenWeightedSimPos_apply {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (R : α → ι → IFV) (isBenefit : ι → Bool) (w : ι → ℝ) (i : α) :
    chenWeightedSimPos R isBenefit w i = ∑ j : ι, w j * chenSimPos R isBenefit i j := by rfl

/-- Weighted negative similarity score `S⁻_i = ∑ j, w_j g⁻_{ij}` in Chen et al.'s method. -/
noncomputable def chenWeightedSimNeg {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (R : α → ι → IFV) (isBenefit : ι → Bool) (w : ι → ℝ) (i : α) : ℝ :=
  ∑ j : ι, w j * chenSimNeg R isBenefit i j

/-- Evaluation of `chenWeightedSimNeg`. -/
@[simp, grind =] lemma chenWeightedSimNeg_apply {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (R : α → ι → IFV) (isBenefit : ι → Bool) (w : ι → ℝ) (i : α) :
    chenWeightedSimNeg R isBenefit w i = ∑ j : ι, w j * chenSimNeg R isBenefit i j := by rfl

/-- Relative degree of closeness `T(A_i) = S⁺_i / (S⁺_i + S⁻_i)` in Chen et al.'s method. -/
noncomputable def chenCloseness {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (R : α → ι → IFV) (isBenefit : ι → Bool) (w : ι → ℝ) (i : α) : ℝ :=
  chenWeightedSimPos R isBenefit w i /
    (chenWeightedSimPos R isBenefit w i + chenWeightedSimNeg R isBenefit w i)

/-- Evaluation of `chenCloseness`. -/
@[simp, grind =] lemma chenCloseness_apply {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (R : α → ι → IFV) (isBenefit : ι → Bool) (w : ι → ℝ) (i : α) :
    chenCloseness R isBenefit w i =
      chenWeightedSimPos R isBenefit w i /
        (chenWeightedSimPos R isBenefit w i + chenWeightedSimNeg R isBenefit w i) := by rfl

/-! ### Counterexample to `leXY` monotonicity for Chen et al.'s method -/

/-- Four-alternative, two-attribute IF decision matrix for the counterexample against Chen
et al.'s TOPSIS method: rows `⟨0, 1⟩`, `⟨3/10, 0⟩`, `⟨64/100, 36/100⟩`, and `⟨1, 0⟩`. -/
noncomputable def chenExm3Matrix (i : Fin 4) (_ : Fin 2) : IFV :=
  match i with
  | ⟨0, _⟩ => ⊥
  | ⟨1, _⟩ => ⟨3 / 10, 0, by norm_num, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨64 / 100, 36 / 100, by norm_num, by norm_num, by norm_num⟩
  | ⟨3, _⟩ => ⊤

/-- Row `0` of `chenExm3Matrix` is `⊥ = ⟨0, 1⟩`. -/
@[simp, grind =] lemma chenExm3Matrix_zero (j : Fin 2) : chenExm3Matrix 0 j = ⊥ := by rfl

/-- Membership degree of row `1` of `chenExm3Matrix`. -/
@[simp, grind =] lemma chenExm3Matrix_one_mem (j : Fin 2) :
    (chenExm3Matrix 1 j).mem = 3 / 10 := by rfl

/-- Non-membership degree of row `1` of `chenExm3Matrix`. -/
@[simp, grind =] lemma chenExm3Matrix_one_nonMem (j : Fin 2) :
    (chenExm3Matrix 1 j).nonMem = 0 := by rfl

/-- Membership degree of row `2` of `chenExm3Matrix`. -/
@[simp, grind =] lemma chenExm3Matrix_two_mem (j : Fin 2) :
    (chenExm3Matrix 2 j).mem = 64 / 100 := by rfl

/-- Non-membership degree of row `2` of `chenExm3Matrix`. -/
@[simp, grind =] lemma chenExm3Matrix_two_nonMem (j : Fin 2) :
    (chenExm3Matrix 2 j).nonMem = 36 / 100 := by rfl

/-- Row `3` of `chenExm3Matrix` is `⊤ = ⟨1, 0⟩`. -/
@[simp, grind =] lemma chenExm3Matrix_three (j : Fin 2) : chenExm3Matrix 3 j = ⊤ := by rfl

/-- Under Xu–Yager's linear order `leXY`, the rows of `chenExm3Matrix` satisfy
`A₁ ≤_XY A₃ ≤_XY A₂ ≤_XY A₄` on every attribute (since `s(A₃) = 0.28 < 0.30 = s(A₂)`). -/
theorem chenExm3_xy_order :
    ∀ j : Fin 2,
      leXY (chenExm3Matrix 0 j) (chenExm3Matrix 2 j) ∧
      leXY (chenExm3Matrix 2 j) (chenExm3Matrix 1 j) ∧
      leXY (chenExm3Matrix 1 j) (chenExm3Matrix 3 j) := fun j ↦
  ⟨by rw [leXY_iff]; left; simp only [IFV.score_apply, chenExm3Matrix_zero, IFV.bot_mem,
      IFV.bot_nonMem, chenExm3Matrix_two_mem, chenExm3Matrix_two_nonMem]; norm_num,
    by rw [leXY_iff]; left; simp only [IFV.score_apply, chenExm3Matrix_two_mem,
      chenExm3Matrix_two_nonMem, chenExm3Matrix_one_mem, chenExm3Matrix_one_nonMem]; norm_num,
    by rw [leXY_iff]; left; simp only [IFV.score_apply, chenExm3Matrix_one_mem,
      chenExm3Matrix_one_nonMem, chenExm3Matrix_three, IFV.top_mem, IFV.top_nonMem]; norm_num⟩

/-- With benefit attributes, the ideal points of `chenExm3Matrix` are `(⊤, ⊤)` and `(⊥, ⊥)`. -/
theorem chenExm3_ideals :
    chenIdealPos chenExm3Matrix (fun _ ↦ true) = (fun _ ↦ ⊤) ∧
    chenIdealNeg chenExm3Matrix (fun _ ↦ true) = (fun _ ↦ ⊥) := by
  refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
  · simp only [chenIdealPos_apply, ↓reduceIte]
    exact liIdealPos_eq_top_of_exists ⟨3, chenExm3Matrix_three j⟩
  · simp only [chenIdealNeg_apply, ↓reduceIte]
    exact liIdealNeg_eq_bot_of_exists ⟨0, chenExm3Matrix_zero j⟩

/-- Exact entries of the positive similarity matrix `G⁺` on `chenExm3Matrix`. -/
theorem chenExm3_simPos (j : Fin 2) :
    chenSimPos chenExm3Matrix (fun _ ↦ true) 0 j = 0 ∧
    chenSimPos chenExm3Matrix (fun _ ↦ true) 1 j = 615 / 1000 ∧
    chenSimPos chenExm3Matrix (fun _ ↦ true) 2 j = 64 / 100 ∧
    chenSimPos chenExm3Matrix (fun _ ↦ true) 3 j = 1 := by
  have hpos : chenIdealPos chenExm3Matrix (fun _ ↦ true) j = ⊤ := congr_fun chenExm3_ideals.1 j
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [chenSimPos_apply, hpos, chenEntrySim_apply]; simp [IFV.hesitancy_apply]; norm_num
  · rw [chenSimPos_apply, hpos, chenEntrySim_apply]; simp [IFV.hesitancy_apply]; norm_num
  · rw [chenSimPos_apply, hpos, chenEntrySim_apply]; simp [IFV.hesitancy_apply]; norm_num
  · rw [chenSimPos_apply, hpos, chenExm3Matrix_three, chenEntrySim_self]

/-- Exact entries of the negative similarity matrix `G⁻` on `chenExm3Matrix`. -/
theorem chenExm3_simNeg (j : Fin 2) :
    chenSimNeg chenExm3Matrix (fun _ ↦ true) 0 j = 1 ∧
    chenSimNeg chenExm3Matrix (fun _ ↦ true) 1 j = 385 / 1000 ∧
    chenSimNeg chenExm3Matrix (fun _ ↦ true) 2 j = 36 / 100 ∧
    chenSimNeg chenExm3Matrix (fun _ ↦ true) 3 j = 0 := by
  have hneg : chenIdealNeg chenExm3Matrix (fun _ ↦ true) j = ⊥ := congr_fun chenExm3_ideals.2 j
  refine ⟨by rw [chenSimNeg_apply, hneg, chenExm3Matrix_zero, chenEntrySim_self],
    by rw [chenSimNeg_apply, hneg, chenEntrySim_apply]; simp [IFV.hesitancy_apply]; norm_num,
    by rw [chenSimNeg_apply, hneg, chenEntrySim_apply]; simp [IFV.hesitancy_apply]; norm_num,
    by rw [chenSimNeg_apply, hneg, chenEntrySim_apply]; simp [IFV.hesitancy_apply]; norm_num⟩

/-- Exact weighted positive and negative scores `S⁺_i` and `S⁻_i` on `chenExm3Matrix` with equal
weights `(1/2, 1/2)`. -/
theorem chenExm3_weightedSim :
    let b := fun _ : Fin 2 ↦ true
    let w := fun _ : Fin 2 ↦ (1 / 2 : ℝ)
    chenWeightedSimPos chenExm3Matrix b w 0 = 0 ∧
    chenWeightedSimPos chenExm3Matrix b w 1 = 615 / 1000 ∧
    chenWeightedSimPos chenExm3Matrix b w 2 = 64 / 100 ∧
    chenWeightedSimPos chenExm3Matrix b w 3 = 1 ∧
    chenWeightedSimNeg chenExm3Matrix b w 0 = 1 ∧
    chenWeightedSimNeg chenExm3Matrix b w 1 = 385 / 1000 ∧
    chenWeightedSimNeg chenExm3Matrix b w 2 = 36 / 100 ∧
    chenWeightedSimNeg chenExm3Matrix b w 3 = 0 := by
  intro b w
  have hp := chenExm3_simPos
  have hn := chenExm3_simNeg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [chenWeightedSimPos_apply, chenWeightedSimNeg_apply, Fin.sum_univ_two, w, b,
      (hp 0).1, (hp 1).1, (hp 0).2.1, (hp 1).2.1, (hp 0).2.2.1, (hp 1).2.2.1,
      (hp 0).2.2.2, (hp 1).2.2.2, (hn 0).1, (hn 1).1, (hn 0).2.1, (hn 1).2.1,
      (hn 0).2.2.1, (hn 1).2.2.1, (hn 0).2.2.2, (hn 1).2.2.2] <;>
    norm_num

/-- Exact relative closeness degrees on `chenExm3Matrix`: `T(A₁) = 0`, `T(A₂) = 615/1000`,
`T(A₃) = 64/100`, `T(A₄) = 1`, giving `T(A₁) < T(A₂) < T(A₃) < T(A₄)` (`A₄ ≻ A₃ ≻ A₂ ≻ A₁`),
which reverses the Xu–Yager order `A₃ ≤_XY A₂`. -/
theorem chenExm3_closeness :
    let b := fun _ : Fin 2 ↦ true
    let w := fun _ : Fin 2 ↦ (1 / 2 : ℝ)
    chenCloseness chenExm3Matrix b w 0 = 0 ∧
    chenCloseness chenExm3Matrix b w 1 = 615 / 1000 ∧
    chenCloseness chenExm3Matrix b w 2 = 64 / 100 ∧
    chenCloseness chenExm3Matrix b w 3 = 1 ∧
    chenCloseness chenExm3Matrix b w 0 < chenCloseness chenExm3Matrix b w 1 ∧
    chenCloseness chenExm3Matrix b w 1 < chenCloseness chenExm3Matrix b w 2 ∧
    chenCloseness chenExm3Matrix b w 2 < chenCloseness chenExm3Matrix b w 3 := by
  intro b w
  obtain ⟨hp0, hp1, hp2, hp3, hn0, hn1, hn2, hn3⟩ := chenExm3_weightedSim
  have ht0 : chenCloseness chenExm3Matrix b w 0 = 0 := by
    rw [chenCloseness_apply, hp0, hn0]; norm_num
  have ht1 : chenCloseness chenExm3Matrix b w 1 = 615 / 1000 := by
    rw [chenCloseness_apply, hp1, hn1]; norm_num
  have ht2 : chenCloseness chenExm3Matrix b w 2 = 64 / 100 := by
    rw [chenCloseness_apply, hp2, hn2]; norm_num
  have ht3 : chenCloseness chenExm3Matrix b w 3 = 1 := by
    rw [chenCloseness_apply, hp3, hn3]; norm_num
  refine ⟨ht0, ht1, ht2, ht3, by rw [ht0, ht1]; norm_num, by rw [ht1, ht2]; norm_num,
    by rw [ht2, ht3]; norm_num⟩

/-- Chen et al.'s IF TOPSIS method is not monotone with respect to Xu–Yager's linear order
`leXY`, even for benefit attributes and normalized positive weights (`0 < w j ≤ 1`,
`∑ j, w j = 1`). -/
theorem chenTopsis_not_monotone_leXY :
    ¬ ∀ (R : Fin 4 → Fin 2 → IFV) (w : Fin 2 → ℝ),
      (∀ j, 0 < w j) → (∀ j, w j ≤ 1) → (∑ j, w j = 1) →
      ∀ (i₁ i₂ : Fin 4), (∀ j, leXY (R i₁ j) (R i₂ j)) →
        chenCloseness R (fun _ ↦ true) w i₁ ≤ chenCloseness R (fun _ ↦ true) w i₂ := by
  intro hmono
  have hle := hmono chenExm3Matrix (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (by simp) 2 1 (fun j ↦ (chenExm3_xy_order j).2.1)
  exact not_lt_of_ge hle chenExm3_closeness.2.2.2.2.2.1

end Papers.arxiv_2206_02567
