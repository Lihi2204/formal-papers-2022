module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxing Wu, Zhiyi Zhu, Chuan Chen, Guanrong
   Chen, Peide Liu, "A Monotonous Intuitionistic Fuzzy TOPSIS Method under General Linear Orders
   via Admissible Distance Measures", arXiv:2206.02567 (v3), https://arxiv.org/abs/2206.02567,
   DOI: https://doi.org/10.1109/TFUZZ.2022.3205435. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2206_02567.Orders

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Intuitionistic Fuzzy Distances, Similarity Formulas, and Drawbacks

This module formalizes Section 2 Eqs. (2)–(11) and all of Section 3 of Wu, Zhu, Chen, Chen, and
Liu (`arXiv:2206.02567v3`), proving under standard Lean axioms that several classical
intuitionistic fuzzy similarity formulas violate the axiomatic similarity conditions
(`IntuitionisticFuzzy.IsAIFSSimilarity`):

1. **Three-parameter normalized distances** (`normHammingDist`, `normEuclideanDist`,
   `normMinkowskiDist`): Hamming, Euclidean, and Minkowski distances including hesitancy `π`, with
   nonnegativity, symmetry, and the specializations `α = 1, 2`.
2. **Classical similarity formulas** (`simSK1`, `simSK2`, `simSzmidtH`, `simSzmidtE`,
   `simXuMinkowski`, `simXC1`, `simXC2`): Szmidt–Kacprzyk ratio formulas (which exceed `1` and
   fail `(S1)`), Szmidt's complement-of-distance formulas, Xu's Minkowski family (recovering
   `simSzmidtH` at `α = 1` and `simSzmidtE` at `α = 2`), and Xu–Chen TOPSIS-style formulas.
3. **Counterexamples to inclusion antitonicity `(S4)` on `Fin 1`**:
   - `simSzmidtE` fails `(S4)` at `⟨0, 1⟩ ≤ ⟨0.1, 0⟩ ≤ ⟨0.4, 0⟩`.
   - `simXuMinkowski α` fails `(S4)` for every `α > 1` along `⟨0, 1⟩ ≤ ⟨μ₂, 0⟩ ≤ ⟨μ₃, 0⟩`
     (`0 < μ₂ < μ₃ < 1/2`), via the positive derivative of `minkowskiCounterexFun α` on
     `(0, 1/2)`.
   - `simXC2` fails `(S4)` at `⟨0, 1⟩ ≤ ⟨0.9, 0.01⟩ ≤ ⟨0.901, 0.007⟩`.

## Source correspondence

All references correspond to `TFS-2022-0555R2.tex`
(`arXiv:2206.02567v3`):

- Section 2, Eqs. (2)–(4) (`\label{Dis-Hamming}`, `\label{Dis-Euclidean}`,
  `\label{Dis-Minkowski}`, lines 513–534): `normHammingDist`, `normEuclideanDist`,
  `normMinkowskiDist`, `normMinkowskiDist_one`, `normMinkowskiDist_two`.
- Section 2, Eqs. (5)–(11) (`\label{SK-similarity}`, `\label{SK-similarity-2}`,
  `\label{S-similarity}`, `\label{S-similarity-2}`, `\label{Xu-similarity-3}`,
  `\label{Xu-similarity}`, `\label{Xu-similarity-2}`, lines 536–589): `simSK1`, `simSK2`,
  `not_isAIFSSimilarity_simSK1`, `not_isAIFSSimilarity_simSK2`, `simSzmidtH`, `simSzmidtE`,
  `simXuMinkowski`, `simXuMinkowski_one_eq_simSzmidtH`, `simXuMinkowski_two_eq_simSzmidtE`,
  `simXC1`, `simXC2`.
- Section 3, Example `\label{Exm-No-Metric-1}` (lines 617–640):
  `simSzmidtE_counterexample_order_and_lt`, `not_isAIFSSimilarity_simSzmidtE`.
- Section 3, unlabelled Minkowski example (lines 642–664): `minkowskiCounterexFun`,
  `hasDerivAt_minkowskiCounterexFun`, `deriv_minkowskiCounterexFun_pos`,
  `strictMonoOn_minkowskiCounterexFun`, `simXuMinkowski_counterexample_order_and_lt`,
  `not_isAIFSSimilarity_simXuMinkowski`.
- Section 3, Example `\label{Exm-No-Metric-3}` (lines 666–708):
  `simXC2_counterexample_order_and_lt`, `not_isAIFSSimilarity_simXC2`.
-/

public section

namespace Papers.arxiv_2206_02567

open IntuitionisticFuzzy

/-! ### Classical three-parameter normalized distances -/

/-- Three-parameter normalized Hamming distance (`\label{Dis-Hamming}`) between two AIFSs on a
finite universe `U`, guarded as `0` when `U` is empty:
`d_Ha(I₁, I₂) = (1 / (2 |U|)) ∑ u, (|μ₁(u) - μ₂(u)| + |ν₁(u) - ν₂(u)| + |π₁(u) - π₂(u)|)`. -/
noncomputable def normHammingDist {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) : ℝ :=
  if Fintype.card U = 0 then 0
  else
    (1 / (2 * (Fintype.card U : ℝ))) *
      ∑ u : U, (|I₁.mem u - I₂.mem u| + |I₁.nonMem u - I₂.nonMem u| +
        |I₁.hesitancy u - I₂.hesitancy u|)

/-- Definitional unfolding of `normHammingDist`. -/
lemma normHammingDist_def {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) :
    normHammingDist I₁ I₂ =
      if Fintype.card U = 0 then 0
      else
        (1 / (2 * (Fintype.card U : ℝ))) *
          ∑ u : U, (|I₁.mem u - I₂.mem u| + |I₁.nonMem u - I₂.nonMem u| +
            |I₁.hesitancy u - I₂.hesitancy u|) := by rfl

/-- Evaluation of `normHammingDist` on a nonempty finite universe `U`. -/
lemma normHammingDist_apply {U : Type*} [Fintype U] [Nonempty U] (I₁ I₂ : AIFS U) :
    normHammingDist I₁ I₂ =
      (1 / (2 * (Fintype.card U : ℝ))) *
        ∑ u : U, (|I₁.mem u - I₂.mem u| + |I₁.nonMem u - I₂.nonMem u| +
          |I₁.hesitancy u - I₂.hesitancy u|) := by
  rw [normHammingDist_def, ite_eq_right_iff.mpr fun h ↦ (Fintype.card_ne_zero h).elim]

/-- Three-parameter normalized Euclidean distance (`\label{Dis-Euclidean}`) between two AIFSs on a
finite universe `U`, guarded as `0` when `U` is empty:
`d_Eu(I₁, I₂) = √((1 / (2 |U|)) ∑ u, (|μ₁ - μ₂|^2 + |ν₁ - ν₂|^2 + |π₁ - π₂|^2))`. -/
noncomputable def normEuclideanDist {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) : ℝ :=
  if Fintype.card U = 0 then 0
  else
    Real.sqrt
      ((1 / (2 * (Fintype.card U : ℝ))) *
        ∑ u : U, (|I₁.mem u - I₂.mem u| ^ 2 + |I₁.nonMem u - I₂.nonMem u| ^ 2 +
          |I₁.hesitancy u - I₂.hesitancy u| ^ 2))

/-- Definitional unfolding of `normEuclideanDist`. -/
lemma normEuclideanDist_def {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) :
    normEuclideanDist I₁ I₂ =
      if Fintype.card U = 0 then 0
      else
        Real.sqrt
          ((1 / (2 * (Fintype.card U : ℝ))) *
            ∑ u : U, (|I₁.mem u - I₂.mem u| ^ 2 + |I₁.nonMem u - I₂.nonMem u| ^ 2 +
              |I₁.hesitancy u - I₂.hesitancy u| ^ 2)) := by rfl

/-- Evaluation of `normEuclideanDist` on a nonempty finite universe `U`. -/
lemma normEuclideanDist_apply {U : Type*} [Fintype U] [Nonempty U] (I₁ I₂ : AIFS U) :
    normEuclideanDist I₁ I₂ =
      Real.sqrt
        ((1 / (2 * (Fintype.card U : ℝ))) *
          ∑ u : U, (|I₁.mem u - I₂.mem u| ^ 2 + |I₁.nonMem u - I₂.nonMem u| ^ 2 +
            |I₁.hesitancy u - I₂.hesitancy u| ^ 2)) := by
  rw [normEuclideanDist_def, ite_eq_right_iff.mpr fun h ↦ (Fintype.card_ne_zero h).elim]

/-- Three-parameter normalized Minkowski distance (`\label{Dis-Minkowski}`) of exponent `α`
between two AIFSs on a finite universe `U`, guarded as `0` when `U` is empty:
`d_M^(α)(I₁, I₂) = ((1 / (2 |U|)) ∑ u, (|μ₁ - μ₂|^α + |ν₁ - ν₂|^α + |π₁ - π₂|^α))^(1 / α)`. -/
noncomputable def normMinkowskiDist {U : Type*} [Fintype U] (α : ℝ) (I₁ I₂ : AIFS U) : ℝ :=
  if Fintype.card U = 0 then 0
  else
    ((1 / (2 * (Fintype.card U : ℝ))) *
      ∑ u : U, (|I₁.mem u - I₂.mem u| ^ α + |I₁.nonMem u - I₂.nonMem u| ^ α +
        |I₁.hesitancy u - I₂.hesitancy u| ^ α)) ^ (1 / α)

/-- Definitional unfolding of `normMinkowskiDist`. -/
lemma normMinkowskiDist_def {U : Type*} [Fintype U] (α : ℝ) (I₁ I₂ : AIFS U) :
    normMinkowskiDist α I₁ I₂ =
      if Fintype.card U = 0 then 0
      else
        ((1 / (2 * (Fintype.card U : ℝ))) *
          ∑ u : U, (|I₁.mem u - I₂.mem u| ^ α + |I₁.nonMem u - I₂.nonMem u| ^ α +
            |I₁.hesitancy u - I₂.hesitancy u| ^ α)) ^ (1 / α) := by rfl

/-- Evaluation of `normMinkowskiDist` on a nonempty finite universe `U`. -/
lemma normMinkowskiDist_apply {U : Type*} [Fintype U] [Nonempty U] (α : ℝ) (I₁ I₂ : AIFS U) :
    normMinkowskiDist α I₁ I₂ =
      ((1 / (2 * (Fintype.card U : ℝ))) *
        ∑ u : U, (|I₁.mem u - I₂.mem u| ^ α + |I₁.nonMem u - I₂.nonMem u| ^ α +
          |I₁.hesitancy u - I₂.hesitancy u| ^ α)) ^ (1 / α) := by
  rw [normMinkowskiDist_def, ite_eq_right_iff.mpr fun h ↦ (Fintype.card_ne_zero h).elim]

/-- `normHammingDist` is nonnegative. -/
theorem normHammingDist_nonneg {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) :
    0 ≤ normHammingDist I₁ I₂ := by
  rw [normHammingDist_def]
  split_ifs with h
  · exact le_rfl
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- `normEuclideanDist` is nonnegative. -/
theorem normEuclideanDist_nonneg {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) :
    0 ≤ normEuclideanDist I₁ I₂ := by
  rw [normEuclideanDist_def]
  split_ifs <;> [exact le_rfl; exact Real.sqrt_nonneg _]

/-- `normMinkowskiDist` is nonnegative for every exponent `α`. -/
theorem normMinkowskiDist_nonneg {U : Type*} [Fintype U] (α : ℝ) (I₁ I₂ : AIFS U) :
    0 ≤ normMinkowskiDist α I₁ I₂ := by
  rw [normMinkowskiDist_def]
  split_ifs with h
  · exact le_rfl
  · refine Real.rpow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ?_)) _
    exact add_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)

/-- `normHammingDist` is symmetric. -/
theorem normHammingDist_symm {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) :
    normHammingDist I₁ I₂ = normHammingDist I₂ I₁ := by
  rw [normHammingDist_def, normHammingDist_def]
  split_ifs
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [abs_sub_comm (I₁.mem u), abs_sub_comm (I₁.nonMem u), abs_sub_comm (I₁.hesitancy u)]

/-- `normEuclideanDist` is symmetric. -/
theorem normEuclideanDist_symm {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) :
    normEuclideanDist I₁ I₂ = normEuclideanDist I₂ I₁ := by
  rw [normEuclideanDist_def, normEuclideanDist_def]
  split_ifs
  · rfl
  · congr 2
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [abs_sub_comm (I₁.mem u), abs_sub_comm (I₁.nonMem u), abs_sub_comm (I₁.hesitancy u)]

/-- `normMinkowskiDist` is symmetric. -/
theorem normMinkowskiDist_symm {U : Type*} [Fintype U] (α : ℝ) (I₁ I₂ : AIFS U) :
    normMinkowskiDist α I₁ I₂ = normMinkowskiDist α I₂ I₁ := by
  rw [normMinkowskiDist_def, normMinkowskiDist_def]
  split_ifs
  · rfl
  · congr 2
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [abs_sub_comm (I₁.mem u), abs_sub_comm (I₁.nonMem u), abs_sub_comm (I₁.hesitancy u)]

/-- At `α = 1`, `normMinkowskiDist` recovers `normHammingDist`. -/
theorem normMinkowskiDist_one {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) :
    normMinkowskiDist 1 I₁ I₂ = normHammingDist I₁ I₂ := by
  rw [normMinkowskiDist_def, normHammingDist_def]
  split_ifs
  · rfl
  · simp only [div_one, Real.rpow_one]

/-- At `α = 2`, `normMinkowskiDist` recovers `normEuclideanDist`. -/
theorem normMinkowskiDist_two {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) :
    normMinkowskiDist 2 I₁ I₂ = normEuclideanDist I₁ I₂ := by
  rw [normMinkowskiDist_def, normEuclideanDist_def]
  split_ifs
  · rfl
  · rw [Real.sqrt_eq_rpow]
    congr 2
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]

/-! ### Classical similarity formulas -/

/-- Szmidt–Kacprzyk Hamming ratio formula (`\label{SK-similarity}`):
`S_SK^1(I₁, I₂) = d_Ha(I₁, I₂) / d_Ha(I₁, I₂ᶜ)`. -/
noncomputable def simSK1 {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) : ℝ :=
  normHammingDist I₁ I₂ / normHammingDist I₁ I₂.compl

/-- Evaluation of `simSK1`. -/
@[simp, grind =] lemma simSK1_apply {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) :
    simSK1 I₁ I₂ = normHammingDist I₁ I₂ / normHammingDist I₁ I₂.compl := by rfl

/-- Szmidt–Kacprzyk Euclidean ratio formula (`\label{SK-similarity-2}`):
`S_SK^2(I₁, I₂) = d_Eu(I₁, I₂) / d_Eu(I₁, I₂ᶜ)`. -/
noncomputable def simSK2 {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) : ℝ :=
  normEuclideanDist I₁ I₂ / normEuclideanDist I₁ I₂.compl

/-- Evaluation of `simSK2`. -/
@[simp, grind =] lemma simSK2_apply {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) :
    simSK2 I₁ I₂ = normEuclideanDist I₁ I₂ / normEuclideanDist I₁ I₂.compl := by rfl

/-- Szmidt's Hamming similarity formula (`\label{S-similarity}`):
`Sim_H^1(I₁, I₂) = 1 - d_Ha(I₁, I₂)`. -/
noncomputable def simSzmidtH {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) : ℝ :=
  1 - normHammingDist I₁ I₂

/-- Evaluation of `simSzmidtH`. -/
@[simp, grind =] lemma simSzmidtH_apply {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) :
    simSzmidtH I₁ I₂ = 1 - normHammingDist I₁ I₂ := by rfl

/-- Szmidt's Euclidean similarity formula (`\label{S-similarity-2}`):
`Sim_E^2(I₁, I₂) = 1 - d_Eu(I₁, I₂)`. -/
noncomputable def simSzmidtE {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) : ℝ :=
  1 - normEuclideanDist I₁ I₂

/-- Evaluation of `simSzmidtE`. -/
@[simp, grind =] lemma simSzmidtE_apply {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) :
    simSzmidtE I₁ I₂ = 1 - normEuclideanDist I₁ I₂ := by rfl

/-- Xu's Minkowski similarity formula (`\label{Xu-similarity-3}`):
`S_Xu^(α)(I₁, I₂) = 1 - d_M^(α)(I₁, I₂)`. -/
noncomputable def simXuMinkowski {U : Type*} [Fintype U] (α : ℝ) (I₁ I₂ : AIFS U) : ℝ :=
  1 - normMinkowskiDist α I₁ I₂

/-- Evaluation of `simXuMinkowski`. -/
@[simp, grind =] lemma simXuMinkowski_apply {U : Type*} [Fintype U] (α : ℝ) (I₁ I₂ : AIFS U) :
    simXuMinkowski α I₁ I₂ = 1 - normMinkowskiDist α I₁ I₂ := by rfl

/-- At `α = 1`, Xu's Minkowski similarity formula coincides with Szmidt's Hamming formula. -/
theorem simXuMinkowski_one_eq_simSzmidtH {U : Type*} [Fintype U] :
    simXuMinkowski (U := U) 1 = simSzmidtH := by
  funext I₁ I₂
  rw [simXuMinkowski_apply, simSzmidtH_apply, normMinkowskiDist_one]

/-- At `α = 2`, Xu's Minkowski similarity formula coincides with Szmidt's Euclidean formula. -/
theorem simXuMinkowski_two_eq_simSzmidtE {U : Type*} [Fintype U] :
    simXuMinkowski (U := U) 2 = simSzmidtE := by
  funext I₁ I₂
  rw [simXuMinkowski_apply, simSzmidtE_apply, normMinkowskiDist_two]

/-- Xu–Chen TOPSIS-style Hamming similarity formula (`\label{Xu-similarity}`):
`S_XC^1(I₁, I₂) = d_Ha(I₁, I₂ᶜ) / (d_Ha(I₁, I₂) + d_Ha(I₁, I₂ᶜ))`. -/
noncomputable def simXC1 {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) : ℝ :=
  normHammingDist I₁ I₂.compl / (normHammingDist I₁ I₂ + normHammingDist I₁ I₂.compl)

/-- Evaluation of `simXC1`. -/
@[simp, grind =] lemma simXC1_apply {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) :
    simXC1 I₁ I₂ =
      normHammingDist I₁ I₂.compl / (normHammingDist I₁ I₂ + normHammingDist I₁ I₂.compl) := by
  rfl

/-- Xu–Chen TOPSIS-style Euclidean similarity formula (`\label{Xu-similarity-2}`):
`S_XC^2(I₁, I₂) = d_Eu(I₁, I₂ᶜ) / (d_Eu(I₁, I₂) + d_Eu(I₁, I₂ᶜ))`. -/
noncomputable def simXC2 {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) : ℝ :=
  normEuclideanDist I₁ I₂.compl / (normEuclideanDist I₁ I₂ + normEuclideanDist I₁ I₂.compl)

/-- Evaluation of `simXC2`. -/
@[simp, grind =] lemma simXC2_apply {U : Type*} [Fintype U] (I₁ I₂ : AIFS U) :
    simXC2 I₁ I₂ =
      normEuclideanDist I₁ I₂.compl /
        (normEuclideanDist I₁ I₂ + normEuclideanDist I₁ I₂.compl) := by rfl

/-! ### Constant AIFSs and singleton-universe helpers -/

/-- Constant intuitionistic fuzzy set on `U` with membership `μ` and non-membership `ν` at every
point. -/
def constAIFS {U : Type*} (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hsum : μ + ν ≤ 1) : AIFS U where
  mem _ := μ
  nonMem _ := ν
  mem_nonneg _ := hμ
  nonMem_nonneg _ := hν
  mem_add_nonMem_le_one _ := hsum

/-- Membership value of `constAIFS`. -/
@[simp, grind =] lemma constAIFS_mem {U : Type*} (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hsum : μ + ν ≤ 1) (u : U) : (constAIFS μ ν hμ hν hsum).mem u = μ := by rfl

/-- Non-membership value of `constAIFS`. -/
@[simp, grind =] lemma constAIFS_nonMem {U : Type*} (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hsum : μ + ν ≤ 1) (u : U) : (constAIFS μ ν hμ hν hsum).nonMem u = ν := by rfl

/-- Order comparison between two constant AIFSs. -/
lemma constAIFS_le_of_le {U : Type*} {μ₁ ν₁ μ₂ ν₂ : ℝ} {hμ₁ : 0 ≤ μ₁} {hν₁ : 0 ≤ ν₁}
    {hs₁ : μ₁ + ν₁ ≤ 1} {hμ₂ : 0 ≤ μ₂} {hν₂ : 0 ≤ ν₂} {hs₂ : μ₂ + ν₂ ≤ 1}
    (hμ : μ₁ ≤ μ₂) (hν : ν₂ ≤ ν₁) :
    constAIFS (U := U) μ₁ ν₁ hμ₁ hν₁ hs₁ ≤ constAIFS (U := U) μ₂ ν₂ hμ₂ hν₂ hs₂ := by
  rw [AIFS.le_iff]
  exact fun _ ↦ ⟨hμ, hν⟩

private lemma constAIFS_compl {U : Type*} (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hsum : μ + ν ≤ 1) :
    (constAIFS (U := U) μ ν hμ hν hsum).compl = constAIFS ν μ hν hμ (by linarith) := by
  ext u <;> simp only [AIFS.mem_compl, AIFS.nonMem_compl, constAIFS_mem, constAIFS_nonMem]

private lemma normHammingDist_fin_one_bot (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hs : μ + ν ≤ 1) :
    normHammingDist (⊥ : AIFS (Fin 1)) (constAIFS μ ν hμ hν hs) =
      (|0 - μ| + |1 - ν| + |0 - (1 - (μ + ν))|) / 2 := by
  rw [normHammingDist_apply]
  simp only [Fintype.card_fin, Nat.cast_one, mul_one, Fin.sum_univ_one, AIFS.hesitancy_apply,
    AIFS.bot_mem, AIFS.bot_nonMem, constAIFS_mem, constAIFS_nonMem]
  norm_num
  ring

private lemma normEuclideanDist_fin_one_bot (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hs : μ + ν ≤ 1) :
    normEuclideanDist (⊥ : AIFS (Fin 1)) (constAIFS μ ν hμ hν hs) =
      Real.sqrt ((|0 - μ| ^ 2 + |1 - ν| ^ 2 + |0 - (1 - (μ + ν))| ^ 2) / 2) := by
  rw [normEuclideanDist_apply]
  simp only [Fintype.card_fin, Nat.cast_one, mul_one, Fin.sum_univ_one, AIFS.hesitancy_apply,
    AIFS.bot_mem, AIFS.bot_nonMem, constAIFS_mem, constAIFS_nonMem]
  congr 1
  norm_num
  ring

private lemma normMinkowskiDist_fin_one_bot (α μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hs : μ + ν ≤ 1) :
    normMinkowskiDist α (⊥ : AIFS (Fin 1)) (constAIFS μ ν hμ hν hs) =
      ((|0 - μ| ^ α + |1 - ν| ^ α + |0 - (1 - (μ + ν))| ^ α) / 2) ^ (1 / α) := by
  rw [normMinkowskiDist_apply]
  simp only [Fintype.card_fin, Nat.cast_one, mul_one, Fin.sum_univ_one, AIFS.hesitancy_apply,
    AIFS.bot_mem, AIFS.bot_nonMem, constAIFS_mem, constAIFS_nonMem]
  congr 1
  norm_num
  ring

/-! ### Failure of `(S1)` for Szmidt–Kacprzyk ratio formulas -/

/-- The Szmidt–Kacprzyk Hamming ratio formula (`\label{SK-similarity}`) is not an AIFS similarity
measure: at `I₁ = ⊥ = ⟨0, 1⟩` and `I₂ = ⟨4/5, 1/5⟩` on `Fin 1`, its value is `4 > 1`. -/
theorem not_isAIFSSimilarity_simSK1 : ¬ IsAIFSSimilarity (simSK1 (U := Fin 1)) := by
  intro hS
  let I₁ : AIFS (Fin 1) := ⊥
  let I₂ : AIFS (Fin 1) := constAIFS (4 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num)
  have h12 : normHammingDist I₁ I₂ = 4 / 5 := by
    dsimp only [I₁, I₂]
    rw [normHammingDist_fin_one_bot]
    norm_num
  have h12c : normHammingDist I₁ I₂.compl = 1 / 5 := by
    dsimp only [I₁, I₂]
    rw [constAIFS_compl, normHammingDist_fin_one_bot]
    norm_num
  have hval : simSK1 I₁ I₂ = 4 := by
    rw [simSK1_apply, h12, h12c]
    norm_num
  linarith [hS.le_one I₁ I₂]

/-- The Szmidt–Kacprzyk Euclidean ratio formula (`\label{SK-similarity-2}`) is not an AIFS
similarity measure: at `I₁ = ⊥ = ⟨0, 1⟩` and `I₂ = ⟨4/5, 1/5⟩` on `Fin 1`, its value is
`4 > 1`. -/
theorem not_isAIFSSimilarity_simSK2 : ¬ IsAIFSSimilarity (simSK2 (U := Fin 1)) := by
  intro hS
  let I₁ : AIFS (Fin 1) := ⊥
  let I₂ : AIFS (Fin 1) := constAIFS (4 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num)
  have h12 : normEuclideanDist I₁ I₂ = 4 / 5 := by
    dsimp only [I₁, I₂]
    rw [normEuclideanDist_fin_one_bot]
    have hrad :
        (|(0 : ℝ) - 4 / 5| ^ 2 + |(1 : ℝ) - 1 / 5| ^ 2 +
          |(0 : ℝ) - (1 - (4 / 5 + 1 / 5))| ^ 2) / 2 = (4 / 5 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
  have h12c : normEuclideanDist I₁ I₂.compl = 1 / 5 := by
    dsimp only [I₁, I₂]
    rw [constAIFS_compl, normEuclideanDist_fin_one_bot]
    have hrad :
        (|(0 : ℝ) - 1 / 5| ^ 2 + |(1 : ℝ) - 4 / 5| ^ 2 +
          |(0 : ℝ) - (1 - (1 / 5 + 4 / 5))| ^ 2) / 2 = (1 / 5 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
  have hval : simSK2 I₁ I₂ = 4 := by
    rw [simSK2_apply, h12, h12c]
    norm_num
  linarith [hS.le_one I₁ I₂]

/-! ### Counterexample to `(S4)` for Szmidt's Euclidean formula -/

/-- Counterexample (`\label{Exm-No-Metric-1}`) for Szmidt's Euclidean similarity formula on
`Fin 1`: with `I₁ = ⟨0, 1⟩`, `I₂ = ⟨1/10, 0⟩`, `I₃ = ⟨4/10, 0⟩`, we have `I₁ ≤ I₂ ≤ I₃`,
`simSzmidtE I₁ I₂ = 1 - √(91/100)`, `simSzmidtE I₁ I₃ = 1 - √(76/100)`, and
`simSzmidtE I₁ I₂ < simSzmidtE I₁ I₃`. -/
theorem simSzmidtE_counterexample_order_and_lt :
    let I₁ : AIFS (Fin 1) := ⊥
    let I₂ : AIFS (Fin 1) := constAIFS (1 / 10) 0 (by norm_num) le_rfl (by norm_num)
    let I₃ : AIFS (Fin 1) := constAIFS (4 / 10) 0 (by norm_num) le_rfl (by norm_num)
    I₁ ≤ I₂ ∧ I₂ ≤ I₃ ∧
      simSzmidtE I₁ I₂ = 1 - Real.sqrt (91 / 100) ∧
      simSzmidtE I₁ I₃ = 1 - Real.sqrt (76 / 100) ∧
      simSzmidtE I₁ I₂ < simSzmidtE I₁ I₃ := by
  intro I₁ I₂ I₃
  have hval12 : simSzmidtE I₁ I₂ = 1 - Real.sqrt (91 / 100) := by
    dsimp only [I₁, I₂]
    rw [simSzmidtE_apply, normEuclideanDist_fin_one_bot]
    congr 2
    norm_num
  have hval13 : simSzmidtE I₁ I₃ = 1 - Real.sqrt (76 / 100) := by
    dsimp only [I₁, I₃]
    rw [simSzmidtE_apply, normEuclideanDist_fin_one_bot]
    congr 2
    norm_num
  have hlt : simSzmidtE I₁ I₂ < simSzmidtE I₁ I₃ := by
    rw [hval12, hval13]
    have hsq : Real.sqrt (76 / 100 : ℝ) < Real.sqrt (91 / 100 : ℝ) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨bot_le, constAIFS_le_of_le (by norm_num) le_rfl, hval12, hval13, hlt⟩

/-- Szmidt's Euclidean similarity formula (`\label{S-similarity-2}`) is not an AIFS similarity
measure (`\label{Exm-No-Metric-1}`). -/
theorem not_isAIFSSimilarity_simSzmidtE : ¬ IsAIFSSimilarity (simSzmidtE (U := Fin 1)) := by
  intro hS
  rcases simSzmidtE_counterexample_order_and_lt with ⟨h12, h23, _, _, hlt⟩
  exact not_le_of_gt hlt (hS.anti_right h12 h23)

/-! ### Counterexample to `(S4)` for Xu's Minkowski formula for every `α > 1` -/

/-- Auxiliary real function `Γ(x) = 1 - ((x^α + 1 + (1 - x)^α) / 2)^(1 / α)` arising from
`simXuMinkowski α ⟨0, 1⟩ ⟨x, 0⟩` on `Fin 1`. -/
noncomputable def minkowskiCounterexFun (α x : ℝ) : ℝ :=
  1 - ((x ^ α + 1 + (1 - x) ^ α) / 2) ^ (1 / α)

/-- Evaluation of `minkowskiCounterexFun`. -/
@[simp, grind =] lemma minkowskiCounterexFun_apply (α x : ℝ) :
    minkowskiCounterexFun α x = 1 - ((x ^ α + 1 + (1 - x) ^ α) / 2) ^ (1 / α) := by rfl

/-- Exact derivative of `minkowskiCounterexFun α` on `(0, 1)`:
`Γ'(x) = -(1 / 2) * ((x^α + 1 + (1 - x)^α) / 2)^(1 / α - 1) * (x^(α - 1) - (1 - x)^(α - 1))`. -/
theorem hasDerivAt_minkowskiCounterexFun {α x : ℝ} (hα : 1 < α) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (minkowskiCounterexFun α)
      (-(1 / 2) * ((x ^ α + 1 + (1 - x) ^ α) / 2) ^ (1 / α - 1) *
        (x ^ (α - 1) - (1 - x) ^ (α - 1))) x := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ α) (1 * α * x ^ (α - 1)) x :=
    (hasDerivAt_id' x).rpow_const (Or.inl hx0.ne')
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ α) ((0 - 1) * α * (1 - x) ^ (α - 1)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).rpow_const (Or.inl h1mx.ne')
  have hdg :
      HasDerivAt (fun t : ℝ ↦ (t ^ α + 1 + (1 - t) ^ α) / 2)
        ((1 * α * x ^ (α - 1) + 0 + (0 - 1) * α * (1 - x) ^ (α - 1)) / 2) x :=
    ((hd1.add (hasDerivAt_const x (1 : ℝ))).add hd2).div_const 2
  have hgpos : 0 < (x ^ α + 1 + (1 - x) ^ α) / 2 := by
    linarith [Real.rpow_pos_of_pos hx0 α, Real.rpow_pos_of_pos h1mx α]
  have hd_full :=
    (hasDerivAt_const x (1 : ℝ)).sub (hdg.rpow_const (p := 1 / α) (Or.inl hgpos.ne'))
  have hαne : α ≠ 0 := by linarith
  have hderiv_eq :
      0 - ((1 * α * x ^ (α - 1) + 0 + (0 - 1) * α * (1 - x) ^ (α - 1)) / 2) *
        (1 / α) * ((x ^ α + 1 + (1 - x) ^ α) / 2) ^ (1 / α - 1) =
      -(1 / 2) * ((x ^ α + 1 + (1 - x) ^ α) / 2) ^ (1 / α - 1) *
        (x ^ (α - 1) - (1 - x) ^ (α - 1)) := by
    field_simp [hαne]
    ring
  have hfun_eq : minkowskiCounterexFun α =
      fun t : ℝ ↦ 1 - ((t ^ α + 1 + (1 - t) ^ α) / 2) ^ (1 / α) :=
    funext fun t ↦ minkowskiCounterexFun_apply α t
  rw [hfun_eq, ← hderiv_eq]
  exact hd_full

/-- For `α > 1` and `x ∈ (0, 1/2)`, the derivative of `minkowskiCounterexFun α` at `x` is strictly
positive. -/
theorem deriv_minkowskiCounterexFun_pos {α x : ℝ} (hα : 1 < α)
    (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < deriv (minkowskiCounterexFun α) x := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := by linarith [hx.2]
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  rw [(hasDerivAt_minkowskiCounterexFun hα hx0 hx1).deriv]
  have hgpos : 0 < (x ^ α + 1 + (1 - x) ^ α) / 2 := by
    linarith [Real.rpow_pos_of_pos hx0 α, Real.rpow_pos_of_pos h1mx α]
  have hpow_pos : 0 < ((x ^ α + 1 + (1 - x) ^ α) / 2) ^ (1 / α - 1) :=
    Real.rpow_pos_of_pos hgpos _
  have hdiff_neg : x ^ (α - 1) - (1 - x) ^ (α - 1) < 0 :=
    sub_neg.mpr (Real.rpow_lt_rpow hx0.le (by linarith [hx.2]) (by linarith))
  exact mul_pos_of_neg_of_neg (by linarith) hdiff_neg

/-- For every `α > 1`, `minkowskiCounterexFun α` is strictly increasing on `(0, 1/2)`. -/
theorem strictMonoOn_minkowskiCounterexFun {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (minkowskiCounterexFun α) (Set.Ioo (0 : ℝ) (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (1 / 2)) ?_ ?_
  · intro x hx
    exact (hasDerivAt_minkowskiCounterexFun hα hx.1 (by linarith [hx.2])).continuousAt
      |>.continuousWithinAt
  · rw [interior_Ioo]
    exact fun x hx ↦ deriv_minkowskiCounterexFun_pos hα hx

/-- Evaluation of `simXuMinkowski α` on `Fin 1` between `⊥ = ⟨0, 1⟩` and `⟨μ, 0⟩`. -/
theorem simXuMinkowski_bot_constAIFS_zero (α : ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    simXuMinkowski α (⊥ : AIFS (Fin 1)) (constAIFS μ 0 hμ0 le_rfl (by linarith)) =
      minkowskiCounterexFun α μ := by
  rw [simXuMinkowski_apply, minkowskiCounterexFun_apply, normMinkowskiDist_fin_one_bot]
  simp only [zero_sub, sub_zero, add_zero, abs_neg]
  rw [abs_of_nonneg hμ0, abs_of_nonneg (by linarith : 0 ≤ 1 - μ), abs_one, Real.one_rpow]

/-- Parametric counterexample for Xu's Minkowski similarity formula on `Fin 1`: for any `α > 1`
and `0 < μ₂ < μ₃ < 1/2`, the AIFSs `I₁ = ⟨0, 1⟩`, `I₂ = ⟨μ₂, 0⟩`, `I₃ = ⟨μ₃, 0⟩` satisfy
`I₁ ≤ I₂ ≤ I₃` while `simXuMinkowski α I₁ I₂ < simXuMinkowski α I₁ I₃`. -/
theorem simXuMinkowski_counterexample_order_and_lt {α μ₂ μ₃ : ℝ} (hα : 1 < α) (hμ₂ : 0 < μ₂)
    (h23 : μ₂ < μ₃) (hμ₃ : μ₃ < 1 / 2) :
    let I₁ : AIFS (Fin 1) := ⊥
    let I₂ : AIFS (Fin 1) := constAIFS μ₂ 0 hμ₂.le le_rfl (by linarith)
    let I₃ : AIFS (Fin 1) := constAIFS μ₃ 0 (by linarith) le_rfl (by linarith)
    I₁ ≤ I₂ ∧ I₂ ≤ I₃ ∧
      simXuMinkowski α I₁ I₂ = minkowskiCounterexFun α μ₂ ∧
      simXuMinkowski α I₁ I₃ = minkowskiCounterexFun α μ₃ ∧
      simXuMinkowski α I₁ I₂ < simXuMinkowski α I₁ I₃ := by
  intro I₁ I₂ I₃
  have hval12 : simXuMinkowski α I₁ I₂ = minkowskiCounterexFun α μ₂ :=
    simXuMinkowski_bot_constAIFS_zero α hμ₂.le (by linarith)
  have hval13 : simXuMinkowski α I₁ I₃ = minkowskiCounterexFun α μ₃ :=
    simXuMinkowski_bot_constAIFS_zero α (by linarith) (by linarith)
  have hlt : simXuMinkowski α I₁ I₂ < simXuMinkowski α I₁ I₃ := by
    rw [hval12, hval13]
    exact strictMonoOn_minkowskiCounterexFun hα ⟨hμ₂, by linarith⟩ ⟨by linarith, hμ₃⟩ h23
  exact ⟨bot_le, constAIFS_le_of_le h23.le le_rfl, hval12, hval13, hlt⟩

/-- For every `α > 1`, Xu's Minkowski similarity formula (`\label{Xu-similarity-3}`) is not an
AIFS similarity measure. -/
theorem not_isAIFSSimilarity_simXuMinkowski {α : ℝ} (hα : 1 < α) :
    ¬ IsAIFSSimilarity (simXuMinkowski α (U := Fin 1)) := by
  intro hS
  rcases simXuMinkowski_counterexample_order_and_lt hα (μ₂ := 1 / 10) (μ₃ := 4 / 10)
    (by norm_num) (by norm_num) (by norm_num) with ⟨h12, h23, _, _, hlt⟩
  exact not_le_of_gt hlt (hS.anti_right h12 h23)

/-! ### Counterexample to `(S4)` for Xu–Chen's Euclidean formula -/

/-- Counterexample (`\label{Exm-No-Metric-3}`) for Xu–Chen's Euclidean similarity formula on
`Fin 1`: with `I₁ = ⟨0, 1⟩`, `I₂ = ⟨9/10, 1/100⟩`, `I₃ = ⟨901/1000, 7/1000⟩`, we have
`I₁ ≤ I₂ ≤ I₃`, exact radical values of the four Euclidean distances, and
`simXC2 I₁ I₂ < simXC2 I₁ I₃`. -/
theorem simXC2_counterexample_order_and_lt :
    let I₁ : AIFS (Fin 1) := ⊥
    let I₂ : AIFS (Fin 1) :=
      constAIFS (9 / 10) (1 / 100) (by norm_num) (by norm_num) (by norm_num)
    let I₃ : AIFS (Fin 1) :=
      constAIFS (901 / 1000) (7 / 1000) (by norm_num) (by norm_num) (by norm_num)
    I₁ ≤ I₂ ∧ I₂ ≤ I₃ ∧
      normEuclideanDist I₁ I₂ = Real.sqrt (8991 / 10000) ∧
      normEuclideanDist I₁ I₂.compl = Real.sqrt (91 / 10000) ∧
      normEuclideanDist I₁ I₃ = Real.sqrt (903157 / 1000000) ∧
      normEuclideanDist I₁ I₃.compl = Real.sqrt (9157 / 1000000) ∧
      simXC2 I₁ I₂ < simXC2 I₁ I₃ := by
  intro I₁ I₂ I₃
  have hd2 : normEuclideanDist I₁ I₂ = Real.sqrt (8991 / 10000) := by
    dsimp only [I₁, I₂]; rw [normEuclideanDist_fin_one_bot]; congr 1; norm_num
  have hd2c : normEuclideanDist I₁ I₂.compl = Real.sqrt (91 / 10000) := by
    dsimp only [I₁, I₂]; rw [constAIFS_compl, normEuclideanDist_fin_one_bot]; congr 1; norm_num
  have hd3 : normEuclideanDist I₁ I₃ = Real.sqrt (903157 / 1000000) := by
    dsimp only [I₁, I₃]; rw [normEuclideanDist_fin_one_bot]; congr 1; norm_num
  have hd3c : normEuclideanDist I₁ I₃.compl = Real.sqrt (9157 / 1000000) := by
    dsimp only [I₁, I₃]; rw [constAIFS_compl, normEuclideanDist_fin_one_bot]; congr 1; norm_num
  have hlt : simXC2 I₁ I₂ < simXC2 I₁ I₃ := by
    rw [simXC2_apply, simXC2_apply, hd2, hd2c, hd3, hd3c]
    have ha : 0 < Real.sqrt (8991 / 10000 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hb : 0 < Real.sqrt (91 / 10000 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hc : 0 < Real.sqrt (903157 / 1000000 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hd : 0 < Real.sqrt (9157 / 1000000 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_div_iff₀ (add_pos ha hb) (add_pos hc hd)]
    have hcross_sq :
        (Real.sqrt (91 / 10000 : ℝ) * Real.sqrt (903157 / 1000000 : ℝ)) ^ 2 <
        (Real.sqrt (9157 / 1000000 : ℝ) * Real.sqrt (8991 / 10000 : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hcross := lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hd.le ha.le) hcross_sq
    linarith
  exact ⟨bot_le, constAIFS_le_of_le (by norm_num) (by norm_num), hd2, hd2c, hd3, hd3c, hlt⟩

/-- Xu–Chen's Euclidean similarity formula (`\label{Xu-similarity-2}`) is not an AIFS similarity
measure (`\label{Exm-No-Metric-3}`). -/
theorem not_isAIFSSimilarity_simXC2 : ¬ IsAIFSSimilarity (simXC2 (U := Fin 1)) := by
  intro hS
  rcases simXC2_counterexample_order_and_lt with ⟨h12, h23, _, _, _, _, hlt⟩
  exact not_le_of_gt hlt (hS.anti_right h12 h23)

end Papers.arxiv_2206_02567
