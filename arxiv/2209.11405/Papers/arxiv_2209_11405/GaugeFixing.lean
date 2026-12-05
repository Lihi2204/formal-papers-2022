module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Cross, Zhiyang He, Anand Natarajan,
   Mario Szegedy, Guanyu Zhu, "Quantum Locally Testable Code with Constant Soundness",
   arXiv:2209.11405 (v3), https://arxiv.org/abs/2209.11405, DOI:
   https://doi.org/10.22331/q-2024-10-18-1501. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11405.Preliminaries

/-!
# Distance Balancing, Star-Graph Gauge Fixing, and Z-Operator Soundness
This module formalizes Section 5.2 (*Distance Balancing*) and the first half of Section 5.3
(*Preserving Soundness*) of Andrew Cross, Zhiyang He, Anand Natarajan, Mario Szegedy, and Guanyu
Zhu, *Quantum Locally Testable Code with Constant Soundness* (`arXiv:2209.11405v3`), in Lean with
standard axioms:
1. **Repetition matrices (Equations 8 & 9)**: `starRepMatrix`, `lineRepMatrix`, `starReduceMatrix`,
   `lineReduceMatrix`, `starToLineMatrix`, `lineToStarMatrix`, kernels, and weights.
2. **Homological product CSS code $Q \times R$ (Equation 7)**: `homologicalCheckX`,
   `homologicalCheckZ`, `homologicalProductCSS`, `starDistBalancedCSS`, `lineDistBalancedCSS`.
3. **Locality analysis (Lemma 5.1 & Lemma 5.4 items 1–4)**: exact row/column weights of
   `homologicalCheckX` and `homologicalCheckZ`, `hasLocalityLe_lineDistBalancedCSS`.
4. **Dimension and distance (Lemma 5.1 & Lemma 5.4)**: `sliceSum`, `embedSlice0`, `sliceAt`,
   `replicateSlice`, `logicalDim_starDistBalancedCSS`, `distX_starDistBalancedCSS`,
   `distZ_starDistBalancedCSS`, `logicalDim_lineDistBalancedCSS`, `distX_lineDistBalancedCSS`,
   `distZ_lineDistBalancedCSS`.
5. **$Z$-operator soundness (First half of Lemma 5.5, Equation 10, and Lemma 5.2)**:
   `starReducedWord`, `starReducedInr`, `zSoundness_starDistBalancedCSS_bound`,
   `hasSoundness_hX_starDistBalancedCSS`, `hasSoundness_hX_starDistBalancedCSS_of_two_mul`, and
   `hasSoundness_hX_lineDistBalancedCSS`.
## Main declarations
* `Papers.arxiv_2209_11405.starRepMatrix`, `Papers.arxiv_2209_11405.lineRepMatrix`,
  `Papers.arxiv_2209_11405.homologicalProductCSS`,
  `Papers.arxiv_2209_11405.starDistBalancedCSS`, `Papers.arxiv_2209_11405.lineDistBalancedCSS`.
* `Papers.arxiv_2209_11405.logicalDim_starDistBalancedCSS`,
  `Papers.arxiv_2209_11405.distX_starDistBalancedCSS`,
  `Papers.arxiv_2209_11405.distZ_starDistBalancedCSS`,
  `Papers.arxiv_2209_11405.zSoundness_starDistBalancedCSS_bound`,
  `Papers.arxiv_2209_11405.hasSoundness_hX_starDistBalancedCSS`,
  `Papers.arxiv_2209_11405.hasSoundness_hX_lineDistBalancedCSS`.
## Source correspondence
* `main.tex`: Equations (7)–(10) and Lemmas 5.1, 5.2, 5.4, and 5.5
  ($Z$-operator soundness half, lines 572–763).
-/

public section
noncomputable section
open Finset Function Matrix
open scoped BigOperators

namespace Papers.arxiv_2209_11405

/-! ### Section 1: Hamming Norm Helpers and Repetition Matrices -/

section HammingHelpers

private lemma hammingNorm_eq_sum_ite {α : Type*} [Fintype α] (u : α → ZMod 2) :
    hammingNorm u = ∑ a : α, if u a ≠ 0 then 1 else 0 := by simp [hammingNorm, Finset.card_filter]
private lemma hammingNorm_add_le {α : Type*} [Fintype α] (u v : α → ZMod 2) :
    hammingNorm (u + v) ≤ hammingNorm u + hammingNorm v := by
  rw [hammingNorm_eq_sum_ite, hammingNorm_eq_sum_ite, hammingNorm_eq_sum_ite,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases hu : u a = 0 <;> by_cases hv : v a = 0 <;> simp [hu, hv]; split_ifs <;> omega
private lemma hammingNorm_sum_le {α γ : Type*} [Fintype α] (s : Finset γ) (f : γ → α → ZMod 2) :
    hammingNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hammingNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)
private lemma hammingNorm_sum_type {α β : Type*} [Fintype α] [Fintype β] (c : α ⊕ β → ZMod 2) :
    hammingNorm c = hammingNorm (c ∘ Sum.inl) + hammingNorm (c ∘ Sum.inr) := by
  simp [hammingNorm_eq_sum_ite, Fintype.sum_sum_type]
private lemma hammingNorm_prod_eq_sum_snd {α β : Type*} [Fintype α] [Fintype β]
    (f : α × β → ZMod 2) : hammingNorm f = ∑ b : β, hammingNorm (fun a ↦ f (a, b)) := by
  simp [hammingNorm_eq_sum_ite, Fintype.sum_prod_type_right]
private lemma hammingNorm_prod_eq_sum_fst {α β : Type*} [Fintype α] [Fintype β]
    (f : α × β → ZMod 2) : hammingNorm f = ∑ a : α, hammingNorm (fun b ↦ f (a, b)) := by
  simp [hammingNorm_eq_sum_ite, Fintype.sum_prod_type]
private lemma ite_ne_zero_le_hammingNorm {α : Type*} [Fintype α]
    (f : (α → ZMod 2) → ZMod 2) (hf0 : f 0 = 0) (s : α → ZMod 2) :
    (if f s ≠ 0 then 1 else 0) ≤ hammingNorm s := by
  split_ifs with h
  · exact Nat.succ_le_iff.mpr (hammingNorm_pos_iff.mpr fun hs ↦ h (hs ▸ hf0))
  · exact Nat.zero_le _
@[simp] private lemma hammingNorm_const_zero {α : Type*} [Fintype α] :
    hammingNorm (fun _ : α ↦ (0 : ZMod 2)) = 0 := hammingNorm_zero
private lemma hammingNorm_ite_const {α : Type*} [Fintype α] (P : Prop) [Decidable P]
    (u : α → ZMod 2) :
    hammingNorm (fun a : α ↦ if P then u a else 0) = if P then hammingNorm u else 0 := by
  split_ifs <;> simp

end HammingHelpers

section RepetitionMatrices

/-- The `(m + 1) × m` star-graph repetition matrix with top `m × m` identity and bottom ones. -/
def starRepMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = Fin.last m then 1 else if i.val = j.val then 1 else 0
/-- Definitional expansion of `starRepMatrix`. -/
theorem starRepMatrix_def (m : ℕ) : starRepMatrix m =
    Matrix.of fun i j ↦ if i = Fin.last m then 1 else if i.val = j.val then 1 else 0 := by rfl
/-- Evaluation of `starRepMatrix m` on a top-block row `Fin.castSucc k`. -/
@[simp, grind =] theorem starRepMatrix_castSucc (m : ℕ) (k j : Fin m) :
    starRepMatrix m (Fin.castSucc k) j = if k = j then 1 else 0 := by
  simp [starRepMatrix, Fin.castSucc_ne_last]; simp [Fin.ext_iff]
/-- Evaluation of `starRepMatrix m` on the bottom row `Fin.last m`. -/
@[simp, grind =] theorem starRepMatrix_last (m : ℕ) (j : Fin m) :
    starRepMatrix m (Fin.last m) j = 1 := by simp [starRepMatrix]
/-- Action of `starRepMatrix m` on `e : Fin m → ZMod 2` at `Fin.castSucc k`. -/
@[simp, grind =] theorem starRepMatrix_mulVec_castSucc (m : ℕ) (e : Fin m → ZMod 2) (k : Fin m) :
    (starRepMatrix m *ᵥ e) (Fin.castSucc k) = e k := by simp [Matrix.mulVec, dotProduct]
/-- Action of `starRepMatrix m` on `e : Fin m → ZMod 2` at `Fin.last m`. -/
@[simp, grind =] theorem starRepMatrix_mulVec_last (m : ℕ) (e : Fin m → ZMod 2) :
    (starRepMatrix m *ᵥ e) (Fin.last m) = ∑ j : Fin m, e j := by simp [Matrix.mulVec, dotProduct]
/-- Every vector in the image of `starRepMatrix m` has total coordinate sum `0`. -/
theorem sum_starRepMatrix_mulVec (m : ℕ) (e : Fin m → ZMod 2) :
    (∑ i : Fin (m + 1), (starRepMatrix m *ᵥ e) i) = 0 := by
  rw [Fin.sum_univ_castSucc]; simp [CharTwo.add_self_eq_zero]
/-- Transpose action of `starRepMatrix m` on `v : Fin (m + 1) → ZMod 2`. -/
@[simp, grind =] theorem transpose_starRepMatrix_mulVec (m : ℕ) (v : Fin (m + 1) → ZMod 2)
    (j : Fin m) : ((starRepMatrix m)ᵀ *ᵥ v) j = v (Fin.castSucc j) + v (Fin.last m) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
/-- Left vector-matrix multiplication by `starRepMatrix m`. -/
@[simp, grind =] theorem vecMul_starRepMatrix (m : ℕ) (v : Fin (m + 1) → ZMod 2) (j : Fin m) :
    (v ᵥ* starRepMatrix m) j = v (Fin.castSucc j) + v (Fin.last m) := by
  rw [← mulVec_transpose, transpose_starRepMatrix_mulVec]

/-- The `m × (m + 1)` zero-slice reduction matrix for `starRepMatrix m`. -/
def starReduceMatrix (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) (ZMod 2) :=
  Matrix.of fun j u ↦ (if u = Fin.castSucc j then 1 else 0) + (if j.val = 0 then 1 else 0)
/-- Definitional expansion of `starReduceMatrix`. -/
theorem starReduceMatrix_def (m : ℕ) : starReduceMatrix m =
    Matrix.of fun j u ↦ (if u = Fin.castSucc j then 1 else 0) + (if j.val = 0 then 1 else 0) :=
  by rfl
/-- Column `0` of `starReduceMatrix m` vanishes identically. -/
@[simp] theorem starReduceMatrix_apply_zero (m : ℕ) (j : Fin m) : starReduceMatrix m j 0 = 0 := by
  simp only [starReduceMatrix, Matrix.of_apply]
  have h : (0 : Fin (m + 1)) = Fin.castSucc j ↔ j.val = 0 := by simp [Fin.ext_iff, eq_comm]
  by_cases hj : j.val = 0 <;> simp [h, hj, CharTwo.add_self_eq_zero]
/-- Action of `starReduceMatrix m` on `z : Fin (m + 1) → ZMod 2`. -/
theorem starReduceMatrix_mulVec (m : ℕ) (z : Fin (m + 1) → ZMod 2) (j : Fin m) :
    (starReduceMatrix m *ᵥ z) j =
      z (Fin.castSucc j) + if j.val = 0 then ∑ u : Fin (m + 1), z u else 0 := by
  simp only [starReduceMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  congr 1; · simp
  · by_cases hj : j.val = 0 <;> simp [hj]
/-- `starReduceMatrix m` is a left inverse of `starRepMatrix m` on vectors. -/
theorem starReduceMatrix_mulVec_starRepMatrix_mulVec (m : ℕ) (e : Fin m → ZMod 2) :
    starReduceMatrix m *ᵥ (starRepMatrix m *ᵥ e) = e := by
  ext j; rw [starReduceMatrix_mulVec, starRepMatrix_mulVec_castSucc, sum_starRepMatrix_mulVec]; simp
/-- `starReduceMatrix m * starRepMatrix m = 1`. -/
@[simp] theorem starReduceMatrix_mul_starRepMatrix (m : ℕ) :
    starReduceMatrix m * starRepMatrix m = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, starRepMatrix_castSucc, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, starRepMatrix_last,
    starReduceMatrix, Matrix.of_apply, Matrix.one_apply]
  have hlast : Fin.last m ≠ Fin.castSucc j := (Fin.castSucc_ne_last j).symm
  simp only [Fin.castSucc_inj, hlast, ↓reduceIte, zero_add, eq_comm (a := k), add_assoc,
    CharTwo.add_self_eq_zero, add_zero]
/-- `starRepMatrix m` is injective on `Fin m → ZMod 2`. -/
@[simp] theorem starRepMatrix_mulVec_eq_zero_iff (m : ℕ) (e : Fin m → ZMod 2) :
    starRepMatrix m *ᵥ e = 0 ↔ e = 0 :=
  ⟨fun h ↦ by rw [← starReduceMatrix_mulVec_starRepMatrix_mulVec m e, h, mulVec_zero],
    fun h ↦ by simp [h]⟩

/-- Adding `starRepMatrix m *ᵥ (starReduceMatrix m *ᵥ z)` concentrates `z` on coordinate `0`. -/
theorem add_starRepMatrix_mulVec_starReduceMatrix (m : ℕ) (z : Fin (m + 1) → ZMod 2) :
    z + starRepMatrix m *ᵥ (starReduceMatrix m *ᵥ z) =
      fun v ↦ if v = 0 then ∑ u : Fin (m + 1), z u else 0 := by
  ext v; refine Fin.lastCases ?_ (fun j ↦ ?_) v
  · simp only [Pi.add_apply, starRepMatrix_mulVec_last]; simp_rw [starReduceMatrix_mulVec]
    rw [Finset.sum_add_distrib]
    have hsum : z (Fin.last m) + ∑ j : Fin m, z (Fin.castSucc j) = ∑ u : Fin (m + 1), z u := by
      rw [Fin.sum_univ_castSucc, add_comm]
    rw [← add_assoc, hsum]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hlast : (Fin.last m : Fin (m + 1)) ≠ 0 := by simp [Fin.ext_iff, hm.ne']
      have h0 : (∑ j : Fin m, if j.val = 0 then ∑ u : Fin (m + 1), z u else 0) =
          ∑ u : Fin (m + 1), z u := by
        have hiff : ∀ j : Fin m, (j.val = 0) ↔ j = ⟨0, hm⟩ := fun j ↦ by simp [Fin.ext_iff]
        simp_rw [hiff]; simp
      rw [h0, CharTwo.add_self_eq_zero]; simp [hlast]
  · change z (Fin.castSucc j) + (starRepMatrix m *ᵥ (starReduceMatrix m *ᵥ z)) (Fin.castSucc j) =
      if Fin.castSucc j = 0 then ∑ u : Fin (m + 1), z u else 0
    rw [starRepMatrix_mulVec_castSucc, starReduceMatrix_mulVec, ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
    have h : (Fin.castSucc j : Fin (m + 1)) = 0 ↔ j.val = 0 := by simp [Fin.ext_iff]
    simp [h]

/-- A vector `v` is checked by `(starRepMatrix m)ᵀ` iff all coordinates equal `v (Fin.last m)`. -/
theorem mem_checkedBy_transpose_starRepMatrix_iff (m : ℕ) (v : Fin (m + 1) → ZMod 2) :
    v ∈ (starRepMatrix m)ᵀ.checkedBy ↔ ∀ i : Fin (m + 1), v i = v (Fin.last m) := by
  rw [Matrix.mem_checkedBy_iff, funext_iff]
  simp only [transpose_starRepMatrix_mulVec, Pi.zero_apply, CharTwo.add_eq_zero]
  exact ⟨fun h i ↦ Fin.lastCases rfl h i, fun h j ↦ h (Fin.castSucc j)⟩
/-- Top-block rows `Fin.castSucc k` of `starRepMatrix m` have Hamming weight `1`. -/
@[simp, grind =] theorem rowWeight_starRepMatrix_castSucc (m : ℕ) (k : Fin m) :
    rowWeight (starRepMatrix m) (Fin.castSucc k) = 1 := by
  rw [rowWeight_def, hammingNorm_eq_sum_ite]; simp [Matrix.row]
/-- The bottom row `Fin.last m` of `starRepMatrix m` has Hamming weight `m`. -/
@[simp, grind =] theorem rowWeight_starRepMatrix_last (m : ℕ) :
    rowWeight (starRepMatrix m) (Fin.last m) = m := by
  rw [rowWeight_def, hammingNorm_eq_sum_ite]; simp [Matrix.row]
/-- Every column of `starRepMatrix m` has Hamming weight `2`. -/
@[simp, grind =] theorem colWeight_starRepMatrix (m : ℕ) (j : Fin m) :
    colWeight (starRepMatrix m) j = 2 := by
  rw [colWeight_def, hammingNorm_eq_sum_ite, Fin.sum_univ_castSucc]; simp [Matrix.col]

/-- The `(m + 1) × m` line-graph repetition matrix with `1` at `Fin.castSucc j` and `Fin.succ j`. -/
def lineRepMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = Fin.castSucc j ∨ i = Fin.succ j then 1 else 0
/-- Definitional expansion of `lineRepMatrix`. -/
theorem lineRepMatrix_def (m : ℕ) : lineRepMatrix m =
    Matrix.of fun i j ↦ if i = Fin.castSucc j ∨ i = Fin.succ j then 1 else 0 := by rfl
/-- Additive indicator decomposition of `lineRepMatrix m i j` in `ZMod 2`. -/
theorem lineRepMatrix_apply_eq_add (m : ℕ) (i : Fin (m + 1)) (j : Fin m) : lineRepMatrix m i j =
      (if i = Fin.castSucc j then 1 else 0) + (if i = Fin.succ j then 1 else 0) := by
  simp only [lineRepMatrix, Matrix.of_apply]
  have hne : Fin.castSucc j ≠ Fin.succ j := fun h ↦ by have h' := congrArg Fin.val h; simp at h'
  by_cases h1 : i = Fin.castSucc j <;> by_cases h2 : i = Fin.succ j
  · exact absurd (h1.symm.trans h2) hne
  · simp [h1, hne]
  · simp [h2, hne.symm]
  · simp [h1, h2]
/-- Transpose action of `lineRepMatrix m` on `v : Fin (m + 1) → ZMod 2`. -/
@[simp, grind =] theorem transpose_lineRepMatrix_mulVec (m : ℕ) (v : Fin (m + 1) → ZMod 2)
    (j : Fin m) : ((lineRepMatrix m)ᵀ *ᵥ v) j = v (Fin.castSucc j) + v (Fin.succ j) := by
  simp only [Matrix.mulVec, dotProduct, transpose_apply, lineRepMatrix_apply_eq_add, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
/-- Left vector-matrix multiplication by `lineRepMatrix m`. -/
@[simp, grind =] theorem vecMul_lineRepMatrix (m : ℕ) (v : Fin (m + 1) → ZMod 2) (j : Fin m) :
    (v ᵥ* lineRepMatrix m) j = v (Fin.castSucc j) + v (Fin.succ j) := by
  rw [← mulVec_transpose, transpose_lineRepMatrix_mulVec]
/-- Every vector in the image of `lineRepMatrix m` has total coordinate sum `0`. -/
theorem sum_lineRepMatrix_mulVec (m : ℕ) (e : Fin m → ZMod 2) :
    (∑ i : Fin (m + 1), (lineRepMatrix m *ᵥ e) i) = 0 := by
  have hdot : (∑ i : Fin (m + 1), (lineRepMatrix m *ᵥ e) i) =
      (fun _ : Fin (m + 1) ↦ (1 : ZMod 2)) ⬝ᵥ (lineRepMatrix m *ᵥ e) := by simp [dotProduct]
  rw [hdot, dotProduct_mulVec]
  have h : (fun _ : Fin (m + 1) ↦ (1 : ZMod 2)) ᵥ* lineRepMatrix m = 0 := by
    ext j; simp [CharTwo.add_self_eq_zero]
  rw [h, zero_dotProduct]

/-- The `m × (m + 1)` upper-tail reduction matrix for `lineRepMatrix m`. -/
def lineReduceMatrix (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) (ZMod 2) :=
  Matrix.of fun j u ↦ if j.val < u.val then 1 else 0
/-- Definitional expansion of `lineReduceMatrix`. -/
theorem lineReduceMatrix_def (m : ℕ) :
    lineReduceMatrix m = Matrix.of fun j u ↦ if j.val < u.val then 1 else 0 := by rfl
/-- Column `0` of `lineReduceMatrix m` vanishes identically. -/
@[simp] theorem lineReduceMatrix_apply_zero (m : ℕ) (j : Fin m) :
    lineReduceMatrix m j 0 = 0 := by simp [lineReduceMatrix]
/-- `lineReduceMatrix m * lineRepMatrix m = 1`. -/
@[simp] theorem lineReduceMatrix_mul_lineRepMatrix (m : ℕ) :
    lineReduceMatrix m * lineRepMatrix m = 1 := by
  ext j k; simp only [Matrix.mul_apply, lineRepMatrix_apply_eq_add, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [lineReduceMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ, Matrix.one_apply,
    Fin.ext_iff]
  rcases lt_trichotomy j.val k.val with hlt | heq | hgt
  · have h1 : j.val < k.val + 1 := by omega
    have h2 : j.val ≠ k.val := by omega
    simp [hlt, h1, h2, CharTwo.add_self_eq_zero]
  · simp [heq]
  · have h1 : ¬ j.val < k.val := by omega
    have h2 : ¬ j.val < k.val + 1 := by omega
    have h3 : j.val ≠ k.val := by omega
    simp [h1, h2, h3]
/-- `lineReduceMatrix m` is a left inverse of `lineRepMatrix m` on vectors. -/
theorem lineReduceMatrix_mulVec_lineRepMatrix_mulVec (m : ℕ) (e : Fin m → ZMod 2) :
    lineReduceMatrix m *ᵥ (lineRepMatrix m *ᵥ e) = e := by
  rw [mulVec_mulVec, lineReduceMatrix_mul_lineRepMatrix, one_mulVec]
/-- `lineRepMatrix m` is injective on `Fin m → ZMod 2`. -/
@[simp] theorem lineRepMatrix_mulVec_eq_zero_iff (m : ℕ) (e : Fin m → ZMod 2) :
    lineRepMatrix m *ᵥ e = 0 ↔ e = 0 :=
  ⟨fun h ↦ by rw [← lineReduceMatrix_mulVec_lineRepMatrix_mulVec m e, h, mulVec_zero],
    fun h ↦ by simp [h]⟩

/-- Adding `lineRepMatrix m *ᵥ (lineReduceMatrix m *ᵥ z)` concentrates `z` on coordinate `0`. -/
theorem add_lineRepMatrix_mulVec_lineReduceMatrix (m : ℕ) (z : Fin (m + 1) → ZMod 2) :
    z + lineRepMatrix m *ᵥ (lineReduceMatrix m *ᵥ z) =
      fun v ↦ if v = 0 then ∑ u : Fin (m + 1), z u else 0 := by
  ext v; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, lineRepMatrix_apply_eq_add, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  have hcast : (∑ k : Fin m, if v = Fin.castSucc k then
        ∑ u : Fin (m + 1), lineReduceMatrix m k u * z u else 0) =
      ∑ u : Fin (m + 1), if v.val < u.val then z u else 0 := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) v
    · have h1 : ∀ k : Fin m, Fin.last m ≠ Fin.castSucc k := fun k ↦ (Fin.castSucc_ne_last k).symm
      have h2 : ∀ u : Fin (m + 1), ¬ m < u.val := fun u ↦ Nat.not_lt.mpr (Nat.le_of_lt_succ u.isLt)
      simp [h1, h2]
    · simp only [Fin.castSucc_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        lineReduceMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul, Fin.val_castSucc]
  have hsucc : (∑ k : Fin m, if v = Fin.succ k then
        ∑ u : Fin (m + 1), lineReduceMatrix m k u * z u else 0) =
      if v = 0 then 0 else ∑ u : Fin (m + 1), if v.val ≤ u.val then z u else 0 := by
    refine Fin.cases ?_ (fun j ↦ ?_) v
    · have h1 : ∀ k : Fin m, (0 : Fin (m + 1)) ≠ Fin.succ k := fun k ↦ (Fin.succ_ne_zero k).symm
      simp [h1]
    · simp only [Fin.succ_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Fin.succ_ne_zero, lineReduceMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul,
        Fin.val_succ, Nat.succ_le_iff]
  rw [hcast, hsucc]
  by_cases hv : v = 0
  · subst hv
    change z 0 + ((∑ u : Fin (m + 1), if 0 < u.val then z u else 0) +
        if (0 : Fin (m + 1)) = 0 then 0 else ∑ u : Fin (m + 1), if 0 ≤ u.val then z u else 0) =
      if (0 : Fin (m + 1)) = 0 then ∑ u : Fin (m + 1), z u else 0
    simp only [↓reduceIte, add_zero]; have hterm : ∀ u : Fin (m + 1),
        z u = (if u = 0 then z 0 else 0) + (if 0 < u.val then z u else 0) := fun u ↦ by
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · have hpos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦ hu (Fin.ext h0); simp [hu, hpos]
    conv_rhs => enter [2, u]; rw [hterm u]
    rw [Finset.sum_add_distrib]; simp
  · simp only [hv, ↓reduceIte, ← Finset.sum_add_distrib]; have hterm : ∀ u : Fin (m + 1),
        (if v.val < u.val then z u else 0) + (if v.val ≤ u.val then z u else 0) =
          if u = v then z v else 0 := fun u ↦ by
      rcases lt_trichotomy v.val u.val with hlt | heq | hgt
      · have hle : v.val ≤ u.val := hlt.le
        have hne : u ≠ v := fun h ↦ by subst h; exact lt_irrefl _ hlt
        simp [hlt, hle, hne, CharTwo.add_self_eq_zero]
      · have hu : u = v := Fin.ext heq.symm; subst hu; simp
      · have h1 : ¬ v.val < u.val := by omega
        have h2 : ¬ v.val ≤ u.val := by omega
        have h3 : u ≠ v := fun h ↦ by subst h; exact lt_irrefl _ hgt
        simp [h1, h2, h3]
    simp_rw [hterm]; simp [CharTwo.add_self_eq_zero]

/-- Column basis-change matrix `starReduceMatrix m * lineRepMatrix m` from star to line graph. -/
def starToLineMatrix (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  starReduceMatrix m * lineRepMatrix m
/-- Definitional expansion of `starToLineMatrix`. -/
theorem starToLineMatrix_def (m : ℕ) :
    starToLineMatrix m = starReduceMatrix m * lineRepMatrix m := by rfl
/-- Inverse column basis-change matrix `lineReduceMatrix m * starRepMatrix m` from line to star. -/
def lineToStarMatrix (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  lineReduceMatrix m * starRepMatrix m
/-- Definitional expansion of `lineToStarMatrix`. -/
theorem lineToStarMatrix_def (m : ℕ) :
    lineToStarMatrix m = lineReduceMatrix m * starRepMatrix m := by rfl
/-- Column operation identity `starRepMatrix m * starToLineMatrix m = lineRepMatrix m`. -/
@[simp] theorem starRepMatrix_mul_starToLineMatrix (m : ℕ) :
    starRepMatrix m * starToLineMatrix m = lineRepMatrix m := by
  ext i j; have h := congrFun (add_starRepMatrix_mulVec_starReduceMatrix m
    (lineRepMatrix m *ᵥ Pi.single j 1)) i
  rw [sum_lineRepMatrix_mulVec] at h; simp only [ite_self, Pi.add_apply] at h
  have hEq : (starRepMatrix m *ᵥ (starReduceMatrix m *ᵥ (lineRepMatrix m *ᵥ Pi.single j 1))) i =
      (lineRepMatrix m *ᵥ Pi.single j 1) i := (CharTwo.add_eq_zero.mp h).symm
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← starToLineMatrix_def] at hEq
  simpa [Matrix.mulVec_single_one] using hEq
/-- Column operation identity `lineRepMatrix m * lineToStarMatrix m = starRepMatrix m`. -/
@[simp] theorem lineRepMatrix_mul_lineToStarMatrix (m : ℕ) :
    lineRepMatrix m * lineToStarMatrix m = starRepMatrix m := by
  ext i j; have h := congrFun (add_lineRepMatrix_mulVec_lineReduceMatrix m
    (starRepMatrix m *ᵥ Pi.single j 1)) i
  rw [sum_starRepMatrix_mulVec] at h; simp only [ite_self, Pi.add_apply] at h
  have hEq : (lineRepMatrix m *ᵥ (lineReduceMatrix m *ᵥ (starRepMatrix m *ᵥ Pi.single j 1))) i =
      (starRepMatrix m *ᵥ Pi.single j 1) i := (CharTwo.add_eq_zero.mp h).symm
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← lineToStarMatrix_def] at hEq
  simpa [Matrix.mulVec_single_one] using hEq
/-- `starToLineMatrix m * lineToStarMatrix m = 1`. -/
@[simp] theorem starToLineMatrix_mul_lineToStarMatrix (m : ℕ) :
    starToLineMatrix m * lineToStarMatrix m = 1 := by
  rw [starToLineMatrix, Matrix.mul_assoc, lineRepMatrix_mul_lineToStarMatrix,
    starReduceMatrix_mul_starRepMatrix]
/-- `lineToStarMatrix m * starToLineMatrix m = 1`. -/
@[simp] theorem lineToStarMatrix_mul_starToLineMatrix (m : ℕ) :
    lineToStarMatrix m * starToLineMatrix m = 1 := by
  rw [lineToStarMatrix, Matrix.mul_assoc, starRepMatrix_mul_starToLineMatrix,
    lineReduceMatrix_mul_lineRepMatrix]

/-- A vector `v` is checked by `(lineRepMatrix m)ᵀ` iff all coordinates equal `v (Fin.last m)`. -/
theorem mem_checkedBy_transpose_lineRepMatrix_iff (m : ℕ) (v : Fin (m + 1) → ZMod 2) :
    v ∈ (lineRepMatrix m)ᵀ.checkedBy ↔ ∀ i : Fin (m + 1), v i = v (Fin.last m) := by
  rw [← mem_checkedBy_transpose_starRepMatrix_iff, Matrix.mem_checkedBy_iff,
    Matrix.mem_checkedBy_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (starRepMatrix m)ᵀ *ᵥ v = (lineToStarMatrix m)ᵀ *ᵥ ((lineRepMatrix m)ᵀ *ᵥ v) := by
          rw [mulVec_mulVec, ← transpose_mul, lineRepMatrix_mul_lineToStarMatrix]
      _ = 0 := by rw [h, mulVec_zero]
  · calc (lineRepMatrix m)ᵀ *ᵥ v = (starToLineMatrix m)ᵀ *ᵥ ((starRepMatrix m)ᵀ *ᵥ v) := by
          rw [mulVec_mulVec, ← transpose_mul, starRepMatrix_mul_starToLineMatrix]
      _ = 0 := by rw [h, mulVec_zero]
/-- Every column of `lineRepMatrix m` has Hamming weight `2`. -/
@[simp, grind =] theorem colWeight_lineRepMatrix (m : ℕ) (j : Fin m) :
    colWeight (lineRepMatrix m) j = 2 := by
  rw [colWeight_def, hammingNorm_eq_sum_ite]; have hterm : ∀ i : Fin (m + 1),
      (if (lineRepMatrix m).col j i ≠ 0 then 1 else 0) =
        (if i = Fin.castSucc j then 1 else 0) + (if i = Fin.succ j then 1 else 0) := fun i ↦ by
    have hne : Fin.castSucc j ≠ Fin.succ j := fun h ↦ by have h' := congrArg Fin.val h; simp at h'
    by_cases h1 : i = Fin.castSucc j <;> by_cases h2 : i = Fin.succ j
    · exact absurd (h1.symm.trans h2) hne
    · simp [Matrix.col, lineRepMatrix, h1, hne]
    · simp [Matrix.col, lineRepMatrix, h2, hne.symm]
    · simp [Matrix.col, lineRepMatrix, h1, h2]
  simp_rw [hterm]; rw [Finset.sum_add_distrib]; simp
/-- Every row of `lineRepMatrix m` has Hamming weight at most `2`. -/
theorem rowWeight_lineRepMatrix_le (m : ℕ) (i : Fin (m + 1)) :
    rowWeight (lineRepMatrix m) i ≤ 2 := by
  rw [rowWeight_def, hammingNorm_eq_sum_ite]; have hterm : ∀ j : Fin m,
      (if (lineRepMatrix m).row i j ≠ 0 then 1 else 0) ≤
        (if j.val = i.val then 1 else 0) + (if j.val + 1 = i.val then 1 else 0) := fun j ↦ by
    change (if lineRepMatrix m i j ≠ 0 then 1 else 0) ≤
      (if j.val = i.val then 1 else 0) + (if j.val + 1 = i.val then 1 else 0)
    rw [lineRepMatrix, Matrix.of_apply]
    by_cases h : i = Fin.castSucc j ∨ i = Fin.succ j
    · rcases h with h | h
      · have hv : j.val = i.val := (congrArg Fin.val h).symm
        simp only [h, hv, true_or, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]; omega
      · have hv : j.val + 1 = i.val := (congrArg Fin.val h).symm
        simp only [h, hv, or_true, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]; omega
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false]; omega
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
  rw [Finset.sum_add_distrib]
  have hle1 : (∑ j : Fin m, if j.val = i.val then 1 else 0) ≤ 1 := by
    by_cases hi : i.val < m
    · have hiff : ∀ j : Fin m, (j.val = i.val) ↔ j = ⟨i.val, hi⟩ := fun j ↦ by simp [Fin.ext_iff]
      simp_rw [hiff]; simp
    · have hiff : ∀ j : Fin m, j.val ≠ i.val := fun j hj ↦ hi (hj ▸ j.isLt)
      simp [hiff]
  have hle2 : (∑ j : Fin m, if j.val + 1 = i.val then 1 else 0) ≤ 1 := by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · simp [hi0]
    · have hlt : i.val - 1 < m := by omega
      have hiff : ∀ j : Fin m, (j.val + 1 = i.val) ↔ j = ⟨i.val - 1, hlt⟩ := fun j ↦ by
        simp [Fin.ext_iff]; omega
      simp_rw [hiff]; simp
  omega
/-- `lineRepMatrix m` has row weight bounded by `2`. -/
theorem hasRowWeightLe_lineRepMatrix (m : ℕ) : HasRowWeightLe (lineRepMatrix m) 2 :=
  hasRowWeightLe_iff.mpr (rowWeight_lineRepMatrix_le m)
/-- `lineRepMatrix m` has column weight bounded by `2`. -/
theorem hasColWeightLe_lineRepMatrix (m : ℕ) : HasColWeightLe (lineRepMatrix m) 2 :=
  hasColWeightLe_iff.mpr fun j ↦ (colWeight_lineRepMatrix m j).le
/-- `lineRepMatrix m` has locality bounded by `2`. -/
theorem hasLocalityLe_lineRepMatrix (m : ℕ) : HasLocalityLe (lineRepMatrix m) 2 :=
  hasLocalityLe_iff.mpr ⟨hasRowWeightLe_lineRepMatrix m, hasColWeightLe_lineRepMatrix m⟩

end RepetitionMatrices

/-! ### Section 2: Homological Product CSS Code $Q \times R$ and Locality -/

section HomologicalProduct
variable {ρX ρZ ιQ V E : Type*} [Fintype ρX] [Fintype ρZ] [Fintype ιQ]

/-- The `X`-check matrix $[H_X \otimes I_V \mid I_{\rho_X} \otimes H_\ell]$ of $Q \times R$. -/
def homologicalCheckX (Q : CSSCode ρX ρZ ιQ) (H_ℓ : Matrix V E (ZMod 2)) :
    Matrix (ρX × V) ((ιQ × V) ⊕ (ρX × E)) (ZMod 2) :=
  Matrix.of fun (r, v) c ↦ by
    classical
    exact match c with
    | Sum.inl (q, v') => if v = v' then Q.hX r q else 0
    | Sum.inr (r', e) => if r = r' then H_ℓ v e else 0
/-- Definitional expansion of `homologicalCheckX`. -/
theorem homologicalCheckX_def (Q : CSSCode ρX ρZ ιQ) (H_ℓ : Matrix V E (ZMod 2)) :
    homologicalCheckX Q H_ℓ = Matrix.of fun (r, v) c ↦ by
      classical
      exact match c with
      | Sum.inl (q, v') => if v = v' then Q.hX r q else 0
      | Sum.inr (r', e) => if r = r' then H_ℓ v e else 0 := by rfl

/-- The `Z`-check matrix $\partial_2^T$ of the homological product CSS code $Q \times R$. -/
def homologicalCheckZ (Q : CSSCode ρX ρZ ιQ) (H_ℓ : Matrix V E (ZMod 2)) :
    Matrix ((ρZ × V) ⊕ (ιQ × E)) ((ιQ × V) ⊕ (ρX × E)) (ZMod 2) :=
  Matrix.of fun s c ↦ by
    classical
    exact match s, c with
    | Sum.inl (sz, v), Sum.inl (q, v') => if v = v' then Q.hZ sz q else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (q, e), Sum.inl (q', v) => if q = q' then H_ℓ v e else 0
    | Sum.inr (q, e), Sum.inr (r, e') => if e = e' then Q.hX r q else 0
/-- Definitional expansion of `homologicalCheckZ`. -/
theorem homologicalCheckZ_def (Q : CSSCode ρX ρZ ιQ) (H_ℓ : Matrix V E (ZMod 2)) :
    homologicalCheckZ Q H_ℓ = Matrix.of fun s c ↦ by
      classical
      exact match s, c with
      | Sum.inl (sz, v), Sum.inl (q, v') => if v = v' then Q.hZ sz q else 0
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr (q, e), Sum.inl (q', v) => if q = q' then H_ℓ v e else 0
      | Sum.inr (q, e), Sum.inr (r, e') => if e = e' then Q.hX r q else 0 := by rfl

/-- Explicit action of $\partial_1^T$ (`u ᵥ* homologicalCheckX Q H_ℓ`) on `Sum.inl (q, v)`. -/
@[simp, grind =] theorem vecMul_homologicalCheckX_inl [Fintype V] (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (u : ρX × V → ZMod 2) (q : ιQ) (v : V) :
    (u ᵥ* homologicalCheckX Q H_ℓ) (Sum.inl (q, v)) = ((fun r ↦ u (r, v)) ᵥ* Q.hX) q := by
  classical
  simp [homologicalCheckX, Matrix.vecMul, dotProduct, Fintype.sum_prod_type_right, eq_comm]
/-- Explicit action of $\partial_1^T$ (`u ᵥ* homologicalCheckX Q H_ℓ`) on `Sum.inr (r, e)`. -/
@[simp, grind =] theorem vecMul_homologicalCheckX_inr [Fintype V] (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (u : ρX × V → ZMod 2) (r : ρX) (e : E) :
    (u ᵥ* homologicalCheckX Q H_ℓ) (Sum.inr (r, e)) = (H_ℓᵀ *ᵥ fun v ↦ u (r, v)) e := by
  classical
  simp [homologicalCheckX, Matrix.vecMul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    eq_comm, mul_comm]
/-- Exact column weight of `homologicalCheckX Q H_ℓ` at a qubit `Sum.inl (q, v)`. -/
@[simp, grind =] theorem colWeight_homologicalCheckX_inl [Fintype V] (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (q : ιQ) (v : V) :
    colWeight (homologicalCheckX Q H_ℓ) (Sum.inl (q, v)) = colWeight Q.hX q := by
  classical
  rw [colWeight_def, colWeight_def, hammingNorm_prod_eq_sum_snd]
  simp [homologicalCheckX, hammingNorm_ite_const]; rfl
/-- Exact column weight of `homologicalCheckX Q H_ℓ` at a qubit `Sum.inr (r, e)`. -/
@[simp, grind =] theorem colWeight_homologicalCheckX_inr [Fintype V] (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (r : ρX) (e : E) :
    colWeight (homologicalCheckX Q H_ℓ) (Sum.inr (r, e)) = colWeight H_ℓ e := by
  classical
  rw [colWeight_def, colWeight_def, hammingNorm_prod_eq_sum_fst]
  simp [homologicalCheckX, hammingNorm_ite_const]; rfl

variable [Fintype V] [Fintype E]

/-- Explicit action of $\partial_1 = \mathrm{homologicalCheckX}\ Q\ H_\ell$ on a 1-chain `c`. -/
@[simp, grind =] theorem homologicalCheckX_mulVec (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (c : (ιQ × V) ⊕ (ρX × E) → ZMod 2) (p : ρX × V) :
    (homologicalCheckX Q H_ℓ *ᵥ c) p = (Q.hX *ᵥ fun q ↦ c (Sum.inl (q, p.2))) p.1 +
        (H_ℓ *ᵥ fun e ↦ c (Sum.inr (p.1, e))) p.2 := by
  classical
  rcases p with ⟨r, v⟩
  simp [homologicalCheckX, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type_right]
/-- Action of `homologicalCheckZ Q H_ℓ` on `Sum.inl (sz, v)`. -/
@[simp, grind =] theorem homologicalCheckZ_mulVec_inl (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (c : (ιQ × V) ⊕ (ρX × E) → ZMod 2) (sz : ρZ) (v : V) :
    (homologicalCheckZ Q H_ℓ *ᵥ c) (Sum.inl (sz, v)) = (Q.hZ *ᵥ fun q ↦ c (Sum.inl (q, v))) sz := by
  classical
  simp [homologicalCheckZ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type_right]
/-- Action of `homologicalCheckZ Q H_ℓ` on `Sum.inr (q, e)`. -/
@[simp, grind =] theorem homologicalCheckZ_mulVec_inr (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (c : (ιQ × V) ⊕ (ρX × E) → ZMod 2) (q : ιQ) (e : E) :
    (homologicalCheckZ Q H_ℓ *ᵥ c) (Sum.inr (q, e)) =
      (H_ℓᵀ *ᵥ fun v ↦ c (Sum.inl (q, v))) e + ((fun r ↦ c (Sum.inr (r, e))) ᵥ* Q.hX) q := by
  classical
  simp [homologicalCheckZ, Matrix.mulVec, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, mul_comm]
/-- Explicit action of $\partial_2$ (`w ᵥ* homologicalCheckZ Q H_ℓ`) on `Sum.inl (q, v)`. -/
@[simp, grind =] theorem vecMul_homologicalCheckZ_inl (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (w : (ρZ × V) ⊕ (ιQ × E) → ZMod 2) (q : ιQ) (v : V) :
    (w ᵥ* homologicalCheckZ Q H_ℓ) (Sum.inl (q, v)) =
      ((fun sz ↦ w (Sum.inl (sz, v))) ᵥ* Q.hZ) q + (H_ℓ *ᵥ fun e ↦ w (Sum.inr (q, e))) v := by
  classical
  simp [homologicalCheckZ, Matrix.vecMul, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type_right, eq_comm, mul_comm]
/-- Explicit action of $\partial_2$ (`w ᵥ* homologicalCheckZ Q H_ℓ`) on `Sum.inr (r, e)`. -/
@[simp, grind =] theorem vecMul_homologicalCheckZ_inr (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (w : (ρZ × V) ⊕ (ιQ × E) → ZMod 2) (r : ρX) (e : E) :
    (w ᵥ* homologicalCheckZ Q H_ℓ) (Sum.inr (r, e)) = (Q.hX *ᵥ fun q ↦ w (Sum.inr (q, e))) r := by
  classical
  simp [homologicalCheckZ, Matrix.vecMul, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type_right, eq_comm, mul_comm]

/-- Chain complex boundary condition `homologicalCheckX Q H_ℓ *ᵥ (w ᵥ* homologicalCheckZ Q H_ℓ)
= 0`. -/
@[simp] theorem homologicalCheckX_mulVec_vecMul_homologicalCheckZ (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (w : (ρZ × V) ⊕ (ιQ × E) → ZMod 2) :
    homologicalCheckX Q H_ℓ *ᵥ (w ᵥ* homologicalCheckZ Q H_ℓ) = 0 := by
  ext ⟨r, v⟩; simp only [homologicalCheckX_mulVec, vecMul_homologicalCheckZ_inl,
    vecMul_homologicalCheckZ_inr, Pi.zero_apply]
  have h1 : (Q.hX *ᵥ fun q ↦
      ((fun sz ↦ w (Sum.inl (sz, v))) ᵥ* Q.hZ) q + (H_ℓ *ᵥ fun e ↦ w (Sum.inr (q, e))) v) r =
      (Q.hX *ᵥ fun q ↦ (H_ℓ *ᵥ fun e ↦ w (Sum.inr (q, e))) v) r := by
    change (Q.hX *ᵥ (((fun sz ↦ w (Sum.inl (sz, v))) ᵥ* Q.hZ) +
        fun q ↦ (H_ℓ *ᵥ fun e ↦ w (Sum.inr (q, e))) v)) r = _
    rw [mulVec_add, Pi.add_apply, ← mulVec_transpose, mulVec_mulVec, Q.comm, zero_mulVec,
      Pi.zero_apply, zero_add]
  rw [h1]; have hswap : (Q.hX *ᵥ fun q ↦ (H_ℓ *ᵥ fun e ↦ w (Sum.inr (q, e))) v) r =
      (H_ℓ *ᵥ fun e ↦ (Q.hX *ᵥ fun q ↦ w (Sum.inr (q, e))) r) v := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hswap, CharTwo.add_self_eq_zero]

/-- CSS orthogonality $\partial_1 (\partial_2^T)^T = 0$ for the homological product complex. -/
theorem homologicalCheckX_mul_transpose_homologicalCheckZ (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) : homologicalCheckX Q H_ℓ * (homologicalCheckZ Q H_ℓ)ᵀ = 0 := by
  rw [← Matrix.generatedBy_le_checkedBy_iff]
  intro x hx; obtain ⟨w, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
  rw [Matrix.mem_checkedBy_iff]; exact homologicalCheckX_mulVec_vecMul_homologicalCheckZ Q H_ℓ w

/-- The homological product CSS code $Q \times R$ of `Q` with a 1-complex `H_ℓ`. -/
def homologicalProductCSS (Q : CSSCode ρX ρZ ιQ) (H_ℓ : Matrix V E (ZMod 2)) :
    CSSCode (ρX × V) ((ρZ × V) ⊕ (ιQ × E)) ((ιQ × V) ⊕ (ρX × E)) where
  hX := homologicalCheckX Q H_ℓ
  hZ := homologicalCheckZ Q H_ℓ
  comm := homologicalCheckX_mul_transpose_homologicalCheckZ Q H_ℓ
/-- The `X`-check matrix of `homologicalProductCSS Q H_ℓ` is `homologicalCheckX Q H_ℓ`. -/
@[simp] theorem homologicalProductCSS_hX (Q : CSSCode ρX ρZ ιQ) (H_ℓ : Matrix V E (ZMod 2)) :
    (homologicalProductCSS Q H_ℓ).hX = homologicalCheckX Q H_ℓ := by rfl
/-- The `Z`-check matrix of `homologicalProductCSS Q H_ℓ` is `homologicalCheckZ Q H_ℓ`. -/
@[simp] theorem homologicalProductCSS_hZ (Q : CSSCode ρX ρZ ιQ) (H_ℓ : Matrix V E (ZMod 2)) :
    (homologicalProductCSS Q H_ℓ).hZ = homologicalCheckZ Q H_ℓ := by rfl

/-- The star-graph distance-balanced CSS code `homologicalProductCSS Q (starRepMatrix m)`. -/
def starDistBalancedCSS (Q : CSSCode ρX ρZ ιQ) (m : ℕ) :
    CSSCode (ρX × Fin (m + 1)) ((ρZ × Fin (m + 1)) ⊕ (ιQ × Fin m))
      ((ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)) :=
  homologicalProductCSS Q (starRepMatrix m)
/-- Definitional expansion of `starDistBalancedCSS`. -/
theorem starDistBalancedCSS_def (Q : CSSCode ρX ρZ ιQ) (m : ℕ) :
    starDistBalancedCSS Q m = homologicalProductCSS Q (starRepMatrix m) := by rfl
/-- The line-graph distance-balanced CSS code `homologicalProductCSS Q (lineRepMatrix m)`. -/
def lineDistBalancedCSS (Q : CSSCode ρX ρZ ιQ) (m : ℕ) :
    CSSCode (ρX × Fin (m + 1)) ((ρZ × Fin (m + 1)) ⊕ (ιQ × Fin m))
      ((ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)) :=
  homologicalProductCSS Q (lineRepMatrix m)
/-- Definitional expansion of `lineDistBalancedCSS`. -/
theorem lineDistBalancedCSS_def (Q : CSSCode ρX ρZ ιQ) (m : ℕ) :
    lineDistBalancedCSS Q m = homologicalProductCSS Q (lineRepMatrix m) := by rfl

/-- Exact row weight of `homologicalCheckX Q H_ℓ` at `(r, v) : ρX × V`. -/
@[simp, grind =] theorem rowWeight_homologicalCheckX (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (p : ρX × V) :
    rowWeight (homologicalCheckX Q H_ℓ) p = rowWeight Q.hX p.1 + rowWeight H_ℓ p.2 := by
  classical
  rcases p with ⟨r, v⟩
  rw [rowWeight_def, rowWeight_def, rowWeight_def, hammingNorm_sum_type,
    hammingNorm_prod_eq_sum_snd, hammingNorm_prod_eq_sum_fst]
  simp [homologicalCheckX, Matrix.row, hammingNorm_ite_const]
/-- Exact row weight of `homologicalCheckZ Q H_ℓ` at a $Z$-check `Sum.inl (sz, v)`. -/
@[simp, grind =] theorem rowWeight_homologicalCheckZ_inl (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (sz : ρZ) (v : V) :
    rowWeight (homologicalCheckZ Q H_ℓ) (Sum.inl (sz, v)) = rowWeight Q.hZ sz := by
  classical
  rw [rowWeight_def, rowWeight_def, hammingNorm_sum_type, hammingNorm_prod_eq_sum_snd]
  simp [homologicalCheckZ, Matrix.row, Function.comp_def, hammingNorm_ite_const]
/-- Exact row weight of `homologicalCheckZ Q H_ℓ` at a $Z$-check `Sum.inr (q, e)`. -/
@[simp, grind =] theorem rowWeight_homologicalCheckZ_inr (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (q : ιQ) (e : E) :
    rowWeight (homologicalCheckZ Q H_ℓ) (Sum.inr (q, e)) = colWeight H_ℓ e + colWeight Q.hX q := by
  classical
  rw [rowWeight_def, colWeight_def, colWeight_def, hammingNorm_sum_type,
    hammingNorm_prod_eq_sum_fst, hammingNorm_prod_eq_sum_snd]
  simp [homologicalCheckZ, Matrix.row, hammingNorm_ite_const]; rfl
/-- Exact column weight of `homologicalCheckZ Q H_ℓ` at a qubit `Sum.inl (q, v)`. -/
@[simp, grind =] theorem colWeight_homologicalCheckZ_inl (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (q : ιQ) (v : V) :
    colWeight (homologicalCheckZ Q H_ℓ) (Sum.inl (q, v)) = colWeight Q.hZ q + rowWeight H_ℓ v := by
  classical
  rw [colWeight_def, colWeight_def, rowWeight_def, hammingNorm_sum_type,
    hammingNorm_prod_eq_sum_snd, hammingNorm_prod_eq_sum_fst]
  simp [homologicalCheckZ, Matrix.row, hammingNorm_ite_const]; rfl
/-- Exact column weight of `homologicalCheckZ Q H_ℓ` at a qubit `Sum.inr (r, e)`. -/
@[simp, grind =] theorem colWeight_homologicalCheckZ_inr (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix V E (ZMod 2)) (r : ρX) (e : E) :
    colWeight (homologicalCheckZ Q H_ℓ) (Sum.inr (r, e)) = rowWeight Q.hX r := by
  classical
  rw [colWeight_def, rowWeight_def, hammingNorm_sum_type, hammingNorm_prod_eq_sum_snd,
    hammingNorm_prod_eq_sum_snd]
  simp [homologicalCheckZ, Matrix.row, hammingNorm_ite_const]

/-- Every `Sum.inl (sz, v)` $Z$-check of `starDistBalancedCSS Q m` has weight `rowWeight Q.hZ
sz`. -/
@[simp, grind =] theorem rowWeight_hZ_starDistBalancedCSS_inl (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (sz : ρZ) (v : Fin (m + 1)) :
    rowWeight (starDistBalancedCSS Q m).hZ (Sum.inl (sz, v)) = rowWeight Q.hZ sz :=
  rowWeight_homologicalCheckZ_inl Q (starRepMatrix m) sz v
/-- Every `Sum.inr (q, j)` $Z$-check of `starDistBalancedCSS Q m` has weight `2 + colWeight Q.hX
q`. -/
@[simp, grind =] theorem rowWeight_hZ_starDistBalancedCSS_inr (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (q : ιQ) (j : Fin m) :
    rowWeight (starDistBalancedCSS Q m).hZ (Sum.inr (q, j)) = 2 + colWeight Q.hX q := by
  simp [starDistBalancedCSS]
/-- Every qubit `Sum.inl (q, v)` of `starDistBalancedCSS Q m` has $X$-column weight `colWeight
Q.hX q`. -/
@[simp, grind =] theorem colWeight_hX_starDistBalancedCSS_inl (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (q : ιQ) (v : Fin (m + 1)) :
    colWeight (starDistBalancedCSS Q m).hX (Sum.inl (q, v)) = colWeight Q.hX q :=
  colWeight_homologicalCheckX_inl Q (starRepMatrix m) q v
/-- Every qubit `Sum.inr (r, j)` of `starDistBalancedCSS Q m` has $X$-column weight `2`. -/
@[simp, grind =] theorem colWeight_hX_starDistBalancedCSS_inr (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (r : ρX) (j : Fin m) :
    colWeight (starDistBalancedCSS Q m).hX (Sum.inr (r, j)) = 2 := by simp [starDistBalancedCSS]
/-- Non-hub qubits `Sum.inl (q, Fin.castSucc j)` have $Z$-column weight `colWeight Q.hZ q + 1`. -/
@[simp, grind =] theorem colWeight_hZ_starDistBalancedCSS_inl_castSucc (Q : CSSCode ρX ρZ ιQ)
    (m : ℕ) (q : ιQ) (j : Fin m) :
    colWeight (starDistBalancedCSS Q m).hZ (Sum.inl (q, Fin.castSucc j)) =
      colWeight Q.hZ q + 1 := by simp [starDistBalancedCSS]
/-- Star-hub qubits `Sum.inl (q, Fin.last m)` have $Z$-column weight `colWeight Q.hZ q + m`. -/
@[simp, grind =] theorem colWeight_hZ_starDistBalancedCSS_inl_last (Q : CSSCode ρX ρZ ιQ)
    (m : ℕ) (q : ιQ) : colWeight (starDistBalancedCSS Q m).hZ (Sum.inl (q, Fin.last m)) =
      colWeight Q.hZ q + m := by simp [starDistBalancedCSS]
/-- Every qubit `Sum.inr (r, j)` of `starDistBalancedCSS Q m` has $Z$-column weight `rowWeight
Q.hX r`. -/
@[simp, grind =] theorem colWeight_hZ_starDistBalancedCSS_inr (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (r : ρX) (j : Fin m) :
    colWeight (starDistBalancedCSS Q m).hZ (Sum.inr (r, j)) = rowWeight Q.hX r :=
  colWeight_homologicalCheckZ_inr Q (starRepMatrix m) r j
/-- Non-hub $X$-checks `(r, Fin.castSucc j)` of `starDistBalancedCSS Q m` have weight `rowWeight
Q.hX r + 1`. -/
@[simp, grind =] theorem rowWeight_hX_starDistBalancedCSS_castSucc (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (r : ρX) (j : Fin m) :
    rowWeight (starDistBalancedCSS Q m).hX (r, Fin.castSucc j) = rowWeight Q.hX r + 1 := by
  simp [starDistBalancedCSS]
/-- Star-hub $X$-checks `(r, Fin.last m)` of `starDistBalancedCSS Q m` have weight `rowWeight
Q.hX r + m`. -/
@[simp, grind =] theorem rowWeight_hX_starDistBalancedCSS_last (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (r : ρX) : rowWeight (starDistBalancedCSS Q m).hX (r, Fin.last m) = rowWeight Q.hX r + m := by
  simp [starDistBalancedCSS]

/-- If `Q.hX` and `Q.hZ` have locality `≤ w`, then `lineDistBalancedCSS Q m` has locality `≤ w +
2`. -/
theorem hasLocalityLe_lineDistBalancedCSS {Q : CSSCode ρX ρZ ιQ} {w : ℕ}
    (hX : HasLocalityLe Q.hX w) (hZ : HasLocalityLe Q.hZ w) (m : ℕ) :
    HasLocalityLe (lineDistBalancedCSS Q m).hX (w + 2) ∧
      HasLocalityLe (lineDistBalancedCSS Q m).hZ (w + 2) := by
  rw [hasLocalityLe_iff] at hX hZ
  rcases hX with ⟨hXrow, hXcol⟩; rcases hZ with ⟨hZrow, hZcol⟩
  rw [hasRowWeightLe_iff] at hXrow hZrow; rw [hasColWeightLe_iff] at hXcol hZcol
  refine ⟨hasLocalityLe_iff.mpr ⟨hasRowWeightLe_iff.mpr ?_, hasColWeightLe_iff.mpr ?_⟩,
    hasLocalityLe_iff.mpr ⟨hasRowWeightLe_iff.mpr ?_, hasColWeightLe_iff.mpr ?_⟩⟩
  · rintro ⟨r, v⟩
    simp only [lineDistBalancedCSS, homologicalProductCSS_hX, rowWeight_homologicalCheckX]
    exact Nat.add_le_add (hXrow r) (rowWeight_lineRepMatrix_le m v)
  · rintro (⟨q, v⟩ | ⟨r, j⟩)
    · simp only [lineDistBalancedCSS, homologicalProductCSS_hX, colWeight_homologicalCheckX_inl]
      exact (hXcol q).trans (Nat.le_add_right w 2)
    · simp only [lineDistBalancedCSS, homologicalProductCSS_hX, colWeight_homologicalCheckX_inr,
        colWeight_lineRepMatrix]; omega
  · rintro (⟨sz, v⟩ | ⟨q, j⟩)
    · simp only [lineDistBalancedCSS, homologicalProductCSS_hZ, rowWeight_homologicalCheckZ_inl]
      exact (hZrow sz).trans (Nat.le_add_right w 2)
    · simp only [lineDistBalancedCSS, homologicalProductCSS_hZ, rowWeight_homologicalCheckZ_inr,
        colWeight_lineRepMatrix]; have := hXcol q; omega
  · rintro (⟨q, v⟩ | ⟨r, j⟩)
    · simp only [lineDistBalancedCSS, homologicalProductCSS_hZ, colWeight_homologicalCheckZ_inl]
      exact Nat.add_le_add (hZcol q) (rowWeight_lineRepMatrix_le m v)
    · simp only [lineDistBalancedCSS, homologicalProductCSS_hZ, colWeight_homologicalCheckZ_inr]
      exact (hXrow r).trans (Nat.le_add_right w 2)

end HomologicalProduct

/-! ### Section 3: Exact Dimension and Distance of Distance-Balanced CSS Codes -/

section DimensionAndDistance
variable {ρX ρZ ιQ : Type*} {m : ℕ}

@[simp] private lemma mulVec_const_zero {α β : Type*} [Fintype β] (M : Matrix α β (ZMod 2)) :
    M *ᵥ (fun _ ↦ 0) = 0 := M.mulVec_zero
@[simp] private lemma vecMul_const_zero {α β : Type*} [Fintype α] (M : Matrix α β (ZMod 2)) :
    (fun _ ↦ 0) ᵥ* M = 0 := M.zero_vecMul

/-- The `v`-slice $x_v \in \mathbb{F}_2^{\iota_Q}$ of a 1-chain `c`. -/
def sliceAt (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) (v : Fin (m + 1)) :
    ιQ → ZMod 2 := fun q ↦ c (Sum.inl (q, v))
/-- Definitional expansion of `sliceAt`. -/
theorem sliceAt_def (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) (v : Fin (m + 1)) :
    sliceAt c v = fun q ↦ c (Sum.inl (q, v)) := by rfl
/-- Pointwise evaluation of `sliceAt`. -/
@[simp, grind =] theorem sliceAt_apply (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2)
    (v : Fin (m + 1)) (q : ιQ) : sliceAt c v q = c (Sum.inl (q, v)) := by rfl

/-- The slice-sum map $\bar{x} = \sum_{v \in \mathrm{Fin}(m+1)} x_v$ projecting `c` to
$\mathbb{F}_2^{\iota_Q}$. -/
def sliceSum (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) : ιQ → ZMod 2 :=
  fun q ↦ ∑ v : Fin (m + 1), c (Sum.inl (q, v))
/-- Definitional expansion of `sliceSum`. -/
theorem sliceSum_def (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    sliceSum c = fun q ↦ ∑ v : Fin (m + 1), c (Sum.inl (q, v)) := by rfl
/-- Pointwise evaluation of `sliceSum`. -/
@[simp, grind =] theorem sliceSum_apply (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2)
    (q : ιQ) : sliceSum c q = ∑ v : Fin (m + 1), c (Sum.inl (q, v)) := by rfl
/-- `sliceSum c` is the sum of the slices `sliceAt c v` over `v : Fin (m + 1)`. -/
theorem sliceSum_eq_sum_sliceAt (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    sliceSum c = ∑ v : Fin (m + 1), sliceAt c v := by ext q; simp
/-- Additivity of `sliceSum`. -/
@[simp] theorem sliceSum_add (c₁ c₂ : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    sliceSum (c₁ + c₂) = sliceSum c₁ + sliceSum c₂ := by ext q; simp [Finset.sum_add_distrib]
/-- Subtraction on `sliceSum`. -/
@[simp] theorem sliceSum_sub (c₁ c₂ : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    sliceSum (c₁ - c₂) = sliceSum c₁ - sliceSum c₂ := by ext q; simp [Finset.sum_sub_distrib]
/-- `sliceSum` maps `0` to `0`. -/
@[simp] theorem sliceSum_zero :
    sliceSum (0 : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) = 0 := by ext q; simp

/-- The zero-slice embedding $x \mapsto (x \otimes v_0, 0)$ into 1-chains. -/
def embedSlice0 (x : ιQ → ZMod 2) : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2 :=
  Sum.elim (fun p ↦ if p.2 = 0 then x p.1 else 0) 0
/-- Definitional expansion of `embedSlice0`. -/
theorem embedSlice0_def (x : ιQ → ZMod 2) : embedSlice0 (ρX := ρX) (m := m) x =
      Sum.elim (fun p ↦ if p.2 = 0 then x p.1 else 0) 0 := by rfl
/-- Evaluation of `embedSlice0` on `Sum.inl (q, v)`. -/
@[simp, grind =] theorem embedSlice0_inl (x : ιQ → ZMod 2) (q : ιQ) (v : Fin (m + 1)) :
    embedSlice0 (ρX := ρX) (m := m) x (Sum.inl (q, v)) = if v = 0 then x q else 0 := by rfl
/-- Evaluation of `embedSlice0` on `Sum.inr p`. -/
@[simp, grind =] theorem embedSlice0_inr (x : ιQ → ZMod 2) (p : ρX × Fin m) :
    embedSlice0 (ρX := ρX) (m := m) x (Sum.inr p) = 0 := by rfl
/-- `sliceSum` is a left inverse of `embedSlice0`. -/
@[simp] theorem sliceSum_embedSlice0 (x : ιQ → ZMod 2) :
    sliceSum (embedSlice0 (ρX := ρX) (m := m) x) = x := by ext q; simp
/-- Additivity of `embedSlice0`. -/
@[simp] theorem embedSlice0_add (x₁ x₂ : ιQ → ZMod 2) : embedSlice0 (ρX := ρX) (m := m) (x₁ + x₂) =
      embedSlice0 (ρX := ρX) (m := m) x₁ + embedSlice0 (ρX := ρX) (m := m) x₂ := by
  ext (⟨q, v⟩ | p)
  · by_cases hv : v = 0 <;> simp [hv]
  · simp

/-- The diagonal repetition embedding $x \mapsto (x \otimes \sum_v v, 0)$ into 1-chains. -/
def replicateSlice (x : ιQ → ZMod 2) : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2 :=
  Sum.elim (fun p ↦ x p.1) 0
/-- Definitional expansion of `replicateSlice`. -/
theorem replicateSlice_def (x : ιQ → ZMod 2) :
    replicateSlice (ρX := ρX) (m := m) x = Sum.elim (fun p ↦ x p.1) 0 := by rfl
/-- Evaluation of `replicateSlice` on `Sum.inl (q, v)`. -/
@[simp, grind =] theorem replicateSlice_inl (x : ιQ → ZMod 2) (q : ιQ) (v : Fin (m + 1)) :
    replicateSlice (ρX := ρX) (m := m) x (Sum.inl (q, v)) = x q := by rfl
/-- Evaluation of `replicateSlice` on `Sum.inr p`. -/
@[simp, grind =] theorem replicateSlice_inr (x : ιQ → ZMod 2) (p : ρX × Fin m) :
    replicateSlice (ρX := ρX) (m := m) x (Sum.inr p) = 0 := by rfl
/-- Every slice `sliceAt (replicateSlice x) v` equals `x`. -/
@[simp] theorem sliceAt_replicateSlice (x : ιQ → ZMod 2) (v : Fin (m + 1)) :
    sliceAt (replicateSlice (ρX := ρX) (m := m) x) v = x := by rfl

variable [Fintype ρX] [Fintype ρZ] [Fintype ιQ]

/-- `embedSlice0` preserves Hamming weight. -/
@[simp] theorem hammingNorm_embedSlice0 (x : ιQ → ZMod 2) :
    hammingNorm (embedSlice0 (ρX := ρX) (m := m) x) = hammingNorm x := by
  rw [hammingNorm_sum_type, hammingNorm_prod_eq_sum_snd]
  simp [embedSlice0, Function.comp_def, hammingNorm_ite_const]
/-- `replicateSlice` multiplies Hamming weight by `m + 1`. -/
@[simp] theorem hammingNorm_replicateSlice (x : ιQ → ZMod 2) :
    hammingNorm (replicateSlice (ρX := ρX) (m := m) x) = (m + 1) * hammingNorm x := by
  rw [hammingNorm_sum_type, hammingNorm_prod_eq_sum_snd]; simp [replicateSlice, Function.comp_def]
/-- The sum of the Hamming weights of all slices `sliceAt c v` is at most `hammingNorm c`. -/
theorem sum_hammingNorm_sliceAt_le (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    (∑ v : Fin (m + 1), hammingNorm (sliceAt c v)) ≤ hammingNorm c := by
  rw [hammingNorm_sum_type, hammingNorm_prod_eq_sum_snd]; exact Nat.le_add_right _ _
/-- The Hamming weight of `sliceSum c` is at most `hammingNorm c`. -/
theorem hammingNorm_sliceSum_le (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    hammingNorm (sliceSum c) ≤ hammingNorm c := by
  rw [sliceSum_eq_sum_sliceAt]
  exact (hammingNorm_sum_le Finset.univ (sliceAt c)).trans (sum_hammingNorm_sliceAt_le c)
private lemma cosetMinWeight_eq_mul_of_bounds {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (C₁ D₁ : TauCeti.LinearCode (ZMod 2) ι₁) (C₂ D₂ : TauCeti.LinearCode (ZMod 2) ι₂) (k : ℕ)
    (h_lower : ∀ c ∈ C₁, c ∉ D₁ → ∃ x ∈ C₂, x ∉ D₂ ∧ k * hammingNorm x ≤ hammingNorm c)
    (h_upper : ∀ x ∈ C₂, x ∉ D₂ → ∃ c ∈ C₁, c ∉ D₁ ∧ hammingNorm c ≤ k * hammingNorm x) :
    cosetMinWeight C₁ D₁ = k * cosetMinWeight C₂ D₂ := by
  rcases Set.eq_empty_or_nonempty ((C₂ : Set (ι₂ → ZMod 2)) \ (D₂ : Set (ι₂ → ZMod 2))) with
    hempty2 | hne2
  · have hempty1 : ((C₁ : Set (ι₁ → ZMod 2)) \ (D₁ : Set (ι₁ → ZMod 2))) = ∅ := by
      ext c; simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_empty_iff_false, iff_false, not_and,
        Classical.not_not]
      intro hcC; by_contra hcD
      obtain ⟨x, hxC, hxD, _⟩ := h_lower c hcC hcD
      have hx : x ∈ ((C₂ : Set (ι₂ → ZMod 2)) \ (D₂ : Set (ι₂ → ZMod 2))) := ⟨hxC, hxD⟩
      rw [hempty2] at hx; exact hx
    simp [cosetMinWeight_def, hempty1, hempty2]
  · have ⟨x₀, hx₀C, hx₀D⟩ := hne2
    obtain ⟨c₀, hc₀C, hc₀D, _⟩ := h_upper x₀ hx₀C hx₀D
    have hne1 : ((C₁ : Set (ι₁ → ZMod 2)) \ (D₁ : Set (ι₁ → ZMod 2))).Nonempty := ⟨c₀, hc₀C, hc₀D⟩
    apply le_antisymm
    · have hmem2 := Nat.sInf_mem (Set.Nonempty.image hammingNorm hne2)
      rcases (Set.mem_image _ _ _).mp hmem2 with ⟨x, ⟨hxC, hxD⟩, hnorm⟩
      obtain ⟨c, hcC, hcD, hle⟩ := h_upper x hxC hxD; rw [cosetMinWeight_def C₂ D₂, ← hnorm]
      exact (cosetMinWeight_le hcC hcD).trans hle
    · have hmem1 := Nat.sInf_mem (Set.Nonempty.image hammingNorm hne1)
      rcases (Set.mem_image _ _ _).mp hmem1 with ⟨c, ⟨hcC, hcD⟩, hnorm⟩
      obtain ⟨x, hxC, hxD, hle⟩ := h_lower c hcC hcD; rw [cosetMinWeight_def C₁ D₁, ← hnorm]
      exact (Nat.mul_le_mul_left k (cosetMinWeight_le hxC hxD)).trans hle

/-! #### General Homology and Cohomology Reduction for Repetition Matrices -/

/-- The 2-chain $w = (0, (I_{\iota_Q} \otimes R)x)$ reducing a 1-chain `c` modulo `cZDual`. -/
def reduceChain (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2))
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) : (ρZ × Fin (m + 1)) ⊕ (ιQ × Fin m) → ZMod 2 :=
  Sum.elim 0 fun p ↦ (R *ᵥ fun v ↦ c (Sum.inl (p.1, v))) p.2
/-- The reduced 1-chain $\bar{c} = c + \partial_2(\mathrm{reduceChain}\ R\ c)$ concentrated on
slice `0`. -/
def reducedWord (Q : CSSCode ρX ρZ ιQ) (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2))
    (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2)) (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2 :=
  c + (reduceChain (ρZ := ρZ) R c ᵥ* homologicalCheckZ Q H_ℓ)
/-- The right ($\rho_X \times \mathrm{Fin}\,m$) component $\bar{y}$ of `reducedWord Q H_ℓ R c`. -/
def reducedInr (Q : CSSCode ρX ρZ ιQ) (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2))
    (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2))
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) : ρX × Fin m → ZMod 2 :=
  fun p ↦ reducedWord Q H_ℓ R c (Sum.inr p)
private lemma sum_homologicalCheckX_mulVec (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2))
    (hsum : ∀ e : Fin m → ZMod 2, (∑ v : Fin (m + 1), (H_ℓ *ᵥ e) v) = 0)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) (r : ρX) :
    (∑ v : Fin (m + 1), (homologicalCheckX Q H_ℓ *ᵥ c) (r, v)) = (Q.hX *ᵥ sliceSum c) r := by
  simp only [homologicalCheckX_mulVec, Finset.sum_add_distrib, hsum, add_zero]
  simp only [Matrix.mulVec, dotProduct, sliceSum_apply, Finset.mul_sum]; rw [Finset.sum_comm]

/-- Syndrome weight of `sliceSum c` under `Q.hX` is at most that of `c` under `homologicalCheckX
Q H_ℓ`. -/
theorem hammingNorm_hX_sliceSum_le (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2))
    (hsum : ∀ e : Fin m → ZMod 2, (∑ v : Fin (m + 1), (H_ℓ *ᵥ e) v) = 0)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    hammingNorm (Q.hX *ᵥ sliceSum c) ≤ hammingNorm (homologicalCheckX Q H_ℓ *ᵥ c) := by
  have hEq : Q.hX *ᵥ sliceSum c =
      ∑ v : Fin (m + 1), fun r ↦ (homologicalCheckX Q H_ℓ *ᵥ c) (r, v) := by
    ext r; rw [Finset.sum_apply, sum_homologicalCheckX_mulVec Q H_ℓ hsum c r]
  rw [hEq, hammingNorm_prod_eq_sum_snd (homologicalCheckX Q H_ℓ *ᵥ c)]
  exact hammingNorm_sum_le Finset.univ _
private lemma sliceSum_mem_cX_of_mem_cX (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2))
    (hsum : ∀ e : Fin m → ZMod 2, (∑ v : Fin (m + 1), (H_ℓ *ᵥ e) v) = 0)
    {c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2}
    (hc : c ∈ (homologicalProductCSS Q H_ℓ).cX) : sliceSum c ∈ Q.cX := by
  rw [CSSCode.cX_def, homologicalProductCSS_hX, Matrix.mem_checkedBy_iff] at hc
  rw [CSSCode.cX_def, Matrix.mem_checkedBy_iff]
  ext r; rw [← sum_homologicalCheckX_mulVec Q H_ℓ hsum c r, hc]; simp
private lemma sliceSum_mem_cZDual_of_mem_cZDual (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2))
    (hsum : ∀ e : Fin m → ZMod 2, (∑ v : Fin (m + 1), (H_ℓ *ᵥ e) v) = 0)
    {c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2}
    (hc : c ∈ (homologicalProductCSS Q H_ℓ).cZDual) : sliceSum c ∈ Q.cZDual := by
  rw [CSSCode.cZDual_def, Matrix.mem_generatedBy_iff] at hc ⊢
  obtain ⟨w, rfl⟩ := hc
  refine ⟨fun sz ↦ ∑ v : Fin (m + 1), w (Sum.inl (sz, v)), ?_⟩
  ext q; rw [sliceSum_apply]; simp_rw [homologicalProductCSS_hZ, vecMul_homologicalCheckZ_inl]
  rw [Finset.sum_add_distrib, hsum, add_zero]
  simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
private lemma homologicalCheckX_mulVec_embedSlice0 (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) (x : ιQ → ZMod 2) (p : ρX × Fin (m + 1)) :
    (homologicalCheckX Q H_ℓ *ᵥ embedSlice0 x) p = if p.2 = 0 then (Q.hX *ᵥ x) p.1 else 0 := by
  rcases p with ⟨r, v⟩; rw [homologicalCheckX_mulVec]; by_cases hv : v = 0 <;> simp [hv]
private lemma embedSlice0_mem_cX_iff (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) (x : ιQ → ZMod 2) :
    embedSlice0 x ∈ (homologicalProductCSS Q H_ℓ).cX ↔ x ∈ Q.cX := by
  rw [CSSCode.cX_def, CSSCode.cX_def, Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff,
    funext_iff, funext_iff]
  simp only [Prod.forall, homologicalProductCSS_hX, homologicalCheckX_mulVec_embedSlice0,
    Pi.zero_apply]
  exact ⟨fun h r ↦ by simpa using h r 0, fun h r v ↦ by split_ifs <;> simp [h r]⟩
private lemma embedSlice0_mem_cZDual_of_mem_cZDual (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) {x : ιQ → ZMod 2} (hx : x ∈ Q.cZDual) :
    embedSlice0 x ∈ (homologicalProductCSS Q H_ℓ).cZDual := by
  rw [CSSCode.cZDual_def, Matrix.mem_generatedBy_iff] at hx ⊢
  obtain ⟨s, rfl⟩ := hx
  refine ⟨Sum.elim (fun p ↦ if p.2 = 0 then s p.1 else 0) 0, ?_⟩
  ext (⟨q, v⟩ | ⟨r, j⟩)
  · rw [homologicalProductCSS_hZ, vecMul_homologicalCheckZ_inl]
    by_cases hv : v = 0 <;> simp [hv]
  · rw [homologicalProductCSS_hZ, vecMul_homologicalCheckZ_inr]; simp
private lemma reducedWord_sub_mem_cZDual (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2))
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    reduceChain (ρZ := ρZ) R c ᵥ* homologicalCheckZ Q H_ℓ ∈
      (homologicalProductCSS Q H_ℓ).cZDual := by
  rw [CSSCode.cZDual_def, Matrix.mem_generatedBy_iff]; exact ⟨reduceChain R c, rfl⟩
private lemma reducedWord_inl (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2))
    (hred : ∀ z : Fin (m + 1) → ZMod 2,
      z + H_ℓ *ᵥ (R *ᵥ z) = fun v ↦ if v = 0 then ∑ u : Fin (m + 1), z u else 0)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) (q : ιQ) (v : Fin (m + 1)) :
    reducedWord Q H_ℓ R c (Sum.inl (q, v)) = if v = 0 then sliceSum c q else 0 := by
  have h := congrFun (hred fun u ↦ c (Sum.inl (q, u))) v
  rw [reducedWord, Pi.add_apply, vecMul_homologicalCheckZ_inl]
  simpa [reduceChain, sliceSum_apply] using h
private lemma reducedWord_eq_embedSlice0_add_inr (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2))
    (hred : ∀ z : Fin (m + 1) → ZMod 2,
      z + H_ℓ *ᵥ (R *ᵥ z) = fun v ↦ if v = 0 then ∑ u : Fin (m + 1), z u else 0)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) : reducedWord Q H_ℓ R c =
      embedSlice0 (sliceSum c) +
        Sum.elim (0 : ιQ × Fin (m + 1) → ZMod 2) (reducedInr Q H_ℓ R c) := by
  ext (⟨q, v⟩ | ⟨r, j⟩)
  · simp [reducedWord_inl Q H_ℓ R hred c q v]
  · simp [reducedInr]
private lemma homologicalCheckX_mulVec_reducedWord (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2))
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    homologicalCheckX Q H_ℓ *ᵥ reducedWord Q H_ℓ R c = homologicalCheckX Q H_ℓ *ᵥ c := by
  rw [reducedWord, mulVec_add, homologicalCheckX_mulVec_vecMul_homologicalCheckZ, add_zero]
private lemma reducedInr_eq_mulVec_syndrome (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2))
    (hleft : ∀ e : Fin m → ZMod 2, R *ᵥ (H_ℓ *ᵥ e) = e) (hred : ∀ z : Fin (m + 1) → ZMod 2,
      z + H_ℓ *ᵥ (R *ᵥ z) = fun v ↦ if v = 0 then ∑ u : Fin (m + 1), z u else 0)
    (hR0 : ∀ j : Fin m, R j 0 = 0) (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) (r : ρX) :
    (fun j ↦ reducedInr Q H_ℓ R c (r, j)) = R *ᵥ fun v ↦ (homologicalCheckX Q H_ℓ *ᵥ c) (r, v) := by
  have hsyn : (fun v ↦ (homologicalCheckX Q H_ℓ *ᵥ c) (r, v)) =
      (fun v : Fin (m + 1) ↦ if v = 0 then (Q.hX *ᵥ sliceSum c) r else 0) +
        (H_ℓ *ᵥ fun j ↦ reducedInr Q H_ℓ R c (r, j)) := by
    ext v; rw [← homologicalCheckX_mulVec_reducedWord Q H_ℓ R c,
      reducedWord_eq_embedSlice0_add_inr Q H_ℓ R hred c, mulVec_add, Pi.add_apply,
      homologicalCheckX_mulVec_embedSlice0]
    simp [homologicalCheckX_mulVec]
  rw [hsyn, mulVec_add, hleft]
  have h0 : R *ᵥ (fun v : Fin (m + 1) ↦ if v = 0 then (Q.hX *ᵥ sliceSum c) r else 0) = 0 := by
    ext j; simp [Matrix.mulVec, dotProduct, hR0 j]
  rw [h0, zero_add]
private lemma reducedWord_eq_embedSlice0_of_mem_cX (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2))
    (hleft : ∀ e : Fin m → ZMod 2, R *ᵥ (H_ℓ *ᵥ e) = e) (hred : ∀ z : Fin (m + 1) → ZMod 2,
      z + H_ℓ *ᵥ (R *ᵥ z) = fun v ↦ if v = 0 then ∑ u : Fin (m + 1), z u else 0)
    (hR0 : ∀ j : Fin m, R j 0 = 0) {c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2}
    (hc : c ∈ (homologicalProductCSS Q H_ℓ).cX) :
    reducedWord Q H_ℓ R c = embedSlice0 (sliceSum c) := by
  have hc0 : homologicalCheckX Q H_ℓ *ᵥ c = 0 := by
    rwa [CSSCode.cX_def, homologicalProductCSS_hX, Matrix.mem_checkedBy_iff] at hc
  have hinr : reducedInr Q H_ℓ R c = 0 := by
    ext ⟨r, j⟩; have hr := congrFun (reducedInr_eq_mulVec_syndrome Q H_ℓ R hleft hred hR0 c r) j
    rw [hr, hc0]; simp
  rw [reducedWord_eq_embedSlice0_add_inr Q H_ℓ R hred c, hinr]; ext (⟨q, v⟩ | ⟨r, j⟩) <;> simp
private lemma mem_cZDual_iff_sliceSum_mem_cZDual_of_mem_cX (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2))
    (hsum : ∀ e : Fin m → ZMod 2, (∑ v : Fin (m + 1), (H_ℓ *ᵥ e) v) = 0)
    (hleft : ∀ e : Fin m → ZMod 2, R *ᵥ (H_ℓ *ᵥ e) = e) (hred : ∀ z : Fin (m + 1) → ZMod 2,
      z + H_ℓ *ᵥ (R *ᵥ z) = fun v ↦ if v = 0 then ∑ u : Fin (m + 1), z u else 0)
    (hR0 : ∀ j : Fin m, R j 0 = 0) {c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2}
    (hc : c ∈ (homologicalProductCSS Q H_ℓ).cX) :
    c ∈ (homologicalProductCSS Q H_ℓ).cZDual ↔ sliceSum c ∈ Q.cZDual := by
  refine ⟨sliceSum_mem_cZDual_of_mem_cZDual Q H_ℓ hsum, fun hslice ↦ ?_⟩
  have hembed := embedSlice0_mem_cZDual_of_mem_cZDual Q H_ℓ hslice
  have hred_eq := reducedWord_eq_embedSlice0_of_mem_cX Q H_ℓ R hleft hred hR0 hc
  have hdiff := reducedWord_sub_mem_cZDual Q H_ℓ R c; have hc_eq : c = reducedWord Q H_ℓ R c +
      (reduceChain (ρZ := ρZ) R c ᵥ* homologicalCheckZ Q H_ℓ) := by
    rw [reducedWord, add_assoc, bitvec_add_self, add_zero]
  rw [hc_eq, hred_eq]; exact (homologicalProductCSS Q H_ℓ).cZDual.add_mem hembed hdiff
private lemma logicalDim_homologicalProductCSS_eq (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2))
    (hsum : ∀ e : Fin m → ZMod 2, (∑ v : Fin (m + 1), (H_ℓ *ᵥ e) v) = 0)
    (hleft : ∀ e : Fin m → ZMod 2, R *ᵥ (H_ℓ *ᵥ e) = e) (hred : ∀ z : Fin (m + 1) → ZMod 2,
      z + H_ℓ *ᵥ (R *ᵥ z) = fun v ↦ if v = 0 then ∑ u : Fin (m + 1), z u else 0)
    (hR0 : ∀ j : Fin m, R j 0 = 0) : (homologicalProductCSS Q H_ℓ).logicalDim = Q.logicalDim := by
  let Q' := homologicalProductCSS Q H_ℓ
  let N' := Q'.cZDual.comap Q'.cX.subtype
  let N := Q.cZDual.comap Q.cX.subtype
  let f : Q'.cX →ₗ[ZMod 2] Q.cX :=
    { toFun := fun c ↦ ⟨sliceSum c.1, sliceSum_mem_cX_of_mem_cX Q H_ℓ hsum c.2⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext (sliceSum_add c₁.1 c₂.1)
      map_smul' := fun a c ↦ by ext q; simp [sliceSum_apply, Finset.mul_sum] }
  let g : Q.cX →ₗ[ZMod 2] Q'.cX :=
    { toFun := fun x ↦ ⟨embedSlice0 x.1, (embedSlice0_mem_cX_iff Q H_ℓ x.1).mpr x.2⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (embedSlice0_add x₁.1 x₂.1)
      map_smul' := fun a x ↦ by
        ext (⟨q, v⟩ | p)
        · by_cases hv : v = 0 <;> simp [hv]
        · simp }
  have hf : N' ≤ N.comap f := fun c hc ↦ sliceSum_mem_cZDual_of_mem_cZDual Q H_ℓ hsum hc
  have hg : N ≤ N'.comap g := fun x hx ↦ embedSlice0_mem_cZDual_of_mem_cZDual Q H_ℓ hx
  let fq := Submodule.mapQ N' N f hf
  let gq := Submodule.mapQ N N' g hg; have hfg : ∀ x : Q.cX ⧸ N, fq (gq x) = x := fun x ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N x
    apply (Submodule.Quotient.eq N).mpr; rw [Submodule.mem_comap]
    change sliceSum (embedSlice0 (ρX := ρX) (m := m) x.1) - x.1 ∈ Q.cZDual
    rw [sliceSum_embedSlice0, sub_self]; exact Q.cZDual.zero_mem
  have hgf : ∀ c : Q'.cX ⧸ N', gq (fq c) = c := fun c ↦ by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective N' c
    apply (Submodule.Quotient.eq N').mpr; rw [Submodule.mem_comap]
    change embedSlice0 (sliceSum c.1) - c.1 ∈ Q'.cZDual
    have hmem : embedSlice0 (sliceSum c.1) - c.1 ∈ Q'.cX :=
      Q'.cX.sub_mem ((embedSlice0_mem_cX_iff Q H_ℓ (sliceSum c.1)).mpr
        (sliceSum_mem_cX_of_mem_cX Q H_ℓ hsum c.2)) c.2
    rw [mem_cZDual_iff_sliceSum_mem_cZDual_of_mem_cX Q H_ℓ R hsum hleft hred hR0 hmem]
    rw [sliceSum_sub, sliceSum_embedSlice0, sub_self]; exact Q.cZDual.zero_mem
  have hequiv : (Q'.cX ⧸ N') ≃ₗ[ZMod 2] (Q.cX ⧸ N) :=
    LinearEquiv.ofLinearMap fq gq (LinearMap.ext hfg) (LinearMap.ext hgf)
  rw [← Q'.finrank_cX_quotient_cZDual, ← Q.finrank_cX_quotient_cZDual]; exact hequiv.finrank_eq
private lemma distX_homologicalProductCSS_eq (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2))
    (hsum : ∀ e : Fin m → ZMod 2, (∑ v : Fin (m + 1), (H_ℓ *ᵥ e) v) = 0)
    (hleft : ∀ e : Fin m → ZMod 2, R *ᵥ (H_ℓ *ᵥ e) = e) (hred : ∀ z : Fin (m + 1) → ZMod 2,
      z + H_ℓ *ᵥ (R *ᵥ z) = fun v ↦ if v = 0 then ∑ u : Fin (m + 1), z u else 0)
    (hR0 : ∀ j : Fin m, R j 0 = 0) : (homologicalProductCSS Q H_ℓ).distX = Q.distX := by
  rw [CSSCode.distX_def, CSSCode.distX_def, ← one_mul (cosetMinWeight Q.cX Q.cZDual)]
  refine cosetMinWeight_eq_mul_of_bounds _ _ _ _ 1 (fun c hcC hcD ↦ ?_) (fun x hxC hxD ↦ ?_)
  · refine ⟨sliceSum c, sliceSum_mem_cX_of_mem_cX Q H_ℓ hsum hcC, fun h ↦ hcD
      ((mem_cZDual_iff_sliceSum_mem_cZDual_of_mem_cX Q H_ℓ R hsum hleft hred hR0 hcC).mpr h), ?_⟩
    rw [one_mul]; exact hammingNorm_sliceSum_le c
  · have hcC : embedSlice0 x ∈ (homologicalProductCSS Q H_ℓ).cX :=
      (embedSlice0_mem_cX_iff Q H_ℓ x).mpr hxC
    refine ⟨embedSlice0 x, hcC, fun h ↦ hxD ?_, ?_⟩
    · have h' := sliceSum_mem_cZDual_of_mem_cZDual Q H_ℓ hsum h
      rwa [sliceSum_embedSlice0] at h'
    · rw [one_mul, hammingNorm_embedSlice0]
private lemma add_transpose_mulVec_transpose_mulVec
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2))
    (hred : ∀ z : Fin (m + 1) → ZMod 2,
      z + H_ℓ *ᵥ (R *ᵥ z) = fun v ↦ if v = 0 then ∑ u : Fin (m + 1), z u else 0)
    (w : Fin (m + 1) → ZMod 2) : w + Rᵀ *ᵥ (H_ℓᵀ *ᵥ w) = fun _ ↦ w 0 := by
  ext u
  let eu : Fin (m + 1) → ZMod 2 := Pi.single u 1; have hdot := congrArg (w ⬝ᵥ ·) (hred eu)
  have hlhs : w ⬝ᵥ (eu + H_ℓ *ᵥ (R *ᵥ eu)) = (w + Rᵀ *ᵥ (H_ℓᵀ *ᵥ w)) u := by
    rw [Pi.add_apply, dotProduct_add, dotProduct_single_one, dotProduct_mulVec, dotProduct_mulVec,
      dotProduct_single_one, mulVec_transpose, mulVec_transpose]
  have hrhs : w ⬝ᵥ (fun v : Fin (m + 1) ↦ if v = 0 then ∑ v' : Fin (m + 1), eu v' else 0) =
      w 0 := by simp [eu, dotProduct]
  exact hlhs.symm.trans (hdot.trans hrhs)
private lemma transpose_mulVec_const_eq_zero (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2))
    (hsum : ∀ e : Fin m → ZMod 2, (∑ v : Fin (m + 1), (H_ℓ *ᵥ e) v) = 0)
    (a : ZMod 2) : (H_ℓᵀ *ᵥ fun _ : Fin (m + 1) ↦ a) = 0 := by
  ext k; have hcol : (∑ v : Fin (m + 1), H_ℓ v k) = 0 := by
    simpa [Matrix.mulVec_single_one] using hsum (Pi.single k 1)
  change (∑ v : Fin (m + 1), H_ℓ v k * a) = 0; rw [← Finset.sum_mul, hcol, zero_mul]
private lemma distZ_homologicalProductCSS_eq (Q : CSSCode ρX ρZ ιQ)
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2))
    (hsum : ∀ e : Fin m → ZMod 2, (∑ v : Fin (m + 1), (H_ℓ *ᵥ e) v) = 0) (hleft : R * H_ℓ = 1)
    (hred : ∀ z : Fin (m + 1) → ZMod 2,
      z + H_ℓ *ᵥ (R *ᵥ z) = fun v ↦ if v = 0 then ∑ u : Fin (m + 1), z u else 0) :
    (homologicalProductCSS Q H_ℓ).distZ = (m + 1) * Q.distZ := by
  have hslice_cZ : ∀ c ∈ (homologicalProductCSS Q H_ℓ).cZ, ∀ v : Fin (m + 1),
      sliceAt c v ∈ Q.cZ := fun c hc v ↦ by
    rw [CSSCode.cZ_def, homologicalProductCSS_hZ, Matrix.mem_checkedBy_iff] at hc
    rw [CSSCode.cZ_def, Matrix.mem_checkedBy_iff]
    ext sz; have h := congrFun hc (Sum.inl (sz, v)); rwa [homologicalCheckZ_mulVec_inl] at h
  have hslice_diff : ∀ c ∈ (homologicalProductCSS Q H_ℓ).cZ, ∀ v : Fin (m + 1),
      sliceAt c v + sliceAt c 0 =
        (fun r ↦ (Rᵀ *ᵥ fun j ↦ c (Sum.inr (r, j))) v) ᵥ* Q.hX := fun c hc v ↦ by
    rw [CSSCode.cZ_def, homologicalProductCSS_hZ, Matrix.mem_checkedBy_iff] at hc
    have h2 : ∀ q : ιQ, (H_ℓᵀ *ᵥ fun u ↦ c (Sum.inl (q, u))) =
          fun j ↦ ((fun r ↦ c (Sum.inr (r, j))) ᵥ* Q.hX) q := fun q ↦ by
      ext j; have h := congrFun hc (Sum.inr (q, j)); rw [homologicalCheckZ_mulVec_inr] at h
      exact CharTwo.add_eq_zero.mp h
    ext q; have hw := congrFun (add_transpose_mulVec_transpose_mulVec H_ℓ R hred
      (fun u ↦ c (Sum.inl (q, u)))) v
    dsimp at hw; have hEq : c (Sum.inl (q, v)) + c (Sum.inl (q, 0)) =
        (Rᵀ *ᵥ (H_ℓᵀ *ᵥ fun u ↦ c (Sum.inl (q, u)))) v := by
      rw [← hw, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [Pi.add_apply, sliceAt_apply, sliceAt_apply, hEq, h2 q]
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, transpose_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hmem_cXDual_of_slice0 : ∀ c ∈ (homologicalProductCSS Q H_ℓ).cZ,
      sliceAt c 0 ∈ Q.cXDual → c ∈ (homologicalProductCSS Q H_ℓ).cXDual :=
    fun c hc h0 ↦ by
      rw [CSSCode.cXDual_def, homologicalProductCSS_hX, Matrix.mem_generatedBy_iff]
      rw [CSSCode.cXDual_def, Matrix.mem_generatedBy_iff] at h0
      obtain ⟨u₀, hu₀⟩ := h0
      refine ⟨fun p ↦ u₀ p.1 + (Rᵀ *ᵥ fun j ↦ c (Sum.inr (p.1, j))) p.2, ?_⟩
      ext (⟨q, v⟩ | ⟨r, j⟩)
      · rw [vecMul_homologicalCheckX_inl]
        change (((fun r ↦ u₀ r) + fun r ↦ (Rᵀ *ᵥ fun j ↦ c (Sum.inr (r, j))) v) ᵥ* Q.hX) q =
          c (Sum.inl (q, v))
        rw [add_vecMul, Pi.add_apply, hu₀, ← hslice_diff c hc v, Pi.add_apply, sliceAt_apply,
          sliceAt_apply, add_comm (c (Sum.inl (q, 0))), add_assoc, CharTwo.add_self_eq_zero,
          add_zero]
      · rw [vecMul_homologicalCheckX_inr]; have hmul : H_ℓᵀ *ᵥ (Rᵀ *ᵥ fun k ↦ c (Sum.inr (r, k))) =
            fun k ↦ c (Sum.inr (r, k)) := by
          rw [mulVec_mulVec, ← transpose_mul, hleft, transpose_one, one_mulVec]
        change (H_ℓᵀ *ᵥ ((fun _ : Fin (m + 1) ↦ u₀ r) +
          (Rᵀ *ᵥ fun k ↦ c (Sum.inr (r, k))))) j = c (Sum.inr (r, j))
        rw [mulVec_add, transpose_mulVec_const_eq_zero H_ℓ hsum, hmul, zero_add]
  have hslice_notMem : ∀ c ∈ (homologicalProductCSS Q H_ℓ).cZ,
      c ∉ (homologicalProductCSS Q H_ℓ).cXDual →
      ∀ v : Fin (m + 1), sliceAt c v ∉ Q.cXDual :=
    fun c hc hcD v hv ↦ hcD (hmem_cXDual_of_slice0 c hc (by
      have hdiff_mem : sliceAt c v + sliceAt c 0 ∈ Q.cXDual := by
        rw [hslice_diff c hc v, CSSCode.cXDual_def, Matrix.mem_generatedBy_iff]; exact ⟨_, rfl⟩
      have h0_eq : sliceAt c 0 = sliceAt c v + (sliceAt c v + sliceAt c 0) := by
        rw [← add_assoc, bitvec_add_self, zero_add]
      rw [h0_eq]; exact Q.cXDual.add_mem hv hdiff_mem))
  rw [CSSCode.distZ_def, CSSCode.distZ_def]
  refine cosetMinWeight_eq_mul_of_bounds _ _ _ _ (m + 1) (fun c hcC hcD ↦ ?_) (fun x hxC hxD ↦ ?_)
  · obtain ⟨vmin, _, hvmin⟩ :=
      Finset.exists_min_image Finset.univ (fun v : Fin (m + 1) ↦ hammingNorm (sliceAt c v))
        Finset.univ_nonempty
    refine ⟨sliceAt c vmin, hslice_cZ c hcC vmin, hslice_notMem c hcC hcD vmin, ?_⟩
    have hsum_le : (m + 1) * hammingNorm (sliceAt c vmin) ≤
        ∑ v : Fin (m + 1), hammingNorm (sliceAt c v) := by
      have hcard : (m + 1) * hammingNorm (sliceAt c vmin) =
          ∑ _v : Fin (m + 1), hammingNorm (sliceAt c vmin) := by simp
      rw [hcard]; exact Finset.sum_le_sum fun v hv ↦ hvmin v hv
    exact hsum_le.trans (sum_hammingNorm_sliceAt_le c)
  · have hrep_cZ : replicateSlice x ∈ (homologicalProductCSS Q H_ℓ).cZ := by
      rw [CSSCode.cZ_def, Matrix.mem_checkedBy_iff] at hxC
      rw [CSSCode.cZ_def, homologicalProductCSS_hZ, Matrix.mem_checkedBy_iff]
      ext (⟨sz, v⟩ | ⟨q, j⟩)
      · rw [homologicalCheckZ_mulVec_inl]; exact congrFun hxC sz
      · rw [homologicalCheckZ_mulVec_inr]
        have hconst := congrFun (transpose_mulVec_const_eq_zero H_ℓ hsum (x q)) j
        simp [replicateSlice, hconst]
    refine ⟨replicateSlice x, hrep_cZ, fun hrepD ↦ hxD ?_, (hammingNorm_replicateSlice x).le⟩
    rw [CSSCode.cXDual_def, homologicalProductCSS_hX, Matrix.mem_generatedBy_iff] at hrepD
    rw [CSSCode.cXDual_def, Matrix.mem_generatedBy_iff]
    obtain ⟨u, hu⟩ := hrepD
    refine ⟨fun r ↦ u (r, 0), ?_⟩
    ext q; have hq := congrFun hu (Sum.inl (q, 0)); simpa [replicateSlice] using hq

/-- Star-graph distance balancing preserves logical dimension. -/
@[simp] theorem logicalDim_starDistBalancedCSS (Q : CSSCode ρX ρZ ιQ) (m : ℕ) :
    (starDistBalancedCSS Q m).logicalDim = Q.logicalDim :=
  logicalDim_homologicalProductCSS_eq Q (starRepMatrix m) (starReduceMatrix m)
    (sum_starRepMatrix_mulVec m) (starReduceMatrix_mulVec_starRepMatrix_mulVec m)
    (add_starRepMatrix_mulVec_starReduceMatrix m) (starReduceMatrix_apply_zero m)
/-- Star-graph distance balancing preserves `distX`. -/
@[simp] theorem distX_starDistBalancedCSS (Q : CSSCode ρX ρZ ιQ) (m : ℕ) :
    (starDistBalancedCSS Q m).distX = Q.distX :=
  distX_homologicalProductCSS_eq Q (starRepMatrix m) (starReduceMatrix m)
    (sum_starRepMatrix_mulVec m) (starReduceMatrix_mulVec_starRepMatrix_mulVec m)
    (add_starRepMatrix_mulVec_starReduceMatrix m) (starReduceMatrix_apply_zero m)
/-- Star-graph distance balancing scales `distZ` by `m + 1`. -/
@[simp] theorem distZ_starDistBalancedCSS (Q : CSSCode ρX ρZ ιQ) (m : ℕ) :
    (starDistBalancedCSS Q m).distZ = (m + 1) * Q.distZ :=
  distZ_homologicalProductCSS_eq Q (starRepMatrix m) (starReduceMatrix m)
    (sum_starRepMatrix_mulVec m) (starReduceMatrix_mul_starRepMatrix m)
    (add_starRepMatrix_mulVec_starReduceMatrix m)

/-- Line-graph distance balancing preserves logical dimension. -/
@[simp] theorem logicalDim_lineDistBalancedCSS (Q : CSSCode ρX ρZ ιQ) (m : ℕ) :
    (lineDistBalancedCSS Q m).logicalDim = Q.logicalDim :=
  logicalDim_homologicalProductCSS_eq Q (lineRepMatrix m) (lineReduceMatrix m)
    (sum_lineRepMatrix_mulVec m) (lineReduceMatrix_mulVec_lineRepMatrix_mulVec m)
    (add_lineRepMatrix_mulVec_lineReduceMatrix m) (lineReduceMatrix_apply_zero m)
/-- Line-graph distance balancing preserves `distX`. -/
@[simp] theorem distX_lineDistBalancedCSS (Q : CSSCode ρX ρZ ιQ) (m : ℕ) :
    (lineDistBalancedCSS Q m).distX = Q.distX :=
  distX_homologicalProductCSS_eq Q (lineRepMatrix m) (lineReduceMatrix m)
    (sum_lineRepMatrix_mulVec m) (lineReduceMatrix_mulVec_lineRepMatrix_mulVec m)
    (add_lineRepMatrix_mulVec_lineReduceMatrix m) (lineReduceMatrix_apply_zero m)
/-- Line-graph distance balancing scales `distZ` by `m + 1`. -/
@[simp] theorem distZ_lineDistBalancedCSS (Q : CSSCode ρX ρZ ιQ) (m : ℕ) :
    (lineDistBalancedCSS Q m).distZ = (m + 1) * Q.distZ :=
  distZ_homologicalProductCSS_eq Q (lineRepMatrix m) (lineReduceMatrix m)
    (sum_lineRepMatrix_mulVec m) (lineReduceMatrix_mul_lineRepMatrix m)
    (add_lineRepMatrix_mulVec_lineReduceMatrix m)

end DimensionAndDistance

/-! ### Section 4: $Z$-Operator Soundness Preservation (First Half of Lemma 5.5 & Lemma 5.2) -/

section ZOperatorSoundness
variable {ρX ρZ ιQ : Type*} [Fintype ρX] [Fintype ρZ] [Fintype ιQ]

/-- The reduced 1-chain $\bar{c} = (\bar{x} \otimes v_0, \bar{y})$ of `c` modulo
`(starDistBalancedCSS Q m).cZDual`. -/
def starReducedWord (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2 :=
  reducedWord Q (starRepMatrix m) (starReduceMatrix m) c
/-- The right component $\bar{y} \in \mathbb{F}_2^{\rho_X} \otimes E$ of `starReducedWord Q m c`. -/
def starReducedInr (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) : ρX × Fin m → ZMod 2 :=
  reducedInr Q (starRepMatrix m) (starReduceMatrix m) c
/-- The reduced 1-chain $\bar{c}$ of `c` modulo `(lineDistBalancedCSS Q m).cZDual`. -/
def lineReducedWord (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2 :=
  reducedWord Q (lineRepMatrix m) (lineReduceMatrix m) c
/-- The right component $\bar{y}$ of `lineReducedWord Q m c`. -/
def lineReducedInr (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) : ρX × Fin m → ZMod 2 :=
  reducedInr Q (lineRepMatrix m) (lineReduceMatrix m) c
private lemma hammingDistInf_cX_le_add_hammingNorm_reducedInr (Q : CSSCode ρX ρZ ιQ) {m : ℕ}
    (H_ℓ : Matrix (Fin (m + 1)) (Fin m) (ZMod 2)) (R : Matrix (Fin m) (Fin (m + 1)) (ZMod 2))
    (hred : ∀ z : Fin (m + 1) → ZMod 2,
      z + H_ℓ *ᵥ (R *ᵥ z) = fun v ↦ if v = 0 then ∑ u : Fin (m + 1), z u else 0)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    TauCeti.hammingDistInf c ((homologicalProductCSS Q H_ℓ).cX : Set _) ≤
      TauCeti.hammingDistInf (sliceSum c) (Q.cX : Set _) + hammingNorm (reducedInr Q H_ℓ R c) := by
  let Q' := homologicalProductCSS Q H_ℓ
  have hd_mem : reduceChain (ρZ := ρZ) R c ᵥ* homologicalCheckZ Q H_ℓ ∈ Q'.cX :=
    Q'.cZDual_le_cX (reducedWord_sub_mem_cZDual Q H_ℓ R c)
  have hdist_eq : TauCeti.hammingDistInf c (Q'.cX : Set _) =
      TauCeti.hammingDistInf (reducedWord Q H_ℓ R c) (Q'.cX : Set _) :=
    (CSSCode.hammingDistInf_add_of_mem c hd_mem).symm
  rw [hdist_eq]
  obtain ⟨x₀, hx₀, hx₀_dist⟩ :=
    TauCeti.exists_mem_hammingDist_eq_hammingDistInf (sliceSum c) ⟨0, Q.cX.zero_mem⟩
  have hembed_mem : embedSlice0 x₀ ∈ Q'.cX := (embedSlice0_mem_cX_iff Q H_ℓ x₀).mpr hx₀
  refine (TauCeti.hammingDistInf_le hembed_mem).trans ?_
  have hsub : -(reducedWord Q H_ℓ R c) + embedSlice0 x₀ = embedSlice0 (-(sliceSum c) + x₀) +
        Sum.elim (0 : ιQ × Fin (m + 1) → ZMod 2) (reducedInr Q H_ℓ R c) := by
    rw [reducedWord_eq_embedSlice0_add_inr Q H_ℓ R hred c]; ext (⟨q, v⟩ | ⟨r, j⟩)
    · by_cases hv : v = 0 <;> simp [hv]
    · simp
  rw [hammingDist_eq_hammingNorm, hsub]
  refine (hammingNorm_add_le _ _).trans ?_
  have hinr_norm : hammingNorm (Sum.elim (0 : ιQ × Fin (m + 1) → ZMod 2) (reducedInr Q H_ℓ R c)) =
        hammingNorm (reducedInr Q H_ℓ R c) := by
    rw [hammingNorm_sum_type]; simp [Function.comp_def]
  rw [hammingNorm_embedSlice0, hinr_norm, ← hammingDist_eq_hammingNorm, hx₀_dist]

/-- Point-to-code distance bound $d(c, \ker \partial_1) \le d(\bar{x}, \ker H_X) + |\bar{y}|$. -/
theorem hammingDistInf_cX_starDistBalancedCSS_le (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    TauCeti.hammingDistInf c ((starDistBalancedCSS Q m).cX : Set _) ≤
      TauCeti.hammingDistInf (sliceSum c) (Q.cX : Set _) + hammingNorm (starReducedInr Q m c) :=
  hammingDistInf_cX_le_add_hammingNorm_reducedInr Q (starRepMatrix m) (starReduceMatrix m)
    (add_starRepMatrix_mulVec_starReduceMatrix m) c
private lemma hammingNorm_starReduceMatrix_mulVec_le (m : ℕ) (s : Fin (m + 1) → ZMod 2) :
    hammingNorm (starReduceMatrix m *ᵥ s) ≤ 2 * hammingNorm s := by
  rw [hammingNorm_eq_sum_ite]; have hterm : ∀ j : Fin m,
      (if (starReduceMatrix m *ᵥ s) j ≠ 0 then 1 else 0) ≤
        (if j.val = 0 then hammingNorm s else 0) +
          (if s (Fin.castSucc j) ≠ 0 then 1 else 0) := fun j ↦ by
    by_cases hj : j.val = 0
    · have hle := ite_ne_zero_le_hammingNorm (fun z ↦ (starReduceMatrix m *ᵥ z) j) (by simp) s
      simp only [hj, ↓reduceIte]; omega
    · rw [starReduceMatrix_mulVec]; simp [hj]
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
  rw [Finset.sum_add_distrib]
  have hle1 : (∑ j : Fin m, if j.val = 0 then hammingNorm s else 0) ≤ hammingNorm s := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hiff : ∀ j : Fin m, (j.val = 0) ↔ j = ⟨0, hm⟩ := fun j ↦ by simp [Fin.ext_iff]
      simp_rw [hiff]; simp
  have hle2 : (∑ j : Fin m, if s (Fin.castSucc j) ≠ 0 then 1 else 0) ≤ hammingNorm s := by
    rw [hammingNorm_eq_sum_ite s, Fin.sum_univ_castSucc]; exact Nat.le_add_right _ _
  omega

/-- Sharp syndrome-weight lower bound $|\bar{y}| \le 2 |\partial_1(c)|$ for `starReducedInr`. -/
theorem hammingNorm_starReducedInr_le (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) : hammingNorm (starReducedInr Q m c) ≤
      2 * hammingNorm ((starDistBalancedCSS Q m).hX *ᵥ c) := by
  rw [hammingNorm_prod_eq_sum_fst (starReducedInr Q m c),
    hammingNorm_prod_eq_sum_fst ((starDistBalancedCSS Q m).hX *ᵥ c), Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hr := reducedInr_eq_mulVec_syndrome Q (starRepMatrix m) (starReduceMatrix m)
    (starReduceMatrix_mulVec_starRepMatrix_mulVec m)
    (add_starRepMatrix_mulVec_starReduceMatrix m) (starReduceMatrix_apply_zero m) c r
  change hammingNorm (fun j ↦ reducedInr Q (starRepMatrix m) (starReduceMatrix m) c (r, j)) ≤
    2 * hammingNorm (fun v ↦ (homologicalCheckX Q (starRepMatrix m) *ᵥ c) (r, v))
  rw [hr]; exact hammingNorm_starReduceMatrix_mulVec_le m _
/-- Three-fold syndrome-weight lower bound $|\bar{y}| \le 3 |\partial_1(c)|$ for
`starReducedInr`. -/
theorem hammingNorm_starReducedInr_le_three_mul (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) : hammingNorm (starReducedInr Q m c) ≤
      3 * hammingNorm ((starDistBalancedCSS Q m).hX *ᵥ c) :=
  (hammingNorm_starReducedInr_le Q m c).trans (by omega)
/-- Combined four-fold syndrome-weight bound $|\bar{y}| + |H_X \bar{x}| \le 4 |\partial_1(c)|$. -/
theorem hammingNorm_starReducedInr_add_hX_sliceSum_le (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    hammingNorm (starReducedInr Q m c) + hammingNorm (Q.hX *ᵥ sliceSum c) ≤
      4 * hammingNorm ((starDistBalancedCSS Q m).hX *ᵥ c) := by
  have h1 := hammingNorm_starReducedInr_le_three_mul Q m c
  have h2 : hammingNorm (Q.hX *ᵥ sliceSum c) ≤ hammingNorm ((starDistBalancedCSS Q m).hX *ᵥ c) :=
    hammingNorm_hX_sliceSum_le Q (starRepMatrix m) (sum_starRepMatrix_mulVec m) c
  omega

/-- $Z$-operator soundness inequality bounding $(r/8)|\rho_X \times V|(d(\bar{x}, C_X) +
|\bar{y}|)$. -/
theorem zSoundness_starDistBalancedCSS_bound {Q : CSSCode ρX ρZ ιQ} {m : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hr1 : r ≤ 1) (hX : HasSoundness Q.hX (2 * r))
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) :
    (r / 8) * (Fintype.card (ρX × Fin (m + 1)) : ℝ) *
        ((TauCeti.hammingDistInf (sliceSum c) (Q.cX : Set _) : ℝ) +
          (hammingNorm (starReducedInr Q m c) : ℝ)) ≤
      (Fintype.card ((ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)) : ℝ) *
        (hammingNorm ((starDistBalancedCSS Q m).hX *ᵥ c) : ℝ) := by
  have hxbar : (2 * r) * (Fintype.card ρX : ℝ) *
      (TauCeti.hammingDistInf (sliceSum c) (Q.cX : Set _) : ℝ) ≤
      (Fintype.card ιQ : ℝ) * (hammingNorm (Q.hX *ᵥ sliceSum c) : ℝ) := by
    rw [CSSCode.cX_def]; exact (hasSoundness_iff.mp hX) (sliceSum c)
  have hsyn1 : (hammingNorm (Q.hX *ᵥ sliceSum c) : ℝ) ≤
      (hammingNorm ((starDistBalancedCSS Q m).hX *ᵥ c) : ℝ) := by
    exact_mod_cast hammingNorm_hX_sliceSum_le Q (starRepMatrix m) (sum_starRepMatrix_mulVec m) c
  have hsyn2 : (hammingNorm (starReducedInr Q m c) : ℝ) ≤
      2 * (hammingNorm ((starDistBalancedCSS Q m).hX *ᵥ c) : ℝ) := by
    exact_mod_cast hammingNorm_starReducedInr_le Q m c
  have hm_le : (m + 1 : ℝ) ≤ 2 * (m : ℝ) := by
    have : m + 1 ≤ 2 * m := by omega
    exact_mod_cast this
  have hcard1 : (Fintype.card (ρX × Fin (m + 1)) : ℝ) =
      (Fintype.card ρX : ℝ) * (m + 1 : ℝ) := by simp [Fintype.card_prod]
  have hcard2 : (Fintype.card ((ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)) : ℝ) =
      (Fintype.card ιQ : ℝ) * (m + 1 : ℝ) + (Fintype.card ρX : ℝ) * (m : ℝ) := by
    simp [Fintype.card_sum, Fintype.card_prod]
  rw [hcard1, hcard2]; have hterm1 : (r / 8) * ((Fintype.card ρX : ℝ) * (m + 1 : ℝ)) *
          (TauCeti.hammingDistInf (sliceSum c) (Q.cX : Set _) : ℝ) ≤
        (Fintype.card ιQ : ℝ) * (m + 1 : ℝ) *
          (hammingNorm ((starDistBalancedCSS Q m).hX *ᵥ c) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hxbar (by positivity : 0 ≤ (m + 1 : ℝ) / 16)
    have hle := mul_le_mul_of_nonneg_left hsyn1
      (by positivity : 0 ≤ (Fintype.card ιQ : ℝ) * (m + 1 : ℝ))
    have hnonneg : 0 ≤ (Fintype.card ιQ : ℝ) * (m + 1 : ℝ) *
        (hammingNorm ((starDistBalancedCSS Q m).hX *ᵥ c) : ℝ) := by positivity
    linarith
  have hterm2 : (r / 8) * ((Fintype.card ρX : ℝ) * (m + 1 : ℝ)) *
          (hammingNorm (starReducedInr Q m c) : ℝ) ≤
        (Fintype.card ρX : ℝ) * (m : ℝ) *
          (hammingNorm ((starDistBalancedCSS Q m).hX *ᵥ c) : ℝ) := by
    have hrm : r * (m + 1 : ℝ) ≤ 2 * (m : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hr1 (by positivity : 0 ≤ (m + 1 : ℝ)); linarith
    have hcoeff : (r / 8) * ((Fintype.card ρX : ℝ) * (m + 1 : ℝ)) ≤
        (Fintype.card ρX : ℝ) * (m : ℝ) / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hrm (by positivity : 0 ≤ (Fintype.card ρX : ℝ) / 8)
      linarith
    have h1 := mul_le_mul_of_nonneg_right hcoeff
      (by positivity : 0 ≤ (hammingNorm (starReducedInr Q m c) : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hsyn2
      (by positivity : 0 ≤ (Fintype.card ρX : ℝ) * (m : ℝ) / 4)
    have hnonneg : 0 ≤ (Fintype.card ρX : ℝ) * (m : ℝ) *
        (hammingNorm ((starDistBalancedCSS Q m).hX *ᵥ c) : ℝ) := by positivity
    linarith
  linarith

/-- Soundness `(r / 8)` of `(starDistBalancedCSS Q m).hX` from soundness `2 * r` of `Q.hX`. -/
theorem hasSoundness_hX_starDistBalancedCSS_of_two_mul {Q : CSSCode ρX ρZ ιQ} {m : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hX : HasSoundness Q.hX (2 * r)) :
    HasSoundness (starDistBalancedCSS Q m).hX (r / 8) := by
  rw [hasSoundness_iff]; intro c
  have hdist : (TauCeti.hammingDistInf c ((starDistBalancedCSS Q m).hX.checkedBy : Set _) : ℝ) ≤
      (TauCeti.hammingDistInf (sliceSum c) (Q.cX : Set _) : ℝ) +
        (hammingNorm (starReducedInr Q m c) : ℝ) := by
    rw [← CSSCode.cX_def]; exact_mod_cast hammingDistInf_cX_starDistBalancedCSS_le Q m c
  have hmul := mul_le_mul_of_nonneg_left hdist
    (by positivity : 0 ≤ (r / 8) * (Fintype.card (ρX × Fin (m + 1)) : ℝ))
  exact hmul.trans (zSoundness_starDistBalancedCSS_bound hm hr1 hX c)
/-- Soundness `R / 16` of `(starDistBalancedCSS Q m).hX` from soundness `R` of `Q.hX`. -/
theorem hasSoundness_hX_starDistBalancedCSS {Q : CSSCode ρX ρZ ιQ} {m : ℕ} {R : ℝ}
    (hm : 1 ≤ m) (hR0 : 0 ≤ R) (hR2 : R ≤ 2) (hX : HasSoundness Q.hX R) :
    HasSoundness (starDistBalancedCSS Q m).hX (R / 16) := by
  have hX' : HasSoundness Q.hX (2 * (R / 2)) := by ring_nf; exact hX
  have h := hasSoundness_hX_starDistBalancedCSS_of_two_mul hm (by linarith) (by linarith) hX'
  ring_nf at h ⊢; exact h
private lemma hammingNorm_lineReduceMatrix_mulVec_le (m : ℕ) (s : Fin (m + 1) → ZMod 2) :
    hammingNorm (lineReduceMatrix m *ᵥ s) ≤ m * hammingNorm s := by
  rw [hammingNorm_eq_sum_ite]; have hle : ∀ j : Fin m,
      (if (lineReduceMatrix m *ᵥ s) j ≠ 0 then 1 else 0) ≤ hammingNorm s := fun j ↦
    ite_ne_zero_le_hammingNorm (fun z ↦ (lineReduceMatrix m *ᵥ z) j) (by simp) s
  refine (Finset.sum_le_sum fun j _ ↦ hle j).trans ?_; simp
/-- Syndrome-weight lower bound $|\bar{y}_{\mathrm{line}}| \le m |\partial_1(c)|$. -/
theorem hammingNorm_lineReducedInr_le (Q : CSSCode ρX ρZ ιQ) (m : ℕ)
    (c : (ιQ × Fin (m + 1)) ⊕ (ρX × Fin m) → ZMod 2) : hammingNorm (lineReducedInr Q m c) ≤
      m * hammingNorm ((lineDistBalancedCSS Q m).hX *ᵥ c) := by
  rw [hammingNorm_prod_eq_sum_fst (lineReducedInr Q m c),
    hammingNorm_prod_eq_sum_fst ((lineDistBalancedCSS Q m).hX *ᵥ c), Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hr := reducedInr_eq_mulVec_syndrome Q (lineRepMatrix m) (lineReduceMatrix m)
    (lineReduceMatrix_mulVec_lineRepMatrix_mulVec m)
    (add_lineRepMatrix_mulVec_lineReduceMatrix m) (lineReduceMatrix_apply_zero m) c r
  change hammingNorm (fun j ↦ reducedInr Q (lineRepMatrix m) (lineReduceMatrix m) c (r, j)) ≤
    m * hammingNorm (fun v ↦ (homologicalCheckX Q (lineRepMatrix m) *ᵥ c) (r, v))
  rw [hr]; exact hammingNorm_lineReduceMatrix_mulVec_le m _
/-- Soundness `R / (2 * (m + 1))` of `(lineDistBalancedCSS Q m).hX` from soundness `R` of `Q.hX`. -/
theorem hasSoundness_hX_lineDistBalancedCSS {Q : CSSCode ρX ρZ ιQ} (m : ℕ) {R : ℝ}
    (hR0 : 0 ≤ R) (hR2 : R ≤ 2) (hX : HasSoundness Q.hX R) :
    HasSoundness (lineDistBalancedCSS Q m).hX (R / (2 * (m + 1 : ℝ))) := by
  rw [hasSoundness_iff]; intro c
  have hdist : (TauCeti.hammingDistInf c ((lineDistBalancedCSS Q m).hX.checkedBy : Set _) : ℝ) ≤
      (TauCeti.hammingDistInf (sliceSum c) (Q.cX : Set _) : ℝ) +
        (hammingNorm (lineReducedInr Q m c) : ℝ) := by
    rw [← CSSCode.cX_def]
    exact_mod_cast hammingDistInf_cX_le_add_hammingNorm_reducedInr Q (lineRepMatrix m)
      (lineReduceMatrix m) (add_lineRepMatrix_mulVec_lineReduceMatrix m) c
  have hxbar : R * (Fintype.card ρX : ℝ) *
      (TauCeti.hammingDistInf (sliceSum c) (Q.cX : Set _) : ℝ) ≤
      (Fintype.card ιQ : ℝ) * (hammingNorm (Q.hX *ᵥ sliceSum c) : ℝ) := by
    rw [CSSCode.cX_def]; exact (hasSoundness_iff.mp hX) (sliceSum c)
  have hsyn1 : (hammingNorm (Q.hX *ᵥ sliceSum c) : ℝ) ≤
      (hammingNorm ((lineDistBalancedCSS Q m).hX *ᵥ c) : ℝ) := by
    exact_mod_cast hammingNorm_hX_sliceSum_le Q (lineRepMatrix m) (sum_lineRepMatrix_mulVec m) c
  have hsyn2 : (hammingNorm (lineReducedInr Q m c) : ℝ) ≤
      (m : ℝ) * (hammingNorm ((lineDistBalancedCSS Q m).hX *ᵥ c) : ℝ) := by
    exact_mod_cast hammingNorm_lineReducedInr_le Q m c
  have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hcoeff : (R / (2 * (m + 1 : ℝ))) * (Fintype.card (ρX × Fin (m + 1)) : ℝ) =
      (R / 2) * (Fintype.card ρX : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  have hcard2 : (Fintype.card ((ιQ × Fin (m + 1)) ⊕ (ρX × Fin m)) : ℝ) =
      (Fintype.card ιQ : ℝ) * (m + 1 : ℝ) + (Fintype.card ρX : ℝ) * (m : ℝ) := by
    simp [Fintype.card_sum, Fintype.card_prod]
  have hmul := mul_le_mul_of_nonneg_left hdist
    (by positivity : 0 ≤ (R / (2 * (m + 1 : ℝ))) * (Fintype.card (ρX × Fin (m + 1)) : ℝ))
  refine hmul.trans ?_; rw [hcoeff, hcard2]
  have hterm1 : (R / 2) * (Fintype.card ρX : ℝ) *
      (TauCeti.hammingDistInf (sliceSum c) (Q.cX : Set _) : ℝ) ≤
      (Fintype.card ιQ : ℝ) * (m + 1 : ℝ) *
        (hammingNorm ((lineDistBalancedCSS Q m).hX *ᵥ c) : ℝ) := by
    have hnonneg : 0 ≤ (Fintype.card ιQ : ℝ) * (hammingNorm (Q.hX *ᵥ sliceSum c) : ℝ) := by
      positivity
    have hle := mul_le_mul_of_nonneg_left hsyn1 (by positivity : 0 ≤ (Fintype.card ιQ : ℝ))
    have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul1 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ (Fintype.card ιQ : ℝ))
    have hmul2 := mul_le_mul_of_nonneg_right hmul1
      (by positivity : 0 ≤ (hammingNorm ((lineDistBalancedCSS Q m).hX *ᵥ c) : ℝ))
    linarith
  have hterm2 : (R / 2) * (Fintype.card ρX : ℝ) * (hammingNorm (lineReducedInr Q m c) : ℝ) ≤
      (Fintype.card ρX : ℝ) * (m : ℝ) *
        (hammingNorm ((lineDistBalancedCSS Q m).hX *ᵥ c) : ℝ) := by
    have hRhalf : (R / 2) * (Fintype.card ρX : ℝ) ≤ (Fintype.card ρX : ℝ) := by
      have : R / 2 ≤ 1 := by linarith
      have hmul1 := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (Fintype.card ρX : ℝ))
      linarith
    have h1 := mul_le_mul_of_nonneg_right hRhalf
      (by positivity : 0 ≤ (hammingNorm (lineReducedInr Q m c) : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hsyn2 (by positivity : 0 ≤ (Fintype.card ρX : ℝ)); linarith
  linarith

end ZOperatorSoundness
end Papers.arxiv_2209_11405
