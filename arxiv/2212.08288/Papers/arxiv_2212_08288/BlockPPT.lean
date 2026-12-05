module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Moradi, Ibrahim Halil Gümüş,
   Mohammad Sababheh, "Further Properties of PPT and Hyponormal Matrices", arXiv:2212.08288,
   https://arxiv.org/abs/2212.08288v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SemidefWeightedMean
public import Papers.arxiv_2212_08288.Prelims

import PaperLib.Analysis.Matrix.BlockMajorization
import PaperLib.Analysis.Matrix.BlockPerturbation
import PaperLib.Analysis.Matrix.UnitaryPolar
import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# PPT Block Matrix Inequalities and Norms for `arxiv-2212.08288`

Formalizes the Section 1 and Section 2 positive partial transpose (PPT) and block matrix norm
results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Weighted geometric mean PPT closure (`Lemma \ref{2}`, extended to all PSD blocks).
* Counterexample to the literal block ordering in `Theorem \ref{5}` (local discrepancy) and its
  repaired statement (`\eqref{16}`, `\eqref{15}`, and the midpoint `t = 1 / 2` inequalities).
* Polar-weighted PPT modulus bounds (`Corollary \ref{6}`, `\eqref{17}`, and Lee `\eqref{7}`).
* Weighted eigenvalue majorization bound (`Corollary \ref{26}` and `\eqref{eq_lee}`).
* Polar-absorbed block norm refinement (`Theorem \ref{10}`), isometric PPT decomposition
  (`Theorem \ref{12}`), block norm bound (`Corollary \ref{13}`), and the Ando–Tao chain
  (`Remark` at `main.tex:431-453`).
* Furuta mixed Cauchy–Schwarz block positivity and norm chain (`Remark` at `main.tex:460-487`,
  with a counterexample to the factor-of-2 typo at `main.tex:475`), plus the block norm bound
  `‖fromBlocks A Xᴴ X B‖ ≤ ‖A + B + |X| + |X^*|‖` (`Theorem` at `main.tex:492-532`).

## Main declarations

* `Papers.arxiv_2212_08288.lemma_2_isPPTBlock_posSemidefWeightedGeometricMean`
* `Papers.arxiv_2212_08288.lemma_2_isPPTBlock_posSemidefWeightedGeometricMean'`
* `Papers.arxiv_2212_08288.theorem_5_literal_counterexample`
* `Papers.arxiv_2212_08288.theorem_5_repaired`
* `Papers.arxiv_2212_08288.theorem_5_repaired_half`
* `Papers.arxiv_2212_08288.corollary_6`
* `Papers.arxiv_2212_08288.corollary_17_fu_lau_tam`
* `Papers.arxiv_2212_08288.theorem_7_lee`
* `Papers.arxiv_2212_08288.corollary_26`
* `Papers.arxiv_2212_08288.theorem_10`
* `Papers.arxiv_2212_08288.theorem_12`
* `Papers.arxiv_2212_08288.corollary_13`
* `Papers.arxiv_2212_08288.corollary_13_half`
* `Papers.arxiv_2212_08288.remark_ando_tao_ppt`
* `Papers.arxiv_2212_08288.remark_ando_ppt_norm_le`
* `Papers.arxiv_2212_08288.remark_furuta_block_psd`
* `Papers.arxiv_2212_08288.remark_furuta_norm_chain`
* `Papers.arxiv_2212_08288.remark_l475_literal_counterexample`
* `Papers.arxiv_2212_08288.remark_norm_eq_half_fromBlocks_abs`
* `Papers.arxiv_2212_08288.theorem_norm_fromBlocks_le_add_abs`
* `Papers.arxiv_2212_08288.nonvacuity_isPPTBlock`

## Source correspondence

Section 1 (`\eqref{7}`, `\eqref{17}`, `Lemma \ref{2}`, `\eqref{eq_lee}`) and Section 2
(`Theorem \ref{5}`, `Corollary \ref{6}`, `Corollary \ref{26}`, `Theorem \ref{10}`,
`Theorem \ref{12}`, `Corollary \ref{13}`, `Remark` L431, `Remark` L460, `Theorem` L492) of
*Further Properties of PPT and Hyponormal Matrices* (`arXiv:2212.08288v1`, `main.tex:116-532`).

## Formalization notes

* `Theorem \ref{5}` (`main.tex:190-204`): literal hypothesis `fromBlocks A X Xᴴ B ≥ 0`
  is false (`theorem_5_literal_counterexample`); repaired to `fromBlocks A Xᴴ X B ≥ 0` matching
  the proof (`theorem_5_repaired`). Proof display at `main.tex:235` also has a typo `BU` for `B`.
* `Remark` (`main.tex:475`): extra factor `2` in `= 2 ‖|T|^{2α} + |T|^{2β}‖` is false
  (`remark_l475_literal_counterexample`); corrected to `= ‖|T|^{2α} + |T|^{2β}‖`
  (`remark_furuta_norm_chain`).
-/

public section

noncomputable section

open Finset Filter Set Topology
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2212_08288

/-! ### 1. Block and Weighted Mean Helpers -/

section Helpers

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private lemma posSemidef_fromBlocks_diag {A B C D : Matrix n n ℂ}
    (h : (Matrix.fromBlocks A B C D).PosSemidef) : A.PosSemidef ∧ D.PosSemidef := by
  refine ⟨?_, ?_⟩
  · have heq : (Matrix.fromBlocks A B C D).submatrix Sum.inl Sum.inl = A := by ext i j; rfl
    rw [← heq]
    exact h.submatrix Sum.inl
  · have heq : (Matrix.fromBlocks A B C D).submatrix Sum.inr Sum.inr = D := by ext i j; rfl
    rw [← heq]
    exact h.submatrix Sum.inr

omit [Fintype n] [DecidableEq n] in
private lemma isPPTBlock_diag_posSemidef {A B X : Matrix n n ℂ} (h : IsPPTBlock A B X) :
    A.PosSemidef ∧ B.PosSemidef :=
  posSemidef_fromBlocks_diag h.posSemidef

private lemma l2_opNorm_conjTranspose_eq (X : Matrix n n ℂ) : ‖Xᴴ‖ = ‖X‖ := by
  simpa [Matrix.star_eq_conjTranspose] using (norm_star X : ‖star X‖ = ‖X‖)

private lemma unitary_conjTranspose_mul_self {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma unitary_self_mul_conjTranspose {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

omit [Fintype n] [DecidableEq n] in
private lemma tendsto_fromBlocks {ι : Type*} {l : Filter ι}
    {P Q : ι → Matrix n n ℂ} {P₀ Q₀ : Matrix n n ℂ} (X Y : Matrix n n ℂ)
    (hP : Tendsto P l (𝓝 P₀)) (hQ : Tendsto Q l (𝓝 Q₀)) :
    Tendsto (fun k ↦ Matrix.fromBlocks (P k) X Y (Q k)) l
      (𝓝 (Matrix.fromBlocks P₀ X Y Q₀)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  rcases i with i | i <;> rcases j with j | j
  · exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hP) i)) j
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hQ) i)) j

/-- Hermitian witness for `2 • |X| - A #_t B`. -/
lemma isHermitian_two_smul_abs_sub (A B X : Matrix n n ℂ) (t : ℝ) :
    ((2 : ℝ) • CFC.sqrt (Xᴴ * X) -
      Matrix.posSemidefWeightedGeometricMean t A B).IsHermitian :=
  ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.smul
    (star_trivial (2 : ℝ))).sub
    (Matrix.isHermitian_posSemidefWeightedGeometricMean t A B)

/-- Hermitian witness for `2 • |X^*| - A #_{1-t} B`. -/
lemma isHermitian_two_smul_abs_conjTranspose_sub (A B X : Matrix n n ℂ) (t : ℝ) :
    ((2 : ℝ) • CFC.sqrt (X * Xᴴ) -
      Matrix.posSemidefWeightedGeometricMean (1 - t) A B).IsHermitian :=
  ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.smul
    (star_trivial (2 : ℝ))).sub
    (Matrix.isHermitian_posSemidefWeightedGeometricMean (1 - t) A B)

end Helpers

/-! ### 2. Weighted Geometric Mean Closure of PPT Blocks (`Lemma \ref{2}`) -/

section Lemma2

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma posSemidef_fromBlocks_geometricMean_of_posDef {P₁ P₂ Q₁ Q₂ X : Matrix n n ℂ}
    (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef)
    (h1 : (Matrix.fromBlocks P₁ Xᴴ X Q₁).PosSemidef)
    (h2 : (Matrix.fromBlocks P₂ Xᴴ X Q₂).PosSemidef) :
    (Matrix.fromBlocks (Matrix.posSemidefGeometricMean P₁ P₂) Xᴴ X
      (Matrix.posSemidefGeometricMean Q₁ Q₂)).PosSemidef := by
  have h1' : (Matrix.fromBlocks P₁ Xᴴ Xᴴᴴ Q₁).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using h1
  have h2' : (Matrix.fromBlocks P₂ Xᴴ Xᴴᴴ Q₂).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using h2
  have hle1 : X * P₁⁻¹ * Xᴴ ≤ Q₁ := by
    rw [Matrix.le_iff]
    simpa only [Matrix.conjTranspose_conjTranspose] using
      (Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁ hP₁ Xᴴ Q₁).mp h1'
  have hle2 : X * P₂⁻¹ * Xᴴ ≤ Q₂ := by
    rw [Matrix.le_iff]
    simpa only [Matrix.conjTranspose_conjTranspose] using
      (Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁ hP₂ Xᴴ Q₂).mp h2'
  have hP₁₂ : (Matrix.posSemidefGeometricMean P₁ P₂).PosDef := by
    rw [hP₁.posSemidefGeometricMean_eq_weightedGeometricMean hP₂.posSemidef]
    exact hP₁.weightedGeometricMean_posDef hP₂ (1 / 2)
  have hinv_eq : (Matrix.posSemidefGeometricMean P₁ P₂)⁻¹ =
      Matrix.posSemidefGeometricMean P₁⁻¹ P₂⁻¹ := by
    rw [hP₁.posSemidefGeometricMean_eq_weightedGeometricMean hP₂.posSemidef,
      hP₁.weightedGeometricMean_inv hP₂ (1 / 2),
      hP₁.inv.posSemidefGeometricMean_eq_weightedGeometricMean hP₂.inv.posSemidef]
  have htrans : X * (Matrix.posSemidefGeometricMean P₁ P₂)⁻¹ * Xᴴ ≤
      Matrix.posSemidefGeometricMean (X * P₁⁻¹ * Xᴴ) (X * P₂⁻¹ * Xᴴ) := by
    rw [hinv_eq]
    simpa [Matrix.conjTranspose_conjTranspose] using
      hP₁.inv.posSemidef.conjTranspose_mul_posSemidefGeometricMean_mul_le hP₂.inv.posSemidef Xᴴ
  have hmono : Matrix.posSemidefGeometricMean (X * P₁⁻¹ * Xᴴ) (X * P₂⁻¹ * Xᴴ) ≤
      Matrix.posSemidefGeometricMean Q₁ Q₂ :=
    (hP₁.inv.posSemidef.mul_mul_conjTranspose_same X).posSemidefGeometricMean_mono
      (hP₂.inv.posSemidef.mul_mul_conjTranspose_same X) hle1 hle2
  have hschur : (Matrix.posSemidefGeometricMean Q₁ Q₂ -
      X * (Matrix.posSemidefGeometricMean P₁ P₂)⁻¹ * Xᴴ).PosSemidef :=
    Matrix.le_iff.mp (htrans.trans hmono)
  have hres := (Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁ hP₁₂ Xᴴ
    (Matrix.posSemidefGeometricMean Q₁ Q₂)).mpr
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hschur)
  simpa only [Matrix.conjTranspose_conjTranspose] using hres

private lemma isPPTBlock_weightedGeometricMean_dyadic {A B X : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (h : IsPPTBlock A B X) :
    ∀ m k : ℕ, k ≤ 2 ^ m →
      IsPPTBlock (Matrix.weightedGeometricMean ((k : ℝ) / (2 : ℝ) ^ m) A B)
        (Matrix.weightedGeometricMean (1 - (k : ℝ) / (2 : ℝ) ^ m) A B) X := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · simp only [CharP.cast_eq_zero, pow_zero, div_one, sub_zero]
      rw [hA.posSemidef.weightedGeometricMean_zero hB.posSemidef,
        hA.weightedGeometricMean_one hB.posSemidef]
      exact h
    · simp only [Nat.cast_one, pow_zero, div_one, sub_self]
      rw [hA.weightedGeometricMean_one hB.posSemidef,
        hA.posSemidef.weightedGeometricMean_zero hB.posSemidef]
      refine isPPTBlock_iff.mpr ⟨?_, ?_⟩
      · exact h.posSemidef_transpose.fromBlocks_swap
      · simpa only [Matrix.conjTranspose_conjTranspose] using
          (by simpa only [Matrix.conjTranspose_conjTranspose] using
            h.posSemidef : (Matrix.fromBlocks A (Xᴴ) (Xᴴ)ᴴ B).PosSemidef).fromBlocks_swap
  | succ m ih =>
    intro k hk
    by_cases heven : k % 2 = 0
    · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero heven
      have hj : j ≤ 2 ^ m := by omega
      have hdiv : ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = (j : ℝ) / (2 : ℝ) ^ m := by
        push_cast; rw [pow_succ]; ring
      simpa only [hdiv] using ih j hj
    · have hk_odd : k = 2 * (k / 2) + 1 := by omega
      set j : ℕ := k / 2
      have hj0 : j ≤ 2 ^ m := by omega
      have hj1 : j + 1 ≤ 2 ^ m := by
        rw [pow_succ, mul_comm] at hk
        omega
      have hs := ih j hj0
      have hu := ih (j + 1) hj1
      let s : ℝ := (j : ℝ) / (2 : ℝ) ^ m
      let u : ℝ := ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
      let P₁ := Matrix.weightedGeometricMean s A B
      let P₂ := Matrix.weightedGeometricMean u A B
      let Q₁ := Matrix.weightedGeometricMean (1 - s) A B
      let Q₂ := Matrix.weightedGeometricMean (1 - u) A B
      have hP₁ : P₁.PosDef := hA.weightedGeometricMean_posDef hB s
      have hP₂ : P₂.PosDef := hA.weightedGeometricMean_posDef hB u
      have hQ₁ : Q₁.PosDef := hA.weightedGeometricMean_posDef hB (1 - s)
      have hQ₂ : Q₂.PosDef := hA.weightedGeometricMean_posDef hB (1 - u)
      have hmid_ppt : IsPPTBlock (Matrix.posSemidefGeometricMean P₁ P₂)
          (Matrix.posSemidefGeometricMean Q₁ Q₂) X := by
        refine isPPTBlock_iff.mpr ⟨?_, ?_⟩
        · exact posSemidef_fromBlocks_geometricMean_of_posDef hP₁ hP₂ hs.posSemidef hu.posSemidef
        · have hs' : (Matrix.fromBlocks P₁ (Xᴴ)ᴴ Xᴴ Q₁).PosSemidef := by
            simpa only [Matrix.conjTranspose_conjTranspose] using hs.posSemidef_transpose
          have hu' : (Matrix.fromBlocks P₂ (Xᴴ)ᴴ Xᴴ Q₂).PosSemidef := by
            simpa only [Matrix.conjTranspose_conjTranspose] using hu.posSemidef_transpose
          simpa only [Matrix.conjTranspose_conjTranspose] using
            posSemidef_fromBlocks_geometricMean_of_posDef hP₁ hP₂ hs' hu'
      have hP_eq : Matrix.posSemidefGeometricMean P₁ P₂ =
          Matrix.weightedGeometricMean ((k : ℝ) / (2 : ℝ) ^ (m + 1)) A B := by
        rw [hP₁.posSemidefGeometricMean_eq_weightedGeometricMean hP₂.posSemidef,
          hA.weightedGeometricMean_midpoint hB s u]
        congr 1
        rw [hk_odd]
        push_cast [s, u]
        rw [pow_succ]
        ring
      have hQ_eq : Matrix.posSemidefGeometricMean Q₁ Q₂ =
          Matrix.weightedGeometricMean (1 - (k : ℝ) / (2 : ℝ) ^ (m + 1)) A B := by
        rw [hQ₁.posSemidefGeometricMean_eq_weightedGeometricMean hQ₂.posSemidef,
          hA.weightedGeometricMean_midpoint hB (1 - s) (1 - u)]
        congr 1
        rw [hk_odd]
        push_cast [s, u]
        rw [pow_succ]
        ring
      simpa only [hP_eq, hQ_eq] using hmid_ppt

private lemma isPPTBlock_weightedGeometricMean_of_posDef {A B X : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (h : IsPPTBlock A B X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsPPTBlock (Matrix.posSemidefWeightedGeometricMean t A B)
      (Matrix.posSemidefWeightedGeometricMean (1 - t) A B) X := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  rw [hA.posSemidefWeightedGeometricMean_eq_weightedGeometricMean ht hB,
    hA.posSemidefWeightedGeometricMean_eq_weightedGeometricMean ht' hB]
  let k : ℕ → ℕ := fun m ↦ Nat.floor (t * (2 : ℝ) ^ m)
  let q : ℕ → ℝ := fun m ↦ (k m : ℝ) / (2 : ℝ) ^ m
  have hk_le : ∀ m : ℕ, k m ≤ 2 ^ m := fun m ↦ by
    refine Nat.floor_le_of_le ?_
    have hmul : t * (2 : ℝ) ^ m ≤ 1 * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right ht.2 (by positivity)
    simpa [one_mul] using hmul
  have hq_tendsto : Tendsto q atTop (𝓝 t) := by
    have hlow : ∀ m : ℕ, t - (1 / 2 : ℝ) ^ m ≤ q m := fun m ↦ by
      have hlt : t * (2 : ℝ) ^ m < (k m : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      calc t - (1 / 2 : ℝ) ^ m
          = (t * (2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m := by
            rw [one_div, inv_pow, sub_div, mul_div_cancel_right₀ _ h2pos.ne', one_div]
        _ ≤ (k m : ℝ) / (2 : ℝ) ^ m := div_le_div_of_nonneg_right (by linarith) h2pos.le
    have hhigh : ∀ m : ℕ, q m ≤ t := fun m ↦ by
      have hle : (k m : ℝ) ≤ t * (2 : ℝ) ^ m := Nat.floor_le (mul_nonneg ht.1 (by positivity))
      exact (div_le_iff₀ (by positivity)).mpr hle
    have hhalf : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have ht_low : Tendsto (fun m : ℕ ↦ t - (1 / 2 : ℝ) ^ m) atTop (𝓝 t) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hhalf
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_low tendsto_const_nhds hlow hhigh
  have h1q_tendsto : Tendsto (fun m : ℕ ↦ 1 - q m) atTop (𝓝 (1 - t)) :=
    tendsto_const_nhds.sub hq_tendsto
  have hcont := hA.continuous_weightedGeometricMean hB
  have hP_tend : Tendsto (fun m : ℕ ↦ Matrix.weightedGeometricMean (q m) A B) atTop
      (𝓝 (Matrix.weightedGeometricMean t A B)) := (hcont.tendsto t).comp hq_tendsto
  have hQ_tend : Tendsto (fun m : ℕ ↦ Matrix.weightedGeometricMean (1 - q m) A B) atTop
      (𝓝 (Matrix.weightedGeometricMean (1 - t) A B)) := (hcont.tendsto (1 - t)).comp h1q_tendsto
  refine isPPTBlock_iff.mpr ⟨?_, ?_⟩
  · exact isClosed_setOfPred_posSemidef.mem_of_tendsto
      (tendsto_fromBlocks Xᴴ X hP_tend hQ_tend)
      (Eventually.of_forall fun m ↦ (isPPTBlock_weightedGeometricMean_dyadic hA hB h m (k m)
        (hk_le m)).posSemidef)
  · exact isClosed_setOfPred_posSemidef.mem_of_tendsto
      (tendsto_fromBlocks X Xᴴ hP_tend hQ_tend)
      (Eventually.of_forall fun m ↦ (isPPTBlock_weightedGeometricMean_dyadic hA hB h m (k m)
        (hk_le m)).posSemidef_transpose)

/-- Weighted geometric mean closure of PPT block matrices, extended to all positive
semidefinite blocks: if `IsPPTBlock A B X` and `t ∈ [0, 1]`, then
`IsPPTBlock (A #_t B) (A #_{1-t} B) X`. -/
theorem lemma_2_isPPTBlock_posSemidefWeightedGeometricMean {A B X : Matrix n n ℂ}
    (h : IsPPTBlock A B X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsPPTBlock (Matrix.posSemidefWeightedGeometricMean t A B)
      (Matrix.posSemidefWeightedGeometricMean (1 - t) A B) X := by
  have ⟨hA, hB⟩ := isPPTBlock_diag_posSemidef h
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have heps_ppt : ∀ ε : ℝ, 0 < ε →
      IsPPTBlock (A + ε • (1 : Matrix n n ℂ)) (B + ε • (1 : Matrix n n ℂ)) X := fun ε hε ↦ by
    have hI :
        (Matrix.fromBlocks (ε • (1 : Matrix n n ℂ)) 0 0 (ε • (1 : Matrix n n ℂ))).PosSemidef := by
      have heq : Matrix.fromBlocks (ε • (1 : Matrix n n ℂ)) 0 0 (ε • (1 : Matrix n n ℂ)) =
          ε • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
        ext (i | i) (j | j) <;> simp [Matrix.smul_apply, Matrix.one_apply]
      rw [heq]
      exact Matrix.PosSemidef.one.smul hε.le
    refine isPPTBlock_iff.mpr ⟨?_, ?_⟩
    · have heq : Matrix.fromBlocks (A + ε • (1 : Matrix n n ℂ)) Xᴴ X (B + ε • 1) =
          Matrix.fromBlocks A Xᴴ X B + Matrix.fromBlocks (ε • 1) 0 0 (ε • 1) := by
        rw [Matrix.fromBlocks_add]; simp
      rw [heq]
      exact h.posSemidef.add hI
    · have heq : Matrix.fromBlocks (A + ε • (1 : Matrix n n ℂ)) X Xᴴ (B + ε • 1) =
          Matrix.fromBlocks A X Xᴴ B + Matrix.fromBlocks (ε • 1) 0 0 (ε • 1) := by
        rw [Matrix.fromBlocks_add]; simp
      rw [heq]
      exact h.posSemidef_transpose.add hI
  have hP_tend : Tendsto (fun ε : ℝ ↦ Matrix.posSemidefWeightedGeometricMean t
      (A + ε • (1 : Matrix n n ℂ)) (B + ε • 1)) (𝓝[>] 0)
      (𝓝 (Matrix.posSemidefWeightedGeometricMean t A B)) := by
    refine (hA.tendsto_weightedGeometricMean_nhdsGT ht hB).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hAε := Matrix.PosDef.posSemidef_add hA ((Matrix.PosDef.one).smul hε)
    have hBε := Matrix.PosDef.posSemidef_add hB ((Matrix.PosDef.one).smul hε)
    exact (hAε.posSemidefWeightedGeometricMean_eq_weightedGeometricMean ht hBε).symm
  have hQ_tend : Tendsto (fun ε : ℝ ↦ Matrix.posSemidefWeightedGeometricMean (1 - t)
      (A + ε • (1 : Matrix n n ℂ)) (B + ε • 1)) (𝓝[>] 0)
      (𝓝 (Matrix.posSemidefWeightedGeometricMean (1 - t) A B)) := by
    refine (hA.tendsto_weightedGeometricMean_nhdsGT ht' hB).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hAε := Matrix.PosDef.posSemidef_add hA ((Matrix.PosDef.one).smul hε)
    have hBε := Matrix.PosDef.posSemidef_add hB ((Matrix.PosDef.one).smul hε)
    exact (hAε.posSemidefWeightedGeometricMean_eq_weightedGeometricMean ht' hBε).symm
  have hev_ppt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPPTBlock (Matrix.posSemidefWeightedGeometricMean t (A + ε • 1) (B + ε • 1))
        (Matrix.posSemidefWeightedGeometricMean (1 - t) (A + ε • 1) (B + ε • 1)) X := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hAε := Matrix.PosDef.posSemidef_add hA ((Matrix.PosDef.one).smul hε)
    have hBε := Matrix.PosDef.posSemidef_add hB ((Matrix.PosDef.one).smul hε)
    exact isPPTBlock_weightedGeometricMean_of_posDef hAε hBε (heps_ppt ε hε) ht
  refine isPPTBlock_iff.mpr ⟨?_, ?_⟩
  · exact isClosed_setOfPred_posSemidef.mem_of_tendsto
      (tendsto_fromBlocks Xᴴ X hP_tend hQ_tend)
      (hev_ppt.mono fun ε hε ↦ hε.posSemidef)
  · exact isClosed_setOfPred_posSemidef.mem_of_tendsto
      (tendsto_fromBlocks X Xᴴ hP_tend hQ_tend)
      (hev_ppt.mono fun ε hε ↦ hε.posSemidef_transpose)

/-- Dual off-diagonal orientation of weighted geometric mean PPT closure (`IsPPTBlock A B Xᴴ`). -/
theorem lemma_2_isPPTBlock_posSemidefWeightedGeometricMean' {A B X : Matrix n n ℂ}
    (h : IsPPTBlock A B Xᴴ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsPPTBlock (Matrix.posSemidefWeightedGeometricMean t A B)
      (Matrix.posSemidefWeightedGeometricMean (1 - t) A B) Xᴴ :=
  lemma_2_isPPTBlock_posSemidefWeightedGeometricMean h ht

end Lemma2

/-! ### 3. Polar-Weighted PPT Bounds (`Theorem \ref{5}` Repair, `Corollary \ref{6}`) -/

section Theorem5AndCorollaries

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Counterexample refuting the literal `fromBlocks A X Xᴴ B ≥ 0` hypothesis for the
polar-weighted geometric mean inequalities: on `Fin 2`, `A = 1`, `B = diag(1/16, 4)`,
`X = [[0, 2], [0, 0]]`, and `U = [[0, 1], [1, 0]]` satisfy `fromBlocks A X Xᴴ B ≥ 0` and
`X = U * |X|` with `U` unitary, while both weighted inequalities and their `t = 1 / 2`
specializations fail for all `t ∈ [0, 1]`. -/
theorem theorem_5_literal_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1 / 16, 4]
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 2], ![0, 0]]
    let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
    U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      (Matrix.fromBlocks A X Xᴴ B).PosSemidef ∧
      X = U * CFC.sqrt (Xᴴ * X) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ¬ (CFC.sqrt (Xᴴ * X) ≤ Matrix.posSemidefGeometricMean
            (Matrix.posSemidefWeightedGeometricMean t A (Uᴴ * B * U))
            (Matrix.posSemidefWeightedGeometricMean (1 - t) A (Uᴴ * B * U)))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ¬ (CFC.sqrt (X * Xᴴ) ≤ Matrix.posSemidefGeometricMean
            (Matrix.posSemidefWeightedGeometricMean t (U * A * Uᴴ) B)
            (Matrix.posSemidefWeightedGeometricMean (1 - t) (U * A * Uᴴ) B))) ∧
      ¬ (CFC.sqrt (Xᴴ * X) ≤ Matrix.posSemidefGeometricMean A (Uᴴ * B * U)) ∧
      ¬ (CFC.sqrt (X * Xᴴ) ≤ Matrix.posSemidefGeometricMean (U * A * Uᴴ) B) := by
  intro A B X U
  have hdiag_wgm : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (a b : Fin 2 → ℝ),
      (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
      Matrix.posSemidefWeightedGeometricMean s (Matrix.diagonal fun i ↦ (a i : ℂ))
          (Matrix.diagonal fun i ↦ (b i : ℂ)) =
        Matrix.diagonal fun i ↦ (((a i ^ (1 - s) * b i ^ s : ℝ)) : ℂ) :=
    fun _ hs _ _ ha hb ↦
      Matrix.posSemidefWeightedGeometricMean_diagonal_ofReal (𝕜 := ℂ) hs ha hb
  have hdiag_gm : ∀ (a b : Fin 2 → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
      Matrix.posSemidefGeometricMean (Matrix.diagonal fun i ↦ (a i : ℂ))
          (Matrix.diagonal fun i ↦ (b i : ℂ)) =
        Matrix.diagonal fun i ↦ ((Real.sqrt (a i * b i) : ℝ) : ℂ) :=
    fun _ _ ha hb ↦
      Matrix.posSemidefGeometricMean_diagonal_ofReal (𝕜 := ℂ) ha hb
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hA_one : A = Matrix.diagonal (fun i : Fin 2 ↦ ((![(1 : ℝ), 1] i : ℝ) : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB_diag : B = Matrix.diagonal (fun i : Fin 2 ↦ ((![(1 / 16 : ℝ), 4] i : ℝ) : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hUBU :
      Uᴴ * B * U = Matrix.diagonal (fun i : Fin 2 ↦ ((![(4 : ℝ), 1 / 16] i : ℝ) : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, B, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hUAU :
      U * A * Uᴴ = Matrix.diagonal (fun i : Fin 2 ↦ ((![(1 : ℝ), 1] i : ℝ) : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, A, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hD1_psd : (Matrix.diagonal ![(0 : ℂ), 2]).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> simp
  have hD1_sq : (Matrix.diagonal ![(0 : ℂ), 2]) ^ 2 = Xᴴ * X := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, sq, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ext_iff]
  have hXabs : CFC.sqrt (Xᴴ * X) = Matrix.diagonal ![(0 : ℂ), 2] := by
    rw [← hD1_sq, sqrt_sq_eq_self hD1_psd]
  have hD2_psd : (Matrix.diagonal ![(2 : ℂ), 0]).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> simp
  have hD2_sq : (Matrix.diagonal ![(2 : ℂ), 0]) ^ 2 = X * Xᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, sq, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ext_iff]
  have hXabs' : CFC.sqrt (X * Xᴴ) = Matrix.diagonal ![(2 : ℂ), 0] := by
    rw [← hD2_sq, sqrt_sq_eq_self hD2_psd]
  have hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef := by
    refine (Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁ Matrix.PosDef.one X B).mpr ?_
    have hdiff : B - Xᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * X =
        Matrix.diagonal ![(1 / 16 : ℂ), 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, X, inv_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.ext_iff]; norm_num
    rw [hdiff]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> simp
  have hpolar : X = U * CFC.sqrt (Xᴴ * X) := by
    rw [hXabs]
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, U, Matrix.mul_apply]
  have h16_fail : ∀ t ∈ Icc (0 : ℝ) 1,
      ¬ (CFC.sqrt (Xᴴ * X) ≤ Matrix.posSemidefGeometricMean
          (Matrix.posSemidefWeightedGeometricMean t A (Uᴴ * B * U))
          (Matrix.posSemidefWeightedGeometricMean (1 - t) A (Uᴴ * B * U))) := by
    intro t ht hle
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
    have ha : ∀ i : Fin 2, 0 ≤ ![(1 : ℝ), 1] i := fun i ↦ by fin_cases i <;> norm_num
    have hb : ∀ i : Fin 2, 0 ≤ ![(4 : ℝ), 1 / 16] i := fun i ↦ by fin_cases i <;> norm_num
    rw [hA_one, hUBU, hdiag_wgm t ht _ _ ha hb, hdiag_wgm (1 - t) ht' _ _ ha hb,
      hdiag_gm _ _
        (fun i ↦ mul_nonneg (Real.rpow_nonneg (ha i) _) (Real.rpow_nonneg (hb i) _))
        (fun i ↦ mul_nonneg (Real.rpow_nonneg (ha i) _) (Real.rpow_nonneg (hb i) _)),
      hXabs] at hle
    have hdiag1 := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (Pi.single 1 1)
    have h16 : (16⁻¹ : ℝ) ^ t * (16⁻¹ : ℝ) ^ (1 - t) = 1 / 16 := by
      rw [← Real.rpow_add (by norm_num), add_sub_cancel, Real.rpow_one, one_div]
    have hsq : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hval : RCLike.re (star (Pi.single (1 : Fin 2) (1 : ℂ)) ⬝ᵥ
        (Matrix.diagonal (fun i ↦ ((Real.sqrt ((![(1 : ℝ), 1] i) ^ (1 - t) *
          (![(4 : ℝ), 1 / 16] i) ^ t * ((![(1 : ℝ), 1] i) ^ (1 - (1 - t)) *
          (![(4 : ℝ), 1 / 16] i) ^ (1 - t))) : ℝ) : ℂ)) -
          Matrix.diagonal ![(0 : ℂ), 2]) *ᵥ Pi.single 1 1) = -7 / 4 := by
      simp only [Fin.isValue, Pi.star_single, star_one, Nat.succ_eq_add_one, Nat.reduceAdd,
        one_div, sub_sub_cancel, Matrix.diagonal_sub, Matrix.mulVec_single, MulOpposite.op_one,
        Matrix.col_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.one_rpow,
        one_mul, one_smul, dotProduct_single, Pi.single_eq_same, RCLike.re_to_complex,
        Complex.sub_re, Complex.ofReal_re, Complex.re_ofNat]
      rw [h16, hsq]
      norm_num
    linarith
  have h15_fail : ∀ t ∈ Icc (0 : ℝ) 1,
      ¬ (CFC.sqrt (X * Xᴴ) ≤ Matrix.posSemidefGeometricMean
          (Matrix.posSemidefWeightedGeometricMean t (U * A * Uᴴ) B)
          (Matrix.posSemidefWeightedGeometricMean (1 - t) (U * A * Uᴴ) B)) := by
    intro t ht hle
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
    have ha : ∀ i : Fin 2, 0 ≤ ![(1 : ℝ), 1] i := fun i ↦ by fin_cases i <;> norm_num
    have hb : ∀ i : Fin 2, 0 ≤ ![(1 / 16 : ℝ), 4] i := fun i ↦ by fin_cases i <;> norm_num
    rw [hUAU, hB_diag, hdiag_wgm t ht _ _ ha hb, hdiag_wgm (1 - t) ht' _ _ ha hb,
      hdiag_gm _ _
        (fun i ↦ mul_nonneg (Real.rpow_nonneg (ha i) _) (Real.rpow_nonneg (hb i) _))
        (fun i ↦ mul_nonneg (Real.rpow_nonneg (ha i) _) (Real.rpow_nonneg (hb i) _)),
      hXabs'] at hle
    have hdiag0 := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (Pi.single 0 1)
    have h16 : (16⁻¹ : ℝ) ^ t * (16⁻¹ : ℝ) ^ (1 - t) = 1 / 16 := by
      rw [← Real.rpow_add (by norm_num), add_sub_cancel, Real.rpow_one, one_div]
    have hsq : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hval : RCLike.re (star (Pi.single (0 : Fin 2) (1 : ℂ)) ⬝ᵥ
        (Matrix.diagonal (fun i ↦ ((Real.sqrt ((![(1 : ℝ), 1] i) ^ (1 - t) *
          (![(1 / 16 : ℝ), 4] i) ^ t * ((![(1 : ℝ), 1] i) ^ (1 - (1 - t)) *
          (![(1 / 16 : ℝ), 4] i) ^ (1 - t))) : ℝ) : ℂ)) -
          Matrix.diagonal ![(2 : ℂ), 0]) *ᵥ Pi.single 0 1) = -7 / 4 := by
      simp only [Fin.isValue, Pi.star_single, star_one, Nat.succ_eq_add_one, Nat.reduceAdd,
        one_div, sub_sub_cancel, Matrix.diagonal_sub, Matrix.mulVec_single, MulOpposite.op_one,
        Matrix.col_diagonal, Matrix.cons_val_zero, Real.one_rpow, one_mul, one_smul,
        dotProduct_single, Pi.single_eq_same, RCLike.re_to_complex, Complex.sub_re,
        Complex.ofReal_re, Complex.re_ofNat]
      rw [h16, hsq]
      norm_num
    linarith
  have h16_half : ¬ (CFC.sqrt (Xᴴ * X) ≤ Matrix.posSemidefGeometricMean A (Uᴴ * B * U)) := by
    intro hle
    refine h16_fail (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
    have hA_psd : A.PosSemidef := Matrix.PosSemidef.one
    have hUBU_psd : (Uᴴ * B * U).PosSemidef := by
      rw [hUBU]
      refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      fin_cases i <;> simp
    have hhalf1 : Matrix.posSemidefWeightedGeometricMean (1 / 2) A (Uᴴ * B * U) =
        Matrix.posSemidefGeometricMean A (Uᴴ * B * U) :=
      hA_psd.posSemidefWeightedGeometricMean_half hUBU_psd
    have hhalf2 : Matrix.posSemidefWeightedGeometricMean (1 - 1 / 2 : ℝ) A (Uᴴ * B * U) =
        Matrix.posSemidefGeometricMean A (Uᴴ * B * U) := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      exact hhalf1
    have hself :=
      (Matrix.posSemidef_posSemidefGeometricMean A (Uᴴ * B * U)).posSemidefGeometricMean_self
    rw [hhalf1, hhalf2, hself]
    exact hle
  have h15_half : ¬ (CFC.sqrt (X * Xᴴ) ≤ Matrix.posSemidefGeometricMean (U * A * Uᴴ) B) := by
    intro hle
    refine h15_fail (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
    have hUAU_psd : (U * A * Uᴴ).PosSemidef := Matrix.PosSemidef.one.mul_mul_conjTranspose_same U
    have hB_psd : B.PosSemidef := by
      rw [hB_diag]
      refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      fin_cases i <;> simp
    have hhalf1 : Matrix.posSemidefWeightedGeometricMean (1 / 2) (U * A * Uᴴ) B =
        Matrix.posSemidefGeometricMean (U * A * Uᴴ) B :=
      hUAU_psd.posSemidefWeightedGeometricMean_half hB_psd
    have hhalf2 : Matrix.posSemidefWeightedGeometricMean (1 - 1 / 2 : ℝ) (U * A * Uᴴ) B =
        Matrix.posSemidefGeometricMean (U * A * Uᴴ) B := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      exact hhalf1
    have hself :=
      (Matrix.posSemidef_posSemidefGeometricMean (U * A * Uᴴ) B).posSemidefGeometricMean_self
    rw [hhalf1, hhalf2, hself]
    exact hle
  exact ⟨hU, hM, hpolar, h16_fail, h15_fail, h16_half, h15_half⟩

/-- Repaired polar-weighted geometric mean bounds under `fromBlocks A Xᴴ X B ≥ 0` and
`X = U * |X|` with `U` unitary, including both `t ∈ [0, 1]` inequalities and their `t = 1 / 2`
specializations. -/
theorem theorem_5_repaired {A B X U : Matrix n n ℂ}
    (hM : (Matrix.fromBlocks A Xᴴ X B).PosSemidef)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hX : X = U * CFC.sqrt (Xᴴ * X))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    CFC.sqrt (Xᴴ * X) ≤ Matrix.posSemidefGeometricMean
      (Matrix.posSemidefWeightedGeometricMean t A (Uᴴ * B * U))
      (Matrix.posSemidefWeightedGeometricMean (1 - t) A (Uᴴ * B * U)) ∧
    CFC.sqrt (X * Xᴴ) ≤ Matrix.posSemidefGeometricMean
      (Matrix.posSemidefWeightedGeometricMean t (U * A * Uᴴ) B)
      (Matrix.posSemidefWeightedGeometricMean (1 - t) (U * A * Uᴴ) B) ∧
    CFC.sqrt (Xᴴ * X) ≤ Matrix.posSemidefGeometricMean A (Uᴴ * B * U) ∧
    CFC.sqrt (X * Xᴴ) ≤ Matrix.posSemidefGeometricMean (U * A * Uᴴ) B := by
  have hXabs_eq : CFC.sqrt (Xᴴ * X) = CFC.abs X :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).eq_abs_of_mul_self_eq
      (CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self X).nonneg)
  have hblk_abs : (Matrix.fromBlocks A (CFC.sqrt (Xᴴ * X)) (CFC.sqrt (Xᴴ * X))
      (Uᴴ * B * U)).PosSemidef := by
    rw [hXabs_eq]
    exact hM.fromBlocks_abs_of_polar hU (by rw [← hXabs_eq, ← hX])
  have hS_herm : (CFC.sqrt (Xᴴ * X)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hppt_abs : IsPPTBlock A (Uᴴ * B * U) (CFC.sqrt (Xᴴ * X)) := by
    refine isPPTBlock_iff.mpr ⟨?_, ?_⟩
    · simpa only [hS_herm.eq] using hblk_abs
    · simpa only [hS_herm.eq] using hblk_abs
  have hppt_t := lemma_2_isPPTBlock_posSemidefWeightedGeometricMean hppt_abs ht
  have h16 : CFC.sqrt (Xᴴ * X) ≤ Matrix.posSemidefGeometricMean
      (Matrix.posSemidefWeightedGeometricMean t A (Uᴴ * B * U))
      (Matrix.posSemidefWeightedGeometricMean (1 - t) A (Uᴴ * B * U)) := by
    refine (Matrix.posSemidef_posSemidefWeightedGeometricMean t A
      (Uᴴ * B * U)).le_posSemidefGeometricMean_of_fromBlocks
      (Matrix.posSemidef_posSemidefWeightedGeometricMean (1 - t) A (Uᴴ * B * U)) hS_herm ?_
    simpa only [hS_herm.eq] using hppt_t.posSemidef
  have ⟨hA, hB⟩ := posSemidef_fromBlocks_diag hM
  have hUBU : (Uᴴ * B * U).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hB.conjTranspose_mul_mul_same U
  have hUU : U * Uᴴ = 1 := unitary_self_mul_conjTranspose hU
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have h15 : CFC.sqrt (X * Xᴴ) ≤ Matrix.posSemidefGeometricMean
      (Matrix.posSemidefWeightedGeometricMean t (U * A * Uᴴ) B)
      (Matrix.posSemidefWeightedGeometricMean (1 - t) (U * A * Uᴴ) B) := by
    rw [abs_conjTranspose_eq_unitary_conj hU hX]
    have hconj := conjugate_le_conjugate U h16
    have hgm_conj := (Matrix.posSemidef_posSemidefWeightedGeometricMean t A
      (Uᴴ * B * U)).posSemidefGeometricMean_unitary_conj
      (Matrix.posSemidef_posSemidefWeightedGeometricMean (1 - t) A (Uᴴ * B * U)) hU
    rw [← hgm_conj, ← hA.posSemidefWeightedGeometricMean_unitary_conj ht hUBU hU,
      ← hA.posSemidefWeightedGeometricMean_unitary_conj ht' hUBU hU] at hconj
    have hB_eq : U * (Uᴴ * B * U) * Uᴴ = B := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.mul_assoc, hUU,
        Matrix.mul_one]
    simpa only [hB_eq] using hconj
  have h16_half : CFC.sqrt (Xᴴ * X) ≤ Matrix.posSemidefGeometricMean A (Uᴴ * B * U) := by
    have hhalf_t := lemma_2_isPPTBlock_posSemidefWeightedGeometricMean hppt_abs
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hS : (Matrix.fromBlocks (Matrix.posSemidefGeometricMean A (Uᴴ * B * U))
        (CFC.sqrt (Xᴴ * X)) (CFC.sqrt (Xᴴ * X))
        (Matrix.posSemidefGeometricMean A (Uᴴ * B * U))).PosSemidef := by
      simpa only [hS_herm.eq, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
        hA.posSemidefWeightedGeometricMean_half hUBU] using hhalf_t.posSemidef
    have hG := Matrix.posSemidef_posSemidefGeometricMean A (Uᴴ * B * U)
    have hle := hG.le_posSemidefGeometricMean_of_fromBlocks hG hS_herm hS
    rwa [hG.posSemidefGeometricMean_self] at hle
  have h15_half : CFC.sqrt (X * Xᴴ) ≤ Matrix.posSemidefGeometricMean (U * A * Uᴴ) B := by
    rw [abs_conjTranspose_eq_unitary_conj hU hX]
    have hconj := conjugate_le_conjugate U h16_half
    rw [← hA.posSemidefGeometricMean_unitary_conj hUBU hU] at hconj
    have hB_eq : U * (Uᴴ * B * U) * Uᴴ = B := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.mul_assoc, hUU,
        Matrix.mul_one]
    simpa only [hB_eq] using hconj
  exact ⟨h16, h15, h16_half, h15_half⟩

/-- Midpoint (`t = 1 / 2`) specialization of `theorem_5_repaired` without a weight parameter. -/
theorem theorem_5_repaired_half {A B X U : Matrix n n ℂ}
    (hM : (Matrix.fromBlocks A Xᴴ X B).PosSemidef)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hX : X = U * CFC.sqrt (Xᴴ * X)) :
    CFC.sqrt (Xᴴ * X) ≤ Matrix.posSemidefGeometricMean A (Uᴴ * B * U) ∧
      CFC.sqrt (X * Xᴴ) ≤ Matrix.posSemidefGeometricMean (U * A * Uᴴ) B := by
  have h := theorem_5_repaired hM hU hX (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Polar-weighted geometric mean bounds for PPT blocks:
`|X| ≤ (A #_t B) # (Uᴴ (A #_{1-t} B) U)` and `|X^*| ≤ (U (A #_t B) Uᴴ) # (A #_{1-t} B)`. -/
theorem corollary_6 {A B X U : Matrix n n ℂ} (h : IsPPTBlock A B X)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hX : X = U * CFC.sqrt (Xᴴ * X))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    CFC.sqrt (Xᴴ * X) ≤ Matrix.posSemidefGeometricMean
      (Matrix.posSemidefWeightedGeometricMean t A B)
      (Uᴴ * Matrix.posSemidefWeightedGeometricMean (1 - t) A B * U) ∧
    CFC.sqrt (X * Xᴴ) ≤ Matrix.posSemidefGeometricMean
      (U * Matrix.posSemidefWeightedGeometricMean t A B * Uᴴ)
      (Matrix.posSemidefWeightedGeometricMean (1 - t) A B) :=
  theorem_5_repaired_half (lemma_2_isPPTBlock_posSemidefWeightedGeometricMean h ht).posSemidef
    hU hX

/-- Unweighted PPT geometric mean bound of Fu–Lau–Tam:
`|X| ≤ (A # B) # (Uᴴ * (A # B) * U)`. -/
theorem corollary_17_fu_lau_tam {A B X U : Matrix n n ℂ} (h : IsPPTBlock A B X)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hX : X = U * CFC.sqrt (Xᴴ * X)) :
    CFC.sqrt (Xᴴ * X) ≤ Matrix.posSemidefGeometricMean
      (Matrix.posSemidefGeometricMean A B)
      (Uᴴ * Matrix.posSemidefGeometricMean A B * U) := by
  have ⟨hA, hB⟩ := isPPTBlock_diag_posSemidef h
  have hcor := (corollary_6 h hU hX (t := 1 / 2) ⟨by norm_num, by norm_num⟩).1
  simpa only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    hA.posSemidefWeightedGeometricMean_half hB] using hcor

/-- Unweighted PPT arithmetic–geometric mean bound of Lee:
`|X| ≤ (1 / 2) • (A # B + Uᴴ * (A # B) * U)`. -/
theorem theorem_7_lee {A B X U : Matrix n n ℂ} (h : IsPPTBlock A B X)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hX : X = U * CFC.sqrt (Xᴴ * X)) :
    CFC.sqrt (Xᴴ * X) ≤ (1 / 2 : ℝ) • (Matrix.posSemidefGeometricMean A B +
      Uᴴ * Matrix.posSemidefGeometricMean A B * U) := by
  have hG : (Matrix.posSemidefGeometricMean A B).PosSemidef :=
    Matrix.posSemidef_posSemidefGeometricMean A B
  have hUGU : (Uᴴ * Matrix.posSemidefGeometricMean A B * U).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hG.conjTranspose_mul_mul_same U
  exact (corollary_17_fu_lau_tam h hU hX).trans (hG.posSemidefGeometricMean_le_half_add hUGU)

/-- Weighted eigenvalue majorization bound for PPT blocks: for `IsPPTBlock A B X`,
`t ∈ [0, 1]`, and index `j`, `λ_j(2|X| - A #_t B) ≤ λ_j(A #_{1-t} B)` and
`λ_j(2|X^*| - A #_{1-t} B) ≤ λ_j(A #_t B)`. -/
theorem corollary_26 {A B X : Matrix n n ℂ} (h : IsPPTBlock A B X)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin (Fintype.card n)) :
    (isHermitian_two_smul_abs_sub A B X t).eigenvalues₀ j ≤
      (Matrix.isHermitian_posSemidefWeightedGeometricMean (1 - t) A B).eigenvalues₀ j ∧
    (isHermitian_two_smul_abs_conjTranspose_sub A B X t).eigenvalues₀ j ≤
      (Matrix.isHermitian_posSemidefWeightedGeometricMean t A B).eigenvalues₀ j := by
  obtain ⟨U, hU, hX⟩ := exists_unitary_polar_decomp X
  obtain ⟨hc1, hc2⟩ := corollary_6 h hU hX ht
  let Gt := Matrix.posSemidefWeightedGeometricMean t A B
  let G1t := Matrix.posSemidefWeightedGeometricMean (1 - t) A B
  have hGt_psd : Gt.PosSemidef := Matrix.posSemidef_posSemidefWeightedGeometricMean t A B
  have hG1t_psd : G1t.PosSemidef := Matrix.posSemidef_posSemidefWeightedGeometricMean (1 - t) A B
  have hUG1tU_psd : (Uᴴ * G1t * U).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hG1t_psd.conjTranspose_mul_mul_same U
  have hUGtU_psd : (U * Gt * Uᴴ).PosSemidef := hGt_psd.mul_mul_conjTranspose_same U
  have hle1_half : CFC.sqrt (Xᴴ * X) ≤ (1 / 2 : ℝ) • (Gt + Uᴴ * G1t * U) :=
    hc1.trans (hGt_psd.posSemidefGeometricMean_le_half_add hUG1tU_psd)
  have hle1_two : (2 : ℝ) • CFC.sqrt (Xᴴ * X) ≤ Gt + Uᴴ * G1t * U := by
    have hsm := smul_le_smul_of_nonneg_left hle1_half (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using hsm
  have hle1_sub : (2 : ℝ) • CFC.sqrt (Xᴴ * X) - Gt ≤ Uᴴ * G1t * U :=
    sub_le_iff_le_add'.mpr hle1_two
  have hle2_half : CFC.sqrt (X * Xᴴ) ≤ (1 / 2 : ℝ) • (U * Gt * Uᴴ + G1t) :=
    hc2.trans (hUGtU_psd.posSemidefGeometricMean_le_half_add hG1t_psd)
  have hle2_two : (2 : ℝ) • CFC.sqrt (X * Xᴴ) ≤ U * Gt * Uᴴ + G1t := by
    have hsm := smul_le_smul_of_nonneg_left hle2_half (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using hsm
  have hle2_sub : (2 : ℝ) • CFC.sqrt (X * Xᴴ) - G1t ≤ U * Gt * Uᴴ :=
    sub_le_iff_le_add.mpr hle2_two
  have hUU' : Uᴴ * U = 1 := unitary_conjTranspose_mul_self hU
  have hUU : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact unitary_self_mul_conjTranspose hU
  refine ⟨?_, ?_⟩
  · have hstep := (isHermitian_two_smul_abs_sub A B X t).eigenvalues₀_le_of_le
      (Matrix.isHermitian_conjTranspose_mul_mul U hG1t_psd.isHermitian) hle1_sub j
    have heig := hG1t_psd.isHermitian.eigenvalues₀_conjTranspose_mul_mul_of_unitary hUU' j
    exact hstep.trans_eq heig
  · have hUGtU_eq : U * Gt * Uᴴ = (Uᴴ)ᴴ * Gt * Uᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
    have hstep := (isHermitian_two_smul_abs_conjTranspose_sub A B X t).eigenvalues₀_le_of_le
      hUGtU_psd.isHermitian hle2_sub j
    have hcongr := Matrix.IsHermitian.eigenvalues₀_congr hUGtU_eq hUGtU_psd.isHermitian
      (Matrix.isHermitian_conjTranspose_mul_mul Uᴴ hGt_psd.isHermitian)
    have heig := hGt_psd.isHermitian.eigenvalues₀_conjTranspose_mul_mul_of_unitary hUU j
    exact hstep.trans_eq ((congrFun hcongr j).trans heig)

end Theorem5AndCorollaries

/-! ### 4. Block Norm Inequalities and Isometric Decompositions -/

section BlockNormsAndDecomp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Polar-absorbed block norm refinement: if `fromBlocks A Xᴴ X B ≥ 0` and `X = U * |X|` with `U`
unitary, then `‖fromBlocks A Xᴴ X B‖ ≤ ‖A + Uᴴ * B * U‖`. -/
theorem theorem_10 {A B X U : Matrix n n ℂ}
    (hM : (Matrix.fromBlocks A Xᴴ X B).PosSemidef)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hX : X = U * CFC.sqrt (Xᴴ * X)) :
    ‖Matrix.fromBlocks A Xᴴ X B‖ ≤ ‖A + Uᴴ * B * U‖ := by
  let Q : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 1 0 0 U
  have hQ : Q ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := fromBlocks_diag_unitary_right hU
  have hQh : Qᴴ ∈ Matrix.unitaryGroup (n ⊕ n) ℂ :=
    (star ⟨Q, hQ⟩ : Matrix.unitaryGroup (n ⊕ n) ℂ).2
  have hU_abs : Uᴴ * X = CFC.sqrt (Xᴴ * X) := conjTranspose_unitary_mul_polar hU hX
  have hX_abs : Xᴴ * U = CFC.sqrt (Xᴴ * X) := conjTranspose_mul_unitary_of_polar hU hX
  have hconj_eq : Qᴴ * Matrix.fromBlocks A Xᴴ X B * Q =
      Matrix.fromBlocks A (CFC.sqrt (Xᴴ * X)) (CFC.sqrt (Xᴴ * X)) (Uᴴ * B * U) := by
    simp only [Q, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hU_abs, hX_abs, Matrix.mul_assoc]
  have hconj_psd : (Matrix.fromBlocks A (CFC.sqrt (Xᴴ * X)) (CFC.sqrt (Xᴴ * X))
      (Uᴴ * B * U)).PosSemidef := by
    rw [← hconj_eq]
    exact hM.conjTranspose_mul_mul_same Q
  have hnorm_eq : ‖Matrix.fromBlocks A Xᴴ X B‖ =
      ‖Matrix.fromBlocks A (CFC.sqrt (Xᴴ * X)) (CFC.sqrt (Xᴴ * X)) (Uᴴ * B * U)‖ := by
    rw [← hconj_eq]
    simpa only [Matrix.conjTranspose_conjTranspose] using
      (l2_opNorm_unitary_conj hQh (Matrix.fromBlocks A Xᴴ X B)).symm
  rw [hnorm_eq]
  exact l2_opNorm_fromBlocks_le_add_of_isHermitian hconj_psd

/-- Isometric decomposition of weighted PPT blocks: if `IsPPTBlock A B X` and `t ∈ [0, 1]`, there
exist isometries `Utilde, Vtilde : Matrix (n ⊕ n) n ℂ` such that
`fromBlocks (A #_t B) X Xᴴ (A #_{1-t} B)` equals
`Utilde * (A #_t B) * Utildeᴴ + Vtilde * (A #_{1-t} B) * Vtildeᴴ`. -/
theorem theorem_12 {A B X : Matrix n n ℂ} (h : IsPPTBlock A B X)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ Utilde Vtilde : Matrix (n ⊕ n) n ℂ,
      Utildeᴴ * Utilde = 1 ∧ Vtildeᴴ * Vtilde = 1 ∧
        Matrix.fromBlocks (Matrix.posSemidefWeightedGeometricMean t A B) X Xᴴ
            (Matrix.posSemidefWeightedGeometricMean (1 - t) A B) =
          Utilde * Matrix.posSemidefWeightedGeometricMean t A B * Utildeᴴ +
            Vtilde * Matrix.posSemidefWeightedGeometricMean (1 - t) A B * Vtildeᴴ := by
  have hppt := lemma_2_isPPTBlock_posSemidefWeightedGeometricMean h ht
  have hpsd : (Matrix.fromBlocks (Matrix.posSemidefWeightedGeometricMean t A B) (Xᴴ)ᴴ Xᴴ
      (Matrix.posSemidefWeightedGeometricMean (1 - t) A B)).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hppt.posSemidef_transpose
  obtain ⟨U, hU, V, hV, heq⟩ := posSemidef_fromBlocks_eq_unitary_sum hpsd
  let Utilde : Matrix (n ⊕ n) n ℂ := U.submatrix id Sum.inl
  let Vtilde : Matrix (n ⊕ n) n ℂ := V.submatrix id Sum.inr
  have hUU : Uᴴ * U = 1 := unitary_conjTranspose_mul_self hU
  have hVV : Vᴴ * V = 1 := unitary_conjTranspose_mul_self hV
  refine ⟨Utilde, Vtilde, ?_, ?_, ?_⟩
  · ext i j
    have hij := congrArg (fun M : Matrix (n ⊕ n) (n ⊕ n) ℂ ↦ M (Sum.inl i) (Sum.inl j)) hUU
    simpa [Utilde, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij
  · ext i j
    have hij := congrArg (fun M : Matrix (n ⊕ n) (n ⊕ n) ℂ ↦ M (Sum.inr i) (Sum.inr j)) hVV
    simpa [Vtilde, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij
  · have hblk_eq : Matrix.fromBlocks (Matrix.posSemidefWeightedGeometricMean t A B) X Xᴴ
        (Matrix.posSemidefWeightedGeometricMean (1 - t) A B) =
        U * Matrix.fromBlocks (Matrix.posSemidefWeightedGeometricMean t A B) 0 0 0 * Uᴴ +
          V * Matrix.fromBlocks 0 0 0
            (Matrix.posSemidefWeightedGeometricMean (1 - t) A B) * Vᴴ := by
      simpa only [Matrix.conjTranspose_conjTranspose] using heq
    rw [hblk_eq]
    congr 1
    · ext p q
      simp only [Utilde, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
        Matrix.conjTranspose_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    · ext p q
      simp only [Vtilde, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
        Matrix.conjTranspose_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]

/-- Weighted PPT block norm bound: for `IsPPTBlock A B X` and `t ∈ [0, 1]`,
`‖fromBlocks (A #_t B) X Xᴴ (A #_{1-t} B)‖ ≤ ‖A #_t B‖ + ‖A #_{1-t} B‖`. -/
theorem corollary_13 {A B X : Matrix n n ℂ} (h : IsPPTBlock A B X)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖Matrix.fromBlocks (Matrix.posSemidefWeightedGeometricMean t A B) X Xᴴ
        (Matrix.posSemidefWeightedGeometricMean (1 - t) A B)‖ ≤
      ‖Matrix.posSemidefWeightedGeometricMean t A B‖ +
        ‖Matrix.posSemidefWeightedGeometricMean (1 - t) A B‖ := by
  have hppt := lemma_2_isPPTBlock_posSemidefWeightedGeometricMean h ht
  have hpsd : (Matrix.fromBlocks (Matrix.posSemidefWeightedGeometricMean t A B) (Xᴴ)ᴴ Xᴴ
      (Matrix.posSemidefWeightedGeometricMean (1 - t) A B)).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hppt.posSemidef_transpose
  simpa only [Matrix.conjTranspose_conjTranspose] using l2_opNorm_fromBlocks_le_add hpsd

/-- Midpoint (`t = 1 / 2`) specialization of `corollary_13`:
`‖fromBlocks (A # B) X Xᴴ (A # B)‖ ≤ 2 * ‖A # B‖`. -/
theorem corollary_13_half {A B X : Matrix n n ℂ} (h : IsPPTBlock A B X) :
    ‖Matrix.fromBlocks (Matrix.posSemidefGeometricMean A B) X Xᴴ
        (Matrix.posSemidefGeometricMean A B)‖ ≤ 2 * ‖Matrix.posSemidefGeometricMean A B‖ := by
  have ⟨hA, hB⟩ := isPPTBlock_diag_posSemidef h
  have hc := corollary_13 h (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  simpa only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    hA.posSemidefWeightedGeometricMean_half hB, two_mul] using hc

/-- Ando–Tao norm refinement chain for PPT blocks:
`‖X‖ ≤ (1 / 2) * ‖fromBlocks (A # B) X Xᴴ (A # B)‖ ≤ ‖A # B‖`. -/
theorem remark_ando_tao_ppt {A B X : Matrix n n ℂ} (h : IsPPTBlock A B X) :
    ‖X‖ ≤ (1 / 2 : ℝ) * ‖Matrix.fromBlocks (Matrix.posSemidefGeometricMean A B) X Xᴴ
        (Matrix.posSemidefGeometricMean A B)‖ ∧
      (1 / 2 : ℝ) * ‖Matrix.fromBlocks (Matrix.posSemidefGeometricMean A B) X Xᴴ
        (Matrix.posSemidefGeometricMean A B)‖ ≤ ‖Matrix.posSemidefGeometricMean A B‖ := by
  have ⟨hA, hB⟩ := isPPTBlock_diag_posSemidef h
  have hppt := lemma_2_isPPTBlock_posSemidefWeightedGeometricMean h (t := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hpsd : (Matrix.fromBlocks (Matrix.posSemidefGeometricMean A B) (Xᴴ)ᴴ Xᴴ
      (Matrix.posSemidefGeometricMean A B)).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      hA.posSemidefWeightedGeometricMean_half hB] using hppt.posSemidef_transpose
  have htao := two_mul_l2_opNorm_le_fromBlocks hpsd
  rw [Matrix.conjTranspose_conjTranspose, l2_opNorm_conjTranspose_eq] at htao
  exact ⟨by linarith, by linarith [corollary_13_half h]⟩

/-- Standalone Ando PPT norm bound: `‖X‖ ≤ ‖A # B‖` for `IsPPTBlock A B X`. -/
theorem remark_ando_ppt_norm_le {A B X : Matrix n n ℂ} (h : IsPPTBlock A B X) :
    ‖X‖ ≤ ‖Matrix.posSemidefGeometricMean A B‖ :=
  (remark_ando_tao_ppt h).1.trans (remark_ando_tao_ppt h).2

/-- Block positivity induced by Furuta's mixed Cauchy–Schwarz inequality (stated for all `α, β : ℝ`
with `1 ≤ α + β`, generalizing `α, β ∈ [0, 1]`): the `2 × 2` block matrix
`fromBlocks (|T|^(2α)) (T * |T|^(α+β-1))ᴴ (T * |T|^(α+β-1)) (|T^*|^(2β))` is positive
semidefinite. -/
theorem remark_furuta_block_psd (T : Matrix n n ℂ) {α β : ℝ} (hαβ : 1 ≤ α + β) :
    (Matrix.fromBlocks ((CFC.sqrt (Tᴴ * T)) ^ (2 * α))
      (T * (CFC.sqrt (Tᴴ * T)) ^ (α + β - 1))ᴴ
      (T * (CFC.sqrt (Tᴴ * T)) ^ (α + β - 1))
      ((CFC.sqrt (T * Tᴴ)) ^ (2 * β))).PosSemidef := by
  have h1 : ((CFC.sqrt (Tᴴ * T)) ^ (2 * α)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := CFC.sqrt (Tᴴ * T)) (y := 2 * α))
  have h2 : ((CFC.sqrt (T * Tᴴ)) ^ (2 * β)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := CFC.sqrt (T * Tᴴ)) (y := 2 * β))
  exact (posSemidef_fromBlocks_iff_inner h1 h2).mpr (furuta_mixed_cauchy_schwarz T hαβ)

/-- Sharp Furuta off-diagonal block norm chain (stated for `1 ≤ α + β`, generalizing
`α, β ∈ [0, 1]`), correcting the extraneous factor `2` in the upper norm identity. -/
theorem remark_furuta_norm_chain (T : Matrix n n ℂ) {α β : ℝ} (hαβ : 1 ≤ α + β) :
    ‖T * (CFC.sqrt (Tᴴ * T)) ^ (α + β - 1)‖ ≤ (1 / 2 : ℝ) *
      ‖Matrix.fromBlocks ((CFC.sqrt (Tᴴ * T)) ^ (2 * α))
        (T * (CFC.sqrt (Tᴴ * T)) ^ (α + β - 1))ᴴ
        (T * (CFC.sqrt (Tᴴ * T)) ^ (α + β - 1))
        ((CFC.sqrt (T * Tᴴ)) ^ (2 * β))‖ ∧
    (1 / 2 : ℝ) * ‖Matrix.fromBlocks ((CFC.sqrt (Tᴴ * T)) ^ (2 * α))
        (T * (CFC.sqrt (Tᴴ * T)) ^ (α + β - 1))ᴴ
        (T * (CFC.sqrt (Tᴴ * T)) ^ (α + β - 1))
        ((CFC.sqrt (T * Tᴴ)) ^ (2 * β))‖ ≤
      (1 / 2 : ℝ) * ‖(CFC.sqrt (Tᴴ * T)) ^ (2 * α) + (CFC.sqrt (Tᴴ * T)) ^ (2 * β)‖ ∧
    (1 / 2 : ℝ) * ‖(CFC.sqrt (Tᴴ * T)) ^ (2 * α) + (CFC.sqrt (Tᴴ * T)) ^ (2 * β)‖ ≤
      ‖(CFC.sqrt (Tᴴ * T)) ^ (2 * α) + (CFC.sqrt (Tᴴ * T)) ^ (2 * β)‖ := by
  have hM := remark_furuta_block_psd T hαβ
  have htao := two_mul_l2_opNorm_le_fromBlocks hM
  obtain ⟨U, hU, hTU⟩ := exists_unitary_polar_decomp T
  let S : Matrix n n ℂ := CFC.sqrt (Tᴴ * T)
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  let P : Matrix n n ℂ := S * S ^ (α + β - 1)
  have hP_psd : P.PosSemidef := by
    let V : Matrix n n ℂ := (hS.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
    have hV : V ∈ Matrix.unitaryGroup n ℂ := hS.isHermitian.eigenvectorUnitary.2
    have hVV' : Vᴴ * V = 1 := unitary_conjTranspose_mul_self hV
    have hspec : S = V * Matrix.diagonal (fun i ↦ (hS.isHermitian.eigenvalues i : ℂ)) * Vᴴ := by
      have h0 := hS.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
    have hd : ∀ i, 0 ≤ hS.isHermitian.eigenvalues i := hS.eigenvalues_nonneg
    have hD : (Matrix.diagonal fun i ↦ (hS.isHermitian.eigenvalues i : ℂ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr ⟨hd i, rfl⟩
    have hpow : S ^ (α + β - 1) = V * Matrix.diagonal
        (fun i ↦ ((hS.isHermitian.eigenvalues i ^ (α + β - 1) : ℝ) : ℂ)) * Vᴴ := by
      conv_lhs => rw [hspec]
      rw [hD.rpow_unitary_conj hV]
      congr 2
      exact Matrix.rpow_diagonal_ofReal (𝕜 := ℂ) hd (α + β - 1)
    have hP_eq : P = V * Matrix.diagonal (fun i ↦ ((hS.isHermitian.eigenvalues i *
        hS.isHermitian.eigenvalues i ^ (α + β - 1) : ℝ) : ℂ)) * Vᴴ := by
      simp only [P]
      nth_rw 1 [hspec]
      rw [hpow]
      simp only [Matrix.mul_assoc]
      congr 1
      rw [← Matrix.mul_assoc Vᴴ, hVV', Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
        Matrix.diagonal_mul_diagonal]
      congr 2; ext i; rw [← Complex.ofReal_mul]
    rw [hP_eq]
    have hdiag_psd : (Matrix.diagonal fun i ↦ ((hS.isHermitian.eigenvalues i *
        hS.isHermitian.eigenvalues i ^ (α + β - 1) : ℝ) : ℂ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr
        ⟨mul_nonneg (hd i) (Real.rpow_nonneg (hd i) _), rfl⟩
    exact hdiag_psd.mul_mul_conjTranspose_same V
  let X : Matrix n n ℂ := T * S ^ (α + β - 1)
  have hXP : X = U * P := by
    simp only [X, P]; rw [← Matrix.mul_assoc, ← hTU]
  have hUU' : Uᴴ * U = 1 := unitary_conjTranspose_mul_self hU
  have hP_abs : P = CFC.sqrt (Xᴴ * X) := by
    have hXabs_eq : CFC.sqrt (Xᴴ * X) = CFC.abs X :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).eq_abs_of_mul_self_eq
        (CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self X).nonneg)
    rw [hXabs_eq]
    refine hP_psd.eq_abs_of_mul_self_eq ?_
    calc P * P = Pᴴ * (Uᴴ * U) * P := by rw [hP_psd.isHermitian.eq, hUU', Matrix.mul_one]
      _ = (U * P)ᴴ * (U * P) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Xᴴ * X := by rw [← hXP]
  have hX_polar : X = U * CFC.sqrt (Xᴴ * X) := hXP.trans (by rw [hP_abs])
  have h10 := theorem_10 hM hU hX_polar
  have hS'_conj : Uᴴ * ((CFC.sqrt (T * Tᴴ)) ^ (2 * β)) * U = S ^ (2 * β) := by
    have habs : CFC.sqrt (T * Tᴴ) = U * S * Uᴴ := abs_conjTranspose_eq_unitary_conj hU hTU
    rw [habs, hS.rpow_unitary_conj hU, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hUU',
      Matrix.one_mul, Matrix.mul_assoc (S ^ (2 * β)), hUU', Matrix.mul_one]
  rw [hS'_conj] at h10
  have hnorm_nn : 0 ≤ ‖S ^ (2 * α) + S ^ (2 * β)‖ := norm_nonneg _
  exact ⟨by linarith, mul_le_mul_of_nonneg_left h10 (by norm_num), by linarith⟩

/-- Counterexample refuting the extraneous factor `2` in the Furuta norm remark equality:
on `Fin 2` with `T = 1`, `U = 1`, `α = 1 / 2`, and `β = 1 / 2`,
`‖|T|^(2α) + Uᴴ |T^*|^(2β) U‖ ≠ 2 * ‖|T|^(2α) + |T|^(2β)‖`. -/
theorem remark_l475_literal_counterexample :
    let T : Matrix (Fin 2) (Fin 2) ℂ := 1
    let U : Matrix (Fin 2) (Fin 2) ℂ := 1
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      T = U * CFC.sqrt (Tᴴ * T) ∧
      α ∈ Icc (0 : ℝ) 1 ∧ β ∈ Icc (0 : ℝ) 1 ∧ 1 ≤ α + β ∧
      ‖(CFC.sqrt (Tᴴ * T)) ^ (2 * α) + Uᴴ * ((CFC.sqrt (T * Tᴴ)) ^ (2 * β)) * U‖ ≠
        2 * ‖(CFC.sqrt (Tᴴ * T)) ^ (2 * α) + (CFC.sqrt (Tᴴ * T)) ^ (2 * β)‖ := by
  intro T U α β
  have hsqrt1 : CFC.sqrt ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1) = 1 := by
    simpa only [Matrix.conjTranspose_one, Matrix.one_mul, ← sq (1 : Matrix (Fin 2) (Fin 2) ℂ),
      one_pow] using sqrt_sq_eq_self (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ))
  have hsqrt2 : CFC.sqrt ((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1ᴴ) = 1 := by
    simpa only [Matrix.conjTranspose_one, Matrix.mul_one] using hsqrt1
  have hrpow1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ (1 : ℝ) = 1 :=
    CFC.rpow_one (1 : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.PosSemidef.one.nonneg)
  refine ⟨(1 : Matrix.unitaryGroup (Fin 2) ℂ).2, ?_, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  · dsimp only [T, U]
    rw [hsqrt1, Matrix.one_mul]
  · dsimp only [T, U, α, β]
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, hsqrt1, hsqrt2, hrpow1,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have htwo : (1 : Matrix (Fin 2) (Fin 2) ℂ) + 1 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [two_smul]
    rw [htwo, norm_smul, Real.norm_of_nonneg (by norm_num), norm_one, mul_one]
    norm_num

/-- Off-diagonal block norm identity: `‖T‖ = (1 / 2) * ‖fromBlocks |T^*| T Tᴴ |T|‖`. -/
theorem remark_norm_eq_half_fromBlocks_abs (T : Matrix n n ℂ) :
    ‖T‖ = (1 / 2 : ℝ) * ‖Matrix.fromBlocks (CFC.sqrt (T * Tᴴ)) T Tᴴ (CFC.sqrt (Tᴴ * T))‖ := by
  let M : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    Matrix.fromBlocks (CFC.sqrt (T * Tᴴ)) T Tᴴ (CFC.sqrt (Tᴴ * T))
  have hM : M.PosSemidef := by
    have h1 : CFC.sqrt (Tᴴ * T) = CFC.abs T :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).eq_abs_of_mul_self_eq
        (CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self T).nonneg)
    have h2 : CFC.sqrt (T * Tᴴ) = CFC.abs Tᴴ := by
      have hTT : (T * Tᴴ).PosSemidef := by
        simpa only [Matrix.conjTranspose_conjTranspose] using
          Matrix.posSemidef_conjTranspose_mul_self Tᴴ
      refine (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).eq_abs_of_mul_self_eq ?_
      rw [Matrix.conjTranspose_conjTranspose]
      exact CFC.sqrt_mul_sqrt_self _ hTT.nonneg
    simp only [M, h1, h2]
    exact Matrix.posSemidef_fromBlocks_abs_conjTranspose_abs T
  have hlow : ‖T‖ ≤ (1 / 2 : ℝ) * ‖M‖ := by
    have hM' :
        (Matrix.fromBlocks (CFC.sqrt (T * Tᴴ)) (Tᴴ)ᴴ Tᴴ (CFC.sqrt (Tᴴ * T))).PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hM
    have htao := two_mul_l2_opNorm_le_fromBlocks hM'
    rw [Matrix.conjTranspose_conjTranspose, l2_opNorm_conjTranspose_eq] at htao
    linarith
  have hhigh : (1 / 2 : ℝ) * ‖M‖ ≤ ‖T‖ := by
    obtain ⟨U, hU, hTU⟩ := exists_unitary_polar_decomp T
    let Q : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks U 0 0 1
    have hQ : Q ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := fromBlocks_diag_unitary_left hU
    have hQh : Qᴴ ∈ Matrix.unitaryGroup (n ⊕ n) ℂ :=
      (star ⟨Q, hQ⟩ : Matrix.unitaryGroup (n ⊕ n) ℂ).2
    have hUU' : Uᴴ * U = 1 := unitary_conjTranspose_mul_self hU
    have habs_conj : Uᴴ * CFC.sqrt (T * Tᴴ) * U = CFC.sqrt (Tᴴ * T) := by
      rw [abs_conjTranspose_eq_unitary_conj hU hTU, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,
        hUU', Matrix.one_mul, Matrix.mul_assoc (CFC.sqrt (Tᴴ * T)), hUU', Matrix.mul_one]
    have hUT : Uᴴ * T = CFC.sqrt (Tᴴ * T) := conjTranspose_unitary_mul_polar hU hTU
    have hTU' : Tᴴ * U = CFC.sqrt (Tᴴ * T) := conjTranspose_mul_unitary_of_polar hU hTU
    have hconj_eq : Qᴴ * M * Q =
        Matrix.fromBlocks (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (Tᴴ * T))
          (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (Tᴴ * T)) := by
      simp only [Q, M, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
        Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, habs_conj, hUT, hTU']
    have hconj_psd : (Matrix.fromBlocks (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (Tᴴ * T))
        (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (Tᴴ * T))).PosSemidef := by
      rw [← hconj_eq]; exact hM.conjTranspose_mul_mul_same Q
    have hnorm_eq : ‖M‖ = ‖Matrix.fromBlocks (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (Tᴴ * T))
        (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (Tᴴ * T))‖ := by
      rw [← hconj_eq]
      simpa only [Matrix.conjTranspose_conjTranspose] using (l2_opNorm_unitary_conj hQh M).symm
    have hhir := l2_opNorm_fromBlocks_le_add_of_isHermitian hconj_psd
    rw [← hnorm_eq, ← two_smul ℝ (CFC.sqrt (Tᴴ * T)), norm_smul,
      Real.norm_of_nonneg (by norm_num)] at hhir
    have hUh : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
      rw [← Matrix.star_eq_conjTranspose]
      exact (star ⟨U, hU⟩ : Matrix.unitaryGroup n ℂ).2
    have hnorm_abs : ‖CFC.sqrt (Tᴴ * T)‖ = ‖T‖ := by
      rw [← hUT, l2_opNorm_unitary_mul hUh]
    rw [hnorm_abs] at hhir
    linarith
  exact le_antisymm hlow hhigh

/-- General block norm bound: if `fromBlocks A Xᴴ X B ≥ 0`, then
`‖fromBlocks A Xᴴ X B‖ ≤ ‖A + B + |X| + |X^*|‖`. -/
theorem theorem_norm_fromBlocks_le_add_abs {A B X : Matrix n n ℂ}
    (hM : (Matrix.fromBlocks A Xᴴ X B).PosSemidef) :
    ‖Matrix.fromBlocks A Xᴴ X B‖ ≤
      ‖A + B + CFC.sqrt (Xᴴ * X) + CFC.sqrt (X * Xᴴ)‖ := by
  have hsplit : Matrix.fromBlocks A Xᴴ X B =
      Matrix.fromBlocks A 0 0 B + Matrix.fromBlocks 0 Xᴴ X 0 := by
    rw [Matrix.fromBlocks_add]; simp
  have hle1 : Matrix.fromBlocks A Xᴴ X B ≤
      Matrix.fromBlocks (A + CFC.sqrt (Xᴴ * X)) 0 0 (B + CFC.sqrt (X * Xᴴ)) := by
    rw [hsplit]
    have hadd :=
      add_le_add (le_refl (Matrix.fromBlocks A 0 0 B)) (fromBlocks_zero_le_fromBlocks_abs X)
    simpa only [Matrix.fromBlocks_add, add_zero, zero_add] using hadd
  have hnorm1 : ‖Matrix.fromBlocks A Xᴴ X B‖ ≤
      ‖Matrix.fromBlocks (A + CFC.sqrt (Xᴴ * X)) 0 0 (B + CFC.sqrt (X * Xᴴ))‖ :=
    l2_opNorm_le_of_le hM hle1
  have ⟨hA, hB⟩ := posSemidef_fromBlocks_diag hM
  have hdiag_psd : (Matrix.fromBlocks (A + CFC.sqrt (Xᴴ * X)) (0 : Matrix n n ℂ) 0
      (B + CFC.sqrt (X * Xᴴ))).PosSemidef :=
    Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr
      ⟨hA.add (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)),
        hB.add (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))⟩
  have hnorm2 := l2_opNorm_fromBlocks_le_add_of_isHermitian hdiag_psd
  have hsum : (A + CFC.sqrt (Xᴴ * X)) + (B + CFC.sqrt (X * Xᴴ)) =
      A + B + CFC.sqrt (Xᴴ * X) + CFC.sqrt (X * Xᴴ) := by
    abel
  rw [hsum] at hnorm2
  exact hnorm1.trans hnorm2

/-- Non-vacuity witness for `IsPPTBlock`: on `Fin 2`, `A = 2 • 1`, `B = 2 • 1`, and the
non-Hermitian off-diagonal block `X = ![![0, 1], ![0, 0]]` satisfy `IsPPTBlock A B X`,
`X ≠ 0`, and `X ≠ Xᴴ`. -/
theorem nonvacuity_isPPTBlock :
    let A : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let B : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    IsPPTBlock A B X ∧ X ≠ 0 ∧ X ≠ Xᴴ := by
  intro A B X
  have hA : A.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hA_inv : A⁻¹ = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
  have h1 : (Matrix.fromBlocks A Xᴴ X B).PosSemidef := by
    have h1' := (Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁ hA Xᴴ B).mpr ?_
    · simpa only [Matrix.conjTranspose_conjTranspose] using h1'
    · have hdiff : B - Xᴴᴴ * A⁻¹ * Xᴴ = Matrix.diagonal ![(3 / 2 : ℂ), 2] := by
        rw [Matrix.conjTranspose_conjTranspose, hA_inv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [B, X, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            Complex.real_smul, Complex.ext_iff]; norm_num
      rw [hdiff]
      refine Matrix.PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr ⟨?_, ?_⟩
      · fin_cases i <;> norm_num
      · fin_cases i <;> simp
  have h2 : (Matrix.fromBlocks A X Xᴴ B).PosSemidef := by
    refine (Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁ hA X B).mpr ?_
    have hdiff : B - Xᴴ * A⁻¹ * X = Matrix.diagonal ![(2 : ℂ), 3 / 2] := by
      rw [hA_inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, X, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Complex.real_smul, Complex.ext_iff]; norm_num
    rw [hdiff]
    refine Matrix.PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> simp
  refine ⟨IsPPTBlock.of_posSemidef h1 h2, ?_, ?_⟩
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [X] at h01
  · intro hh
    have h01 := congrFun (congrFun hh 0) 1
    simp [X, Matrix.conjTranspose_apply] at h01

end BlockNormsAndDecomp

end Papers.arxiv_2212_08288
