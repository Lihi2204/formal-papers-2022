module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dariusz Chruściński, Gen Kimura, Hiromichi
   Ohno, Tanmay Singal, "Bounding the Frobenius norm of a q-deformed commutator",
   arXiv:2202.11520, https://arxiv.org/abs/2202.11520, DOI:
   https://doi.org/10.1016/j.laa.2022.03.021. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11520.Defs

import PaperLib.Analysis.Matrix.NumericalRange
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Positive-$q$ Traceless Conjecture and $2 \times 2$ Traceless Bounds

Formalization of Conjecture 1 and Proposition 3 (both proofs and sharpness) in Section 1 and
Section 3 (, ll. 347–419) of Chruściński, Kimura, Ohno, and Singal,
*Bounding the Frobenius norm of a $q$-deformed commutator* (`arXiv:2202.11520`,
`arxiv.tex`).

## Main declarations

- `PosTracelessQCommutatorConjectureFor`, `PosTracelessQCommutatorConjecture`,
  `posTracelessQCommutatorConjectureFor_iff_trace_left`,
  `posTracelessQCommutatorConjectureFor_congr_equiv`,
  `frobenius_norm_sq_commutator_le_two_of_posTracelessQCommutatorConjectureFor`,
  `frobenius_norm_sq_commutator_le_two_of_posTracelessQCommutatorConjecture`.
- `hollowFinTwo`, `exists_mem_unitaryGroup_star_mul_mul_eq_hollowFinTwo`,
  `hollowFinTwo_bw_gap_eq_pos_sos`, `hollowFinTwo_bw_gap_eq_neg_sos`, `hollowFinTwo_bw_gap_nonneg`.
- `four_mul_abs_det_re_le_sq_trace_re_of_isHermitian_fin_two`,
  `l2_opNorm_le_trace_re_of_isHermitian_fin_two`,
  `forall_ne_zero_ratio_sq_qCommutatorKronecker_le_bw_iff`, `hollowKroneckerBlockOne`,
  `hollowKroneckerBlockTwo`, `finTwoParityEquiv`,
  `reindex_qCommutatorKronecker_mul_conjTranspose_hollowFinTwo`,
  `l2_opNorm_sq_qCommutatorKronecker_hollowFinTwo_le`,
  `l2_opNorm_sq_qCommutatorKronecker_le_of_trace_eq_zero_fin_two`.
- `frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_fin_two`,
  `frobenius_norm_sq_qCommutator_le_of_card_le_two_of_trace_eq_zero_or`,
  `posTracelessQCommutatorConjectureFor_of_card_le_two`,
  `frobenius_norm_sq_commutator_le_two_of_card_le_two`, `tracelessSharpWitnessA`,
  `tracelessSharpWitnessB`, `frobenius_norm_sq_qCommutator_tracelessSharpWitness`,
  `exists_trace_eq_zero_ne_zero_frobenius_norm_sq_qCommutator_eq_of_two_le_card`,
  `exists_trace_eq_zero_ne_zero_frobenius_norm_sq_qCommutator_eq_fin_two`.

## Source correspondence

- ,  (ll. 170, 204, 351–355):
  `PosTracelessQCommutatorConjectureFor`, `PosTracelessQCommutatorConjecture`,
  `frobenius_norm_sq_sub_trace_div_card_smul_one`,
  `frobenius_norm_sq_commutator_le_two_of_posTracelessQCommutatorConjectureFor`,
  `frobenius_norm_sq_commutator_le_two_of_posTracelessQCommutatorConjecture`.
- ,  first proof & sharpness (ll. 253, 358–378):
  `hollowFinTwo`, `exists_mem_unitaryGroup_star_mul_mul_eq_hollowFinTwo`,
  `hollowFinTwo_bw_gap_eq_pos_sos`, `hollowFinTwo_bw_gap_eq_neg_sos`, `hollowFinTwo_bw_gap_nonneg`,
  `frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_fin_two`,
  `frobenius_norm_sq_qCommutator_le_of_card_le_two_of_trace_eq_zero_or`,
  `posTracelessQCommutatorConjectureFor_of_card_le_two`,
  `frobenius_norm_sq_commutator_le_two_of_card_le_two`, `tracelessSharpWitnessA`,
  `tracelessSharpWitnessB`, `frobenius_norm_sq_qCommutator_tracelessSharpWitness`,
  `exists_trace_eq_zero_ne_zero_frobenius_norm_sq_qCommutator_eq_of_two_le_card`,
  `exists_trace_eq_zero_ne_zero_frobenius_norm_sq_qCommutator_eq_fin_two`.
- , , ,
  second proof (ll. 393–419): `four_mul_abs_det_re_le_sq_trace_re_of_isHermitian_fin_two`,
  `l2_opNorm_le_trace_re_of_isHermitian_fin_two`,
  `forall_ne_zero_ratio_sq_qCommutatorKronecker_le_bw_iff`, `hollowKroneckerBlockOne`,
  `hollowKroneckerBlockTwo`, `finTwoParityEquiv`,
  `reindex_qCommutatorKronecker_mul_conjTranspose_hollowFinTwo`,
  `l2_opNorm_sq_qCommutatorKronecker_hollowFinTwo_le`,
  `l2_opNorm_sq_qCommutatorKronecker_le_of_trace_eq_zero_fin_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11520

open Matrix
open scoped ComplexConjugate InnerProductSpace Kronecker Matrix

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma conj_mul_self_eq_ofReal_norm_sq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

section FrobeniusTraceHelper
open scoped Matrix.Norms.Frobenius

private lemma ofReal_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) : ((‖M‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
  rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]; push_cast; rfl

private lemma frobenius_norm_sq_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (c : ℂ) : ‖Matrix.single i j c‖ ^ 2 = ‖c‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq, Finset.sum_eq_single i
    (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hr.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Finset.sum_eq_single j
    (fun s _ hs ↦ by simp [hs.symm]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp [Complex.normSq_eq_norm_sq]

end FrobeniusTraceHelper

/-! ### 1. Positive-$q$ Traceless Conjecture and Conditional Böttcher–Wenzel Recovery -/

section PosConjectureAndBW
open scoped Matrix.Norms.Frobenius

/-- Predicate asserting that for all `A, B : Matrix ι ι ℂ` with `A.trace = 0` or `B.trace = 0`,
`‖qCommutator q A B‖_F ^ 2 ≤ (1 + q ^ 2) * ‖A‖_F ^ 2 * ‖B‖_F ^ 2`. -/
def PosTracelessQCommutatorConjectureFor (ι : Type*) [Fintype ι] (q : ℝ) : Prop :=
  ∀ A B : Matrix ι ι ℂ, A.trace = 0 ∨ B.trace = 0 →
    ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2
theorem posTracelessQCommutatorConjectureFor_def (ι : Type*) [Fintype ι] (q : ℝ) :
    PosTracelessQCommutatorConjectureFor ι q =
      (∀ A B : Matrix ι ι ℂ, A.trace = 0 ∨ B.trace = 0 →
        ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2) := by rfl
@[simp, grind =] theorem posTracelessQCommutatorConjectureFor_iff {ι : Type*} [Fintype ι] {q : ℝ} :
    PosTracelessQCommutatorConjectureFor ι q ↔
      ∀ A B : Matrix ι ι ℂ, A.trace = 0 ∨ B.trace = 0 →
        ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by rfl

/-- Predicate asserting `PosTracelessQCommutatorConjectureFor (Fin n) q` for every `n : ℕ` and
`0 < q`. -/
def PosTracelessQCommutatorConjecture : Prop :=
  ∀ (n : ℕ) ⦃q : ℝ⦄, 0 < q → PosTracelessQCommutatorConjectureFor (Fin n) q
theorem posTracelessQCommutatorConjecture_def :
    PosTracelessQCommutatorConjecture =
      (∀ (n : ℕ) ⦃q : ℝ⦄, 0 < q → PosTracelessQCommutatorConjectureFor (Fin n) q) := by rfl
@[simp, grind =] theorem posTracelessQCommutatorConjecture_iff :
    PosTracelessQCommutatorConjecture ↔
      ∀ (n : ℕ) ⦃q : ℝ⦄, 0 < q → PosTracelessQCommutatorConjectureFor (Fin n) q := by rfl

/-- By conjugate-transpose symmetry `([A, B]_q)ᴴ = [Bᴴ, Aᴴ]_q`, `A.trace = 0 ∨ B.trace = 0` in
`PosTracelessQCommutatorConjectureFor` is equivalent to `A.trace = 0`. -/
theorem posTracelessQCommutatorConjectureFor_iff_trace_left {ι : Type*} [Fintype ι] {q : ℝ} :
    PosTracelessQCommutatorConjectureFor ι q ↔
      ∀ A B : Matrix ι ι ℂ, A.trace = 0 →
        ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  refine ⟨fun h A B hA ↦ h A B (Or.inl hA), fun h A B htr ↦ ?_⟩
  rcases htr with hA | hB
  · exact h A B hA
  · have h1 := h Bᴴ Aᴴ (by rw [trace_conjTranspose, hB, star_zero])
    rw [frobenius_norm_qCommutator_conjTranspose, frobenius_norm_conjTranspose,
      frobenius_norm_conjTranspose] at h1; linarith

private lemma trace_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (A : Matrix ι ι ℂ) : (reindex e e A).trace = A.trace := by
  simp only [trace, diag_apply, reindex_apply, submatrix_apply]
  exact Equiv.sum_comp e.symm fun i ↦ A i i

private lemma posTracelessQCommutatorConjectureFor_of_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {q : ℝ} (h : PosTracelessQCommutatorConjectureFor ι q) :
    PosTracelessQCommutatorConjectureFor κ q := fun A B htr ↦ by
  have h1 := h (reindex e.symm e.symm A) (reindex e.symm e.symm B)
    (by simpa only [trace_reindex] using htr)
  rwa [← qCommutator_reindex, frobenius_norm_reindex, frobenius_norm_reindex,
    frobenius_norm_reindex] at h1

/-- `PosTracelessQCommutatorConjectureFor` is invariant under equivalence of finite index types. -/
theorem posTracelessQCommutatorConjectureFor_congr_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (q : ℝ) :
    PosTracelessQCommutatorConjectureFor ι q ↔ PosTracelessQCommutatorConjectureFor κ q :=
  ⟨posTracelessQCommutatorConjectureFor_of_equiv e,
    posTracelessQCommutatorConjectureFor_of_equiv e.symm⟩

private lemma trace_sub_trace_div_card_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) :
    (A - (A.trace / (Fintype.card ι : ℂ)) • (1 : Matrix ι ι ℂ)).trace = 0 := by
  rw [trace_sub, trace_smul, trace_one, smul_eq_mul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]

private lemma commutator_sub_smul_one_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (A B : Matrix ι ι ℂ) :
    (A - c • (1 : Matrix ι ι ℂ)) * B - B * (A - c • (1 : Matrix ι ι ℂ)) = A * B - B * A := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]; abel

/-- Frobenius Pythagorean identity for orthogonal projection onto the traceless subspace. -/
theorem frobenius_norm_sq_sub_trace_div_card_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℂ) :
    ‖A - (A.trace / (Fintype.card ι : ℂ)) • (1 : Matrix ι ι ℂ)‖ ^ 2 =
      ‖A‖ ^ 2 - ‖A.trace‖ ^ 2 / (Fintype.card ι : ℝ) := by
  have hne_c : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set c : ℂ := A.trace / (Fintype.card ι : ℂ)
  apply Complex.ofReal_injective
  rw [ofReal_frobenius_norm_sq, Complex.ofReal_sub, ofReal_frobenius_norm_sq, Complex.ofReal_div,
    ← conj_mul_self_eq_ofReal_norm_sq A.trace, Complex.ofReal_natCast]
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul,
    trace_conjTranspose, trace_one, RCLike.star_def, smul_eq_mul]
  dsimp only [c]
  rw [map_div₀, show conj (Fintype.card ι : ℂ) = (Fintype.card ι : ℂ) by simp]
  field_simp [hne_c]; ring

private lemma frobenius_norm_sq_sub_trace_div_card_smul_one_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (A : Matrix ι ι ℂ) :
    ‖A - (A.trace / (Fintype.card ι : ℂ)) • (1 : Matrix ι ι ℂ)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_sub_trace_div_card_smul_one]
  linarith [div_nonneg (sq_nonneg ‖A.trace‖) (Nat.cast_nonneg (Fintype.card ι))]

/-- Assuming `PosTracelessQCommutatorConjectureFor ι 1`, every pair `A, B : Matrix ι ι ℂ` satisfies
the Böttcher–Wenzel bound `‖A * B - B * A‖_F ^ 2 ≤ 2 * ‖A‖_F ^ 2 * ‖B‖_F ^ 2`. -/
theorem frobenius_norm_sq_commutator_le_two_of_posTracelessQCommutatorConjectureFor
    {ι : Type*} [Fintype ι] (h : PosTracelessQCommutatorConjectureFor ι 1)
    (A B : Matrix ι ι ℂ) : ‖A * B - B * A‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  by_cases hne : Nonempty ι
  · let A₀ : Matrix ι ι ℂ := A - (A.trace / (Fintype.card ι : ℂ)) • (1 : Matrix ι ι ℂ)
    have hcomm : A * B - B * A = qCommutator 1 A₀ B := by
      rw [qCommutator_one_param, commutator_sub_smul_one_left]
    rw [hcomm]
    nlinarith [h A₀ B (Or.inl (trace_sub_trace_div_card_smul_one A)),
      frobenius_norm_sq_sub_trace_div_card_smul_one_le A, sq_nonneg ‖B‖]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have h1 := h A B (Or.inl (by simp))
    rw [qCommutator_one_param] at h1; linarith

/-- Assuming `PosTracelessQCommutatorConjecture`, every pair of complex square matrices over a
finite index type satisfies `‖A * B - B * A‖_F ^ 2 ≤ 2 * ‖A‖_F ^ 2 * ‖B‖_F ^ 2`. -/
theorem frobenius_norm_sq_commutator_le_two_of_posTracelessQCommutatorConjecture
    (h : PosTracelessQCommutatorConjecture) {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    ‖A * B - B * A‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  frobenius_norm_sq_commutator_le_two_of_posTracelessQCommutatorConjectureFor
    ((posTracelessQCommutatorConjectureFor_congr_equiv (Fintype.equivFin ι).symm 1).mp
      (h (Fintype.card ι) one_pos)) A B

end PosConjectureAndBW

/-! ### 2. $2 \times 2$ Traceless Bounds: First Proof via Hollowization and Sum of Squares -/

section HollowFinTwo
open scoped Matrix.Norms.Frobenius

/-- Off-diagonal (`hollow`) $2 \times 2$ complex matrix `[[0, a], [b, 0]]`. -/
def hollowFinTwo (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, a], ![b, 0]]
theorem hollowFinTwo_def (a b : ℂ) : hollowFinTwo a b = Matrix.of ![![0, a], ![b, 0]] := by rfl
@[simp, grind =] theorem hollowFinTwo_zero_zero (a b : ℂ) : hollowFinTwo a b 0 0 = 0 := by rfl
@[simp, grind =] theorem hollowFinTwo_zero_one (a b : ℂ) : hollowFinTwo a b 0 1 = a := by rfl
@[simp, grind =] theorem hollowFinTwo_one_zero (a b : ℂ) : hollowFinTwo a b 1 0 = b := by rfl
@[simp, grind =] theorem hollowFinTwo_one_one (a b : ℂ) : hollowFinTwo a b 1 1 = 0 := by rfl
/-- Every hollow $2 \times 2$ matrix `hollowFinTwo a b` has trace zero. -/
@[simp, grind =]
theorem trace_hollowFinTwo (a b : ℂ) : (hollowFinTwo a b).trace = 0 := by simp [trace_fin_two]

/-- Squared Frobenius norm of `hollowFinTwo a b`: `‖hollowFinTwo a b‖_F ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2`. -/
theorem frobenius_norm_sq_hollowFinTwo (a b : ℂ) : ‖hollowFinTwo a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [Complex.normSq_eq_norm_sq]

/-- Every traceless $2 \times 2$ complex matrix is unitarily similar to `hollowFinTwo a b`. -/
theorem exists_mem_unitaryGroup_star_mul_mul_eq_hollowFinTwo
    {A : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0) :
    ∃ U ∈ unitaryGroup (Fin 2) ℂ, ∃ a b : ℂ, star U * A * U = hollowFinTwo a b := by
  have htr' : A 0 0 + A 1 1 = 0 := by rwa [trace_fin_two] at htr
  have hmid : (1 / 2 : ℝ) • A 0 0 + (1 / 2 : ℝ) • A 1 1 = 0 := by
    simp only [Complex.real_smul]; push_cast; linear_combination (1 / 2 : ℂ) * htr'
  have h0mem : (0 : ℂ) ∈ A.numericalRange :=
    hmid ▸ (convex_numericalRange A) (A.diag_mem_numericalRange 0) (A.diag_mem_numericalRange 1)
      (by positivity) (by positivity) (by norm_num)
  obtain ⟨u, hu, hu0⟩ := mem_numericalRange_iff_exists_dotProduct.mp h0mem
  have hu_sq : conj (u 0) * u 0 + conj (u 1) * u 1 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow, Fin.sum_univ_two] at h
    rw [conj_mul_self_eq_ofReal_norm_sq, conj_mul_self_eq_ofReal_norm_sq, ← Complex.ofReal_add,
      ← h, Complex.ofReal_one]
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![u 0, -conj (u 1)], ![u 1, conj (u 0)]]
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff']; ext i j; fin_cases i <;> fin_cases j
    · simpa [U, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] using hu_sq
    · simp [U, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [U, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [U, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hu_sq
  have h00 : (star U * A * U) 0 0 = 0 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def] at hu0
    simp only [U, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      RCLike.star_def, of_apply, cons_val_zero, cons_val_one]; linear_combination hu0
  have htrU : (star U * A * U).trace = 0 := by
    rw [trace_mul_cycle, Unitary.mul_star_self_of_mem hU, Matrix.one_mul, htr]
  have h11 : (star U * A * U) 1 1 = 0 := by rwa [trace_fin_two, h00, zero_add] at htrU
  refine ⟨U, hU, (star U * A * U) 0 1, (star U * A * U) 1 0, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11]

/-- Sum-of-squares identity for the `(1 + q ^ 2)` Frobenius $q$-commutator gap of
`hollowFinTwo a₁₂ a₂₁` with `+ 2 * q * ‖a₁₂ * conj (B 0 1) + a₂₁ * conj (B 1 0)‖ ^ 2`. -/
theorem hollowFinTwo_bw_gap_eq_pos_sos (q : ℝ) (a₁₂ a₂₁ : ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 + q ^ 2) * ‖hollowFinTwo a₁₂ a₂₁‖ ^ 2 * ‖B‖ ^ 2 -
        ‖qCommutator q (hollowFinTwo a₁₂ a₂₁) B‖ ^ 2 =
      (1 - q) ^ 2 * (‖a₁₂‖ ^ 2 * ‖B 0 1‖ ^ 2 + ‖a₂₁‖ ^ 2 * ‖B 1 0‖ ^ 2) +
        ‖a₁₂‖ ^ 2 * ‖B 0 0 + (q : ℂ) * B 1 1‖ ^ 2 +
        ‖a₂₁‖ ^ 2 * ‖B 1 1 + (q : ℂ) * B 0 0‖ ^ 2 +
        2 * q * ‖a₁₂ * conj (B 0 1) + a₂₁ * conj (B 1 0)‖ ^ 2 := by
  rw [frobenius_norm_sq_hollowFinTwo, frobenius_norm_sq_eq_sum_normSq B,
    frobenius_norm_sq_eq_sum_normSq (qCommutator q (hollowFinTwo a₁₂ a₂₁) B),
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [qCommutator_apply, Matrix.mul_apply, Fin.sum_univ_two,
    hollowFinTwo_zero_zero, hollowFinTwo_zero_one, hollowFinTwo_one_zero, hollowFinTwo_one_one,
    zero_mul, mul_zero, zero_add, add_zero, Complex.normSq_apply, norm_sq_eq_re_sq_add_im_sq,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Sum-of-squares identity for the `(1 + q ^ 2)` Frobenius $q$-commutator gap of
`hollowFinTwo a₁₂ a₂₁` with `- 2 * q * ‖a₁₂ * conj (B 0 1) - a₂₁ * conj (B 1 0)‖ ^ 2`. -/
theorem hollowFinTwo_bw_gap_eq_neg_sos (q : ℝ) (a₁₂ a₂₁ : ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 + q ^ 2) * ‖hollowFinTwo a₁₂ a₂₁‖ ^ 2 * ‖B‖ ^ 2 -
        ‖qCommutator q (hollowFinTwo a₁₂ a₂₁) B‖ ^ 2 =
      (1 + q) ^ 2 * (‖a₁₂‖ ^ 2 * ‖B 0 1‖ ^ 2 + ‖a₂₁‖ ^ 2 * ‖B 1 0‖ ^ 2) +
        ‖a₁₂‖ ^ 2 * ‖B 0 0 + (q : ℂ) * B 1 1‖ ^ 2 +
        ‖a₂₁‖ ^ 2 * ‖B 1 1 + (q : ℂ) * B 0 0‖ ^ 2 -
        2 * q * ‖a₁₂ * conj (B 0 1) - a₂₁ * conj (B 1 0)‖ ^ 2 := by
  rw [hollowFinTwo_bw_gap_eq_pos_sos]
  simp only [norm_sq_eq_re_sq_add_im_sq, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- Nonnegativity of the `(1 + q ^ 2)` Frobenius $q$-commutator gap of `hollowFinTwo a₁₂ a₂₁`. -/
theorem hollowFinTwo_bw_gap_nonneg (q : ℝ) (a₁₂ a₂₁ : ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ (1 + q ^ 2) * ‖hollowFinTwo a₁₂ a₂₁‖ ^ 2 * ‖B‖ ^ 2 -
      ‖qCommutator q (hollowFinTwo a₁₂ a₂₁) B‖ ^ 2 := by
  rcases le_or_gt 0 q with hq | hq
  · rw [hollowFinTwo_bw_gap_eq_pos_sos]; positivity
  · rw [hollowFinTwo_bw_gap_eq_neg_sos]
    have hterm : 2 * q * ‖a₁₂ * conj (B 0 1) - a₂₁ * conj (B 1 0)‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    linarith [show 0 ≤ (1 + q) ^ 2 * (‖a₁₂‖ ^ 2 * ‖B 0 1‖ ^ 2 + ‖a₂₁‖ ^ 2 * ‖B 1 0‖ ^ 2) +
      ‖a₁₂‖ ^ 2 * ‖B 0 0 + (q : ℂ) * B 1 1‖ ^ 2 +
      ‖a₂₁‖ ^ 2 * ‖B 1 1 + (q : ℂ) * B 0 0‖ ^ 2 by positivity]

end HollowFinTwo

/-! ### 3. $2 \times 2$ Traceless Bounds: Second Proof via Kronecker Block Decomposition -/

section KroneckerL2Helpers
open scoped Matrix.Norms.L2Operator

private lemma isHermitian_fin_two_trace_det {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    (M 0 0).im = 0 ∧ (M 1 1).im = 0 ∧ M 1 0 = conj (M 0 1) ∧
      M.trace.re = (M 0 0).re + (M 1 1).re ∧
      M.det.re = (M 0 0).re * (M 1 1).re - ‖M 0 1‖ ^ 2 := by
  have h00 : (M 0 0).im = 0 := Complex.conj_eq_iff_im.mp (by simpa using congr_fun₂ hM 0 0)
  have h11 : (M 1 1).im = 0 := Complex.conj_eq_iff_im.mp (by simpa using congr_fun₂ hM 1 1)
  have h10 : M 1 0 = conj (M 0 1) := by simpa using (congr_fun₂ hM 1 0).symm
  refine ⟨h00, h11, h10, by rw [trace_fin_two]; simp, ?_⟩
  rw [det_fin_two, h10, norm_sq_eq_re_sq_add_im_sq]; simp [h00, h11]; ring

/-- Discriminant bound `4 * |M.det.re| ≤ M.trace.re ^ 2` for a $2 \times 2$ Hermitian matrix `M`
with `0 ≤ M.det.re`. -/
theorem four_mul_abs_det_re_le_sq_trace_re_of_isHermitian_fin_two
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) (hdet : 0 ≤ M.det.re) :
    4 * |M.det.re| ≤ M.trace.re ^ 2 := by
  obtain ⟨_, _, _, htr_eq, hdet_eq⟩ := isHermitian_fin_two_trace_det hM
  rw [abs_of_nonneg hdet, hdet_eq, htr_eq]
  nlinarith [sq_nonneg ((M 0 0).re - (M 1 1).re), sq_nonneg ‖M 0 1‖]

/-- Spectral operator-norm bound `‖M‖_op ≤ M.trace.re` for a $2 \times 2$ Hermitian matrix `M` with
`0 ≤ M.trace.re` and `0 ≤ M.det.re`. -/
theorem l2_opNorm_le_trace_re_of_isHermitian_fin_two
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    (htr : 0 ≤ M.trace.re) (hdet : 0 ≤ M.det.re) :
    @Norm.norm (Matrix (Fin 2) (Fin 2) ℂ) instL2OpNormedAddCommGroup.toNorm M ≤ M.trace.re := by
  change ‖M‖ ≤ M.trace.re; rw [← hM.numericalRadius_eq_l2_opNorm]
  obtain ⟨h00, h11, h10, htr_eq, hdet_eq⟩ := isHermitian_fin_two_trace_det hM
  set d₀ : ℝ := (M 0 0).re; set d₁ : ℝ := (M 1 1).re
  have hd0 : 0 ≤ d₀ := by nlinarith [sq_nonneg ‖M 0 1‖, htr_eq, hdet_eq]
  have hd1 : 0 ≤ d₁ := by nlinarith [sq_nonneg ‖M 0 1‖, htr_eq, hdet_eq]
  refine (numericalRadius_le_iff htr).mpr fun z hz ↦ ?_
  have hz_im : z.im = 0 := forall_mem_numericalRange_im_eq_zero_iff_isHermitian.mpr hM z hz
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff_exists_dotProduct.mp hz
  have hx_sq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x; rwa [hx, one_pow, Fin.sum_univ_two, eq_comm] at h
  set r : ℝ := (conj (x 0) * M 0 1 * x 1).re
  have hr_sq : r ^ 2 ≤ d₀ * d₁ * ‖x 0‖ ^ 2 * ‖x 1‖ ^ 2 := by
    have h2 : r ^ 2 ≤ ‖conj (x 0) * M 0 1 * x 1‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg r) (Complex.abs_re_le_norm _) 2
    rw [norm_mul, norm_mul, RingHomIsometric.norm_map, mul_pow, mul_pow] at h2
    nlinarith [hdet_eq, mul_nonneg (sq_nonneg ‖x 0‖) (sq_nonneg ‖x 1‖)]
  have hq_re : (star x.ofLp ⬝ᵥ M *ᵥ x.ofLp).re = d₀ * ‖x 0‖ ^ 2 + d₁ * ‖x 1‖ ^ 2 + 2 * r := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, h10,
      norm_sq_eq_re_sq_add_im_sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, h00, h11, d₀, d₁, r]; ring
  have hlo : 0 ≤ d₀ * ‖x 0‖ ^ 2 + d₁ * ‖x 1‖ ^ 2 + 2 * r := by
    nlinarith [sq_nonneg (d₀ * ‖x 0‖ ^ 2 - d₁ * ‖x 1‖ ^ 2), hr_sq,
      show 0 ≤ d₀ * ‖x 0‖ ^ 2 + d₁ * ‖x 1‖ ^ 2 by positivity]
  have hhi : d₀ * ‖x 0‖ ^ 2 + d₁ * ‖x 1‖ ^ 2 + 2 * r ≤ d₀ + d₁ := by
    rw [← mul_one (d₀ + d₁), ← hx_sq]
    nlinarith [sq_nonneg (d₁ * ‖x 0‖ ^ 2 - d₀ * ‖x 1‖ ^ 2), hr_sq,
      show 0 ≤ d₁ * ‖x 0‖ ^ 2 + d₀ * ‖x 1‖ ^ 2 by positivity]
  have hnorm_eq : ‖star x.ofLp ⬝ᵥ M *ᵥ x.ofLp‖ = |(star x.ofLp ⬝ᵥ M *ᵥ x.ofLp).re| := by
    have hsq := norm_sq_eq_re_sq_add_im_sq (star x.ofLp ⬝ᵥ M *ᵥ x.ofLp); rw [hz_im] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [hsq, sq_abs]; ring)
  rw [hnorm_eq, hq_re, abs_of_nonneg hlo, htr_eq]; exact hhi

private lemma norm_toEuclideanCLM_sq_le {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} {c : ℝ} (hM : ‖M‖ ≤ c) (x : EuclideanSpace ℂ m) :
    ‖toEuclideanCLM (n := m) (𝕜 := ℂ) M x‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2 := by
  have h := (toEuclideanCLM (n := m) (𝕜 := ℂ) M).le_opNorm x; rw [l2_opNorm_toEuclideanCLM] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (h.trans (mul_le_mul_of_nonneg_right hM
    (norm_nonneg _))) 2).trans_eq (mul_pow _ _ 2)

private lemma l2_opNorm_fromBlocks_zero_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M₁ : Matrix m m ℂ) (M₂ : Matrix n n ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h₁ : ‖M₁‖ ≤ c) (h₂ : ‖M₂‖ ≤ c) :
    ‖fromBlocks M₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) M₂‖ ≤ c := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  let x₁ : EuclideanSpace ℂ m := WithLp.toLp 2 fun i ↦ x.ofLp (Sum.inl i)
  let x₂ : EuclideanSpace ℂ n := WithLp.toLp 2 fun j ↦ x.ofLp (Sum.inr j)
  have hx_sq : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; rfl
  have hout_sq : ‖toEuclideanCLM (n := m ⊕ n) (𝕜 := ℂ) (fromBlocks M₁ 0 0 M₂) x‖ ^ 2 =
      ‖toEuclideanCLM (n := m) (𝕜 := ℂ) M₁ x₁‖ ^ 2 +
        ‖toEuclideanCLM (n := n) (𝕜 := ℂ) M₂ x₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> congr 2 <;>
      simp [mulVec, dotProduct, Fintype.sum_sum_type, x₁, x₂]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp ?_
  rw [hout_sq, mul_pow, hx_sq]
  linarith [norm_toEuclideanCLM_sq_le h₁ x₁, norm_toEuclideanCLM_sq_le h₂ x₂]

private lemma l2_opNorm_reindex_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (f : α ≃ β) (N : Matrix α α ℂ) : ‖reindex f f N‖ ≤ ‖N‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg N) fun y ↦ ?_
  let x : EuclideanSpace ℂ α := WithLp.toLp 2 (y.ofLp ∘ f)
  have hx_norm : ‖x‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp f fun b ↦ ‖y.ofLp b‖ ^ 2
  have hout_norm : ‖toEuclideanCLM (n := β) (𝕜 := ℂ) (reindex f f N) y‖ =
      ‖toEuclideanCLM (n := α) (𝕜 := ℂ) N x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine (Equiv.sum_comp f fun b ↦
        ‖(toEuclideanCLM (n := β) (𝕜 := ℂ) (reindex f f N) y).ofLp b‖ ^ 2).symm.trans
        (Finset.sum_congr rfl fun a _ ↦ ?_)
      congr 2
      simp only [toEuclideanCLM_apply, toLpLin_apply, mulVec, dotProduct, reindex_apply,
        submatrix_apply, Equiv.symm_apply_apply]
      exact (Equiv.sum_comp f fun j ↦ N a (f.symm j) * y.ofLp j).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ by simp [x])
  rw [hout_norm, ← hx_norm, ← l2_opNorm_toEuclideanCLM]
  exact (toEuclideanCLM (n := α) (𝕜 := ℂ) N).le_opNorm x

private lemma l2_opNorm_reindex_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    @Norm.norm (Matrix κ κ ℂ) instL2OpNormedAddCommGroup.toNorm (reindex e e M) =
      @Norm.norm (Matrix ι ι ℂ) instL2OpNormedAddCommGroup.toNorm M := by
  change ‖reindex e e M‖ = ‖M‖
  refine le_antisymm (l2_opNorm_reindex_le e M) ?_
  have hrev := l2_opNorm_reindex_le e.symm (reindex e e M)
  rwa [show reindex e.symm e.symm (reindex e e M) = M by ext i j; simp] at hrev

end KroneckerL2Helpers

section KroneckerSecondProof
open scoped Matrix.Norms.Frobenius

/-- Equivalence between the vectorized ratio bound `(‖M_A vec(B)‖ / ‖vec(B)‖) ^ 2 ≤
(1 + q ^ 2) * ‖A‖_F ^ 2` over nonzero `B` and `‖qCommutatorKronecker q A‖_op ^ 2 ≤
(1 + q ^ 2) * ‖A‖_F ^ 2`. -/
theorem forall_ne_zero_ratio_sq_qCommutatorKronecker_le_bw_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (A : Matrix ι ι ℂ) :
    (∀ B : Matrix ι ι ℂ, B ≠ 0 →
        (‖WithLp.toLp 2 (qCommutatorKronecker q A *ᵥ B.vec)‖ /
          ‖WithLp.toLp 2 B.vec‖) ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2) ↔
      @Norm.norm (Matrix (ι × ι) (ι × ι) ℂ) instL2OpNormedAddCommGroup.toNorm
        (qCommutatorKronecker q A) ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 := by
  rw [← forall_frobenius_norm_sq_qCommutator_le_bw_iff_l2_opNorm_sq_le q A]
  refine ⟨fun h B ↦ ?_, fun h B hB ↦ ?_⟩
  · rcases eq_or_ne B 0 with rfl | hB
    · simp
    · have h1 := h B hB
      rwa [norm_toLp_qCommutatorKronecker_mulVec_eq_frobenius_norm,
        norm_toLp_vec_eq_frobenius_norm, div_pow,
        div_le_iff₀ (pow_pos (norm_pos_iff.mpr hB) 2)] at h1
  · rw [norm_toLp_qCommutatorKronecker_mulVec_eq_frobenius_norm, norm_toLp_vec_eq_frobenius_norm,
      div_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hB) 2)]
    exact h B

/-- Even-parity $2 \times 2$ Gram block of `M_A * M_Aᴴ` for `A = hollowFinTwo a b`. -/
def hollowKroneckerBlockOne (q : ℝ) (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![((‖a‖ ^ 2 + q ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ), ((-q * (‖a‖ ^ 2 + ‖b‖ ^ 2) : ℝ) : ℂ)],
    ![((-q * (‖a‖ ^ 2 + ‖b‖ ^ 2) : ℝ) : ℂ), ((‖b‖ ^ 2 + q ^ 2 * ‖a‖ ^ 2 : ℝ) : ℂ)]]
theorem hollowKroneckerBlockOne_def (q : ℝ) (a b : ℂ) :
    hollowKroneckerBlockOne q a b =
      Matrix.of ![![((‖a‖ ^ 2 + q ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ), ((-q * (‖a‖ ^ 2 + ‖b‖ ^ 2) : ℝ) : ℂ)],
        ![((-q * (‖a‖ ^ 2 + ‖b‖ ^ 2) : ℝ) : ℂ), ((‖b‖ ^ 2 + q ^ 2 * ‖a‖ ^ 2 : ℝ) : ℂ)]] := by rfl

/-- Odd-parity $2 \times 2$ Gram block of `M_A * M_Aᴴ` for `A = hollowFinTwo a b`. -/
def hollowKroneckerBlockTwo (q : ℝ) (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(((1 + q ^ 2) * ‖b‖ ^ 2 : ℝ) : ℂ), -2 * (q : ℂ) * conj a * b],
    ![-2 * (q : ℂ) * a * conj b, (((1 + q ^ 2) * ‖a‖ ^ 2 : ℝ) : ℂ)]]
theorem hollowKroneckerBlockTwo_def (q : ℝ) (a b : ℂ) :
    hollowKroneckerBlockTwo q a b =
      Matrix.of ![![(((1 + q ^ 2) * ‖b‖ ^ 2 : ℝ) : ℂ), -2 * (q : ℂ) * conj a * b],
        ![-2 * (q : ℂ) * a * conj b, (((1 + q ^ 2) * ‖a‖ ^ 2 : ℝ) : ℂ)]] := by rfl

/-- Parity-grouping equivalence `Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2` separating `(0, 0), (1, 1)` from
`(0, 1), (1, 0)`. -/
def finTwoParityEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2 where
  toFun | Sum.inl 0 => (0, 0) | Sum.inl 1 => (1, 1) | Sum.inr 0 => (0, 1) | Sum.inr 1 => (1, 0)
  invFun ij := if ij.1 = ij.2 then Sum.inl ij.1 else Sum.inr ij.1
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv ij := by rcases ij with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
@[simp, grind =] theorem finTwoParityEquiv_inl_zero : finTwoParityEquiv (Sum.inl 0) = (0, 0) := by
  rfl
@[simp, grind =] theorem finTwoParityEquiv_inl_one : finTwoParityEquiv (Sum.inl 1) = (1, 1) := by
  rfl
@[simp, grind =] theorem finTwoParityEquiv_inr_zero : finTwoParityEquiv (Sum.inr 0) = (0, 1) := by
  rfl
@[simp, grind =] theorem finTwoParityEquiv_inr_one : finTwoParityEquiv (Sum.inr 1) = (1, 0) := by
  rfl
@[simp, grind =] theorem finTwoParityEquiv_symm_apply (ij : Fin 2 × Fin 2) :
    finTwoParityEquiv.symm ij = if ij.1 = ij.2 then Sum.inl ij.1 else Sum.inr ij.1 := by rfl

/-- Reindexing `M_A * M_Aᴴ` for `A = hollowFinTwo a b` along `finTwoParityEquiv.symm` decomposes it
as the block-diagonal direct sum `hollowKroneckerBlockOne q a b ⊕ hollowKroneckerBlockTwo q a b`. -/
theorem reindex_qCommutatorKronecker_mul_conjTranspose_hollowFinTwo (q : ℝ) (a b : ℂ) :
    reindex finTwoParityEquiv.symm finTwoParityEquiv.symm
        (qCommutatorKronecker q (hollowFinTwo a b) *
          (qCommutatorKronecker q (hollowFinTwo a b))ᴴ) =
      fromBlocks (hollowKroneckerBlockOne q a b) 0 0 (hollowKroneckerBlockTwo q a b) := by
  ext u v
  rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply,
      hollowKroneckerBlockOne_def, hollowKroneckerBlockTwo_def, norm_sq_eq_re_sq_add_im_sq,
      -Complex.ofReal_pow] <;> ring)

/-- `hollowKroneckerBlockOne q a b` is Hermitian. -/
theorem isHermitian_hollowKroneckerBlockOne (q : ℝ) (a b : ℂ) :
    (hollowKroneckerBlockOne q a b).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hollowKroneckerBlockOne_def]

/-- `hollowKroneckerBlockTwo q a b` is Hermitian. -/
theorem isHermitian_hollowKroneckerBlockTwo (q : ℝ) (a b : ℂ) :
    (hollowKroneckerBlockTwo q a b).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hollowKroneckerBlockTwo_def, mul_assoc, mul_comm, mul_left_comm]

/-- Trace formula `(hollowKroneckerBlockOne q a b).trace = (1 + q ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2)`. -/
theorem trace_hollowKroneckerBlockOne (q : ℝ) (a b : ℂ) :
    (hollowKroneckerBlockOne q a b).trace = (((1 + q ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) : ℝ) : ℂ) := by
  rw [trace_fin_two, hollowKroneckerBlockOne_def]; simp; ring

/-- Trace formula `(hollowKroneckerBlockTwo q a b).trace = (1 + q ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2)`. -/
theorem trace_hollowKroneckerBlockTwo (q : ℝ) (a b : ℂ) :
    (hollowKroneckerBlockTwo q a b).trace = (((1 + q ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) : ℝ) : ℂ) := by
  rw [trace_fin_two, hollowKroneckerBlockTwo_def]; simp; ring

/-- Determinant formula `(hollowKroneckerBlockOne q a b).det = (1 - q ^ 2) ^ 2 * ‖a * b‖ ^ 2`. -/
theorem det_hollowKroneckerBlockOne (q : ℝ) (a b : ℂ) :
    (hollowKroneckerBlockOne q a b).det = (((1 - q ^ 2) ^ 2 * ‖a * b‖ ^ 2 : ℝ) : ℂ) := by
  rw [hollowKroneckerBlockOne_def, det_fin_two_of, norm_mul, mul_pow]; simp; ring

/-- Determinant formula `(hollowKroneckerBlockTwo q a b).det = (1 - q ^ 2) ^ 2 * ‖a * b‖ ^ 2`. -/
theorem det_hollowKroneckerBlockTwo (q : ℝ) (a b : ℂ) :
    (hollowKroneckerBlockTwo q a b).det = (((1 - q ^ 2) ^ 2 * ‖a * b‖ ^ 2 : ℝ) : ℂ) := by
  rw [hollowKroneckerBlockTwo_def, det_fin_two_of, norm_mul, mul_pow]
  have hab : a * conj b * (conj a * b) = ((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) := by
    calc a * conj b * (conj a * b) = (conj a * a) * (conj b * b) := by ring
      _ = ((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) := by
            rw [conj_mul_self_eq_ofReal_norm_sq, conj_mul_self_eq_ofReal_norm_sq]; push_cast; rfl
  simp only [neg_mul, mul_neg, neg_neg]
  calc (((1 + q ^ 2) * ‖b‖ ^ 2 : ℝ) : ℂ) * (((1 + q ^ 2) * ‖a‖ ^ 2 : ℝ) : ℂ) -
        2 * (q : ℂ) * conj a * b * (2 * (q : ℂ) * a * conj b)
      = (((1 + q ^ 2) * ‖b‖ ^ 2 : ℝ) : ℂ) * (((1 + q ^ 2) * ‖a‖ ^ 2 : ℝ) : ℂ) -
          4 * (q : ℂ) ^ 2 * (a * conj b * (conj a * b)) := by ring
    _ = (((1 - q ^ 2) ^ 2 * (‖a‖ ^ 2 * ‖b‖ ^ 2) : ℝ) : ℂ) := by rw [hab]; push_cast; ring

/-- The real part of `(hollowKroneckerBlockOne q a b).det` is nonnegative. -/
theorem det_re_hollowKroneckerBlockOne_nonneg (q : ℝ) (a b : ℂ) :
    0 ≤ (hollowKroneckerBlockOne q a b).det.re := by
  rw [det_hollowKroneckerBlockOne, Complex.ofReal_re]; positivity

/-- The real part of `(hollowKroneckerBlockTwo q a b).det` is nonnegative. -/
theorem det_re_hollowKroneckerBlockTwo_nonneg (q : ℝ) (a b : ℂ) :
    0 ≤ (hollowKroneckerBlockTwo q a b).det.re := by
  rw [det_hollowKroneckerBlockTwo, Complex.ofReal_re]; positivity

/-- Discriminant inequality `4 * |det.re| ≤ trace.re ^ 2` for `hollowKroneckerBlockOne q a b`. -/
theorem four_mul_abs_det_re_le_sq_trace_re_hollowKroneckerBlockOne (q : ℝ) (a b : ℂ) :
    4 * |(hollowKroneckerBlockOne q a b).det.re| ≤
      (hollowKroneckerBlockOne q a b).trace.re ^ 2 :=
  four_mul_abs_det_re_le_sq_trace_re_of_isHermitian_fin_two
    (isHermitian_hollowKroneckerBlockOne q a b) (det_re_hollowKroneckerBlockOne_nonneg q a b)

/-- Discriminant inequality `4 * |det.re| ≤ trace.re ^ 2` for `hollowKroneckerBlockTwo q a b`. -/
theorem four_mul_abs_det_re_le_sq_trace_re_hollowKroneckerBlockTwo (q : ℝ) (a b : ℂ) :
    4 * |(hollowKroneckerBlockTwo q a b).det.re| ≤
      (hollowKroneckerBlockTwo q a b).trace.re ^ 2 :=
  four_mul_abs_det_re_le_sq_trace_re_of_isHermitian_fin_two
    (isHermitian_hollowKroneckerBlockTwo q a b) (det_re_hollowKroneckerBlockTwo_nonneg q a b)

/-- Squared `L2Operator` norm bound `‖qCommutatorKronecker q (hollowFinTwo a b)‖_op ^ 2 ≤
(1 + q ^ 2) * ‖hollowFinTwo a b‖_F ^ 2`. -/
theorem l2_opNorm_sq_qCommutatorKronecker_hollowFinTwo_le (q : ℝ) (a b : ℂ) :
    @Norm.norm (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) instL2OpNormedAddCommGroup.toNorm
      (qCommutatorKronecker q (hollowFinTwo a b)) ^ 2 ≤
        (1 + q ^ 2) * ‖hollowFinTwo a b‖ ^ 2 := by
  let c : ℝ := (1 + q ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2)
  have hc : 0 ≤ c := by positivity
  have htr₁ : (hollowKroneckerBlockOne q a b).trace.re = c := by
    rw [trace_hollowKroneckerBlockOne, Complex.ofReal_re]
  have htr₂ : (hollowKroneckerBlockTwo q a b).trace.re = c := by
    rw [trace_hollowKroneckerBlockTwo, Complex.ofReal_re]
  have hb₁ := l2_opNorm_le_trace_re_of_isHermitian_fin_two
    (isHermitian_hollowKroneckerBlockOne q a b) (htr₁ ▸ hc)
    (det_re_hollowKroneckerBlockOne_nonneg q a b)
  have hb₂ := l2_opNorm_le_trace_re_of_isHermitian_fin_two
    (isHermitian_hollowKroneckerBlockTwo q a b) (htr₂ ▸ hc)
    (det_re_hollowKroneckerBlockTwo_nonneg q a b)
  rw [htr₁] at hb₁; rw [htr₂] at hb₂
  rw [l2_opNorm_sq_qCommutatorKronecker_eq_mul_conjTranspose,
    ← l2_opNorm_reindex_eq finTwoParityEquiv.symm,
    reindex_qCommutatorKronecker_mul_conjTranspose_hollowFinTwo, frobenius_norm_sq_hollowFinTwo]
  exact l2_opNorm_fromBlocks_zero_le _ _ hc hb₁ hb₂

/-- For any traceless $2 \times 2$ complex matrix `A` and `q : ℝ`,
`‖qCommutatorKronecker q A‖_op ^ 2 ≤ (1 + q ^ 2) * ‖A‖_F ^ 2`. -/
theorem l2_opNorm_sq_qCommutatorKronecker_le_of_trace_eq_zero_fin_two
    {A : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0) (q : ℝ) :
    @Norm.norm (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) instL2OpNormedAddCommGroup.toNorm
      (qCommutatorKronecker q A) ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 := by
  obtain ⟨U, hU, a, b, hA⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_hollowFinTwo htr
  refine (forall_frobenius_norm_sq_qCommutator_le_bw_iff_l2_opNorm_sq_le q A).mp fun B ↦
    frobenius_norm_sq_qCommutator_le_of_star_unitary_conj hU ?_
  rw [hA]
  exact (forall_frobenius_norm_sq_qCommutator_le_bw_iff_l2_opNorm_sq_le q (hollowFinTwo a b)).mpr
    (l2_opNorm_sq_qCommutatorKronecker_hollowFinTwo_le q a b) (star U * B * U)

end KroneckerSecondProof

/-! ### 4. Main $2 \times 2$ Traceless Theorems, Cardinality $\le 1$, and Sharpness -/

section PropThreeMainAndSharpness
open scoped Matrix.Norms.Frobenius

/-- For any `q : ℝ`, traceless $2 \times 2$ complex matrix `A`, and $2 \times 2$ complex matrix `B`,
`‖qCommutator q A B‖_F ^ 2 ≤ (1 + q ^ 2) * ‖A‖_F ^ 2 * ‖B‖_F ^ 2`. -/
theorem frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_fin_two (q : ℝ)
    {A : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  obtain ⟨U, hU, a, b, hA⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_hollowFinTwo htr
  refine frobenius_norm_sq_qCommutator_le_of_star_unitary_conj hU ?_
  rw [hA]; linarith [hollowFinTwo_bw_gap_nonneg q a b (star U * B * U)]

private lemma eq_zero_of_card_le_one_of_trace_eq_zero {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 1) {A : Matrix ι ι ℂ} (htr : A.trace = 0) : A = 0 := by
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
  ext i j; rw [Subsingleton.elim j i]
  exact (Fintype.sum_subsingleton (fun k ↦ A k k) i).symm.trans htr

/-- Over any finite index type with `Fintype.card ι ≤ 2`, if `A.trace = 0` or `B.trace = 0`, then
`‖qCommutator q A B‖_F ^ 2 ≤ (1 + q ^ 2) * ‖A‖_F ^ 2 * ‖B‖_F ^ 2` for every `q : ℝ`. -/
theorem frobenius_norm_sq_qCommutator_le_of_card_le_two_of_trace_eq_zero_or
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι ≤ 2) (q : ℝ)
    {A B : Matrix ι ι ℂ} (htr : A.trace = 0 ∨ B.trace = 0) :
    ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  by_cases h1 : Fintype.card ι ≤ 1
  · rcases htr with hA | hB <;> [rw [eq_zero_of_card_le_one_of_trace_eq_zero h1 hA];
      rw [eq_zero_of_card_le_one_of_trace_eq_zero h1 hB]] <;> simp
  · let e : ι ≃ Fin 2 := Fintype.equivOfCardEq ((by omega : Fintype.card ι = 2).trans
      (Fintype.card_fin 2).symm)
    have hfin2 : PosTracelessQCommutatorConjectureFor (Fin 2) q :=
      posTracelessQCommutatorConjectureFor_iff_trace_left.mpr fun X Y hX ↦
        frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_fin_two q hX Y
    exact (posTracelessQCommutatorConjectureFor_congr_equiv e.symm q).mp hfin2 A B htr

/-- `PosTracelessQCommutatorConjectureFor ι q` holds for all `q : ℝ` when `Fintype.card ι ≤ 2`. -/
theorem posTracelessQCommutatorConjectureFor_of_card_le_two {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 2) (q : ℝ) : PosTracelessQCommutatorConjectureFor ι q :=
  fun _ _ htr ↦ frobenius_norm_sq_qCommutator_le_of_card_le_two_of_trace_eq_zero_or hcard q htr

/-- Unconditional Böttcher–Wenzel commutator bound `‖A * B - B * A‖_F ^ 2 ≤ 2 * ‖A‖_F ^ 2 *
‖B‖_F ^ 2` for complex square matrices over a finite index type with `Fintype.card ι ≤ 2`. -/
theorem frobenius_norm_sq_commutator_le_two_of_card_le_two {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 2) (A B : Matrix ι ι ℂ) :
    ‖A * B - B * A‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  frobenius_norm_sq_commutator_le_two_of_posTracelessQCommutatorConjectureFor
    (posTracelessQCommutatorConjectureFor_of_card_le_two hcard 1) A B

/-- Standard matrix unit `Matrix.single i j 1` attaining the `(1 + q ^ 2)` traceless Frobenius
$q$-commutator bound when `i ≠ j`. -/
def tracelessSharpWitnessA {ι : Type*} [DecidableEq ι] (i j : ι) : Matrix ι ι ℂ :=
  Matrix.single i j 1
theorem tracelessSharpWitnessA_def {ι : Type*} [DecidableEq ι] (i j : ι) :
    tracelessSharpWitnessA i j = Matrix.single i j 1 := by rfl

/-- Diagonal matrix assigning `-q` at `i`, `1` at `j` (`i ≠ j`), and `0` elsewhere, paired with
`tracelessSharpWitnessA i j` to attain `(1 + q ^ 2)`. -/
def tracelessSharpWitnessB {ι : Type*} [DecidableEq ι] (i j : ι) (q : ℝ) : Matrix ι ι ℂ :=
  diagonal fun k ↦ if k = i then -(q : ℂ) else if k = j then 1 else 0
theorem tracelessSharpWitnessB_def {ι : Type*} [DecidableEq ι] (i j : ι) (q : ℝ) :
    tracelessSharpWitnessB i j q =
      diagonal fun k ↦ if k = i then -(q : ℂ) else if k = j then 1 else 0 := by rfl

/-- For distinct indices `i ≠ j`, `tracelessSharpWitnessA i j` is traceless. -/
theorem trace_tracelessSharpWitnessA {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) : (tracelessSharpWitnessA i j).trace = 0 := by
  simp [tracelessSharpWitnessA_def, trace, hij]

/-- `tracelessSharpWitnessA i j` is nonzero for any indices `i, j : ι`. -/
theorem tracelessSharpWitnessA_ne_zero {ι : Type*} [DecidableEq ι] (i j : ι) :
    tracelessSharpWitnessA i j ≠ 0 := fun h ↦
  one_ne_zero (α := ℂ) (by simpa [tracelessSharpWitnessA_def] using congr_fun₂ h i j)

/-- For distinct indices `i ≠ j`, `tracelessSharpWitnessB i j q` is nonzero. -/
theorem tracelessSharpWitnessB_ne_zero {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (q : ℝ) : tracelessSharpWitnessB i j q ≠ 0 := fun h ↦
  one_ne_zero (α := ℂ) (by simpa [tracelessSharpWitnessB_def, hij.symm] using congr_fun₂ h j j)

/-- For distinct indices `i ≠ j`, `(tracelessSharpWitnessA i j, tracelessSharpWitnessB i j q)`
attains `(1 + q ^ 2) * ‖A‖_F ^ 2 * ‖B‖_F ^ 2` with equality. -/
theorem frobenius_norm_sq_qCommutator_tracelessSharpWitness {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (q : ℝ) :
    ‖qCommutator q (tracelessSharpWitnessA i j) (tracelessSharpWitnessB i j q)‖ ^ 2 =
      (1 + q ^ 2) * ‖tracelessSharpWitnessA i j‖ ^ 2 * ‖tracelessSharpWitnessB i j q‖ ^ 2 := by
  let d : ι → ℂ := fun k ↦ if k = i then -(q : ℂ) else if k = j then 1 else 0
  have hcomm : qCommutator q (tracelessSharpWitnessA i j) (tracelessSharpWitnessB i j q) =
      Matrix.single i j (((1 + q ^ 2 : ℝ) : ℂ)) := by
    ext r s
    simp only [tracelessSharpWitnessA_def, tracelessSharpWitnessB_def, qCommutator_apply,
      mul_diagonal, diagonal_mul, single_apply]
    rcases eq_or_ne i r with rfl | hri <;> rcases eq_or_ne j s with rfl | hjs
    · simp [hij.symm]; ring
    · simp [hjs]
    · simp [hri]
    · simp [hri, hjs]
  have hfB : ‖tracelessSharpWitnessB i j q‖ ^ 2 = 1 + q ^ 2 := by
    rw [tracelessSharpWitnessB_def, frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq]
    have hsub : (∑ k : ι, ‖d k‖ ^ 2) = ∑ k ∈ ({i, j} : Finset ι), ‖d k‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [d, hk.1, hk.2]
    change (∑ k : ι, ‖d k‖ ^ 2) = 1 + q ^ 2
    rw [hsub, Finset.sum_pair hij]; simp [d, hij.symm]; ring
  rw [hcomm, tracelessSharpWitnessA_def, frobenius_norm_sq_single, frobenius_norm_sq_single, hfB,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]; norm_num; ring

/-- Over any finite index type with `2 ≤ Fintype.card ι` and `q : ℝ`, there exist nonzero matrices
`A, B : Matrix ι ι ℂ` with `A.trace = 0` attaining `(1 + q ^ 2) * ‖A‖_F ^ 2 * ‖B‖_F ^ 2`. -/
theorem exists_trace_eq_zero_ne_zero_frobenius_norm_sq_qCommutator_eq_of_two_le_card
    {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) (q : ℝ) :
    ∃ A B : Matrix ι ι ℂ, A ≠ 0 ∧ B ≠ 0 ∧ A.trace = 0 ∧
      ‖qCommutator q A B‖ ^ 2 = (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  exact ⟨tracelessSharpWitnessA i j, tracelessSharpWitnessB i j q,
    tracelessSharpWitnessA_ne_zero i j, tracelessSharpWitnessB_ne_zero hij q,
    trace_tracelessSharpWitnessA hij, frobenius_norm_sq_qCommutator_tracelessSharpWitness hij q⟩

/-- For every `q : ℝ`, there exist nonzero $2 \times 2$ complex matrices `A, B` with `A.trace = 0`
attaining `‖qCommutator q A B‖_F ^ 2 = (1 + q ^ 2) * ‖A‖_F ^ 2 * ‖B‖_F ^ 2`. -/
theorem exists_trace_eq_zero_ne_zero_frobenius_norm_sq_qCommutator_eq_fin_two (q : ℝ) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A ≠ 0 ∧ B ≠ 0 ∧ A.trace = 0 ∧
      ‖qCommutator q A B‖ ^ 2 = (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
  exists_trace_eq_zero_ne_zero_frobenius_norm_sq_qCommutator_eq_of_two_le_card (by simp) q

end PropThreeMainAndSharpness

end Papers.arxiv_2202_11520
