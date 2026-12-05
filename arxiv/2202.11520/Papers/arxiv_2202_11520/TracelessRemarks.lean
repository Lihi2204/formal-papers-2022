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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2202_11520.Defs
public import TauCeti.LinearAlgebra.Matrix.Pauli

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Complex Pauli and Rank-One Remarks on Traceless $q$-Deformed Commutators

Formalization of Remark 1 (the complex Pauli / $\mathfrak{sl}_2(\mathbb{C})$ proof when both
$2 \times 2$ factors are traceless, ll. 421–434) and Remark 2 (the unitary singular-value normal
form and Frobenius bound for traceless rank-one matrices in arbitrary dimension, ll. 436–438) in
Section 3 of Chruściński, Kimura, Ohno, and Singal,
*Bounding the Frobenius norm of a $q$-deformed commutator* (`arXiv:2202.11520`,
`arxiv.tex`).

## Main declarations

- `pauliComplex`, `pauliComplex_ofReal`, `pauliComplex_injective`, `exists_pauliComplex_eq_iff`,
  `pauliComplex_mul_pauliComplex`, `conjTranspose_pauliComplex`, `trace_pauliComplex_mul`,
  `frobenius_norm_sq_pauliComplex`, `qCommutator_pauliComplex`,
  `frobenius_norm_sq_qCommutator_pauliComplex`, `norm_sq_dotProduct_complex_le`,
  `sum_norm_sq_crossProduct_complex_le`, `frobenius_norm_sq_qCommutator_pauliComplex_le`,
  `frobenius_norm_sq_qCommutator_le_of_both_trace_eq_zero_fin_two`.
- `exists_mem_unitaryGroup_star_mul_mul_eq_single_of_trace_eq_zero_of_rank_eq_one`,
  `frobenius_norm_sq_qCommutator_single_le`,
  `frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_of_rank_eq_one`,
  `frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_of_rank_le_one`,
  `frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_and_rank_le_one_or`.

## Source correspondence

- Remark 1 complex Pauli expansion & $\mathfrak{sl}_2(\mathbb{C})$ algebra (ll. 421–430):
  `pauliComplex`, `pauliComplex_ofReal`, `pauliComplex_injective`, `exists_pauliComplex_eq_iff`,
  `pauliComplex_mul_pauliComplex`, `conjTranspose_pauliComplex`, `trace_pauliComplex_mul`,
  `frobenius_norm_sq_pauliComplex`, `qCommutator_pauliComplex`,
  `frobenius_norm_sq_qCommutator_pauliComplex`.
- Remark 1 complex dot-product and cross-product norm bounds (l. 431) & Frobenius inequality
  (ll. 432–434): `norm_sq_dotProduct_complex_le`, `sum_norm_sq_crossProduct_complex_le`,
  `frobenius_norm_sq_qCommutator_pauliComplex_le`,
  `frobenius_norm_sq_qCommutator_le_of_both_trace_eq_zero_fin_two`.
- Remark 2 traceless rank-one SVD normal form & Frobenius inequality (ll. 436–438):
  `exists_mem_unitaryGroup_star_mul_mul_eq_single_of_trace_eq_zero_of_rank_eq_one`,
  `frobenius_norm_sq_qCommutator_single_le`,
  `frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_of_rank_eq_one`,
  `frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_of_rank_le_one`,
  `frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_and_rank_le_one_or`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11520

open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix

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

/-! ### 1. Complex Pauli / $\mathfrak{sl}_2(\mathbb{C})$ Proof for Traceless $2 \times 2$ Pairs -/

section ComplexPauliRemark
open scoped Matrix.Norms.Frobenius

/-- Complex-linear Pauli map $\boldsymbol{a} \mapsto \boldsymbol{a} \cdot \boldsymbol{\sigma}$
sending $a \in \mathbb{C}^3$ to `[[a 2, a 0 - I * a 1], [a 0 + I * a 1, -a 2]]`. -/
def pauliComplex : (Fin 3 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun a := Matrix.of ![![a 2, a 0 - Complex.I * a 1], ![a 0 + Complex.I * a 1, -a 2]]
  map_add' a b := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c a := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
theorem pauliComplex_apply (a : Fin 3 → ℂ) :
    pauliComplex a = Matrix.of ![![a 2, a 0 - Complex.I * a 1], ![a 0 + Complex.I * a 1, -a 2]] :=
  by rfl
@[simp, grind =] theorem pauliComplex_zero_zero (a : Fin 3 → ℂ) : pauliComplex a 0 0 = a 2 := by
  rfl
@[simp, grind =] theorem pauliComplex_zero_one (a : Fin 3 → ℂ) :
    pauliComplex a 0 1 = a 0 - Complex.I * a 1 := by rfl
@[simp, grind =] theorem pauliComplex_one_zero (a : Fin 3 → ℂ) :
    pauliComplex a 1 0 = a 0 + Complex.I * a 1 := by rfl
@[simp, grind =] theorem pauliComplex_one_one (a : Fin 3 → ℂ) : pauliComplex a 1 1 = -a 2 := by
  rfl
/-- Every complex Pauli linear combination `pauliComplex a` has trace zero. -/
@[simp, grind =]
theorem trace_pauliComplex (a : Fin 3 → ℂ) : (pauliComplex a).trace = 0 := by simp [trace_fin_two]

/-- On real coordinate vectors coerced to $\mathbb{C}^3$, `pauliComplex` agrees with
`TauCeti.pauli`. -/
theorem pauliComplex_ofReal (r : Fin 3 → ℝ) :
    pauliComplex (fun k ↦ (r k : ℂ)) = TauCeti.pauli r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply] <;> ring

/-- `pauliComplex` is injective on $\mathbb{C}^3$. -/
theorem pauliComplex_injective : Function.Injective pauliComplex := by
  intro a b hab
  have h2 : a 2 = b 2 := by simpa using congr_fun₂ hab 0 0
  have h01 : a 0 - Complex.I * a 1 = b 0 - Complex.I * b 1 := by simpa using congr_fun₂ hab 0 1
  have h10 : a 0 + Complex.I * a 1 = b 0 + Complex.I * b 1 := by simpa using congr_fun₂ hab 1 0
  have h1_mul : (2 * Complex.I) * (a 1 - b 1) = 0 := by linear_combination h10 - h01
  have h1 : a 1 = b 1 := sub_eq_zero.mp <|
    (mul_eq_zero.mp h1_mul).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  ext k; fin_cases k
  · simp; linear_combination (1 / 2 : ℂ) * h01 + (1 / 2 : ℂ) * h10
  · simpa using h1
  · simpa using h2

/-- A $2 \times 2$ complex matrix lies in the range of `pauliComplex` iff its trace is zero. -/
theorem exists_pauliComplex_eq_iff {A : Matrix (Fin 2) (Fin 2) ℂ} :
    (∃ a : Fin 3 → ℂ, pauliComplex a = A) ↔ A.trace = 0 := by
  refine ⟨by rintro ⟨a, rfl⟩; exact trace_pauliComplex a, fun htr ↦ ?_⟩
  rw [trace_fin_two] at htr
  refine ⟨![(A 0 1 + A 1 0) / 2, -Complex.I * (A 1 0 - A 0 1) / 2, A 0 0], ?_⟩
  ext i j; fin_cases i <;> fin_cases j
  · simp
  · apply Complex.ext <;> simp <;> ring
  · apply Complex.ext <;> simp <;> ring
  · simp; linear_combination -htr

/-- Product identity `(a · σ)(b · σ) = (a ⬝ᵥ b) • 1 + I • ((a ⨯₃ b) · σ)` for `pauliComplex`. -/
theorem pauliComplex_mul_pauliComplex (a b : Fin 3 → ℂ) :
    pauliComplex a * pauliComplex b =
      (a ⬝ᵥ b) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • pauliComplex (a ⨯₃ b) := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- Conjugate transpose identity `(a · σ)ᴴ = (star a) · σ` for `pauliComplex`. -/
theorem conjTranspose_pauliComplex (a : Fin 3 → ℂ) :
    (pauliComplex a)ᴴ = pauliComplex (star a) := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring

/-- Trace pairing `(pauliComplex a * pauliComplex b).trace = 2 * (a ⬝ᵥ b)`. -/
theorem trace_pauliComplex_mul (a b : Fin 3 → ℂ) :
    (pauliComplex a * pauliComplex b).trace = 2 * (a ⬝ᵥ b) := by
  rw [pauliComplex_mul_pauliComplex, trace_add, trace_smul, trace_smul, trace_pauliComplex,
    trace_one]; simp [mul_comm]

/-- Squared Frobenius norm identity `‖pauliComplex a‖_F ^ 2 = 2 * ∑ k, ‖a k‖ ^ 2`. -/
theorem frobenius_norm_sq_pauliComplex (a : Fin 3 → ℂ) :
    ‖pauliComplex a‖ ^ 2 = 2 * ∑ k : Fin 3, ‖a k‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [ofReal_frobenius_norm_sq, conjTranspose_pauliComplex, trace_pauliComplex_mul]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_mul_self_eq_ofReal_norm_sq]
  push_cast; rfl

/-- Decomposition of `[a · σ, b · σ]_q` into scalar and traceless Pauli parts. -/
theorem qCommutator_pauliComplex (q : ℝ) (a b : Fin 3 → ℂ) :
    qCommutator q (pauliComplex a) (pauliComplex b) =
      ((1 - (q : ℂ)) * (a ⬝ᵥ b)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (1 + (q : ℂ))) • pauliComplex (a ⨯₃ b) := by
  rw [qCommutator_def, pauliComplex_mul_pauliComplex a b, pauliComplex_mul_pauliComplex b a,
    dotProduct_comm b a, ← cross_anticomm a b, map_neg]
  ext i j; simp; ring

/-- Squared Frobenius norm of `qCommutator q (pauliComplex a) (pauliComplex b)` in terms of
`a ⬝ᵥ b` and `a ⨯₃ b`. -/
theorem frobenius_norm_sq_qCommutator_pauliComplex (q : ℝ) (a b : Fin 3 → ℂ) :
    ‖qCommutator q (pauliComplex a) (pauliComplex b)‖ ^ 2 =
      2 * ((1 - q) ^ 2 * ‖a ⬝ᵥ b‖ ^ 2 + (1 + q) ^ 2 * ∑ k : Fin 3, ‖(a ⨯₃ b) k‖ ^ 2) := by
  set c₁ : ℂ := (1 - (q : ℂ)) * (a ⬝ᵥ b); set c₂ : ℂ := Complex.I * (1 + (q : ℂ))
  set P : Matrix (Fin 2) (Fin 2) ℂ := pauliComplex (a ⨯₃ b)
  apply Complex.ofReal_injective
  rw [qCommutator_pauliComplex, ofReal_frobenius_norm_sq]
  change ((c₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c₂ • P)ᴴ *
      (c₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c₂ • P)).trace = _
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, trace_add, trace_smul,
    trace_conjTranspose, trace_one, Fintype.card_fin, Nat.cast_ofNat, RCLike.star_def,
    smul_eq_mul, P, trace_pauliComplex, map_zero, mul_zero, add_zero, zero_add,
    ← ofReal_frobenius_norm_sq, frobenius_norm_sq_pauliComplex]
  have hconj_sq (r : ℝ) : conj ((r : ℂ)) * (r : ℂ) = ((r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_ofReal]; push_cast; ring
  have hc₁ : conj c₁ * c₁ = (((1 - q) ^ 2 * ‖a ⬝ᵥ b‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [c₁]; rw [map_mul, show (1 - (q : ℂ)) = ((1 - q : ℝ) : ℂ) by push_cast; rfl,
      mul_mul_mul_comm, hconj_sq, conj_mul_self_eq_ofReal_norm_sq]; push_cast; rfl
  have hc₂ : conj c₂ * c₂ = (((1 + q) ^ 2 : ℝ) : ℂ) := by
    dsimp only [c₂]; rw [map_mul, Complex.conj_I,
      show (1 + (q : ℂ)) = ((1 + q : ℝ) : ℂ) by push_cast; rfl, mul_mul_mul_comm, hconj_sq]; simp
  have hassoc (u z : ℂ) : u * (conj u * z) = (conj u * u) * z := by ring
  rw [hassoc c₁, hassoc c₂, hc₁, hc₂]; push_cast; ring

private lemma lagrange_complex_fin_three (a b : Fin 3 → ℂ) :
    (∑ k : Fin 3, ‖a k‖ ^ 2) * (∑ k : Fin 3, ‖b k‖ ^ 2) =
      ‖∑ k : Fin 3, conj (a k) * b k‖ ^ 2 + ∑ k : Fin 3, ‖(a ⨯₃ b) k‖ ^ 2 := by
  simp [Fin.sum_univ_three, cross_apply, norm_sq_eq_re_sq_add_im_sq]; ring

/-- Cauchy–Schwarz inequality for the complex bilinear dot product `a ⬝ᵥ b` on $\mathbb{C}^3$. -/
theorem norm_sq_dotProduct_complex_le (a b : Fin 3 → ℂ) :
    ‖a ⬝ᵥ b‖ ^ 2 ≤ (∑ k : Fin 3, ‖a k‖ ^ 2) * (∑ k : Fin 3, ‖b k‖ ^ 2) := by
  have hlag := lagrange_complex_fin_three (star a) b
  simp only [Pi.star_apply, RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply,
    RingHomIsometric.norm_map] at hlag
  change ‖∑ k : Fin 3, a k * b k‖ ^ 2 ≤ _
  linarith [show 0 ≤ ∑ k : Fin 3, ‖(star a ⨯₃ b) k‖ ^ 2 by positivity]

/-- Euclidean norm inequality for the complex cross product `a ⨯₃ b` on $\mathbb{C}^3$. -/
theorem sum_norm_sq_crossProduct_complex_le (a b : Fin 3 → ℂ) :
    ∑ k : Fin 3, ‖(a ⨯₃ b) k‖ ^ 2 ≤ (∑ k : Fin 3, ‖a k‖ ^ 2) * (∑ k : Fin 3, ‖b k‖ ^ 2) := by
  linarith [lagrange_complex_fin_three a b, sq_nonneg ‖∑ k : Fin 3, conj (a k) * b k‖]

/-- For all `q : ℝ` and `a, b : Fin 3 → ℂ`, `‖qCommutator q (pauliComplex a) (pauliComplex b)‖_F ^ 2
≤ (1 + q ^ 2) * ‖pauliComplex a‖_F ^ 2 * ‖pauliComplex b‖_F ^ 2`. -/
theorem frobenius_norm_sq_qCommutator_pauliComplex_le (q : ℝ) (a b : Fin 3 → ℂ) :
    ‖qCommutator q (pauliComplex a) (pauliComplex b)‖ ^ 2 ≤
      (1 + q ^ 2) * ‖pauliComplex a‖ ^ 2 * ‖pauliComplex b‖ ^ 2 := by
  rw [frobenius_norm_sq_qCommutator_pauliComplex, frobenius_norm_sq_pauliComplex,
    frobenius_norm_sq_pauliComplex]
  nlinarith [norm_sq_dotProduct_complex_le a b, sum_norm_sq_crossProduct_complex_le a b,
    sq_nonneg (1 - q), sq_nonneg (1 + q)]

/-- When both $2 \times 2$ complex matrices `A` and `B` are traceless, expanding in `pauliComplex`
yields `‖qCommutator q A B‖_F ^ 2 ≤ (1 + q ^ 2) * ‖A‖_F ^ 2 * ‖B‖_F ^ 2`. -/
theorem frobenius_norm_sq_qCommutator_le_of_both_trace_eq_zero_fin_two (q : ℝ)
    {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.trace = 0) (hB : B.trace = 0) :
    ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  obtain ⟨a, rfl⟩ := exists_pauliComplex_eq_iff.mpr hA
  obtain ⟨b, rfl⟩ := exists_pauliComplex_eq_iff.mpr hB
  exact frobenius_norm_sq_qCommutator_pauliComplex_le q a b

end ComplexPauliRemark

/-! ### 2. Traceless Rank-One Normal Form and Frobenius Bound -/

section RankOneUnitaryNormalForm

private lemma exists_unit_outer_of_rank_eq_one {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hrk : A.rank = 1) :
    ∃ (u v : EuclideanSpace ℂ ι) (a : ℝ), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 < a ∧
      ∀ r s : ι, A r s = (a : ℂ) * u.ofLp r * conj (v.ofLp s) := by
  classical
  let T := A.toEuclideanLin
  have hfin : Module.finrank ℂ (LinearMap.range T) = 1 := by
    rwa [← rank_eq_finrank_range_toEuclideanLin]
  obtain ⟨u₀, hu₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 <
    Module.finrank ℂ (LinearMap.range T))
  have hu₀_pos : 0 < ‖(u₀ : EuclideanSpace ℂ ι)‖ :=
    norm_pos_iff.mpr fun h ↦ hu₀_ne (Subtype.ext h)
  let u : EuclideanSpace ℂ ι := (‖(u₀ : EuclideanSpace ℂ ι)‖ : ℂ)⁻¹ • (u₀ : EuclideanSpace ℂ ι)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu₀_pos.le,
      inv_mul_cancel₀ hu₀_pos.ne']
  have hu_inner : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu_norm, RCLike.ofReal_one, one_pow]
  let u' : LinearMap.range T := ⟨u, Submodule.smul_mem _ _ u₀.2⟩
  have hu'_ne : u' ≠ 0 := fun h ↦ by have h0 : u = 0 := congrArg Subtype.val h; simp [h0] at hu_norm
  let w : EuclideanSpace ℂ ι := Aᴴ.toEuclideanLin u
  have hTx (x : EuclideanSpace ℂ ι) : T x = ⟪w, x⟫_ℂ • u := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hfin hu'_ne
      ⟨T x, LinearMap.mem_range_self T x⟩
    have hc_val : c • u = T x := congrArg Subtype.val hc
    have hc_eq : c = ⟪w, x⟫_ℂ := by
      calc c = ⟪u, c • u⟫_ℂ := by rw [inner_smul_right, hu_inner, mul_one]
        _ = ⟪u, T x⟫_ℂ := by rw [hc_val]
        _ = ⟪w, x⟫_ℂ := by
              rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint]
    rw [← hc_eq, hc_val]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hT0 : T = 0 := by ext x; simp [hTx x, hw0]
    rw [hT0, LinearMap.range_zero, finrank_bot] at hfin; omega
  set a : ℝ := ‖w‖; have ha_pos : 0 < a := norm_pos_iff.mpr hw_ne
  let v : EuclideanSpace ℂ ι := (a : ℂ)⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
      inv_mul_cancel₀ ha_pos.ne']
  have hw_eq : w = (a : ℂ) • v :=
    (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ha_pos.ne') w).symm
  refine ⟨u, v, a, hu_norm, hv_norm, ha_pos, fun r s ↦ ?_⟩
  have heval := congr_fun (congrArg WithLp.ofLp (hTx (EuclideanSpace.single s 1))) r
  have hlhs : (T (EuclideanSpace.single s 1)).ofLp r = A r s := by
    simp [T, toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single, mulVec_single]
  have hrhs : ⟪w, EuclideanSpace.single s 1⟫_ℂ = (a : ℂ) * conj (v.ofLp s) := by
    rw [hw_eq, inner_smul_left, Complex.conj_ofReal]; simp [PiLp.inner_apply, EuclideanSpace.single]
  rw [hlhs, WithLp.ofLp_smul, Pi.smul_apply, hrhs, smul_eq_mul] at heval; linear_combination heval

private lemma exists_unitary_of_orthonormal_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u v : EuclideanSpace ℂ ι} (hu : ⟪u, u⟫_ℂ = 1) (hv : ⟪v, v⟫_ℂ = 1) (hvu : ⟪v, u⟫_ℂ = 0) :
    ∃ (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (U : Matrix ι ι ℂ) (i j : ι),
      U ∈ unitaryGroup ι ℂ ∧ i ≠ j ∧ b i = u ∧ b j = v ∧ ∀ r k, U r k = (b k).ofLp r := by
  have huv : ⟪u, v⟫_ℂ = 0 := by rw [← inner_conj_symm, hvu, map_zero]
  have huv_ne : u ≠ v := fun h ↦ one_ne_zero (hu.symm.trans (by simpa only [← h] using huv))
  let S : Set (EuclideanSpace ℂ ι) := {u, v}
  have horth : Orthonormal ℂ ((↑) : S → EuclideanSpace ℂ ι) := by
    rw [orthonormal_iff_ite]; rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp only [↓reduceIte]; exact hu
    · simp [Subtype.ext_iff, huv_ne, huv]
    · simp [Subtype.ext_iff, huv_ne.symm, hvu]
    · simp only [↓reduceIte]; exact hv
  obtain ⟨Y, b₀, hSY, hb₀⟩ := horth.exists_orthonormalBasis_extension
  let e : ι ≃ Y := Fintype.equivOfCardEq <| by
    rw [← finrank_euclideanSpace (𝕜 := ℂ) (ι := ι), Module.finrank_eq_card_finset_basis b₀.toBasis,
      Fintype.card_coe]
  let b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := b₀.reindex e.symm
  have hb_apply (k : ι) : b k = (e k : EuclideanSpace ℂ ι) := by
    simp [b, OrthonormalBasis.reindex_apply, hb₀]
  let i : ι := e.symm ⟨u, Finset.mem_coe.mp (hSY (by simp [S]))⟩
  let j : ι := e.symm ⟨v, Finset.mem_coe.mp (hSY (by simp [S]))⟩
  have hbi : b i = u := by simp [i, hb_apply]
  have hbj : b j = v := by simp [j, hb_apply]
  exact ⟨b, (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis, i, j,
    (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b,
    fun h ↦ huv_ne (by rw [← hbi, ← hbj, h]), hbi, hbj, fun r k ↦ by
      simp [Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]⟩

/-- Every traceless rank-one complex square matrix `A : Matrix ι ι ℂ` is unitarily similar to an
off-diagonal scalar matrix unit `Matrix.single i j (a : ℂ)` with `i ≠ j` and `0 ≤ a`. -/
theorem exists_mem_unitaryGroup_star_mul_mul_eq_single_of_trace_eq_zero_of_rank_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (htr : A.trace = 0) (hrk : A.rank = 1) :
    ∃ U ∈ unitaryGroup ι ℂ, ∃ i j : ι, i ≠ j ∧ ∃ a : ℝ, 0 ≤ a ∧
      star U * A * U = Matrix.single i j (a : ℂ) := by
  obtain ⟨u, v, a, hu_norm, hv_norm, ha_pos, hA_entry⟩ := exists_unit_outer_of_rank_eq_one hrk
  have hu_in : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu_norm, RCLike.ofReal_one, one_pow]
  have hv_in : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv_norm, RCLike.ofReal_one, one_pow]
  have hvu_orth : ⟪v, u⟫_ℂ = 0 := by
    have htr_sum : A.trace = (a : ℂ) * ⟪v, u⟫_ℂ := by
      simp only [trace, diag_apply, hA_entry, PiLp.inner_apply, RCLike.inner_apply', Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [htr] at htr_sum
    exact (mul_eq_zero.mp htr_sum.symm).resolve_left (Complex.ofReal_ne_zero.mpr ha_pos.ne')
  obtain ⟨b, U, i, j, hU, hij, hbi, hbj, hU_apply⟩ :=
    exists_unitary_of_orthonormal_pair hu_in hv_in hvu_orth
  refine ⟨U, hU, i, j, hij, a, ha_pos.le, ?_⟩
  ext k l
  have hkl : (star U * A * U) k l = (a : ℂ) * ⟪b k, b i⟫_ℂ * ⟪b j, b l⟫_ℂ := by
    simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def,
      hU_apply, hA_entry, ← hbi, ← hbj, PiLp.inner_apply, RCLike.inner_apply',
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hkl, orthonormal_iff_ite.mp b.orthonormal k i, orthonormal_iff_ite.mp b.orthonormal j l,
    single_apply]
  rcases eq_or_ne k i with rfl | hki
  · rcases eq_or_ne l j with rfl | hjl
    · simp
    · simp [hjl.symm]
  · simp [hki, hki.symm]

end RankOneUnitaryNormalForm

section RankOneTraceless
open scoped Matrix.Norms.Frobenius

private lemma two_diag_add_erase_row_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q₀ : ι} (hpq : p ≠ q₀) (M : Matrix ι ι ℂ) :
    ‖M p p‖ ^ 2 + ‖M q₀ q₀‖ ^ 2 + (∑ s ∈ Finset.univ.erase p, ‖M p s‖ ^ 2) ≤
      ∑ r : ι, ∑ s : ι, ‖M r s‖ ^ 2 := by
  have hpair : (∑ r ∈ ({p, q₀} : Finset ι), ∑ s : ι, ‖M r s‖ ^ 2) ≤
      ∑ r : ι, ∑ s : ι, ‖M r s‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Finset.sum_pair hpq, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hpair
  linarith [Finset.single_le_sum (f := fun s ↦ ‖M q₀ s‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ q₀)]

/-- For distinct indices `i ≠ j`, `c : ℂ`, `q : ℝ`, and `B : Matrix ι ι ℂ`, `‖qCommutator q
(Matrix.single i j c) B‖_F ^ 2 ≤ (1 + q ^ 2) * ‖Matrix.single i j c‖_F ^ 2 * ‖B‖_F ^ 2`. -/
theorem frobenius_norm_sq_qCommutator_single_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) {i j : ι} (hij : i ≠ j) (c : ℂ) (B : Matrix ι ι ℂ) :
    ‖qCommutator q (Matrix.single i j c) B‖ ^ 2 ≤
      (1 + q ^ 2) * ‖Matrix.single i j c‖ ^ 2 * ‖B‖ ^ 2 := by
  have hB_sq : ‖B‖ ^ 2 = ∑ r : ι, ∑ s : ι, ‖B r s‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_normSq]; simp only [Complex.normSq_eq_norm_sq]
  have hlhs : ‖qCommutator q (Matrix.single i j c) B‖ ^ 2 =
      ‖c‖ ^ 2 * (‖B j j - (q : ℂ) * B i i‖ ^ 2 + (∑ s ∈ Finset.univ.erase j, ‖B j s‖ ^ 2) +
        q ^ 2 * ∑ r ∈ Finset.univ.erase i, ‖B r i‖ ^ 2) := by
    rw [frobenius_norm_sq_eq_sum_normSq]; simp only [Complex.normSq_eq_norm_sq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrow_i : (∑ s : ι, ‖qCommutator q (Matrix.single i j c) B i s‖ ^ 2) =
        ‖c‖ ^ 2 * (‖B j j - (q : ℂ) * B i i‖ ^ 2 + ∑ s ∈ Finset.univ.erase j, ‖B j s‖ ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hij_e : qCommutator q (Matrix.single i j c) B i j = c * (B j j - (q : ℂ) * B i i) := by
        simp [qCommutator_apply, Matrix.mul_apply, single_apply]; ring
      have his_e : ∀ s ∈ Finset.univ.erase j,
          ‖qCommutator q (Matrix.single i j c) B i s‖ ^ 2 = ‖c‖ ^ 2 * ‖B j s‖ ^ 2 := fun s hs ↦ by
        have heq : qCommutator q (Matrix.single i j c) B i s = c * B j s := by
          simp [qCommutator_apply, Matrix.mul_apply, single_apply, (Finset.ne_of_mem_erase hs).symm]
        rw [heq, norm_mul, mul_pow]
      rw [hij_e, norm_mul, mul_pow, Finset.sum_congr rfl his_e, ← Finset.mul_sum, mul_add]
    have hrows_other : (∑ r ∈ Finset.univ.erase i,
          ∑ s : ι, ‖qCommutator q (Matrix.single i j c) B r s‖ ^ 2) =
        ‖c‖ ^ 2 * (q ^ 2 * ∑ r ∈ Finset.univ.erase i, ‖B r i‖ ^ 2) := by
      have hrow_r : ∀ r ∈ Finset.univ.erase i,
          (∑ s : ι, ‖qCommutator q (Matrix.single i j c) B r s‖ ^ 2) =
            ‖c‖ ^ 2 * (q ^ 2 * ‖B r i‖ ^ 2) := fun r hr ↦ by
        have hri : i ≠ r := (Finset.ne_of_mem_erase hr).symm
        rw [Finset.sum_eq_single j]
        · have heq : qCommutator q (Matrix.single i j c) B r j = -((q : ℂ) * (B r i * c)) := by
            simp [qCommutator_apply, Matrix.mul_apply, single_apply, hri]
          rw [heq, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
            mul_pow, sq_abs]; ring
        · intro s _ hsj; simp [qCommutator_apply, Matrix.mul_apply, hri, hsj.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [Finset.sum_congr rfl hrow_r, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hrow_i, hrows_other]; ring
  have hrow_b := (two_diag_add_erase_row_le hij.symm B).trans_eq hB_sq.symm
  have hcol_b : ‖B i i‖ ^ 2 + ‖B j j‖ ^ 2 + (∑ r ∈ Finset.univ.erase i, ‖B r i‖ ^ 2) ≤ ‖B‖ ^ 2 := by
    simpa only [transpose_apply, ← Finset.sum_comm, ← hB_sq] using two_diag_add_erase_row_le hij Bᵀ
  have hdiag_sos : ‖B j j - (q : ℂ) * B i i‖ ^ 2 ≤ (1 + q ^ 2) * (‖B j j‖ ^ 2 + ‖B i i‖ ^ 2) := by
    have hid : (1 + q ^ 2) * (‖B j j‖ ^ 2 + ‖B i i‖ ^ 2) - ‖B j j - (q : ℂ) * B i i‖ ^ 2 =
        ‖(q : ℂ) * B j j + B i i‖ ^ 2 := by
      simp only [norm_sq_eq_re_sq_add_im_sq, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    linarith [sq_nonneg ‖(q : ℂ) * B j j + B i i‖]
  rw [hlhs, frobenius_norm_sq_single]
  have hinner_le : ‖B j j - (q : ℂ) * B i i‖ ^ 2 + (∑ s ∈ Finset.univ.erase j, ‖B j s‖ ^ 2) +
      q ^ 2 * (∑ r ∈ Finset.univ.erase i, ‖B r i‖ ^ 2) ≤ (1 + q ^ 2) * ‖B‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hcol_b (sq_nonneg q)]
  nlinarith [sq_nonneg ‖c‖]

/-- For any traceless rank-one `A : Matrix ι ι ℂ`, `B : Matrix ι ι ℂ`, and `q : ℝ`,
`‖qCommutator q A B‖_F ^ 2 ≤ (1 + q ^ 2) * ‖A‖_F ^ 2 * ‖B‖_F ^ 2`. -/
theorem frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_of_rank_eq_one
    {ι : Type*} [Fintype ι] (q : ℝ) {A : Matrix ι ι ℂ} (htr : A.trace = 0) (hrk : A.rank = 1)
    (B : Matrix ι ι ℂ) : ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  obtain ⟨U, hU, i, j, hij, a, _, hA⟩ :=
    exists_mem_unitaryGroup_star_mul_mul_eq_single_of_trace_eq_zero_of_rank_eq_one htr hrk
  refine frobenius_norm_sq_qCommutator_le_of_star_unitary_conj hU ?_
  rw [hA]; exact frobenius_norm_sq_qCommutator_single_le q hij (a : ℂ) (star U * B * U)

/-- For any traceless `A : Matrix ι ι ℂ` with `A.rank ≤ 1`, `B : Matrix ι ι ℂ`, and `q : ℝ`,
`‖qCommutator q A B‖_F ^ 2 ≤ (1 + q ^ 2) * ‖A‖_F ^ 2 * ‖B‖_F ^ 2`. -/
theorem frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_of_rank_le_one
    {ι : Type*} [Fintype ι] (q : ℝ) {A : Matrix ι ι ℂ} (htr : A.trace = 0) (hrk : A.rank ≤ 1)
    (B : Matrix ι ι ℂ) : ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos A.rank with hrk0 | hpos
  · have hfin : Module.finrank ℂ (LinearMap.range A.toEuclideanLin) = 0 := by
      rwa [← rank_eq_finrank_range_toEuclideanLin]
    have hA0 : A = 0 := toEuclideanLin.map_eq_zero_iff.mp
      (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hfin))
    rw [hA0]; simp
  · exact frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_of_rank_eq_one q htr (by omega) B

/-- Symmetric left-or-right Frobenius $q$-commutator bound when either `A` or `B` is traceless of
rank at most `1`. -/
theorem frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_and_rank_le_one_or
    {ι : Type*} [Fintype ι] (q : ℝ) {A B : Matrix ι ι ℂ}
    (h : (A.trace = 0 ∧ A.rank ≤ 1) ∨ (B.trace = 0 ∧ B.rank ≤ 1)) :
    ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  rcases h with ⟨hA, hrkA⟩ | ⟨hB, hrkB⟩
  · exact frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_of_rank_le_one q hA hrkA B
  · have hBh : (Bᴴ).trace = 0 := by rw [trace_conjTranspose, hB, star_zero]
    have hrkBh : (Bᴴ).rank ≤ 1 := by open scoped ComplexOrder in rwa [rank_conjTranspose]
    have h1 := frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_of_rank_le_one q hBh hrkBh Aᴴ
    rw [frobenius_norm_qCommutator_conjTranspose, frobenius_norm_conjTranspose,
      frobenius_norm_conjTranspose] at h1; linarith

end RankOneTraceless

end Papers.arxiv_2202_11520
