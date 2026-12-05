module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.BellContractions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Conjugation-Closed Error Bases and Lemma 7.1

Formalizes the commutation of `E ⊗ E*` with `F ⊗ F*`, Lemma 7.1 (`|β⟩⟨β| = q⁻² ∑_E E ⊗ E*`),
generalized phased conjugation-closed unitary bases `(op e).map star = barPhase e • op (barIdx e)`,
and concrete Pauli instantiations (`weylPauliMat`, `pauliFinTwoOp`, `qubitPauliMat`) from Section 7
(`\label{section:networks}`, lines 907–927) of ChunJun Cao and Brad Lackey, *Quantum weight
enumerators and tensor networks* (`arXiv:2211.02756`,
`enumerators_journal.tex`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.02756».op_map_star_mul`,
  `Papers.«arxiv-2211.02756».commute_kronecker_map_star`,
  `Papers.«arxiv-2211.02756».bellProj_eq_inv_card_sq_smul_sum`,
  `Papers.«arxiv-2211.02756».sum_kronecker_map_star_eq_smul_bellProj`.
* `Papers.«arxiv-2211.02756».norm_barPhase_eq_one_of_hbar`,
  `Papers.«arxiv-2211.02756».star_barPhase_of_hbar`,
  `Papers.«arxiv-2211.02756».barIdx_involutive_of_hbar`,
  `Papers.«arxiv-2211.02756».barPhase_barIdx_of_hbar`.
* `Papers.«arxiv-2211.02756».bellProj_eq_inv_card_sq_smul_sum_bar`,
  `Papers.«arxiv-2211.02756».bellProj_eq_inv_card_sq_smul_sum_bar_conjTranspose`,
  `Papers.«arxiv-2211.02756».trace_bellProj_mul_kronecker_op_of_hbar`,
  `Papers.«arxiv-2211.02756».trace_bellProj_mul_kronecker_op_conjTranspose_of_hbar`.
* `Papers.«arxiv-2211.02756».weylPauliMat_map_star_smul`,
  `Papers.«arxiv-2211.02756».pauliFinTwoOp_map_star`,
  `Papers.«arxiv-2211.02756».pauliFinTwoOp_map_star_smul`,
  `Papers.«arxiv-2211.02756».qubitPauliMat_map_star_smul`.

## Source correspondence

* `enumerators_journal.tex`:
  Section 7 (`\label{section:networks}`), lines 907–927 (including Lemma 7.1, lines 913–927).

## Formalization notes

* Lines 925, 933, and 979 treat entrywise complex conjugation `E ↦ E*` as mapping `𝓔` to `𝓔`
  without scalar phase factors. This holds literally for `weylPauliMat q` and `pauliFinTwoOp`,
  whereas for the Hermitian qubit Pauli basis `qubitPauliMat`, `Y* = -Y` introduces a `-1` phase;
  we track `(barIdx, barPhase)` explicitly alongside exact phase-free witnesses.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

/-! ### Commutation of `E ⊗ E*`, Lemma 7.1, and conjugation-closed bases -/

section CommutationAndLemma71

/-- Entrywise conjugated error-basis operators satisfy `E* F* = ω(E, F)⁻¹ F* E*` (`L907–908`). -/
theorem op_map_star_mul {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder) (e f : ι) :
    (op e).map star * (op f).map star =
      (commPhase e f)⁻¹ • ((op f).map star * (op e).map star) := by
  have h := congrArg (fun M : Matrix α α ℂ ↦ M.map star) (hE.comm_mul e f)
  have hm (A B : Matrix α α ℂ) : (A * B).map star = A.map star * B.map star := by
    ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']
  have hs (c : ℂ) (A : Matrix α α ℂ) : (c • A).map star = star c • A.map star := by
    ext i j; simp
  rw [hm, hs, hm, hE.star_commPhase e f] at h
  exact h

/-- `E ⊗ E*` commutes with `F ⊗ F*` for any nice error basis (`L907–911`). -/
theorem commute_kronecker_map_star {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder) (e f : ι) :
    Commute (op e ⊗ₖ (op e).map star) (op f ⊗ₖ (op f).map star) := by
  rw [Commute, SemiconjBy]
  calc (op e ⊗ₖ (op e).map star) * (op f ⊗ₖ (op f).map star)
      = (op e * op f) ⊗ₖ ((op e).map star * (op f).map star) :=
          (Matrix.mul_kronecker_mul _ _ _ _).symm
    _ = (commPhase e f • (op f * op e)) ⊗ₖ
          ((commPhase e f)⁻¹ • ((op f).map star * (op e).map star)) := by
          rw [hE.comm_mul e f, op_map_star_mul hE e f]
    _ = (commPhase e f * (commPhase e f)⁻¹) •
          ((op f * op e) ⊗ₖ ((op f).map star * (op e).map star)) := by
          ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
          simp only [Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul]; ring
    _ = (op f ⊗ₖ (op f).map star) * (op e ⊗ₖ (op e).map star) := by
          rw [mul_inv_cancel₀ (hE.commPhase_ne_zero e f), one_smul, Matrix.mul_kronecker_mul]

/-- **Lemma 7.1 (`L913–927`)**: For any unitary basis `op`, the Bell projector expands as
`|β⟩⟨β| = |α|⁻² ∑_E E ⊗ E*`. -/
theorem bellProj_eq_inv_card_sq_smul_sum {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx) :
    bellProj α = ((Fintype.card α : ℂ) ^ 2)⁻¹ • ∑ e : ι, op e ⊗ₖ (op e).map star := by
  ext ⟨j₁, j₂⟩ ⟨k₁, k₂⟩
  simp only [bellProj_apply_eq_ite, Matrix.smul_apply, Matrix.sum_apply, Matrix.kronecker_apply,
    Matrix.map_apply, smul_eq_mul]
  have hentry :
      (∑ e : ι, op e j₁ k₁ * star (op e j₂ k₂)) =
        if j₁ = j₂ ∧ k₁ = k₂ then (Fintype.card α : ℂ) else 0 := by
    have hcomp := hB.entry_completeness j₂ k₂ j₁ k₁
    rw [Finset.sum_congr rfl fun e _ ↦ mul_comm (op e j₁ k₁) (star (op e j₂ k₂))]
    simpa only [eq_comm] using hcomp
  rw [hentry]
  split_ifs with h
  · field_simp [hB.card_carrier_ne_zero]
  · simp

/-- Unscaled form of Lemma 7.1: `∑_E E ⊗ E* = |α|² • |β⟩⟨β|`. -/
theorem sum_kronecker_map_star_eq_smul_bellProj {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx) :
    ∑ e : ι, op e ⊗ₖ (op e).map star = (Fintype.card α : ℂ) ^ 2 • bellProj α := by
  rw [bellProj_eq_inv_card_sq_smul_sum hB, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 hB.card_carrier_ne_zero), one_smul]

section ConjugationClosed

/-- Any phase factor `barPhase e` satisfying `(op e).map star = barPhase e • op (barIdx e)` for
a unitary basis has modulus `1`. -/
theorem norm_barPhase_eq_one_of_hbar {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    {barIdx : ι → ι} {barPhase : ι → ℂ}
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e)) (e : ι) :
    ‖barPhase e‖ = 1 := by
  have h1 : ((op e).map star)ᴴ * (op e).map star = 1 := by
    have hu : (op e)ᴴ * op e = 1 := hB.conjTranspose_mul_op e
    ext i j
    have hlhs : (((op e).map star)ᴴ * (op e).map star) i j = star (((op e)ᴴ * op e) i j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_sum,
        star_mul', star_star]
    rw [hlhs]; simpa [Matrix.one_apply] using congrArg star (congr_fun₂ hu i j)
  have h2 : ((op e).map star)ᴴ * (op e).map star =
      (star (barPhase e) * barPhase e) • (1 : Matrix α α ℂ) := by
    rw [hbar e, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      hB.conjTranspose_mul_op (barIdx e), smul_smul]
  obtain ⟨a₀⟩ := hB.nonempty_site
  have h3 : (1 : ℂ) = star (barPhase e) * barPhase e := by
    simpa using congr_fun₂ (h1.symm.trans h2) a₀ a₀
  have hre : Complex.normSq (barPhase e) = 1 := by
    have h4 := congrArg Complex.re h3.symm
    rwa [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at h4
  rw [Complex.normSq_eq_norm_sq] at hre
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).mp hre

/-- Complex conjugation equals inversion on `barPhase e`. -/
theorem star_barPhase_of_hbar {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    {barIdx : ι → ι} {barPhase : ι → ℂ}
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e)) (e : ι) :
    star (barPhase e) = (barPhase e)⁻¹ :=
  (Complex.inv_eq_conj (norm_barPhase_eq_one_of_hbar hB hbar e)).symm

private lemma op_eq_smul_barIdx_barIdx {α ι : Type*}
    {op : ι → Matrix α α ℂ} {barIdx : ι → ι} {barPhase : ι → ℂ}
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e)) (e : ι) :
    op e = (star (barPhase e) * barPhase (barIdx e)) • op (barIdx (barIdx e)) := by
  calc op e = ((op e).map star).map star := by ext i j; simp
    _ = (barPhase e • op (barIdx e)).map star := by rw [hbar e]
    _ = star (barPhase e) • (op (barIdx e)).map star := by ext i j; simp
    _ = (star (barPhase e) * barPhase (barIdx e)) • op (barIdx (barIdx e)) := by
          rw [hbar (barIdx e), smul_smul]

/-- `barIdx` is automatically an involution whenever `(op e).map star = barPhase e • op (barIdx e)`
on a unitary basis. -/
theorem barIdx_involutive_of_hbar {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    {barIdx : ι → ι} {barPhase : ι → ℂ}
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e)) (e : ι) :
    barIdx (barIdx e) = e := by
  have hmap := op_eq_smul_barIdx_barIdx hbar e
  have htr : ((op e)ᴴ * op e).trace =
      (star (barPhase e) * barPhase (barIdx e)) *
        ((op e)ᴴ * op (barIdx (barIdx e))).trace := by
    conv_lhs => arg 1; arg 2; rw [hmap]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hB.trace_conjTranspose_mul_self] at htr
  by_contra hne
  rw [hB.trace_conjTranspose_mul_ne (Ne.symm hne), mul_zero] at htr
  exact hB.card_carrier_ne_zero htr

/-- `barPhase` is invariant under `barIdx`. -/
theorem barPhase_barIdx_of_hbar {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    {barIdx : ι → ι} {barPhase : ι → ℂ}
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e)) (e : ι) :
    barPhase (barIdx e) = barPhase e := by
  have hmap := op_eq_smul_barIdx_barIdx hbar e
  rw [barIdx_involutive_of_hbar hB hbar e] at hmap
  have h1 :
      (1 : Matrix α α ℂ) = (star (barPhase e) * barPhase (barIdx e)) • (1 : Matrix α α ℂ) := by
    calc (1 : Matrix α α ℂ) = (op e)ᴴ * op e := (hB.conjTranspose_mul_op e).symm
      _ = (op e)ᴴ * ((star (barPhase e) * barPhase (barIdx e)) • op e) := by nth_rw 2 [hmap]
      _ = (star (barPhase e) * barPhase (barIdx e)) • (1 : Matrix α α ℂ) := by
            rw [Matrix.mul_smul, hB.conjTranspose_mul_op e]
  obtain ⟨a₀⟩ := hB.nonempty_site
  have h2 : (1 : ℂ) = star (barPhase e) * barPhase (barIdx e) := by
    simpa using congr_fun₂ h1 a₀ a₀
  have hnorm : barPhase e * star (barPhase e) = 1 := by
    rw [star_barPhase_of_hbar hB hbar e, mul_inv_cancel₀
      (norm_ne_zero_iff.mp (by rw [norm_barPhase_eq_one_of_hbar hB hbar e]; exact one_ne_zero))]
  calc barPhase (barIdx e) = (barPhase e * star (barPhase e)) * barPhase (barIdx e) := by
          rw [hnorm, one_mul]
    _ = barPhase e * (star (barPhase e) * barPhase (barIdx e)) := mul_assoc _ _ _
    _ = barPhase e := by rw [← h2, mul_one]

/-- Phased Bell-projector expansion in a conjugation-closed unitary basis. -/
theorem bellProj_eq_inv_card_sq_smul_sum_bar {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    {barIdx : ι → ι} {barPhase : ι → ℂ}
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e)) :
    bellProj α =
      ((Fintype.card α : ℂ) ^ 2)⁻¹ • ∑ e : ι, barPhase e • (op e ⊗ₖ op (barIdx e)) := by
  rw [bellProj_eq_inv_card_sq_smul_sum hB]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hbar e]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Adjoint phased Bell-projector expansion `|β⟩⟨β| = |α|⁻² ∑_E star(α_E) (E ⊗ Ē)ᴴ`. -/
theorem bellProj_eq_inv_card_sq_smul_sum_bar_conjTranspose {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    {barIdx : ι → ι} {barPhase : ι → ℂ}
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e)) :
    bellProj α =
      ((Fintype.card α : ℂ) ^ 2)⁻¹ • ∑ e : ι, star (barPhase e) • (op e ⊗ₖ op (barIdx e))ᴴ := by
  have h := congrArg Matrix.conjTranspose (bellProj_eq_inv_card_sq_smul_sum_bar hB hbar)
  rw [bellProj_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    star_inv₀, star_pow, star_natCast] at h
  simpa only [Matrix.conjTranspose_smul] using h

/-- Trace evaluation `(bellProj α * (op a ⊗ₖ op b)).trace` in a conjugation-closed unitary
basis (`L976–980`). -/
theorem trace_bellProj_mul_kronecker_op_of_hbar {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    {barIdx : ι → ι} {barPhase : ι → ℂ}
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e)) (a b : ι) :
    (bellProj α * (op a ⊗ₖ op b)).trace = if b = barIdx a then star (barPhase a) else 0 := by
  rw [trace_bellProj_mul_kronecker]
  have htr : (op a)ᵀ = star (barPhase a) • (op (barIdx a))ᴴ := by
    have hm : (op a)ᵀ = ((op a).map star)ᴴ := by ext i j; simp
    rw [hm, hbar a, Matrix.conjTranspose_smul]
  rw [htr, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    hB.trace_conjTranspose_mul_ite (barIdx a) b]
  by_cases h : b = barIdx a
  · subst h; simp only [↓reduceIte]; rw [mul_left_comm, inv_mul_cancel₀ hB.card_carrier_ne_zero,
      mul_one]
  · simp [h, Ne.symm h]

/-- Trace evaluation `(bellProj α * (op a ⊗ₖ op b)ᴴ).trace` in a conjugation-closed unitary
basis (`L922–926`). -/
theorem trace_bellProj_mul_kronecker_op_conjTranspose_of_hbar {α ι : Type*} [Fintype α]
    [DecidableEq α] [Fintype ι] [DecidableEq ι] {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) {barIdx : ι → ι} {barPhase : ι → ℂ}
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e)) (a b : ι) :
    (bellProj α * (op a ⊗ₖ op b)ᴴ).trace = if b = barIdx a then barPhase a else 0 := by
  rw [trace_bellProj_mul_kronecker_conjTranspose, hbar a, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, hB.trace_mul_conjTranspose_ite (barIdx a) b]
  by_cases h : b = barIdx a
  · subst h; simp only [↓reduceIte]; rw [mul_left_comm, inv_mul_cancel₀ hB.card_carrier_ne_zero,
      mul_one]
  · simp [h, Ne.symm h]

/-- Entrywise conjugation of `weylPauliMat q` is exact (`barPhase = 1`, `barIdx (a, b) = (a, -b)`).
-/
theorem weylPauliMat_map_star_smul (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) :
    (weylPauliMat q p).map star = (1 : ℂ) • weylPauliMat q (p.1, -p.2) := by
  rw [one_smul, weylPauliMat_map_star]

/-- Every operator in `pauliFinTwoOp` has real entries and is fixed by entrywise conjugation. -/
theorem pauliFinTwoOp_map_star (p : Fin 2 × Fin 2) :
    (pauliFinTwoOp p).map star = pauliFinTwoOp p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliFinTwoOp_def])

/-- Phased conjugation law for `pauliFinTwoOp` (`barPhase = 1`, `barIdx = id`). -/
theorem pauliFinTwoOp_map_star_smul (p : Fin 2 × Fin 2) :
    (pauliFinTwoOp p).map star = (1 : ℂ) • pauliFinTwoOp p := by
  rw [one_smul, pauliFinTwoOp_map_star]

/-- Phased conjugation law for `qubitPauliMat`: `barIdx = id` and `barPhase (1, 1) = -1` (`1`
elsewhere). -/
theorem qubitPauliMat_map_star_smul (p : Fin 2 × Fin 2) :
    (qubitPauliMat p).map star =
      (if p = (1, 1) then (-1 : ℂ) else 1) • qubitPauliMat p := by
  rw [qubitPauliMat_map_star]
  split_ifs <;> simp

end ConjugationClosed

end CommutationAndLemma71

end Papers.arxiv_2211_02756
