module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.ConjugationClosedBasis

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Enumerator Trace Operator and Discrete Wigner Intertwining

Formalizes the algebraic enumerator trace operators `enumTrace` (`∧^{j,k}`) and `enumTracePure`,
their matrix-unit evaluations, their intertwining with the generalized discrete Wigner transform
(`enumTrace_comp_tensorWignerTransform`, `∧^{j,k} ∘ Ψ^{(m)} = Ψ^{(m-2)} ∘ ∧^{j,k}`), and leg
reindexings (`traceSubLegEquiv`, `traceLegsArrowEquiv`, `complTraceEquiv`, `complTraceArrowEquiv`,
`legsInsert_twoLegsInsert_eq`, `tensorWignerTransform_reindex`) from Section 7
(`\label{section:networks}`, lines 929–985) of ChunJun Cao and Brad Lackey, *Quantum weight
enumerators and tensor networks* (`arXiv:2211.02756`,
`enumerators_journal.tex`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.02756».enumTrace`, `Papers.«arxiv-2211.02756».enumTrace_single`,
  `Papers.«arxiv-2211.02756».enumTrace_map_algHom`.
* `Papers.«arxiv-2211.02756».enumTracePure`, `Papers.«arxiv-2211.02756».enumTracePure_single`.
* `Papers.«arxiv-2211.02756».enumTrace_comp_tensorWignerTransform`,
  `Papers.«arxiv-2211.02756».enumTracePure_comp_tensorWignerTransform`.
* `Papers.«arxiv-2211.02756».traceSubLegEquiv`, `Papers.«arxiv-2211.02756».traceLegsArrowEquiv`,
  `Papers.«arxiv-2211.02756».complTraceEquiv`, `Papers.«arxiv-2211.02756».complTraceArrowEquiv`,
  `Papers.«arxiv-2211.02756».legsInsert_twoLegsInsert_eq`,
  `Papers.«arxiv-2211.02756».tensorWignerTransform_reindex`.

## Source correspondence

* `enumerators_journal.tex`:
  Section 7 (`\label{section:networks}`), lines 929–985.

## Formalization notes

* Line 933 writes `e_{E \setminus \{E_j, E_k\}, E' \setminus \{E'_j, E'_k\}}` when `E_k = E_j^*`
  and `E'_k = (E'_j)^*` without scalar phase factors; when `(op e).map star = barPhase e •
  op (barIdx e)` (e.g. `qubitPauliMat` where `Y* = -Y`), `enumTrace` carries the phase factor
  `star (barPhase (e j)) * barPhase (e' j)` (`enumTracePure` specializes to `barPhase = 1`).
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

/-! ### Enumerator trace and Wigner intertwining -/

section EnumeratorTrace

private lemma sum_four_comm {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  have h1 (x : α) : (∑ b : β, ∑ c : γ, ∑ d : δ, f x b c d) =
      ∑ c : γ, ∑ d : δ, ∑ b : β, f x b c d := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

/-- Enumerator trace `∧^{j,k}` on `Matrix (κ → ι) (κ → ι) R`, contracting legs `j` and `k`
along `(barIdx, barPhase)` (`L931–934`, generalized to conjugation phases `(op e).map star =
barPhase e • op (barIdx e)`). -/
def enumTrace {κ ι R : Type*} [DecidableEq κ] [Fintype ι] [CommSemiring R] [Algebra ℂ R]
    (barIdx : ι → ι) (barPhase : ι → ℂ) (j k : κ) :
    Matrix (κ → ι) (κ → ι) R →ₗ[R]
      Matrix ({s : κ // s ≠ j ∧ s ≠ k} → ι) ({s : κ // s ≠ j ∧ s ≠ k} → ι) R where
  toFun T := Matrix.of fun e0 e1 ↦ ∑ g : ι, ∑ g' : ι,
    (star (barPhase g) * barPhase g') •
      T (twoLegsInsert j k g (barIdx g) e0) (twoLegsInsert j k g' (barIdx g') e1)
  map_add' T₁ T₂ := by
    ext e0 e1; simp only [Matrix.of_apply, Matrix.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r T := by
    ext e0 e1; simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ r _

/-- Definitional expansion of `enumTrace`. -/
theorem enumTrace_def {κ ι R : Type*} [DecidableEq κ] [Fintype ι] [CommSemiring R] [Algebra ℂ R]
    (barIdx : ι → ι) (barPhase : ι → ℂ) (j k : κ) :
    (enumTrace (R := R) barIdx barPhase j k : Matrix (κ → ι) (κ → ι) R → _) = fun T ↦
      Matrix.of fun e0 e1 ↦ ∑ g : ι, ∑ g' : ι,
        (star (barPhase g) * barPhase g') •
          T (twoLegsInsert j k g (barIdx g) e0) (twoLegsInsert j k g' (barIdx g') e1) := by
  rfl

@[simp]
theorem enumTrace_apply {κ ι R : Type*} [DecidableEq κ] [Fintype ι] [CommSemiring R]
    [Algebra ℂ R] (barIdx : ι → ι) (barPhase : ι → ℂ) (j k : κ) (T : Matrix (κ → ι) (κ → ι) R)
    (e0 e1 : {s : κ // s ≠ j ∧ s ≠ k} → ι) :
    enumTrace barIdx barPhase j k T e0 e1 =
      ∑ g : ι, ∑ g' : ι,
        (star (barPhase g) * barPhase g') •
          T (twoLegsInsert j k g (barIdx g) e0) (twoLegsInsert j k g' (barIdx g') e1) := by
  rfl

/-- Action of `enumTrace` on a matrix unit `Matrix.single e e' r` (`L932–933`). -/
theorem enumTrace_single {κ ι R : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [CommSemiring R] [Algebra ℂ R] (barIdx : ι → ι) (barPhase : ι → ℂ)
    {j k : κ} (hjk : j ≠ k) (e e' : κ → ι) (r : R) :
    enumTrace barIdx barPhase j k (Matrix.single e e' r) =
      if e k = barIdx (e j) ∧ e' k = barIdx (e' j) then
        Matrix.single (fun s : {s : κ // s ≠ j ∧ s ≠ k} ↦ e s.1)
          (fun s : {s : κ // s ≠ j ∧ s ≠ k} ↦ e' s.1)
          ((star (barPhase (e j)) * barPhase (e' j)) • r)
      else 0 := by
  ext f0 f1
  simp only [enumTrace_apply]
  have heq (g : ι) (h : κ → ι) (fSub : {s : κ // s ≠ j ∧ s ≠ k} → ι) :
      twoLegsInsert j k g (barIdx g) fSub = h ↔
        g = h j ∧ barIdx g = h k ∧ fSub = (fun s : {s : κ // s ≠ j ∧ s ≠ k} ↦ h s.1) := by
    constructor
    · intro hp
      refine ⟨by simpa using congr_fun hp j, by simpa [hjk] using congr_fun hp k, ?_⟩
      ext s; simpa [s.2.1, s.2.2] using congr_fun hp s.1
    · rintro ⟨rfl, hk, rfl⟩
      ext s
      by_cases hsj : s = j
      · subst hsj; simp
      · by_cases hsk : s = k
        · subst hsk; simp [hjk, hk]
        · simp [hsj, hsk]
  by_cases hcond : e k = barIdx (e j) ∧ e' k = barIdx (e' j)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
    by_cases hf : f0 = (fun s : {s : κ // s ≠ j ∧ s ≠ k} ↦ e s.1) ∧
        f1 = (fun s : {s : κ // s ≠ j ∧ s ≠ k} ↦ e' s.1)
    · rcases hf with ⟨rfl, rfl⟩
      simp only [Matrix.single_apply, true_and]
      rw [Finset.sum_eq_single (e j)
        (fun g _ hg ↦ Finset.sum_eq_zero fun g' _ ↦ by
          have hne : twoLegsInsert j k g (barIdx g) (fun s ↦ e s.1) ≠ e :=
            fun he ↦ hg ((heq g e _).mp he).1
          simp [hne.symm])
        (fun hm ↦ absurd (Finset.mem_univ (e j)) hm)]
      rw [Finset.sum_eq_single (e' j)
        (fun g' _ hg' ↦ by
          have hne : twoLegsInsert j k g' (barIdx g') (fun s ↦ e' s.1) ≠ e' :=
            fun he' ↦ hg' ((heq g' e' _).mp he').1
          simp [hne.symm])
        (fun hm ↦ absurd (Finset.mem_univ (e' j)) hm)]
      have h1 : twoLegsInsert j k (e j) (barIdx (e j)) (fun s ↦ e s.1) = e :=
        (heq (e j) e _).mpr ⟨rfl, hcond.1.symm, rfl⟩
      have h2 : twoLegsInsert j k (e' j) (barIdx (e' j)) (fun s ↦ e' s.1) = e' :=
        (heq (e' j) e' _).mpr ⟨rfl, hcond.2.symm, rfl⟩
      simp [h1, h2]
    · simp only [Matrix.single_apply]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.1.symm, h.2.symm⟩ hf)]
      refine Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun g' _ ↦ ?_
      have hne : ¬ (e = twoLegsInsert j k g (barIdx g) f0 ∧
          e' = twoLegsInsert j k g' (barIdx g') f1) := fun ⟨h1, h2⟩ ↦
        hf ⟨((heq g e f0).mp h1.symm).2.2, ((heq g' e' f1).mp h2.symm).2.2⟩
      simp [hne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), Matrix.zero_apply]
    refine Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun g' _ ↦ ?_
    have hne : ¬ (e = twoLegsInsert j k g (barIdx g) f0 ∧
        e' = twoLegsInsert j k g' (barIdx g') f1) := by
      rintro ⟨h1, h2⟩
      obtain ⟨rfl, hk1, _⟩ := (heq g e f0).mp h1.symm
      obtain ⟨rfl, hk2, _⟩ := (heq g' e' f1).mp h2.symm
      exact hcond ⟨hk1.symm, hk2.symm⟩
    simp [hne]

/-- Entrywise `ℂ`-algebra homomorphisms commute with `enumTrace`. -/
theorem enumTrace_map_algHom {κ ι R S : Type*} [DecidableEq κ] [Fintype ι] [CommSemiring R]
    [Algebra ℂ R] [CommSemiring S] [Algebra ℂ S] (barIdx : ι → ι) (barPhase : ι → ℂ)
    (j k : κ) (φ : R →ₐ[ℂ] S) (T : Matrix (κ → ι) (κ → ι) R) :
    (enumTrace barIdx barPhase j k T).map φ = enumTrace barIdx barPhase j k (T.map φ) := by
  ext e0 e1
  simp only [Matrix.map_apply, enumTrace_apply, map_sum, AlgHom.map_smul_of_tower]

/-- Exact-conjugation specialization `enumTracePure barIdx j k := enumTrace barIdx (fun _ ↦ 1) j k`
for error bases closed under `(op e).map star = op (barIdx e)`. -/
def enumTracePure {κ ι R : Type*} [DecidableEq κ] [Fintype ι] [CommSemiring R] [Algebra ℂ R]
    (barIdx : ι → ι) (j k : κ) :
    Matrix (κ → ι) (κ → ι) R →ₗ[R]
      Matrix ({s : κ // s ≠ j ∧ s ≠ k} → ι) ({s : κ // s ≠ j ∧ s ≠ k} → ι) R :=
  enumTrace barIdx (fun _ ↦ 1) j k

/-- Definitional expansion of `enumTracePure`. -/
theorem enumTracePure_def {κ ι R : Type*} [DecidableEq κ] [Fintype ι] [CommSemiring R]
    [Algebra ℂ R] (barIdx : ι → ι) (j k : κ) :
    (enumTracePure (R := R) barIdx j k : Matrix (κ → ι) (κ → ι) R → _) =
      enumTrace barIdx (fun _ ↦ 1) j k := by
  rfl

@[simp]
theorem enumTracePure_apply {κ ι R : Type*} [DecidableEq κ] [Fintype ι] [CommSemiring R]
    [Algebra ℂ R] (barIdx : ι → ι) (j k : κ) (T : Matrix (κ → ι) (κ → ι) R)
    (e0 e1 : {s : κ // s ≠ j ∧ s ≠ k} → ι) :
    enumTracePure barIdx j k T e0 e1 =
      ∑ g : ι, ∑ g' : ι,
        T (twoLegsInsert j k g (barIdx g) e0) (twoLegsInsert j k g' (barIdx g') e1) := by
  simp [enumTracePure_def]

/-- Action of `enumTracePure` on a matrix unit `Matrix.single e e' r` (`L932–933`). -/
theorem enumTracePure_single {κ ι R : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] [CommSemiring R] [Algebra ℂ R] (barIdx : ι → ι) {j k : κ} (hjk : j ≠ k)
    (e e' : κ → ι) (r : R) :
    enumTracePure barIdx j k (Matrix.single e e' r) =
      if e k = barIdx (e j) ∧ e' k = barIdx (e' j) then
        Matrix.single (fun s : {s : κ // s ≠ j ∧ s ≠ k} ↦ e s.1)
          (fun s : {s : κ // s ≠ j ∧ s ≠ k} ↦ e' s.1) r
      else 0 := by
  simpa [enumTracePure_def] using enumTrace_single barIdx (fun _ ↦ 1) hjk e e' r

private lemma inv_card_fun_twoLegs {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α]
    {j k : κ} (hjk : j ≠ k) (hα : (Fintype.card α : ℂ) ≠ 0) :
    ((Fintype.card (κ → α) : ℂ) ^ 2)⁻¹ * (Fintype.card α : ℂ) ^ 4 =
      ((Fintype.card ({s : κ // s ≠ j ∧ s ≠ k} → α) : ℂ) ^ 2)⁻¹ := by
  have hcard : Fintype.card (κ → α) =
      Fintype.card α ^ 2 * Fintype.card ({s : κ // s ≠ j ∧ s ≠ k} → α) := by
    have he := Fintype.card_congr (twoLegsInsertEquiv (γ := α) j k hjk)
    rw [Fintype.card_prod, Fintype.card_prod, ← sq] at he
    exact he.symm
  rw [hcard]; push_cast; field_simp [hα]

private lemma sum_kronecker_four_trace {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) {barIdx : ι → ι} {barPhase : ι → ℂ}
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e)) (a b a' b' : ι) :
    (∑ g : ι, ∑ g' : ι, (star (barPhase g) * barPhase g') *
      ((op g ⊗ₖ op (barIdx g))ᴴ * (op a ⊗ₖ op b) *
        (op g' ⊗ₖ op (barIdx g')) * (op a' ⊗ₖ op b')ᴴ).trace) =
      if b = barIdx a ∧ b' = barIdx a' then
        (Fintype.card α : ℂ) ^ 4 * (star (barPhase a) * barPhase a')
      else 0 := by
  have hterm (g g' : ι) :
      (star (barPhase g) * barPhase g') *
          ((op g ⊗ₖ op (barIdx g))ᴴ * (op a ⊗ₖ op b) *
            (op g' ⊗ₖ op (barIdx g')) * (op a' ⊗ₖ op b')ᴴ).trace =
        ((star (barPhase g) • (op g ⊗ₖ op (barIdx g))ᴴ) * (op a ⊗ₖ op b) *
          (barPhase g' • (op g' ⊗ₖ op (barIdx g'))) * (op a' ⊗ₖ op b')ᴴ).trace := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  have hsum : (∑ g : ι, ∑ g' : ι,
      ((star (barPhase g) • (op g ⊗ₖ op (barIdx g))ᴴ) * (op a ⊗ₖ op b) *
        (barPhase g' • (op g' ⊗ₖ op (barIdx g'))) * (op a' ⊗ₖ op b')ᴴ).trace) =
      ((∑ g : ι, star (barPhase g) • (op g ⊗ₖ op (barIdx g))ᴴ) * (op a ⊗ₖ op b) *
        (∑ g' : ι, barPhase g' • (op g' ⊗ₖ op (barIdx g'))) * (op a' ⊗ₖ op b')ᴴ).trace := by
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_comm
  simp_rw [hterm]
  rw [hsum]
  have hL : (∑ g : ι, star (barPhase g) • (op g ⊗ₖ op (barIdx g))ᴴ) =
      (Fintype.card α : ℂ) ^ 2 • bellProj α := by
    rw [bellProj_eq_inv_card_sq_smul_sum_bar_conjTranspose hB hbar, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hB.card_carrier_ne_zero), one_smul]
  have hR : (∑ g' : ι, barPhase g' • (op g' ⊗ₖ op (barIdx g'))) =
      (Fintype.card α : ℂ) ^ 2 • bellProj α := by
    rw [bellProj_eq_inv_card_sq_smul_sum_bar hB hbar, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hB.card_carrier_ne_zero), one_smul]
  rw [hL, hR]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [trace_bellProj_mul_bellProj_mul_conjTranspose,
    trace_bellProj_mul_kronecker_op_of_hbar hB hbar a b,
    trace_bellProj_mul_kronecker_op_conjTranspose_of_hbar hB hbar a' b']
  by_cases hb : b = barIdx a <;> by_cases hb' : b' = barIdx a' <;> simp [hb, hb']; ring

/-- **Intertwining of enumerator trace and discrete Wigner transform (`L959–985`)**:
`∧^{j,k} ∘ Ψ^{(m)} = Ψ^{(m-2)} ∘ ∧^{j,k}`. -/
theorem enumTrace_comp_tensorWignerTransform
    {κ α ι R : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    [Fintype ι] [CommSemiring R] [Algebra ℂ R]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (barIdx : ι → ι) (barPhase : ι → ℂ)
    (hbar : ∀ e : ι, (op e).map star = barPhase e • op (barIdx e))
    {j k : κ} (hjk : j ≠ k) (T : Matrix (κ → ι) (κ → ι) R) :
    enumTrace barIdx barPhase j k (tensorWignerTransform op T) =
      tensorWignerTransform op (enumTrace barIdx barPhase j k T) := by
  classical
  ext f0 f1
  simp only [enumTrace_apply, tensorWignerTransform_apply, Finset.smul_sum]
  calc ∑ g : ι, ∑ g' : ι, ∑ e : κ → ι, ∑ e' : κ → ι,
        (star (barPhase g) * barPhase g') •
          ((((Fintype.card (κ → α) : ℂ) ^ 2)⁻¹ *
            ((multiOp op (twoLegsInsert j k g (barIdx g) f0))ᴴ * multiOp op e *
              multiOp op (twoLegsInsert j k g' (barIdx g') f1) *
              (multiOp op e')ᴴ).trace) • T e e')
      = ∑ e : κ → ι, ∑ e' : κ → ι, ∑ g : ι, ∑ g' : ι,
          (star (barPhase g) * barPhase g') •
            ((((Fintype.card (κ → α) : ℂ) ^ 2)⁻¹ *
              ((multiOp op (twoLegsInsert j k g (barIdx g) f0))ᴴ * multiOp op e *
                multiOp op (twoLegsInsert j k g' (barIdx g') f1) *
                (multiOp op e')ᴴ).trace) • T e e') := sum_four_comm _
    _ = ∑ a : ι, ∑ b : ι, ∑ e0 : {s : κ // s ≠ j ∧ s ≠ k} → ι,
          ∑ a' : ι, ∑ b' : ι, ∑ e1 : {s : κ // s ≠ j ∧ s ≠ k} → ι,
          ∑ g : ι, ∑ g' : ι,
            (((Fintype.card (κ → α) : ℂ) ^ 2)⁻¹ *
              ((multiOp op f0)ᴴ * multiOp op e0 * multiOp op f1 * (multiOp op e1)ᴴ).trace *
              ((star (barPhase g) * barPhase g') *
                ((op g ⊗ₖ op (barIdx g))ᴴ * (op a ⊗ₖ op b) *
                  (op g' ⊗ₖ op (barIdx g')) * (op a' ⊗ₖ op b')ᴴ).trace)) •
              T (twoLegsInsert j k a b e0) (twoLegsInsert j k a' b' e1) := by
          rw [← Fintype.sum_equiv (twoLegsInsertEquiv j k hjk) _ _ fun _ ↦ rfl,
            Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun e0 _ ↦ ?_
          rw [← Fintype.sum_equiv (twoLegsInsertEquiv j k hjk) _ _ fun _ ↦ rfl,
            Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦
            Finset.sum_congr rfl fun e1 _ ↦ Finset.sum_congr rfl fun g _ ↦
              Finset.sum_congr rfl fun g' _ ↦ ?_
          simp only [twoLegsInsertEquiv_apply,
            multiOp_four_trace_twoLegsInsert op hjk g (barIdx g) a b g' (barIdx g') a' b'
              f0 e0 f1 e1,
            smul_smul]
          congr 1; ring
    _ = ∑ a : ι, ∑ e0 : {s : κ // s ≠ j ∧ s ≠ k} → ι,
          ∑ a' : ι, ∑ e1 : {s : κ // s ≠ j ∧ s ≠ k} → ι,
          ((((Fintype.card ({s : κ // s ≠ j ∧ s ≠ k} → α) : ℂ) ^ 2)⁻¹ *
            ((multiOp op f0)ᴴ * multiOp op e0 * multiOp op f1 * (multiOp op e1)ᴴ).trace) *
            (star (barPhase a) * barPhase a')) •
            T (twoLegsInsert j k a (barIdx a) e0) (twoLegsInsert j k a' (barIdx a') e1) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e0 _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e1 _ ↦ ?_
          have hcollapse (b b' : ι) :
              (∑ g : ι, ∑ g' : ι,
                (((Fintype.card (κ → α) : ℂ) ^ 2)⁻¹ *
                  ((multiOp op f0)ᴴ * multiOp op e0 * multiOp op f1 *
                    (multiOp op e1)ᴴ).trace *
                  ((star (barPhase g) * barPhase g') *
                    ((op g ⊗ₖ op (barIdx g))ᴴ * (op a ⊗ₖ op b) *
                      (op g' ⊗ₖ op (barIdx g')) * (op a' ⊗ₖ op b')ᴴ).trace)) •
                  T (twoLegsInsert j k a b e0) (twoLegsInsert j k a' b' e1)) =
                if b = barIdx a ∧ b' = barIdx a' then
                  ((((Fintype.card ({s : κ // s ≠ j ∧ s ≠ k} → α) : ℂ) ^ 2)⁻¹ *
                    ((multiOp op f0)ᴴ * multiOp op e0 * multiOp op f1 *
                      (multiOp op e1)ᴴ).trace) *
                    (star (barPhase a) * barPhase a')) •
                    T (twoLegsInsert j k a b e0) (twoLegsInsert j k a' b' e1)
                else 0 := by
            simp_rw [← Finset.sum_smul, ← Finset.mul_sum,
              sum_kronecker_four_trace hB hbar a b a' b']
            split_ifs with h
            · congr 1
              calc ((Fintype.card (κ → α) : ℂ) ^ 2)⁻¹ *
                      ((multiOp op f0)ᴴ * multiOp op e0 * multiOp op f1 *
                        (multiOp op e1)ᴴ).trace *
                      ((Fintype.card α : ℂ) ^ 4 * (star (barPhase a) * barPhase a'))
                  = (((Fintype.card (κ → α) : ℂ) ^ 2)⁻¹ * (Fintype.card α : ℂ) ^ 4) *
                      ((multiOp op f0)ᴴ * multiOp op e0 * multiOp op f1 *
                        (multiOp op e1)ᴴ).trace *
                      (star (barPhase a) * barPhase a') := by ring
                _ = ((Fintype.card ({s : κ // s ≠ j ∧ s ≠ k} → α) : ℂ) ^ 2)⁻¹ *
                      ((multiOp op f0)ᴴ * multiOp op e0 * multiOp op f1 *
                        (multiOp op e1)ᴴ).trace *
                      (star (barPhase a) * barPhase a') := by
                      rw [inv_card_fun_twoLegs hjk hB.card_carrier_ne_zero]
            · simp
          simp_rw [hcollapse]
          rw [Finset.sum_eq_single (barIdx a)
            (fun b _ hb ↦ Finset.sum_eq_zero fun b' _ ↦ by simp [hb])
            (fun hm ↦ absurd (Finset.mem_univ (barIdx a)) hm)]
          rw [Finset.sum_eq_single (barIdx a')
            (fun b' _ hb' ↦ by simp [hb'])
            (fun hm ↦ absurd (Finset.mem_univ (barIdx a')) hm)]
          simp
    _ = ∑ e0 : {s : κ // s ≠ j ∧ s ≠ k} → ι, ∑ e1 : {s : κ // s ≠ j ∧ s ≠ k} → ι,
          ∑ a : ι, ∑ a' : ι,
            (((Fintype.card ({s : κ // s ≠ j ∧ s ≠ k} → α) : ℂ) ^ 2)⁻¹ *
              ((multiOp op f0)ᴴ * multiOp op e0 * multiOp op f1 * (multiOp op e1)ᴴ).trace) •
              ((star (barPhase a) * barPhase a') •
                T (twoLegsInsert j k a (barIdx a) e0)
                  (twoLegsInsert j k a' (barIdx a') e1)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e0 _ ↦ ?_
          conv_lhs => arg 2; intro a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e1 _ ↦ ?_
          simp_rw [smul_smul]

/-- Exact-conjugation specialization of `enumTrace_comp_tensorWignerTransform` when
`(op e).map star = op (barIdx e)`. -/
theorem enumTracePure_comp_tensorWignerTransform
    {κ α ι R : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    [Fintype ι] [CommSemiring R] [Algebra ℂ R]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (barIdx : ι → ι) (hbar : ∀ e : ι, (op e).map star = op (barIdx e))
    {j k : κ} (hjk : j ≠ k) (T : Matrix (κ → ι) (κ → ι) R) :
    enumTracePure barIdx j k (tensorWignerTransform op T) =
      tensorWignerTransform op (enumTracePure barIdx j k T) :=
  enumTrace_comp_tensorWignerTransform hB barIdx (fun _ ↦ 1)
    (fun e ↦ by simpa using hbar e) hjk T

/-- Canonical identification between `J.subtype (fun s ↦ s ≠ j ∧ s ≠ k)` and
`{s : ↥J // s ≠ ⟨j, hj⟩ ∧ s ≠ ⟨k, hk⟩}`. -/
def traceSubLegEquiv {σ : Type*} [DecidableEq σ] (J : Finset σ) {j k : σ} (hj : j ∈ J)
    (hk : k ∈ J) :
    ↥(J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k) ≃
      {s : ↥J // s ≠ ⟨j, hj⟩ ∧ s ≠ ⟨k, hk⟩} where
  toFun s := ⟨⟨s.1.1, Finset.mem_subtype.mp s.2⟩,
    fun h ↦ s.1.2.1 (congrArg Subtype.val h), fun h ↦ s.1.2.2 (congrArg Subtype.val h)⟩
  invFun s := ⟨⟨s.1.1, fun h ↦ s.2.1 (Subtype.ext h), fun h ↦ s.2.2 (Subtype.ext h)⟩,
    Finset.mem_subtype.mpr s.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem traceSubLegEquiv_apply_val {σ : Type*} [DecidableEq σ] (J : Finset σ) {j k : σ}
    (hj : j ∈ J) (hk : k ∈ J) (s : ↥(J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)) :
    (traceSubLegEquiv J hj hk s).1.1 = s.1.1 := by
  rfl

@[simp]
theorem traceSubLegEquiv_symm_apply_val {σ : Type*} [DecidableEq σ] (J : Finset σ) {j k : σ}
    (hj : j ∈ J) (hk : k ∈ J) (s : {s : ↥J // s ≠ ⟨j, hj⟩ ∧ s ≠ ⟨k, hk⟩}) :
    ((traceSubLegEquiv J hj hk).symm s).1.1 = s.1.1 := by
  rfl

/-- Equivalence on `ι`-valued leg indexings induced by `traceSubLegEquiv`. -/
def traceLegsArrowEquiv {σ : Type*} [DecidableEq σ] (ι : Type*) (J : Finset σ) {j k : σ}
    (hj : j ∈ J) (hk : k ∈ J) :
    (↥(J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k) → ι) ≃
      ({s : ↥J // s ≠ ⟨j, hj⟩ ∧ s ≠ ⟨k, hk⟩} → ι) :=
  Equiv.arrowCongr (traceSubLegEquiv J hj hk) (Equiv.refl ι)

/-- Definitional expansion of `traceLegsArrowEquiv`. -/
theorem traceLegsArrowEquiv_def {σ : Type*} [DecidableEq σ] (ι : Type*) (J : Finset σ) {j k : σ}
    (hj : j ∈ J) (hk : k ∈ J) :
    traceLegsArrowEquiv ι J hj hk = Equiv.arrowCongr (traceSubLegEquiv J hj hk) (Equiv.refl ι) := by
  rfl

@[simp]
theorem traceLegsArrowEquiv_symm_apply {σ : Type*} [DecidableEq σ] (ι : Type*) (J : Finset σ)
    {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (e0 : {s : ↥J // s ≠ ⟨j, hj⟩ ∧ s ≠ ⟨k, hk⟩} → ι) :
    (traceLegsArrowEquiv ι J hj hk).symm e0 = e0 ∘ traceSubLegEquiv J hj hk := by
  rfl

/-- Canonical identification of the untraced complement `{s : σ // s ∉ J}` before and after
removing `j, k ∈ J`. -/
def complTraceEquiv {σ : Type*} [DecidableEq σ] (J : Finset σ) {j k : σ} (hj : j ∈ J)
    (hk : k ∈ J) :
    {s : σ // s ∉ J} ≃
      {s : {s : σ // s ≠ j ∧ s ≠ k} // s ∉ J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k} where
  toFun s := ⟨⟨s.1, fun h ↦ s.2 (h ▸ hj), fun h ↦ s.2 (h ▸ hk)⟩,
    by simpa [Finset.mem_subtype] using s.2⟩
  invFun s := ⟨s.1.1, by simpa [Finset.mem_subtype] using s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence on `ι`-valued untraced complement indexings induced by `complTraceEquiv`. -/
def complTraceArrowEquiv {σ : Type*} [DecidableEq σ] (ι : Type*) (J : Finset σ) {j k : σ}
    (hj : j ∈ J) (hk : k ∈ J) :
    ({s : σ // s ∉ J} → ι) ≃
      ({s : {s : σ // s ≠ j ∧ s ≠ k} // s ∉ J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k} → ι) :=
  Equiv.arrowCongr (complTraceEquiv J hj hk) (Equiv.refl ι)

@[simp]
theorem complTraceArrowEquiv_apply {σ : Type*} [DecidableEq σ] (ι : Type*) (J : Finset σ)
    {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (f : {s : σ // s ∉ J} → ι)
    (s : {s : {s : σ // s ≠ j ∧ s ≠ k} // s ∉ J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k}) :
    complTraceArrowEquiv ι J hj hk f s = f ((complTraceEquiv J hj hk).symm s) := by
  rfl

/-- Commutation between `legsInsert` and `twoLegsInsert` when tracing two legs `j ≠ k` in `J`. -/
theorem legsInsert_twoLegsInsert_eq {σ ι : Type*} [DecidableEq σ]
    (J : Finset σ) {j k : σ} (hj : j ∈ J) (hk : k ∈ J) (_hjk : j ≠ k)
    (g₁ g₂ : ι) (e0 : {s : ↥J // s ≠ ⟨j, hj⟩ ∧ s ≠ ⟨k, hk⟩} → ι) (f : {s : σ // s ∉ J} → ι) :
    legsInsert J (twoLegsInsert ⟨j, hj⟩ ⟨k, hk⟩ g₁ g₂ e0) f =
      twoLegsInsert j k g₁ g₂
        (legsInsert (J.subtype fun s : σ ↦ s ≠ j ∧ s ≠ k)
          ((traceLegsArrowEquiv ι J hj hk).symm e0) (complTraceArrowEquiv ι J hj hk f)) := by
  ext s
  by_cases hsj : s = j
  · subst hsj; simp [legsInsert_of_mem hj]
  · by_cases hsk : s = k
    · subst hsk
      have hneJ : (⟨s, hk⟩ : ↥J) ≠ ⟨j, hj⟩ := fun h ↦ hsj (congrArg Subtype.val h)
      simp [legsInsert_of_mem hk, twoLegsInsert_def, hsj, hneJ]
    · have hs' : s ≠ j ∧ s ≠ k := ⟨hsj, hsk⟩
      rw [twoLegsInsert_of_ne j k hs']
      by_cases hsJ : s ∈ J
      · have hsSub : (⟨s, hs'⟩ : {x : σ // x ≠ j ∧ x ≠ k}) ∈
            J.subtype (fun x : σ ↦ x ≠ j ∧ x ≠ k) := Finset.mem_subtype.mpr hsJ
        rw [legsInsert_of_mem hsJ, legsInsert_of_mem hsSub]
        have hne1 : (⟨s, hsJ⟩ : ↥J) ≠ ⟨j, hj⟩ := fun h ↦ hsj (congrArg Subtype.val h)
        have hne2 : (⟨s, hsJ⟩ : ↥J) ≠ ⟨k, hk⟩ := fun h ↦ hsk (congrArg Subtype.val h)
        rw [twoLegsInsert_of_ne _ _ ⟨hne1, hne2⟩]; rfl
      · have hsSub : (⟨s, hs'⟩ : {x : σ // x ≠ j ∧ x ≠ k}) ∉
            J.subtype (fun x : σ ↦ x ≠ j ∧ x ≠ k) := by simpa [Finset.mem_subtype] using hsJ
        rw [legsInsert_of_notMem hsJ, legsInsert_of_notMem hsSub]; rfl

/-- `tensorWignerTransform` commutes with leg reindexing `Equiv.arrowCongr e (Equiv.refl ι)`. -/
theorem tensorWignerTransform_reindex {κ₁ κ₂ α ι R : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] [Fintype α] [Fintype ι] [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (e : κ₁ ≃ κ₂) (T : Matrix (κ₁ → ι) (κ₁ → ι) R) :
    (tensorWignerTransform op T).reindex
        (Equiv.arrowCongr e (Equiv.refl ι)) (Equiv.arrowCongr e (Equiv.refl ι)) =
      tensorWignerTransform op (T.reindex
        (Equiv.arrowCongr e (Equiv.refl ι)) (Equiv.arrowCongr e (Equiv.refl ι))) := by
  ext f f'
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tensorWignerTransform_apply]
  rw [← Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl ι)) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl ι)) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun d' _ ↦ ?_
  have hcard : Fintype.card (κ₁ → α) = Fintype.card (κ₂ → α) :=
    Fintype.card_congr (Equiv.arrowCongr e (Equiv.refl α))
  have htr :
      ((multiOp op ((Equiv.arrowCongr e (Equiv.refl ι)).symm f))ᴴ * multiOp op d *
          multiOp op ((Equiv.arrowCongr e (Equiv.refl ι)).symm f') * (multiOp op d')ᴴ).trace =
        ((multiOp op f)ᴴ * multiOp op (Equiv.arrowCongr e (Equiv.refl ι) d) *
          multiOp op f' * (multiOp op (Equiv.arrowCongr e (Equiv.refl ι) d'))ᴴ).trace := by
    rw [multiOp_four_trace, multiOp_four_trace]
    rw [← Equiv.prod_comp e fun s ↦
      ((op (f s))ᴴ * op (Equiv.arrowCongr e (Equiv.refl ι) d s) *
        op (f' s) * (op (Equiv.arrowCongr e (Equiv.refl ι) d' s))ᴴ).trace]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    simp [Equiv.arrowCongr_apply]
  simp only [Equiv.symm_apply_apply, hcard, htr]

end EnumeratorTrace

end Papers.arxiv_2211_02756
