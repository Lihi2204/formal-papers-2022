module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Li, Yun Shang, "Improvement of
   quantum walk-based search algorithms in single marked vertex graphs", arXiv:2209.04162,
   https://arxiv.org/abs/2209.04162. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Fourier
public import Papers.arxiv_2209_04162.ScheduleAnalysis

import CslibFrontier.Foundations.Data.ZMod.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Circuit Primitives and Phase Estimation (Lemma 1)

This module formalizes the reusable quantum-circuit primitives and Lemma 1 of Li & Shang
(arXiv:2209.04162):

- **Unitary circuit primitives**: controlled unitary powers `ctrlPow`, Kronecker-product unitaries
  `kroneckerUnitary`, ancilla/register projections (`projAncilla`, `extractAncilla`, `projFirst`).
- **Lemma 1 (`lem:phase estimation`, `main.tex:196–205`, Cleve et al. 1998)**: explicit unitary
  `qpeUnitary A τ` over `ι × ZMod (2 ^ τ)` built from `Cslib.Quantum.qft (2 ^ τ)` and
  `ctrlPow A (2 ^ τ)`, exact action on eigenvectors (`qpeAmp τ φ`), exact preservation of
  `1`-eigenvectors, and the Jordan-inequality error bound
  `‖qpeAmp τ φ‖² ≤ π² / (2^{2τ} φ²)` (`main.tex:440`).
- **Single-step Szegedy walk QPE projection**: `qpeWalkProj` and the spectral norm identity
  `norm_sq_qpeWalkProj_nonfixed` (`main.tex:432–437`).
-/

namespace Papers.arxiv_2209_04162

open Cslib.Probability Cslib.Quantum Matrix

public section

/-! ## Unitary circuit primitives -/

section CircuitPrimitives

variable {ι κ : Type*}

/-- **Controlled unitary power** `W_ctrl = ∑_{l=0}^{N-1} A^l ⊗ |l⟩⟨l|` on `ι × ZMod N`
(`main.tex:198, 500`). -/
noncomputable def ctrlPow [Fintype ι] [DecidableEq ι] (A : Matrix.unitaryGroup ι ℂ) (N : ℕ)
    [NeZero N] : Matrix.unitaryGroup (ι × ZMod N) ℂ :=
  ⟨Matrix.of fun p q ↦ if p.2 = q.2 then ((A.1 ^ p.2.val) p.1 q.1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨x, l⟩ ⟨y, l'⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hsum : ∑ p : ι × ZMod N,
        (if l = p.2 then (A.1 ^ l.val) x p.1 else 0) *
          star (if l' = p.2 then (A.1 ^ l'.val) y p.1 else 0) =
        if l = l' then ((A.1 ^ l.val) * (A.1 ^ l.val)ᴴ) x y else 0 := by
      rw [Fintype.sum_prod_type]
      by_cases hll : l = l'
      · subst hll
        simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hterm : ∀ m : ZMod N,
            (if l = m then (A.1 ^ l.val) x z else 0) *
              star (if l = m then (A.1 ^ l.val) y z else 0) =
            if m = l then (A.1 ^ l.val) x z * star ((A.1 ^ l.val) y z) else 0 := by
          intro m
          by_cases hml : m = l
          · subst hml; simp
          · simp [hml, Ne.symm hml]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      · simp only [hll, ↓reduceIte]
        refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hlm : l = m
        · subst hlm; simp [Ne.symm hll]
        · simp [hlm]
    rw [hsum]
    by_cases hll : l = l'
    · subst hll
      have hU : (A.1 ^ l.val) * (A.1 ^ l.val)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (A ^ l.val).2
      simp only [↓reduceIte, hU, Matrix.one_apply]
      by_cases hxy : x = y <;> simp [hxy]
    · simp [hll]⟩

/-- Entry formula for `ctrlPow`. -/
theorem ctrlPow_apply [Fintype ι] [DecidableEq ι] (A : Matrix.unitaryGroup ι ℂ) (N : ℕ)
    [NeZero N] (p q : ι × ZMod N) :
    (ctrlPow A N : Matrix (ι × ZMod N) (ι × ZMod N) ℂ) p q =
      if p.2 = q.2 then ((A.1 ^ p.2.val) p.1 q.1) else 0 := by
  rfl

/-- `ctrlPow A N` acts on `|ψ⟩ ⊗ |l⟩` as `(A^l |ψ⟩) ⊗ |l⟩`. -/
theorem applyMatrix_ctrlPow_prodState_ket [Fintype ι] [DecidableEq ι]
    (A : Matrix.unitaryGroup ι ℂ) (N : ℕ) [NeZero N] (ψ : EuclideanSpace ℂ ι) (l : ZMod N) :
    applyMatrix (ctrlPow A N : Matrix (ι × ZMod N) (ι × ZMod N) ℂ) (prodState ψ (ket l)) =
      prodState (applyMatrix (A.1 ^ l.val) ψ) (ket l) := by
  ext ⟨x, m⟩
  rw [applyMatrix_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, prodState_apply,
    applyMatrix_apply, Matrix.mulVec, dotProduct, ket_apply]
  have hterm : ∀ z : ι, ∑ k : ZMod N,
      (ctrlPow A N : Matrix (ι × ZMod N) (ι × ZMod N) ℂ) (x, m) (z, k) *
        (prodState ψ (ket l)).ofLp (z, k) =
      if m = l then (A.1 ^ l.val) x z * ψ.ofLp z else 0 := by
    intro z
    have hinner : ∀ k : ZMod N,
        (ctrlPow A N : Matrix (ι × ZMod N) (ι × ZMod N) ℂ) (x, m) (z, k) *
          (prodState ψ (ket l)).ofLp (z, k) =
        if k = l then (if m = l then (A.1 ^ l.val) x z * ψ.ofLp z else 0) else 0 := by
      intro k
      rw [ctrlPow_apply, prodState_apply, ket_apply]
      by_cases hkl : k = l
      · subst hkl
        by_cases hml : m = k
        · subst hml; simp
        · simp [hml]
      · simp [hkl]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hterm]
  by_cases hml : m = l
  · subst hml; simp
  · simp [hml]

/-- `ctrlPow A N` acts on an eigenvector `|ψ⟩` (`A |ψ⟩ = μ |ψ⟩`) tensored with any `|φ⟩` by
multiplying the `l`-th amplitude of `|φ⟩` by `μ ^ l.val`. -/
theorem applyMatrix_ctrlPow_eigenvector [Fintype ι] [DecidableEq ι]
    (A : Matrix.unitaryGroup ι ℂ) (N : ℕ) [NeZero N] {ψ : EuclideanSpace ℂ ι} {μ : ℂ}
    (heig : applyMatrix (A : Matrix ι ι ℂ) ψ = μ • ψ) (φ : EuclideanSpace ℂ (ZMod N)) :
    applyMatrix (ctrlPow A N : Matrix (ι × ZMod N) (ι × ZMod N) ℂ) (prodState ψ φ) =
      prodState ψ (WithLp.toLp 2 fun l : ZMod N ↦ μ ^ l.val * φ.ofLp l) := by
  have hpow : ∀ n : ℕ, applyMatrix (A.1 ^ n) ψ = μ ^ n • ψ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', applyMatrix_mul, ih, applyMatrix_smul, heig, smul_smul, ← pow_succ]
  ext ⟨x, l⟩
  rw [applyMatrix_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, prodState_apply]
  have hinner : ∀ z : ι, ∑ m : ZMod N,
      (ctrlPow A N : Matrix (ι × ZMod N) (ι × ZMod N) ℂ) (x, l) (z, m) *
        (prodState ψ φ).ofLp (z, m) =
      (A.1 ^ l.val) x z * (ψ.ofLp z * φ.ofLp l) := by
    intro z
    have ht : ∀ m : ZMod N,
        (ctrlPow A N : Matrix (ι × ZMod N) (ι × ZMod N) ℂ) (x, l) (z, m) *
          (prodState ψ φ).ofLp (z, m) =
        if m = l then (A.1 ^ l.val) x z * (ψ.ofLp z * φ.ofLp l) else 0 := by
      intro m
      rw [ctrlPow_apply, prodState_apply]
      by_cases hml : m = l
      · subst hml; simp
      · simp [hml, Ne.symm hml]
    simp_rw [ht]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  have hfact : ∑ z : ι, (A.1 ^ l.val) x z * (ψ.ofLp z * φ.ofLp l) =
      (applyMatrix (A.1 ^ l.val) ψ).ofLp x * φ.ofLp l := by
    rw [applyMatrix_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hfact, hpow l.val]
  simp only [PiLp.smul_apply, smul_eq_mul]
  change (μ ^ l.val * ψ.ofLp x) * φ.ofLp l = ψ.ofLp x * (μ ^ l.val * φ.ofLp l)
  ring

/-- Kronecker product of two unitary matrices as an element of `Matrix.unitaryGroup (ι × κ) ℂ`. -/
noncomputable def kroneckerUnitary [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ) :
    Matrix.unitaryGroup (ι × κ) ℂ :=
  ⟨Matrix.kronecker (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ), Matrix.kronecker_mem_unitary U.2 V.2⟩

/-- Entry formula for `kroneckerUnitary`. -/
theorem kroneckerUnitary_apply [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ) (p q : ι × κ) :
    (kroneckerUnitary U V : Matrix (ι × κ) (ι × κ) ℂ) p q =
      (U : Matrix ι ι ℂ) p.1 q.1 * (V : Matrix κ κ ℂ) p.2 q.2 := by
  rfl

/-- Action of `kroneckerUnitary U V` on a product state `|ψ⟩ ⊗ |φ⟩`. -/
theorem applyMatrix_kroneckerUnitary_prodState [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ)
    (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    applyMatrix (kroneckerUnitary U V : Matrix (ι × κ) (ι × κ) ℂ) (prodState ψ φ) =
      prodState (applyMatrix (U : Matrix ι ι ℂ) ψ) (applyMatrix (V : Matrix κ κ ℂ) φ) := by
  ext ⟨i, k⟩
  rw [applyMatrix_apply, prodState_apply, applyMatrix_apply, applyMatrix_apply]
  exact congrFun (Cslib.Quantum.kronecker_mulVec_prodState (U : Matrix ι ι ℂ)
    (V : Matrix κ κ ℂ) ψ φ) (i, k)

/-- Orthogonal projection `I ⊗ |z⟩⟨z|` onto ancilla state `z : κ`. -/
noncomputable def projAncilla [DecidableEq κ] (z : κ) (Ψ : EuclideanSpace ℂ (ι × κ)) :
    EuclideanSpace ℂ (ι × κ) :=
  WithLp.toLp 2 fun p ↦ if p.2 = z then Ψ.ofLp p else 0

/-- Coordinate formula for `projAncilla`. -/
@[simp]
theorem projAncilla_apply [DecidableEq κ] (z : κ) (Ψ : EuclideanSpace ℂ (ι × κ)) (p : ι × κ) :
    (projAncilla z Ψ).ofLp p = if p.2 = z then Ψ.ofLp p else 0 := by
  rfl

/-- `projAncilla z` is a contraction: `‖projAncilla z Ψ‖ ≤ ‖Ψ‖`. -/
theorem norm_projAncilla_le [Fintype ι] [Fintype κ] [DecidableEq κ] (z : κ)
    (Ψ : EuclideanSpace ℂ (ι × κ)) :
    ‖projAncilla z Ψ‖ ≤ ‖Ψ‖ := by
  have hsq : ‖projAncilla z Ψ‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [projAncilla_apply]
    split_ifs
    · exact le_rfl
    · simp
  nlinarith [norm_nonneg (projAncilla z Ψ), norm_nonneg Ψ]

/-- Extract the slice `x ↦ Ψ(x, z)` from a bipartite state `Ψ : EuclideanSpace ℂ (ι × κ)`. -/
noncomputable def extractAncilla (z : κ) (Ψ : EuclideanSpace ℂ (ι × κ)) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun x ↦ Ψ.ofLp (x, z)

/-- Coordinate formula for `extractAncilla`. -/
@[simp]
theorem extractAncilla_apply (z : κ) (Ψ : EuclideanSpace ℂ (ι × κ)) (x : ι) :
    (extractAncilla z Ψ).ofLp x = Ψ.ofLp (x, z) := by
  rfl

/-- `extractAncilla z` is additive. -/
theorem extractAncilla_add (z : κ) (Ψ Φ : EuclideanSpace ℂ (ι × κ)) :
    extractAncilla z (Ψ + Φ) = extractAncilla z Ψ + extractAncilla z Φ := by
  ext x; simp

/-- `extractAncilla z` is homogeneous. -/
theorem extractAncilla_smul (z : κ) (c : ℂ) (Ψ : EuclideanSpace ℂ (ι × κ)) :
    extractAncilla z (c • Ψ) = c • extractAncilla z Ψ := by
  ext x; simp

/-- `extractAncilla z` commutes with finite sums. -/
theorem extractAncilla_sum {α : Type*} (s : Finset α) (z : κ)
    (f : α → EuclideanSpace ℂ (ι × κ)) :
    extractAncilla z (∑ a ∈ s, f a) = ∑ a ∈ s, extractAncilla z (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, extractAncilla_add, ih, Finset.sum_insert ha]

/-- `extractAncilla z` on a product state `|ψ⟩ ⊗ |φ⟩` yields `φ(z) • |ψ⟩`. -/
theorem extractAncilla_prodState (z : κ) (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    extractAncilla z (prodState ψ φ) = φ.ofLp z • ψ := by
  ext x
  simp [prodState_apply, mul_comm]

/-- `projAncilla z Ψ = prodState (extractAncilla z Ψ) (ket z)`. -/
theorem projAncilla_eq_prodState_extractAncilla [DecidableEq κ] (z : κ)
    (Ψ : EuclideanSpace ℂ (ι × κ)) :
    projAncilla z Ψ = prodState (extractAncilla z Ψ) (ket z) := by
  ext ⟨x, y⟩
  simp only [projAncilla_apply, prodState_apply, extractAncilla_apply, ket_apply]
  by_cases hy : y = z
  · subst hy; simp
  · simp [hy]

/-- `‖extractAncilla z Ψ‖ ≤ ‖Ψ‖`. -/
theorem norm_extractAncilla_le [Fintype ι] [Fintype κ] (z : κ)
    (Ψ : EuclideanSpace ℂ (ι × κ)) :
    ‖extractAncilla z Ψ‖ ≤ ‖Ψ‖ := by
  classical
  have heq : ‖projAncilla z Ψ‖ = ‖extractAncilla z Ψ‖ := by
    rw [projAncilla_eq_prodState_extractAncilla, norm_prodState, norm_ket, mul_one]
  rw [← heq]
  exact norm_projAncilla_le z Ψ

/-- Orthogonal projection `|g⟩⟨g|_1 ⊗ I` onto the first register being `g : ι`. -/
noncomputable def projFirst [DecidableEq ι] (g : ι) (Ψ : EuclideanSpace ℂ (ι × κ)) :
    EuclideanSpace ℂ (ι × κ) :=
  WithLp.toLp 2 fun p ↦ if p.1 = g then Ψ.ofLp p else 0

/-- Coordinate formula for `projFirst`. -/
@[simp]
theorem projFirst_apply [DecidableEq ι] (g : ι) (Ψ : EuclideanSpace ℂ (ι × κ)) (p : ι × κ) :
    (projFirst g Ψ).ofLp p = if p.1 = g then Ψ.ofLp p else 0 := by
  rfl

/-- `projFirst g` is additive. -/
theorem projFirst_add [DecidableEq ι] (g : ι) (Ψ Φ : EuclideanSpace ℂ (ι × κ)) :
    projFirst g (Ψ + Φ) = projFirst g Ψ + projFirst g Φ := by
  ext p
  simp only [PiLp.add_apply, projFirst_apply]
  split_ifs <;> simp

/-- `projFirst g` is homogeneous. -/
theorem projFirst_smul [DecidableEq ι] (g : ι) (c : ℂ) (Ψ : EuclideanSpace ℂ (ι × κ)) :
    projFirst g (c • Ψ) = c • projFirst g Ψ := by
  ext p
  simp only [PiLp.smul_apply, smul_eq_mul, projFirst_apply]
  split_ifs <;> simp

/-- `projFirst g` is a contraction: `‖projFirst g Ψ‖ ≤ ‖Ψ‖`. -/
theorem norm_projFirst_le [Fintype ι] [Fintype κ] [DecidableEq ι] (g : ι)
    (Ψ : EuclideanSpace ℂ (ι × κ)) :
    ‖projFirst g Ψ‖ ≤ ‖Ψ‖ := by
  have hsq : ‖projFirst g Ψ‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [projFirst_apply]
    split_ifs
    · exact le_rfl
    · simp
  nlinarith [norm_nonneg (projFirst g Ψ), norm_nonneg Ψ]

/-- `‖projFirst g Ψ‖^2` equals the Born-rule measurement probability of observing `g` in the
first register (`Cslib.Quantum.measureProb`). -/
theorem norm_projFirst_sq_eq_measureProb [Fintype ι] [Fintype κ] [DecidableEq ι] (g : ι)
    (Ψ : EuclideanSpace ℂ (ι × κ)) :
    ‖projFirst g Ψ‖ ^ 2 = measureProb Ψ (Finset.univ.filter fun p : ι × κ ↦ p.1 = g) := by
  rw [EuclideanSpace.norm_sq_eq, measureProb, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [projFirst_apply]
  split_ifs <;> simp

/-- `‖projFirst g (prodState ψ φ)‖ = ‖ψ.ofLp g‖ * ‖φ‖`. -/
theorem norm_projFirst_prodState [Fintype ι] [Fintype κ] [DecidableEq ι] (g : ι)
    (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    ‖projFirst g (prodState ψ φ)‖ = ‖ψ.ofLp g‖ * ‖φ‖ := by
  have heq : projFirst g (prodState ψ φ) = ψ.ofLp g • prodState (ket g) φ := by
    ext ⟨x, y⟩
    simp only [projFirst_apply, PiLp.smul_apply, smul_eq_mul, prodState_apply, ket_apply]
    by_cases hxg : x = g
    · subst hxg; simp
    · simp [hxg]
  rw [heq, norm_smul, norm_prodState, norm_ket, one_mul]

/-- Reverse triangle inequality for `projFirst`: `‖projFirst g Ψ‖ - ‖Φ‖ ≤ ‖projFirst g (Ψ + Φ)‖`.
-/
theorem norm_projFirst_sub_le [Fintype ι] [Fintype κ] [DecidableEq ι] (g : ι)
    (Ψ Φ : EuclideanSpace ℂ (ι × κ)) :
    ‖projFirst g Ψ‖ - ‖Φ‖ ≤ ‖projFirst g (Ψ + Φ)‖ := by
  have h1 : ‖projFirst g Ψ‖ ≤ ‖projFirst g (Ψ + Φ)‖ + ‖projFirst g Φ‖ := by
    have hsplit : projFirst g Ψ = projFirst g (Ψ + Φ) - projFirst g Φ := by
      rw [projFirst_add, add_sub_cancel_right]
    calc ‖projFirst g Ψ‖ = ‖projFirst g (Ψ + Φ) - projFirst g Φ‖ := by rw [hsplit]
      _ ≤ ‖projFirst g (Ψ + Φ)‖ + ‖projFirst g Φ‖ := norm_sub_le _ _
  linarith [norm_projFirst_le g Φ]

end CircuitPrimitives

/-! ## Lemma 1: Quantum phase estimation (`lem:phase estimation`, `main.tex:196–205`) -/

section PhaseEstimation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Quantum Phase Estimation unitary (`lem:phase estimation`, `main.tex:196–205`, Cleve et al.
1998)**: `U_qee(A, τ) = (I ⊗ QFT_{2^τ}†) · ctrl(A) · (I ⊗ QFT_{2^τ})` on `ι × ZMod (2 ^ τ)`. -/
noncomputable def qpeUnitary (A : Matrix.unitaryGroup ι ℂ) (τ : ℕ) :
    Matrix.unitaryGroup (ι × ZMod (2 ^ τ)) ℂ :=
  kroneckerUnitary 1 (qft (2 ^ τ))⁻¹ * ctrlPow A (2 ^ τ) * kroneckerUnitary 1 (qft (2 ^ τ))

/-- Semantic expansion of `qpeUnitary A τ` as a product of its three unitary factors. -/
theorem qpeUnitary_eq (A : Matrix.unitaryGroup ι ℂ) (τ : ℕ) :
    qpeUnitary A τ =
      kroneckerUnitary 1 (qft (2 ^ τ))⁻¹ * ctrlPow A (2 ^ τ) *
        kroneckerUnitary 1 (qft (2 ^ τ)) := by
  rfl

/-- Exact controlled-`A` call count of `qpeUnitary A τ`: `2^τ - 1 = ∑_{j=0}^{τ-1} 2^j`
(`main.tex:203`). -/
def qpeControlledCalls (τ : ℕ) : ℕ := 2 ^ τ - 1

/-- Semantic value of `qpeControlledCalls`. -/
theorem qpeControlledCalls_eq (τ : ℕ) : qpeControlledCalls τ = 2 ^ τ - 1 := by rfl

/-- Exact phase-estimation ancilla count: `τ` qubits (`main.tex:203`). -/
def qpeAncillas (τ : ℕ) : ℕ := τ

/-- Semantic value of `qpeAncillas`. -/
theorem qpeAncillas_eq (τ : ℕ) : qpeAncillas τ = τ := by rfl

/-- The `|0^τ⟩` amplitude after phase estimation on an eigenphase `φ`:
`δ(τ, φ) = (1 / 2^τ) ∑_{l=0}^{2^τ-1} e^{i φ l}` (`main.tex:419`). -/
noncomputable def qpeAmp (τ : ℕ) (φ : ℝ) : ℂ :=
  ((2 ^ τ : ℕ) : ℂ)⁻¹ * ∑ l ∈ Finset.range (2 ^ τ), Complex.exp (Complex.I * (φ : ℂ) * (l : ℂ))

/-- The post-QPE ancilla state `|ξ(φ)⟩ ∈ ℂ^{ZMod (2^τ)}` produced when `qpeUnitary A τ` acts on
an eigenvector of `A` with eigenvalue `e^{i φ}` (`main.tex:416`). -/
noncomputable def qpeEigenState (τ : ℕ) (φ : ℝ) : EuclideanSpace ℂ (ZMod (2 ^ τ)) :=
  applyMatrix (((qft (2 ^ τ))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ τ)) ℂ) :
      Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ)
    (WithLp.toLp 2 fun l : ZMod (2 ^ τ) ↦
      Complex.exp (Complex.I * (φ : ℂ) * (l.val : ℂ)) * (((Real.sqrt (2 ^ τ : ℕ))⁻¹ : ℝ) : ℂ))

/-- `qft N` maps `|0⟩` to the uniform superposition `l ↦ 1 / √N`. -/
private theorem applyMatrix_qft_ket_zero (N : ℕ) [NeZero N] :
    applyMatrix (qft N : Matrix (ZMod N) (ZMod N) ℂ) (ket (0 : ZMod N)) =
      WithLp.toLp 2 (fun _ : ZMod N ↦ (((Real.sqrt N)⁻¹ : ℝ) : ℂ)) := by
  ext l
  rw [applyMatrix_apply, Matrix.mulVec, dotProduct]
  have hterm : ∀ k : ZMod N,
      (qft N : Matrix (ZMod N) (ZMod N) ℂ) l k * (ket (0 : ZMod N)).ofLp k =
      if k = 0 then (qft N : Matrix (ZMod N) (ZMod N) ℂ) l 0 else 0 := by
    intro k
    rw [ket_apply]
    by_cases hk : k = 0 <;> simp [hk]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, qft_apply, mul_zero, AddChar.map_zero_eq_one, mul_one]

/-- **Lemma 1 (`lem:phase estimation`) — Eigenvector Action (`main.tex:415–416`)**:
If `A |ψ⟩ = e^{i φ} |ψ⟩`, then `U_qee(A, τ) (|ψ⟩ ⊗ |0^τ⟩) = |ψ⟩ ⊗ |ξ(φ)⟩`. -/
theorem qpeUnitary_apply_eigenvector (A : Matrix.unitaryGroup ι ℂ) (τ : ℕ)
    {ψ : EuclideanSpace ℂ ι} {φ : ℝ}
    (heig : applyMatrix (A : Matrix ι ι ℂ) ψ = Complex.exp (Complex.I * (φ : ℂ)) • ψ) :
    applyMatrix (qpeUnitary A τ : Matrix (ι × ZMod (2 ^ τ)) (ι × ZMod (2 ^ τ)) ℂ)
        (prodState ψ (ket (0 : ZMod (2 ^ τ)))) =
      prodState ψ (qpeEigenState τ φ) := by
  unfold qpeUnitary
  simp only [Submonoid.coe_mul, applyMatrix_mul]
  rw [applyMatrix_kroneckerUnitary_prodState, OneMemClass.coe_one, applyMatrix_one,
    applyMatrix_qft_ket_zero]
  rw [applyMatrix_ctrlPow_eigenvector A (2 ^ τ) heig]
  rw [applyMatrix_kroneckerUnitary_prodState, OneMemClass.coe_one, applyMatrix_one]
  congr 1
  unfold qpeEigenState
  congr 1
  ext l
  simp only [← Complex.exp_nat_mul]
  congr 2
  ring

/-- **Lemma 1 (`lem:phase estimation`) — Fixed-Point Preservation (`main.tex:415`)**:
If `A |ψ⟩ = |ψ⟩`, then `U_qee(A, τ) (|ψ⟩ ⊗ |0^τ⟩) = |ψ⟩ ⊗ |0^τ⟩`. -/
theorem qpeUnitary_apply_fixed (A : Matrix.unitaryGroup ι ℂ) (τ : ℕ)
    {ψ : EuclideanSpace ℂ ι} (hfix : applyMatrix (A : Matrix ι ι ℂ) ψ = ψ) :
    applyMatrix (qpeUnitary A τ : Matrix (ι × ZMod (2 ^ τ)) (ι × ZMod (2 ^ τ)) ℂ)
        (prodState ψ (ket (0 : ZMod (2 ^ τ)))) =
      prodState ψ (ket (0 : ZMod (2 ^ τ))) := by
  have heig : applyMatrix (A : Matrix ι ι ℂ) ψ = Complex.exp (Complex.I * (0 : ℝ)) • ψ := by
    simpa using hfix
  rw [qpeUnitary_apply_eigenvector A τ heig]
  congr 1
  unfold qpeEigenState
  have hv : (WithLp.toLp 2 fun l : ZMod (2 ^ τ) ↦
      Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (l.val : ℂ)) *
        (((Real.sqrt (2 ^ τ : ℕ))⁻¹ : ℝ) : ℂ)) =
      applyMatrix (qft (2 ^ τ) : Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ)
        (ket (0 : ZMod (2 ^ τ))) := by
    rw [applyMatrix_qft_ket_zero]
    ext l
    simp
  rw [hv, ← applyMatrix_mul]
  have hinv : (((qft (2 ^ τ))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ τ)) ℂ) :
      Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) *
      (qft (2 ^ τ) : Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) = 1 := by
    have h := inv_mul_cancel (qft (2 ^ τ))
    exact congrArg Subtype.val h
  rw [hinv, applyMatrix_one]

/-- Exact `|0^τ⟩` amplitude of `qpeEigenState τ φ` (`main.tex:419`):
`⟨0^τ | ξ(φ)⟩ = (1 / 2^τ) ∑_{l=0}^{2^τ-1} e^{i φ l}`. -/
theorem qpeEigenState_zero_apply (τ : ℕ) (φ : ℝ) :
    (qpeEigenState τ φ).ofLp (0 : ZMod (2 ^ τ)) = qpeAmp τ φ := by
  unfold qpeEigenState qpeAmp
  rw [applyMatrix_apply, Matrix.mulVec, dotProduct]
  have hrow : ∀ l : ZMod (2 ^ τ),
      ((((qft (2 ^ τ))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ τ)) ℂ) :
        Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) 0 l) =
      (((Real.sqrt (2 ^ τ : ℕ))⁻¹ : ℝ) : ℂ) := by
    intro l
    have hinv : (((qft (2 ^ τ))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ τ)) ℂ) :
        Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) =
        star (qft (2 ^ τ) : Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) := rfl
    rw [hinv, Matrix.star_apply, qft_apply, mul_zero, AddChar.map_zero_eq_one, mul_one,
      Complex.star_def, Complex.conj_ofReal]
  have hterm : ∀ l : ZMod (2 ^ τ),
      ((((qft (2 ^ τ))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ τ)) ℂ) :
        Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) 0 l) *
        (Complex.exp (Complex.I * (φ : ℂ) * (l.val : ℂ)) *
          (((Real.sqrt (2 ^ τ : ℕ))⁻¹ : ℝ) : ℂ)) =
      ((2 ^ τ : ℕ) : ℂ)⁻¹ * Complex.exp (Complex.I * (φ : ℂ) * (l.val : ℂ)) := by
    intro l
    rw [hrow l]
    calc (((Real.sqrt (2 ^ τ : ℕ))⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (φ : ℂ) * (l.val : ℂ)) *
            (((Real.sqrt (2 ^ τ : ℕ))⁻¹ : ℝ) : ℂ))
        = ((((Real.sqrt (2 ^ τ : ℕ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ τ : ℕ))⁻¹ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (φ : ℂ) * (l.val : ℂ)) := by ring
      _ = ((2 ^ τ : ℕ) : ℂ)⁻¹ * Complex.exp (Complex.I * (φ : ℂ) * (l.val : ℂ)) := by
            rw [Cslib.Quantum.sqrt_inv_mul_sqrt_inv]
  change ∑ l : ZMod (2 ^ τ), _ = _
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun l _ ↦ l.val) (fun l _ ↦ Finset.mem_range.mpr l.val_lt)
    (fun a _ b _ hab ↦ ZMod.val_injective (2 ^ τ) hab)
    (fun n hn ↦ ⟨(n : ZMod (2 ^ τ)), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
    (fun _ _ ↦ rfl)

/-- Symmetry `‖qpeAmp τ (-φ)‖ = ‖qpeAmp τ φ‖` (`δ_k = |δ_k^+| = |δ_k^-|`, `main.tex:439`). -/
theorem norm_qpeAmp_neg (τ : ℕ) (φ : ℝ) :
    ‖qpeAmp τ (-φ)‖ = ‖qpeAmp τ φ‖ := by
  have hconj : qpeAmp τ (-φ) = (starRingEnd ℂ) (qpeAmp τ φ) := by
    unfold qpeAmp
    rw [map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
    congr 1
    push_cast
    ring
  rw [hconj, Complex.norm_conj]

/-- **Jordan-inequality phase estimation tail bound (`main.tex:440`)**:
For any `φ ∈ ℝ` with `0 < |φ| ≤ π`, `‖qpeAmp τ φ‖² ≤ π² / (2^{2τ} φ²)`. -/
theorem norm_qpeAmp_sq_le (τ : ℕ) {φ : ℝ} (hφ0 : 0 < |φ|) (hφpi : |φ| ≤ Real.pi) :
    ‖qpeAmp τ φ‖ ^ 2 ≤ Real.pi ^ 2 / (((2 ^ τ : ℕ) : ℝ) ^ 2 * φ ^ 2) := by
  have hnorm_le : ‖qpeAmp τ φ‖ ≤ Real.pi / (((2 ^ τ : ℕ) : ℝ) * |φ|) := by
    unfold qpeAmp
    set z : ℂ := Complex.exp (Complex.I * (φ : ℂ))
    have hpow_eq : ∀ l : ℕ, Complex.exp (Complex.I * (φ : ℂ) * (l : ℂ)) = z ^ l := by
      intro l
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [hpow_eq]
    have hhalf_pos : 0 < |φ| / 2 := half_pos hφ0
    have hhalf_le : |φ| / 2 ≤ Real.pi / 2 := by linarith
    have hjordan : |φ| / Real.pi ≤ Real.sin (|φ| / 2) := by
      have h := Real.mul_le_sin hhalf_pos.le hhalf_le
      have : 2 / Real.pi * (|φ| / 2) = |φ| / Real.pi := by field_simp [Real.pi_pos.ne']
      linarith
    have hsin_pos : 0 < Real.sin (|φ| / 2) :=
      lt_of_lt_of_le (div_pos hφ0 Real.pi_pos) hjordan
    have hnorm_sub : ‖z - 1‖ = 2 * Real.sin (|φ| / 2) := by
      have hfactor : z - 1 = Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
          ((2 : ℂ) * Complex.I * (Real.sin (φ / 2) : ℂ)) := by
        dsimp [z]
        rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I,
          mul_comm Complex.I ((φ / 2 : ℝ) : ℂ), Complex.exp_mul_I]
        have hcos2 : Complex.cos (φ : ℂ) = 1 - 2 * Complex.sin ((φ / 2 : ℝ) : ℂ) ^ 2 := by
          have hr : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
            have h := Real.cos_two_mul (φ / 2)
            have h2 : 2 * (φ / 2) = φ := by ring
            rw [h2] at h
            linarith [Real.sin_sq_add_cos_sq (φ / 2)]
          exact_mod_cast hr
        have hsin2 : Complex.sin (φ : ℂ) =
            2 * Complex.sin ((φ / 2 : ℝ) : ℂ) * Complex.cos ((φ / 2 : ℝ) : ℂ) := by
          have hr : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
            have h := Real.sin_two_mul (φ / 2)
            have h2 : 2 * (φ / 2) = φ := by ring
            rwa [h2] at h
          exact_mod_cast hr
        rw [hcos2, hsin2, Complex.ofReal_sin]
        have hI2 : Complex.I ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
        ring_nf
        rw [hI2]
        ring
      rw [hfactor, norm_mul, norm_mul, norm_mul]
      have hexp1 : ‖Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (φ / 2)
      rw [hexp1, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      congr 1
      rcases le_or_gt 0 φ with hφ_nn | hφ_neg
      · have hs : 0 < Real.sin (φ / 2) := by rwa [abs_of_nonneg hφ_nn] at hsin_pos
        rw [abs_of_nonneg hφ_nn, abs_of_nonneg hs.le]
      · rw [abs_of_neg hφ_neg, neg_div, Real.sin_neg] at hsin_pos ⊢
        rw [abs_of_neg (by linarith)]
    have hz_ne : z ≠ 1 := by
      intro hz1
      rw [hz1, sub_self, norm_zero] at hnorm_sub
      linarith
    rw [geom_sum_eq hz_ne, norm_mul, norm_inv, Complex.norm_natCast, norm_div, hnorm_sub]
    have hnum : ‖z ^ (2 ^ τ) - 1‖ ≤ 2 := by
      have hz_norm : ‖z‖ = 1 := by
        dsimp [z]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
      calc ‖z ^ (2 ^ τ) - 1‖ ≤ ‖z ^ (2 ^ τ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ ^ (2 ^ τ) + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [hz_norm, one_pow]; norm_num
    have hdiv_le : ‖z ^ (2 ^ τ) - 1‖ / (2 * Real.sin (|φ| / 2)) ≤ Real.pi / |φ| := by
      calc ‖z ^ (2 ^ τ) - 1‖ / (2 * Real.sin (|φ| / 2))
          ≤ 2 / (2 * Real.sin (|φ| / 2)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (Real.sin (|φ| / 2))⁻¹ := by
            field_simp [hsin_pos.ne']
        _ ≤ (|φ| / Real.pi)⁻¹ :=
            inv_anti₀ (div_pos hφ0 Real.pi_pos) hjordan
        _ = Real.pi / |φ| := inv_div |φ| Real.pi
    calc (((2 ^ τ : ℕ) : ℝ)⁻¹) * (‖z ^ (2 ^ τ) - 1‖ / (2 * Real.sin (|φ| / 2)))
        ≤ (((2 ^ τ : ℕ) : ℝ)⁻¹) * (Real.pi / |φ|) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = Real.pi / (((2 ^ τ : ℕ) : ℝ) * |φ|) := by
          rw [inv_mul_eq_div, div_div, mul_comm]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [div_pow, mul_pow, sq_abs] at hsq
  exact hsq

end PhaseEstimation

/-! ## Single-step QPE projection on a Szegedy walk (`main.tex:413–455`) -/

section WalkQPEProjection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-step projected QPE operator on `V × V`:
`Ψ ↦ extractAncilla 0 (qpeUnitary W τ (Ψ ⊗ |0^τ⟩))`, matching
`Π_{0^τ} U_qee(W, τ) (Ψ ⊗ |0^τ⟩) = (qpeWalkProj W τ Ψ) ⊗ |0^τ⟩`. -/
noncomputable def qpeWalkProj (W : Matrix.unitaryGroup (V × V) ℂ) (τ : ℕ)
    (Ψ : EuclideanSpace ℂ (V × V)) : EuclideanSpace ℂ (V × V) :=
  extractAncilla (0 : ZMod (2 ^ τ))
    (applyMatrix (qpeUnitary W τ : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
      (prodState Ψ (ket (0 : ZMod (2 ^ τ)))))

/-- Coordinate expansion of `qpeWalkProj`. -/
theorem qpeWalkProj_apply (W : Matrix.unitaryGroup (V × V) ℂ) (τ : ℕ)
    (Ψ : EuclideanSpace ℂ (V × V)) (x : V × V) :
    (qpeWalkProj W τ Ψ).ofLp x =
      (applyMatrix (qpeUnitary W τ : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
        (prodState Ψ (ket (0 : ZMod (2 ^ τ))))).ofLp (x, 0) := by
  rfl

/-- `qpeWalkProj W τ` is additive. -/
theorem qpeWalkProj_add (W : Matrix.unitaryGroup (V × V) ℂ) (τ : ℕ)
    (Ψ Φ : EuclideanSpace ℂ (V × V)) :
    qpeWalkProj W τ (Ψ + Φ) = qpeWalkProj W τ Ψ + qpeWalkProj W τ Φ := by
  unfold qpeWalkProj
  rw [prodState_add_left, applyMatrix_add, extractAncilla_add]

/-- `qpeWalkProj W τ` is homogeneous. -/
theorem qpeWalkProj_smul (W : Matrix.unitaryGroup (V × V) ℂ) (τ : ℕ)
    (c : ℂ) (Ψ : EuclideanSpace ℂ (V × V)) :
    qpeWalkProj W τ (c • Ψ) = c • qpeWalkProj W τ Ψ := by
  unfold qpeWalkProj
  rw [prodState_smul_left, applyMatrix_smul, extractAncilla_smul]

/-- `qpeWalkProj W τ` commutes with finite sums. -/
theorem qpeWalkProj_sum {α : Type*} (s : Finset α) (W : Matrix.unitaryGroup (V × V) ℂ) (τ : ℕ)
    (f : α → EuclideanSpace ℂ (V × V)) :
    qpeWalkProj W τ (∑ a ∈ s, f a) = ∑ a ∈ s, qpeWalkProj W τ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold qpeWalkProj
    have h0 : prodState (0 : EuclideanSpace ℂ (V × V)) (ket (0 : ZMod (2 ^ τ))) = 0 := by
      ext p; simp [prodState_apply]
    rw [Finset.sum_empty, h0, applyMatrix_zero]
    ext p; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, qpeWalkProj_add, ih, Finset.sum_insert ha]

/-- `qpeWalkProj W τ` is a contraction: `‖qpeWalkProj W τ Ψ‖ ≤ ‖Ψ‖`. -/
theorem norm_qpeWalkProj_le (W : Matrix.unitaryGroup (V × V) ℂ) (τ : ℕ)
    (Ψ : EuclideanSpace ℂ (V × V)) :
    ‖qpeWalkProj W τ Ψ‖ ≤ ‖Ψ‖ := by
  unfold qpeWalkProj
  calc ‖extractAncilla (0 : ZMod (2 ^ τ))
          (applyMatrix (qpeUnitary W τ : Matrix ((V × V) × ZMod (2 ^ τ)) _ ℂ)
            (prodState Ψ (ket (0 : ZMod (2 ^ τ)))))‖
      ≤ ‖applyMatrix (qpeUnitary W τ : Matrix ((V × V) × ZMod (2 ^ τ)) _ ℂ)
          (prodState Ψ (ket (0 : ZMod (2 ^ τ))))‖ :=
        norm_extractAncilla_le _ _
    _ = ‖prodState Ψ (ket (0 : ZMod (2 ^ τ)))‖ := norm_applyMatrix_unitary _ _
    _ = ‖Ψ‖ := by rw [norm_prodState, norm_ket, mul_one]

/-- `qpeWalkProj (walkOperator P v₀) τ` fixes `|π⟩ ⊗ |v₀⟩` (`main.tex:415`). -/
theorem qpeWalkProj_quantumStationary {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π)
    (v₀ : V) (τ : ℕ) :
    qpeWalkProj (walkOperator P v₀) τ (prodState (quantumStationary π) (ket v₀)) =
      prodState (quantumStationary π) (ket v₀) := by
  unfold qpeWalkProj
  rw [qpeUnitary_apply_fixed (walkOperator P v₀) τ (walkOperator_quantumStationary hrev v₀),
    extractAncilla_prodState, ket_apply]
  simp only [↓reduceIte, one_smul]

/-- **QPE Spectral Norm Identity (`main.tex:432–437`)**:
For any reversible PSD chain `P` with strictly positive stationary distribution `π`, coefficients
`c : V → ℂ` supported on `{k | λ_k < 1}`, and any `τ : ℕ`,
`‖qpeWalkProj (walkOperator P v₀) τ (∑_{λ_k < 1} c_k |v_k⟩|v₀⟩)‖² = ∑_{λ_k < 1} ‖c_k‖² ‖δ_k‖²`. -/
theorem norm_sq_qpeWalkProj_nonfixed {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π)
    (hpos : ∀ x : V, 0 < (π x).toReal) (hpsd : IsPositiveSemidefinite P π)
    (v₀ : V) (τ : ℕ) (c : V → ℂ) :
    ‖qpeWalkProj (walkOperator P v₀) τ
        (∑ k ∈ Finset.univ.filter (fun k : V ↦ discEigenvalue P k < 1),
          c k • prodState (discEigenvector P k) (ket v₀))‖ ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : V ↦ discEigenvalue P k < 1),
        ‖c k‖ ^ 2 * ‖qpeAmp τ (discEigenphase P k)‖ ^ 2 := by
  set S := Finset.univ.filter (fun k : V ↦ discEigenvalue P k < 1)
  have habs : ∀ k ∈ S, |discEigenvalue P k| < 1 := by
    intro k hk
    have hlt : discEigenvalue P k < 1 := (Finset.mem_filter.mp hk).2
    have hnn : 0 ≤ discEigenvalue P k := discEigenvalue_nonneg hrev hpos hpsd k
    rwa [abs_of_nonneg hnn]
  have hterm : ∀ k ∈ S,
      qpeWalkProj (walkOperator P v₀) τ (c k • prodState (discEigenvector P k) (ket v₀)) =
        (c k * ((Real.sqrt 2 : ℂ)⁻¹) * qpeAmp τ (discEigenphase P k)) •
            walkEigenvectorPlus P v₀ k +
          (c k * ((Real.sqrt 2 : ℂ)⁻¹) * qpeAmp τ (-discEigenphase P k)) •
            walkEigenvectorMinus P v₀ k := by
    intro k hk
    rw [qpeWalkProj_smul, prodState_discEigenvector_eq_plus_add_minus, qpeWalkProj_smul,
      qpeWalkProj_add]
    have hplus : qpeWalkProj (walkOperator P v₀) τ (walkEigenvectorPlus P v₀ k) =
        qpeAmp τ (discEigenphase P k) • walkEigenvectorPlus P v₀ k := by
      unfold qpeWalkProj
      rw [qpeUnitary_apply_eigenvector (walkOperator P v₀) τ
        (walkOperator_eigenvectorPlus P v₀ k (habs k hk)),
        extractAncilla_prodState, qpeEigenState_zero_apply]
    have hminus : qpeWalkProj (walkOperator P v₀) τ (walkEigenvectorMinus P v₀ k) =
        qpeAmp τ (-discEigenphase P k) • walkEigenvectorMinus P v₀ k := by
      unfold qpeWalkProj
      have heigM : applyMatrix (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ)
          (walkEigenvectorMinus P v₀ k) =
          Complex.exp (Complex.I * ((-discEigenphase P k : ℝ) : ℂ)) •
            walkEigenvectorMinus P v₀ k := by
        convert walkOperator_eigenvectorMinus P v₀ k (habs k hk) using 3
        push_cast; ring
      rw [qpeUnitary_apply_eigenvector (walkOperator P v₀) τ heigM,
        extractAncilla_prodState, qpeEigenState_zero_apply]
    rw [hplus, hminus, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  rw [qpeWalkProj_sum, Finset.sum_congr rfl hterm]
  set a : V → ℂ := fun k ↦ c k * ((Real.sqrt 2 : ℂ)⁻¹) * qpeAmp τ (discEigenphase P k)
  set b : V → ℂ := fun k ↦ c k * ((Real.sqrt 2 : ℂ)⁻¹) * qpeAmp τ (-discEigenphase P k)
  set Ψ := ∑ k ∈ S, (a k • walkEigenvectorPlus P v₀ k + b k • walkEigenvectorMinus P v₀ k)
  have hinner : inner ℂ Ψ Ψ =
      ((∑ k ∈ S, ‖c k‖ ^ 2 * ‖qpeAmp τ (discEigenphase P k)‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [Ψ]
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [inner_sum]
    have hcross : ∀ k ∈ S,
        inner ℂ (a j • walkEigenvectorPlus P v₀ j + b j • walkEigenvectorMinus P v₀ j)
          (a k • walkEigenvectorPlus P v₀ k + b k • walkEigenvectorMinus P v₀ k) =
        if j = k then ((‖a j‖ ^ 2 + ‖b j‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro k hk
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_walkEigenvectorPlus_plus P v₀ j k (habs j hj),
        inner_walkEigenvectorMinus_minus P v₀ j k (habs j hj),
        inner_walkEigenvectorPlus_minus P v₀ j k (habs j hj)]
      have hmp : inner ℂ (walkEigenvectorMinus P v₀ j) (walkEigenvectorPlus P v₀ k) = 0 := by
        rw [← inner_conj_symm, inner_walkEigenvectorPlus_minus P v₀ k j (habs k hk), map_zero]
      rw [hmp]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
        rw [mul_comm ((starRingEnd ℂ) (a j)) (a j), Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm ((starRingEnd ℂ) (b j)) (b j), Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_add]
      · simp [hjk]
    rw [Finset.sum_congr rfl hcross, Finset.sum_ite_eq]
    simp only [hj, ↓reduceIte]
    congr 1
    dsimp [a, b]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), norm_qpeAmp_neg]
    ring_nf
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [inner_self_eq_norm_sq_to_K] at hinner
  have hinner' : ((‖Ψ‖ ^ 2 : ℝ) : ℂ) =
      ((∑ k ∈ S, ‖c k‖ ^ 2 * ‖qpeAmp τ (discEigenphase P k)‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_pow] using hinner
  exact Complex.ofReal_inj.mp hinner'

/-- Explicit matrix entry of `walkOperator P v₀ = V(P)† S V(P) R_{v₀}` in terms of the
row Householder reflections. -/
theorem walkOperator_apply_eq (P : MarkovChain V) (v₀ a b c d : V) :
    (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ) (a, b) (c, d) =
      ((householderRealMatrix (fun z ↦ Real.sqrt (P a z).toReal) v₀ c b *
          householderRealMatrix (fun z ↦ Real.sqrt (P c z).toReal) v₀ a d *
          (if d = v₀ then (1 : ℝ) else -1) : ℝ) : ℂ) := by
  rw [walkOperator_eq_prod]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    walkPrepare_entry, swapUnitary_entry, reflectInit_entry, Complex.star_def,
    apply_ite (starRingEnd ℂ), map_zero, Complex.conj_ofReal]
  have hinner : ∀ x' y' : V,
      (∑ x'' : V, ∑ y'' : V,
        (if x'' = a then
          (householderRealMatrix (fun z ↦ Real.sqrt (P x'' z).toReal) v₀ y'' b : ℂ) else 0) *
        (if x'' = y' ∧ y'' = x' then (1 : ℂ) else 0)) =
      if y' = a then
        (householderRealMatrix (fun z ↦ Real.sqrt (P a z).toReal) v₀ x' b : ℂ)
      else 0 := by
    intro x' y'
    have hx'' : ∀ x'' : V,
        (∑ y'' : V,
          (if x'' = a then
            (householderRealMatrix (fun z ↦ Real.sqrt (P x'' z).toReal) v₀ y'' b : ℂ) else 0) *
          (if x'' = y' ∧ y'' = x' then (1 : ℂ) else 0)) =
        if x'' = a then
          (if y' = a then
            (householderRealMatrix (fun z ↦ Real.sqrt (P a z).toReal) v₀ x' b : ℂ) else 0)
        else 0 := by
      intro x''
      by_cases hxa : x'' = a
      · subst hxa
        simp only [↓reduceIte]
        by_cases hya : y' = x''
        · subst hya
          simp only [true_and, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ]
        · simp [hya, Ne.symm hya]
      · simp [hxa]
    simp_rw [hx'']
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  have hmid : ∀ x y : V,
      (∑ x' : V, ∑ y' : V,
        (if y' = a then
          (householderRealMatrix (fun z ↦ Real.sqrt (P a z).toReal) v₀ x' b : ℂ) else 0) *
        (if x' = x then
          (householderRealMatrix (fun z ↦ Real.sqrt (P x' z).toReal) v₀ y' y : ℂ) else 0)) =
      (householderRealMatrix (fun z ↦ Real.sqrt (P a z).toReal) v₀ x b : ℂ) *
        (householderRealMatrix (fun z ↦ Real.sqrt (P x z).toReal) v₀ a y : ℂ) := by
    intro x y
    have hx' : ∀ x' : V,
        (∑ y' : V,
          (if y' = a then
            (householderRealMatrix (fun z ↦ Real.sqrt (P a z).toReal) v₀ x' b : ℂ) else 0) *
          (if x' = x then
            (householderRealMatrix (fun z ↦ Real.sqrt (P x' z).toReal) v₀ y' y : ℂ) else 0)) =
        if x' = x then
          (householderRealMatrix (fun z ↦ Real.sqrt (P a z).toReal) v₀ x b : ℂ) *
            (householderRealMatrix (fun z ↦ Real.sqrt (P x z).toReal) v₀ a y : ℂ)
        else 0 := by
      intro x'
      by_cases hxx : x' = x
      · subst hxx
        simp only [↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
      · simp [hxx]
    simp_rw [hx']
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hmid]
  have hout : ∀ x : V,
      (∑ y : V,
        (householderRealMatrix (fun z ↦ Real.sqrt (P a z).toReal) v₀ x b : ℂ) *
          (householderRealMatrix (fun z ↦ Real.sqrt (P x z).toReal) v₀ a y : ℂ) *
        if (x, y) = (c, d) then (if y = v₀ then (1 : ℂ) else -1) else 0) =
      if x = c then
        (householderRealMatrix (fun z ↦ Real.sqrt (P a z).toReal) v₀ c b : ℂ) *
          (householderRealMatrix (fun z ↦ Real.sqrt (P c z).toReal) v₀ a d : ℂ) *
          (if d = v₀ then (1 : ℂ) else -1)
      else 0 := by
    intro x
    by_cases hxc : x = c
    · subst hxc
      simp only [Prod.mk.injEq, true_and, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    · simp only [Prod.mk.injEq, hxc, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hout]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  split_ifs <;> push_cast <;> ring

end WalkQPEProjection

end

end Papers.arxiv_2209_04162
