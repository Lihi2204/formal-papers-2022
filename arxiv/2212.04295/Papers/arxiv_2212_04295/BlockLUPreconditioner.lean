module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siobhán Correnty, Elias Jarlebring, Daniel
   B. Szyld, "Preconditioned Chebyshev BiCG for parameterized linear systems", arXiv:2212.04295v3,
   https://arxiv.org/abs/2212.04295. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2212_04295.ChebyshevLinearization

/-!
# Block LU Preconditioner for the Chebyshev Companion Pencil

Section 4 of Correnty, Jarlebring, and Szyld (*Preconditioned Chebyshev BiCG for parameterized
linear systems*, `arXiv:2212.04295v3`): cyclic permutation $\Pi$, permuted pencil $(K - \sigma
M)\Pi$,
block LU decomposition $L_\sigma U_\sigma = (K - \sigma M)\Pi$, explicit inverses $L_\sigma^{-1}$
and $U_\sigma^{-1}$, shift-and-invert preconditioner factorizations for $(K - \sigma M)^{-1}$ and
$(K - \sigma M)^{-T}$, and forward/backward block-substitution solves.

## Main declarations

- `chebyshevU`: rescaled Chebyshev polynomials of the second kind $U_m(\sigma / a)$.
- `blockCyclicPermBlocks`, `blockCyclicPerm`: permutation $\Pi$, orthogonality, and vector actions.
- `blockLBlocks`, `blockL`, `blockUBlocks`, `blockU`, `companionPencil_mul_blockCyclicPerm_eq`,
  `blockL_mul_blockU`: block LU factorization $L_\sigma U_\sigma = (K - \sigma M)\Pi$ ($d \ge 2$).
- `blockUInvBlocks`, `blockUInv`, `blockLInvBlocks`, `blockLInv`, `isUnit_blockU`,
  `isUnit_blockL_iff_isUnit_chebMatrixPoly`, `companionPencil_inv_mulVec`,
  `companionPencil_inv_transpose_mulVec`: explicit inverses and preconditioner factorizations.
- `blockLForwardSolve`, `blockLTransposeBackwardSolve`: recursive forward/backward block solves.
- `exists_wrong_lastRow_permutation_fin_three`, `exists_wrong_lastRow_permutation_fin_four`,
  `exists_nondegenerate_blockLU_preconditioner_witness`: counterexamples and real witness.

## Source correspondence

- `submission3_black.tex` (`arXiv:2212.04295v3`), Section 4:
  Equation (4.3), block LU factorization $L_\sigma U_\sigma = (K - \sigma M)\Pi$, explicit
  inverses and solves, Equation (4.4), and Equation (4.5).

## Formalization notes

- In `submission3_black.tex` (Section 4, Equation (4.3) and the display for $L_\sigma$), the
  $(d-1, d-3)$ block entry is printed as `(-P_d + P_{d+2})`, whereas shifting column $d-2$ of
  $K - \sigma M$ one block left produces `(-P_d + P_{d-2})`. Formalized using `-P_d + P_{d-2}`,
  with counterexamples `exists_wrong_lastRow_permutation_fin_three` and
  `exists_wrong_lastRow_permutation_fin_four`.
-/

@[expose] public section
open scoped Matrix
namespace Papers.arxiv_2212_04295

section ChebyshevU
variable {K : Type*} [Field K]

/-- Degree-`m` Chebyshev polynomial of the second kind rescaled to `[-a, a]`, $U_m(\sigma/a)$. -/
noncomputable def chebyshevU (a : K) (m : ℕ) (σ : K) : K :=
  (Polynomial.Chebyshev.U K (m : ℤ)).eval (σ / a)

/-- Definitional expansion of `chebyshevU`. -/
theorem chebyshevU_def (a : K) (m : ℕ) (σ : K) :
    chebyshevU a m σ = (Polynomial.Chebyshev.U K (m : ℤ)).eval (σ / a) := rfl

/-- Zero-th rescaled Chebyshev polynomial of the second kind evaluates to `1`. -/
@[simp, grind =] theorem chebyshevU_zero (a σ : K) :
    chebyshevU a 0 σ = 1 := by simp [chebyshevU_def]

/-- First rescaled Chebyshev polynomial of the second kind evaluates to `2 * σ / a`. -/
@[simp, grind =] theorem chebyshevU_one (a σ : K) : chebyshevU a 1 σ = 2 * σ / a := by
  simp only [chebyshevU_def, Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]; ring

/-- Three-term recurrence for `chebyshevU` at step `m + 2`. -/
theorem chebyshevU_succ_succ (a : K) (m : ℕ) (σ : K) :
    chebyshevU a (m + 2) σ = (2 * σ / a) * chebyshevU a (m + 1) σ - chebyshevU a m σ := by
  rw [chebyshevU_def, chebyshevU_def, chebyshevU_def, show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by omega,
    Polynomial.Chebyshev.U_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega]; ring

end ChebyshevU

section PrivateHelpers

private lemma comp_mul_comp {K : Type*} [CommRing K] {d n : ℕ}
    (A B : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K)) :
    Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K A * Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n)
      K B = Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K (A * B) :=
  ((Matrix.compRingEquiv (Fin d) (Fin n) K).map_mul A B).symm
private lemma comp_one_eq {K : Type*} [CommRing K] {d n : ℕ} :
    Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K 1 = 1 := Matrix.comp_one
private lemma comp_mulVec_block {K : Type*} [CommRing K] {d n : ℕ}
    (A : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K)) (x : Fin d × Fin n → K) (i : Fin d)
    (r : Fin n) : (Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K A *ᵥ x) (i, r) =
      ∑ j : Fin d, (A i j *ᵥ fun s ↦ x (j, s)) r := by
  simp only [Matrix.mulVec, dotProduct, Matrix.comp_apply, Fintype.sum_prod_type]
private lemma comp_transpose_mulVec_block {K : Type*} [CommRing K] {d n : ℕ}
    (A : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K)) (x : Fin d × Fin n → K) (i : Fin d)
    (r : Fin n) : ((Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K A)ᵀ *ᵥ x) (i, r) =
      ∑ j : Fin d, ((A j i)ᵀ *ᵥ fun s ↦ x (j, s)) r := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.comp_apply,
    Fintype.sum_prod_type]
private lemma mulVec_eq_mul_col {K : Type*} [CommRing K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (r : Fin n) : (M *ᵥ v) r = (M * Matrix.of fun s (_ : Fin n) ↦ v s) r r := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
private lemma transpose_mulVec_eq_row_mul {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (w : Fin n → K) (r : Fin n) :
    (Mᵀ *ᵥ w) r = (Matrix.of (fun (_ : Fin n) s ↦ w s) * M) r r := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
private lemma sum_finset_eq_add_two {α ι : Type*} [AddCommMonoid α] (s : Finset ι) {i₀ i₁ : ι}
    (h0 : i₀ ∈ s) (h1 : i₁ ∈ s) (hne : i₀ ≠ i₁) (f : ι → α)
    (hz : ∀ k ∈ s, k ≠ i₀ → k ≠ i₁ → f k = 0) : ∑ k ∈ s, f k = f i₀ + f i₁ := by
  classical
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
    ⟨hne.symm, h1⟩), Finset.sum_eq_zero (fun k hk ↦ hz k (Finset.mem_erase.mp
      (Finset.mem_erase.mp hk).2).2 (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1), add_zero]
private lemma sum_finset_tridiag {α ι : Type*} [AddCommMonoid α] (s : Finset ι) {p₁ p₂ : Prop}
    [Decidable p₁] [Decidable p₂] (h21 : p₂ → p₁) {j₀ j₁ j₂ : ι} (h0 : j₀ ∈ s)
    (h1 : p₁ → j₁ ∈ s ∧ j₀ ≠ j₁) (h2 : p₂ → j₂ ∈ s ∧ j₀ ≠ j₂ ∧ j₁ ≠ j₂) (f : ι → α)
    (hz : ∀ k ∈ s, k ≠ j₀ → (p₁ → k ≠ j₁) → (p₂ → k ≠ j₂) → f k = 0) :
    ∑ k ∈ s, f k = f j₀ + (if p₁ then f j₁ else 0) + (if p₂ then f j₂ else 0) := by
  classical
  by_cases hp1 : p₁ <;> by_cases hp2 : p₂
  · obtain ⟨hj1, h01⟩ := h1 hp1; obtain ⟨hj2, h02, h12⟩ := h2 hp2; simp only [hp1, hp2, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
      ⟨h01.symm, hj1⟩), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm,
      Finset.mem_erase.mpr ⟨h02.symm, hj2⟩⟩), Finset.sum_eq_zero (fun k hk ↦ hz k
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).2
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
      (fun _ ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1)
      (fun _ ↦ (Finset.mem_erase.mp hk).1)), add_zero, add_assoc]
  · obtain ⟨hj1, h01⟩ := h1 hp1; simp only [hp1, hp2, ↓reduceIte, add_zero]
    exact sum_finset_eq_add_two s h0 hj1 h01 f fun k hk h₀ h₁ ↦
      hz k hk h₀ (fun _ ↦ h₁) (absurd · hp2)
  · exact absurd (h21 hp2) hp1
  · simp only [hp1, hp2, ↓reduceIte, add_zero]
    exact Finset.sum_eq_single_of_mem j₀ h0 fun k hk h₀ ↦ hz k hk h₀ (absurd · hp1) (absurd · hp2)
private lemma sum_ite_eq_single_fin {α : Type*} [AddCommMonoid α] {d : ℕ} (k₀ : Fin d)
    (P : Fin d → Prop) [DecidablePred P] (f : Fin d → α) (hP : ∀ k, P k ↔ k = k₀) :
    (∑ k : Fin d, if P k then f k else 0) = f k₀ :=
  (Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [show ¬ P k from fun h ↦ hk ((hP k).mp h)])
    (fun hm ↦ False.elim (hm (Finset.mem_univ k₀)))).trans (by simp [(hP k₀).mpr rfl])
private lemma det_comp_of_isLowerTriangular {K : Type*} [CommRing K] {d n : ℕ}
    (A : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K)) (hBT : A.IsLowerTriangular) :
    (Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K A).det = ∏ i : Fin d, (A i i).det := by
  let b : Fin d × Fin n → (Fin d)ᵒᵈ := fun p ↦ OrderDual.toDual p.1
  rw [(hBT.comp : (Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K A).BlockTriangular b).det_fintype,
    ← Equiv.prod_comp OrderDual.toDual]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  let eqv : Fin n ≃ { p : Fin d × Fin n // b p = OrderDual.toDual i } := ⟨fun r ↦ ⟨(i, r), rfl⟩,
    fun p ↦ p.1.2, fun _ ↦ rfl, fun p ↦ Subtype.ext (Prod.ext (OrderDual.toDual.injective p.2).symm
      rfl)⟩; rw [← Matrix.det_reindex_self eqv.symm]; rfl
private lemma det_comp_of_isUpperTriangular {K : Type*} [CommRing K] {d n : ℕ}
    (A : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K)) (hBT : A.IsUpperTriangular) :
    (Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K A).det = ∏ i : Fin d, (A i i).det := by
  let b : Fin d × Fin n → Fin d := fun p ↦ p.1
  rw [(hBT.comp : (Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K A).BlockTriangular b).det_fintype]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let eqv : Fin n ≃ { p : Fin d × Fin n // b p = i } := ⟨fun r ↦ ⟨(i, r), rfl⟩,
    fun p ↦ p.1.2, fun _ ↦ rfl, fun p ↦ Subtype.ext (Prod.ext p.2.symm rfl)⟩
  rw [← Matrix.det_reindex_self eqv.symm]; rfl

end PrivateHelpers

section CyclicPermutation
variable {K : Type*} [CommRing K]

/-- Block `d × d` form of the cyclic block permutation $\Pi$. -/
def blockCyclicPermBlocks {d n : ℕ} : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K) :=
  Matrix.of fun i j : Fin d ↦ if i.1 = (j.1 + 1) % d then 1 else 0

/-- Definitional expansion of `blockCyclicPermBlocks`. -/
theorem blockCyclicPermBlocks_def {d n : ℕ} : (blockCyclicPermBlocks : Matrix (Fin d) (Fin d)
    (Matrix (Fin n) (Fin n) K)) = Matrix.of fun i j : Fin d ↦
      if i.1 = (j.1 + 1) % d then 1 else 0 := rfl

/-- Block-entry evaluation of `blockCyclicPermBlocks`. -/
@[simp, grind =] theorem blockCyclicPermBlocks_apply {d n : ℕ} (i j : Fin d) :
    (blockCyclicPermBlocks : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K)) i j =
      if i.1 = (j.1 + 1) % d then 1 else 0 := rfl

/-- Flattened `dn × dn` cyclic block permutation matrix $\Pi$. -/
def blockCyclicPerm {d n : ℕ} : Matrix (Fin d × Fin n) (Fin d × Fin n) K :=
  Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K blockCyclicPermBlocks

/-- Definitional expansion of `blockCyclicPerm`. -/
theorem blockCyclicPerm_def {d n : ℕ} : (blockCyclicPerm : Matrix (Fin d × Fin n) (Fin d × Fin n)
    K) = Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K blockCyclicPermBlocks := rfl

/-- Entrywise evaluation of `blockCyclicPerm`. -/
@[simp, grind =] theorem blockCyclicPerm_apply {d n : ℕ} (p q : Fin d × Fin n) :
    (blockCyclicPerm : Matrix (Fin d × Fin n) (Fin d × Fin n) K) p q =
      blockCyclicPermBlocks p.1 q.1 p.2 q.2 := rfl

private lemma cyclicPred_iff {d : ℕ} (hd : 0 < d) (i k : Fin d) : i.1 = (k.1 + 1) % d ↔
    k = if i.1 = 0 then ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ else ⟨i.1 - 1, by omega⟩ := by
  constructor <;> intro h
  · ext; have := k.isLt; by_cases hk1 : k.1 + 1 < d
    · rw [Nat.mod_eq_of_lt hk1] at h; by_cases hi0 : i.1 = 0 <;> simp [hi0] <;> omega
    · rw [show k.1 + 1 = d by omega, Nat.mod_self] at h; simp [h]; omega
  · rw [h]; by_cases hi0 : i.1 = 0 <;> simp only [hi0, ↓reduceIte]
    · rw [Nat.sub_add_cancel hd, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]; omega

/-- $\Pi \Pi^{\top} = I_{dn}$. -/
@[simp] theorem blockCyclicPerm_mul_transpose {d n : ℕ} :
    (blockCyclicPerm : Matrix (Fin d × Fin n) (Fin d × Fin n) K) * blockCyclicPermᵀ = 1 := by
  have htr : (blockCyclicPermBlocks : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K))ᵀ.map
      (·ᵀ) = blockCyclicPermBlocksᵀ :=
    Matrix.ext fun i j ↦ by simp [blockCyclicPermBlocks_apply]; split_ifs <;> simp
  rw [blockCyclicPerm_def, Matrix.transpose_comp, htr, comp_mul_comp]
  suffices h : (blockCyclicPermBlocks : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K)) *
      blockCyclicPermBlocksᵀ = 1 by rw [h, comp_one_eq]
  refine Matrix.ext fun i j ↦ ?_; simp only [Matrix.mul_apply, Matrix.transpose_apply,
    blockCyclicPermBlocks_apply, Matrix.one_apply]
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let k₀ : Fin d := if i.1 = 0 then ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ else ⟨i.1 - 1, by omega⟩
  rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_univ _)]
  · have hk₀ : i.1 = (k₀.1 + 1) % d := (cyclicPred_iff hd i k₀).mpr rfl
    by_cases hij : i = j <;> simp [hij, hk₀, show i = j → j.1 = (k₀.1 + 1) % d from
      (· ▸ hk₀), show ¬ i = j → ¬ j.1 = (k₀.1 + 1) % d from fun h e ↦
      h (Fin.ext (hk₀.trans e.symm))]
  · intro k _ hk; simp [show ¬ i.1 = (k.1 + 1) % d from fun e ↦ hk ((cyclicPred_iff hd i k).mp e)]

/-- $\Pi^{\top} \Pi = I_{dn}$. -/
@[simp] theorem transpose_mul_blockCyclicPerm {d n : ℕ} : (blockCyclicPerm : Matrix (Fin d × Fin n)
    (Fin d × Fin n) K)ᵀ * blockCyclicPerm = 1 := mul_eq_one_comm.mp blockCyclicPerm_mul_transpose

/-- The cyclic block permutation matrix $\Pi$ is invertible (with inverse $\Pi^{\top}$). -/
theorem isUnit_blockCyclicPerm {d n : ℕ} : IsUnit (blockCyclicPerm : Matrix (Fin d × Fin n)
    (Fin d × Fin n) K) := ⟨⟨blockCyclicPerm, blockCyclicPermᵀ, blockCyclicPerm_mul_transpose,
      transpose_mul_blockCyclicPerm⟩, rfl⟩

/-- $\Pi^{-1} = \Pi^{\top}$. -/
theorem blockCyclicPerm_inv_eq_transpose {d n : ℕ} : (blockCyclicPerm : Matrix (Fin d × Fin n)
    (Fin d × Fin n) K)⁻¹ = blockCyclicPermᵀ := Matrix.inv_eq_right_inv blockCyclicPerm_mul_transpose

/-- Explicit action of $\Pi$ on a block vector. -/
theorem blockCyclicPerm_mulVec {d n : ℕ} (x : Fin d × Fin n → K) (i : Fin d) (r : Fin n) :
    ((blockCyclicPerm : Matrix (Fin d × Fin n) (Fin d × Fin n) K) *ᵥ x) (i, r) = if i.1 = 0 then
      x (⟨d - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.one_pos⟩, r)
    else x (⟨i.1 - 1, by omega⟩, r) := by
  rw [blockCyclicPerm_def, comp_mulVec_block]; have hd : 0 < d := i.pos
  let k₀ : Fin d := if i.1 = 0 then ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ else ⟨i.1 - 1, by omega⟩
  rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_univ _)]
  · rw [blockCyclicPermBlocks_apply, ite_eq_left_iff.mpr (absurd ((cyclicPred_iff hd i k₀).mpr
      rfl)), Matrix.one_mulVec]; by_cases hi0 : i.1 = 0 <;> simp [k₀, hi0]
  · intro j _ hj; simp [show ¬ i.1 = (j.1 + 1) % d from fun e ↦ hj ((cyclicPred_iff hd i j).mp e)]

/-- Explicit action of $\Pi^{\top}$ on a block vector. -/
theorem blockCyclicPerm_transpose_mulVec {d n : ℕ} (y : Fin d × Fin n → K) (i : Fin d)
    (r : Fin n) : ((blockCyclicPerm : Matrix (Fin d × Fin n) (Fin d × Fin n) K)ᵀ *ᵥ y) (i, r) =
      if h : i.1 + 1 < d then y (⟨i.1 + 1, h⟩, r)
      else y (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩, r) := by
  rw [blockCyclicPerm_def, comp_transpose_mulVec_block]; have hd : 0 < d := i.pos
  let k₀ : Fin d := ⟨(i.1 + 1) % d, Nat.mod_lt _ hd⟩
  rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_univ _)]
  · rw [blockCyclicPermBlocks_apply, ite_eq_left_iff.mpr (absurd rfl), Matrix.transpose_one,
      Matrix.one_mulVec]; by_cases h : i.1 + 1 < d
    · simp only [h, ↓reduceDIte, show k₀ = ⟨i.1 + 1, h⟩ from Fin.ext (Nat.mod_eq_of_lt h)]
    · simp only [h, ↓reduceDIte, show k₀ = ⟨0, hd⟩ from
        Fin.ext (by have := i.isLt; simp [k₀, show i.1 + 1 = d by omega])]
  · intro j _ hj; simp [show ¬ j.1 = (i.1 + 1) % d from fun heq ↦ hj (Fin.ext heq)]

end CyclicPermutation

section BlockLUDefs
variable {K : Type*} [Field K]

/-- Block `d × d` lower triangular factor $L_\sigma$ of $(K - \sigma M)\Pi$. -/
noncomputable def blockLBlocks {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (σ : K) : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K) := Matrix.of fun i j : Fin d ↦
  if i.1 + 1 < d then if i = j then 1 else if i.1 = j.1 + 1 then (-(2 * σ / a)) • 1
    else if i.1 = j.1 + 2 then 1 else 0
  else if hj : j.1 + 1 < d then P ⟨j.1 + 1, by omega⟩ - (if j.1 + 3 = d then P (Fin.last d)
    else 0) + (if j.1 + 2 = d then (2 * σ / a) • P (Fin.last d) else 0)
  else chebMatrixPoly a P σ
/-- Definitional expansion of `blockLBlocks`. -/
theorem blockLBlocks_def {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) :
    blockLBlocks a P σ = Matrix.of fun i j : Fin d ↦ if i.1 + 1 < d then if i = j then 1
      else if i.1 = j.1 + 1 then (-(2 * σ / a)) • 1 else if i.1 = j.1 + 2 then 1 else 0
      else if hj : j.1 + 1 < d then P ⟨j.1 + 1, by omega⟩ - (if j.1 + 3 = d then P (Fin.last d)
        else 0) + (if j.1 + 2 = d then (2 * σ / a) • P (Fin.last d) else 0)
      else chebMatrixPoly a P σ := rfl
/-- Block-entry evaluation of `blockLBlocks`. -/
@[simp, grind =] theorem blockLBlocks_apply {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (i j : Fin d) : blockLBlocks a P σ i j =
      if i.1 + 1 < d then if i = j then 1 else if i.1 = j.1 + 1 then (-(2 * σ / a)) • 1
        else if i.1 = j.1 + 2 then 1 else 0
      else if hj : j.1 + 1 < d then P ⟨j.1 + 1, by omega⟩ - (if j.1 + 3 = d then P (Fin.last d)
        else 0) + (if j.1 + 2 = d then (2 * σ / a) • P (Fin.last d) else 0)
      else chebMatrixPoly a P σ := rfl

/-- Flattened `dn × dn` lower triangular factor $L_\sigma$. -/
noncomputable def blockL {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) K :=
  Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K (blockLBlocks a P σ)
/-- Definitional expansion of `blockL`. -/
theorem blockL_def {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) :
    blockL a P σ = Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K (blockLBlocks a P σ) := rfl
/-- Entrywise evaluation of `blockL`. -/
@[simp, grind =] theorem blockL_apply {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (p q : Fin d × Fin n) :
    blockL a P σ p q = blockLBlocks a P σ p.1 q.1 p.2 q.2 := rfl

/-- Block `d × d` upper triangular factor $U_\sigma$ of $(K - \sigma M)\Pi$. -/
noncomputable def blockUBlocks {d n : ℕ} (a σ : K) :
    Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K) := Matrix.of fun i j : Fin d ↦
  if i = j then 1 else if i.1 + 1 < d ∧ j.1 + 1 = d then (-chebyshevTau a (i.1 + 1) σ) • 1 else 0
/-- Definitional expansion of `blockUBlocks`. -/
theorem blockUBlocks_def {d n : ℕ} (a σ : K) : (blockUBlocks a σ : Matrix (Fin d) (Fin d)
    (Matrix (Fin n) (Fin n) K)) = Matrix.of fun i j : Fin d ↦ if i = j then 1
      else if i.1 + 1 < d ∧ j.1 + 1 = d then (-chebyshevTau a (i.1 + 1) σ) • 1 else 0 := rfl
/-- Block-entry evaluation of `blockUBlocks`. -/
@[simp, grind =] theorem blockUBlocks_apply {d n : ℕ} (a σ : K) (i j : Fin d) :
    (blockUBlocks a σ : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K)) i j = if i = j then 1
      else if i.1 + 1 < d ∧ j.1 + 1 = d then (-chebyshevTau a (i.1 + 1) σ) • 1 else 0 := rfl

/-- Flattened `dn × dn` upper triangular factor $U_\sigma$. -/
noncomputable def blockU {d n : ℕ} (a σ : K) : Matrix (Fin d × Fin n) (Fin d × Fin n) K :=
  Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K (blockUBlocks a σ)
/-- Definitional expansion of `blockU`. -/
theorem blockU_def {d n : ℕ} (a σ : K) : (blockU a σ : Matrix (Fin d × Fin n) (Fin d × Fin n) K) =
    Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K (blockUBlocks a σ) := rfl
/-- Entrywise evaluation of `blockU`. -/
@[simp, grind =] theorem blockU_apply {d n : ℕ} (a σ : K) (p q : Fin d × Fin n) : (blockU a σ :
    Matrix (Fin d × Fin n) (Fin d × Fin n) K) p q = blockUBlocks a σ p.1 q.1 p.2 q.2 := rfl

/-- Block `d × d` explicit inverse $U_\sigma^{-1}$. -/
noncomputable def blockUInvBlocks {d n : ℕ} (a σ : K) :
    Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K) := Matrix.of fun i j : Fin d ↦
  if i = j then 1 else if i.1 + 1 < d ∧ j.1 + 1 = d then (chebyshevTau a (i.1 + 1) σ) • 1 else 0
/-- Definitional expansion of `blockUInvBlocks`. -/
theorem blockUInvBlocks_def {d n : ℕ} (a σ : K) : (blockUInvBlocks a σ : Matrix (Fin d) (Fin d)
    (Matrix (Fin n) (Fin n) K)) = Matrix.of fun i j : Fin d ↦ if i = j then 1
      else if i.1 + 1 < d ∧ j.1 + 1 = d then (chebyshevTau a (i.1 + 1) σ) • 1 else 0 := rfl
/-- Block-entry evaluation of `blockUInvBlocks`. -/
@[simp, grind =] theorem blockUInvBlocks_apply {d n : ℕ} (a σ : K) (i j : Fin d) :
    (blockUInvBlocks a σ : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K)) i j =
      if i = j then 1
      else if i.1 + 1 < d ∧ j.1 + 1 = d then (chebyshevTau a (i.1 + 1) σ) • 1 else 0 := rfl

/-- Flattened `dn × dn` inverse $U_\sigma^{-1}$. -/
noncomputable def blockUInv {d n : ℕ} (a σ : K) : Matrix (Fin d × Fin n) (Fin d × Fin n) K :=
  Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K (blockUInvBlocks a σ)
/-- Definitional expansion of `blockUInv`. -/
theorem blockUInv_def {d n : ℕ} (a σ : K) : (blockUInv a σ : Matrix (Fin d × Fin n)
    (Fin d × Fin n) K) = Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K (blockUInvBlocks a σ) := rfl
/-- Entrywise evaluation of `blockUInv`. -/
@[simp, grind =] theorem blockUInv_apply {d n : ℕ} (a σ : K) (p q : Fin d × Fin n) :
    (blockUInv a σ : Matrix (Fin d × Fin n) (Fin d × Fin n) K) p q =
      blockUInvBlocks a σ p.1 q.1 p.2 q.2 := rfl

/-- Block `d × d` explicit inverse $L_\sigma^{-1}$. -/
noncomputable def blockLInvBlocks {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (σ : K) : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K) := Matrix.of fun i j : Fin d ↦
  if i.1 + 1 < d then if j.1 ≤ i.1 then (chebyshevU a (i.1 - j.1) σ) • 1 else 0
  else if j.1 + 1 < d then -(chebMatrixPoly a P σ)⁻¹ * ∑ k : Fin d,
    if k.1 + 1 < d ∧ j.1 ≤ k.1 then (chebyshevU a (k.1 - j.1) σ) • blockLBlocks a P σ i k else 0
  else (chebMatrixPoly a P σ)⁻¹
/-- Definitional expansion of `blockLInvBlocks`. -/
theorem blockLInvBlocks_def {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (σ : K) : blockLInvBlocks a P σ = Matrix.of fun i j : Fin d ↦
      if i.1 + 1 < d then if j.1 ≤ i.1 then (chebyshevU a (i.1 - j.1) σ) • 1 else 0
      else if j.1 + 1 < d then -(chebMatrixPoly a P σ)⁻¹ * ∑ k : Fin d, if k.1 + 1 < d ∧ j.1 ≤ k.1
        then (chebyshevU a (k.1 - j.1) σ) • blockLBlocks a P σ i k else 0
      else (chebMatrixPoly a P σ)⁻¹ := rfl
/-- Block-entry evaluation of `blockLInvBlocks`. -/
@[simp, grind =] theorem blockLInvBlocks_apply {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (i j : Fin d) :
    blockLInvBlocks a P σ i j =
      if i.1 + 1 < d then if j.1 ≤ i.1 then (chebyshevU a (i.1 - j.1) σ) • 1 else 0
      else if j.1 + 1 < d then -(chebMatrixPoly a P σ)⁻¹ * ∑ k : Fin d, if k.1 + 1 < d ∧ j.1 ≤ k.1
        then (chebyshevU a (k.1 - j.1) σ) • blockLBlocks a P σ i k else 0
      else (chebMatrixPoly a P σ)⁻¹ := rfl

/-- Flattened `dn × dn` inverse $L_\sigma^{-1}$. -/
noncomputable def blockLInv {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (σ : K) : Matrix (Fin d × Fin n) (Fin d × Fin n) K :=
  Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K (blockLInvBlocks a P σ)
/-- Definitional expansion of `blockLInv`. -/
theorem blockLInv_def {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) :
    blockLInv a P σ = Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K (blockLInvBlocks a P σ) := rfl
/-- Entrywise evaluation of `blockLInv`. -/
@[simp, grind =] theorem blockLInv_apply {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (p q : Fin d × Fin n) :
    blockLInv a P σ p q = blockLInvBlocks a P σ p.1 q.1 p.2 q.2 := rfl

end BlockLUDefs

section Factorization
variable {K : Type*} [Field K]

private lemma blockLBlocks_row_lt {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (σ : K) {i : Fin d} (hi : i.1 + 1 < d) (j : Fin d) :
    blockLBlocks a P σ i j = if i = j then 1 else if i.1 = j.1 + 1 then (-(2 * σ / a)) • 1
      else if i.1 = j.1 + 2 then 1 else 0 := by simp only [blockLBlocks_apply, hi, ↓reduceIte]

private lemma blockLBlocks_row_last {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (σ : K) {i : Fin d} (hi : ¬ i.1 + 1 < d) (j : Fin d) :
    blockLBlocks a P σ i j = if hj : j.1 + 1 < d then P ⟨j.1 + 1, by omega⟩ -
      (if j.1 + 3 = d then P (Fin.last d) else 0) +
      (if j.1 + 2 = d then (2 * σ / a) • P (Fin.last d) else 0)
    else chebMatrixPoly a P σ := by simp only [blockLBlocks_apply, hi, ↓reduceIte]

private lemma blockLBlocks_row_lt_col_last {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) {i k : Fin d}
    (hi : i.1 + 1 < d) (hk : ¬ k.1 + 1 < d) : blockLBlocks a P σ i k = 0 := by
  rw [blockLBlocks_row_lt a P σ hi k]; simp [show i ≠ k from fun h ↦ hk (h ▸ hi),
    show i.1 ≠ k.1 + 1 by have := k.isLt; omega, show i.1 ≠ k.1 + 2 by have := k.isLt; omega]

private lemma blockLBlocks_row_lt_sum {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) {i : Fin d} (hi : i.1 + 1 < d)
    (f : Fin d → Matrix (Fin n) (Fin n) K) : ∑ k : Fin d, blockLBlocks a P σ i k * f k = f i +
      (if _ : 0 < i.1 then (-(2 * σ / a)) • f ⟨i.1 - 1, by omega⟩ else 0) +
      (if _ : 1 < i.1 then f ⟨i.1 - 2, by omega⟩ else 0) := by
  let k1 : Fin d := ⟨i.1 - 1, by omega⟩; let k2 : Fin d := ⟨i.1 - 2, by omega⟩
  rw [sum_finset_tridiag Finset.univ (p₁ := 0 < i.1) (p₂ := 1 < i.1) (fun h ↦ by omega)
    (Finset.mem_univ i) (fun h ↦ ⟨Finset.mem_univ k1, fun e ↦ by
      have := congr_arg Fin.val e; dsimp [k1] at this; omega⟩) (fun h ↦ ⟨Finset.mem_univ k2,
    fun e ↦ by have := congr_arg Fin.val e; dsimp [k2] at this; omega,
    fun e ↦ by have := congr_arg Fin.val e; dsimp [k1, k2] at this; omega⟩)]
  · rw [show blockLBlocks a P σ i i = 1 from by rw [blockLBlocks_row_lt a P σ hi i]; simp,
      Matrix.one_mul]; congr 1
    · congr 1; split_ifs with h1
      · rw [show blockLBlocks a P σ i k1 = (-(2 * σ / a)) • 1 from by
          rw [blockLBlocks_row_lt a P σ hi k1]; simp [show i ≠ k1 from fun e ↦ by
            have := congr_arg Fin.val e; dsimp [k1] at this; omega,
            show i.1 = k1.1 + 1 by dsimp [k1]; omega], Matrix.smul_mul, Matrix.one_mul]
      · rfl
    · split_ifs with h2
      · rw [show blockLBlocks a P σ i k2 = 1 from by
          rw [blockLBlocks_row_lt a P σ hi k2]; simp [show i ≠ k2 from fun e ↦ by
            have := congr_arg Fin.val e; dsimp [k2] at this; omega,
            show i.1 = k2.1 + 2 by dsimp [k2]; omega], Matrix.one_mul]
      · rfl
  · intro k _ hk0 hk1 hk2; rw [blockLBlocks_row_lt a P σ hi k]
    simp [hk0.symm, show i.1 ≠ k.1 + 1 from fun h ↦ hk1 (by omega) (Fin.ext (by dsimp [k1]; omega)),
      show i.1 ≠ k.1 + 2 from fun h ↦ hk2 (by omega) (Fin.ext (by dsimp [k2]; omega))]

private lemma blockLBlocks_row_lt_mulVec {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) {i : Fin d} (hi : i.1 + 1 < d)
    (z : Fin d × Fin n → K) (r : Fin n) :
    (∑ k : Fin d, (blockLBlocks a P σ i k *ᵥ fun s ↦ z (k, s)) r) = z (i, r) -
      (if h1 : 0 < i.1 then (2 * σ / a) * z (⟨i.1 - 1, by omega⟩, r) else 0) +
      (if h2 : 1 < i.1 then z (⟨i.1 - 2, by omega⟩, r) else 0) := by
  have hM := congr_fun (congr_fun (blockLBlocks_row_lt_sum a P σ hi
    (fun k ↦ Matrix.of fun s (_ : Fin n) ↦ z (k, s))) r) r
  simp only [Matrix.sum_apply, Matrix.add_apply] at hM; simp_rw [mulVec_eq_mul_col, hM]
  split_ifs <;> simp <;> ring

private lemma block_mul_blockCyclicPermBlocks {d n : ℕ}
    (A : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K)) (i j : Fin d) :
    (A * (blockCyclicPermBlocks : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K))) i j =
      A i ⟨(j.1 + 1) % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩ := by
  let k₀ : Fin d := ⟨(j.1 + 1) % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem k₀ (Finset.mem_univ _)]
  · simp [k₀]
  · intro k _ hk; simp [show ¬ k.1 = (j.1 + 1) % d from fun h ↦ hk (Fin.ext h)]

private lemma companionSub_lt {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (σ : K) {i k : Fin d} (hi : i.1 + 1 < d) :
    companionKBlocks P i k - σ • companionMBlocks a P i k =
      (if k.1 + 1 = i.1 ∨ i.1 + 1 = k.1 then 1 else 0) - if i = k then
        (if k.1 = 0 then (σ / a) • 1 else if k.1 + 1 < d then (2 * σ / a) • 1 else 0) else 0 := by
  rw [companionKBlocks_apply, companionMBlocks_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
  by_cases hik : i = k
  · subst hik; simp only [↓reduceIte]; congr 1
    split_ifs <;> simp only [smul_smul] <;> (congr 1; ring)
  · simp [hik]

/-- Exact block formula for the permuted companion pencil `(K - σ M) * Π` when `2 ≤ d`. -/
theorem companionPencil_mul_blockCyclicPerm_eq {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) :
    (companionK P - σ • companionM a P) * blockCyclicPerm =
      Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K (Matrix.of fun i j : Fin d ↦
        if i.1 + 1 < d then if j.1 + 1 < d then if i = j then 1
          else if i.1 = j.1 + 1 then (-(2 * σ / a)) • 1 else if i.1 = j.1 + 2 then 1 else 0
        else if i.1 = 0 then (-(σ / a)) • 1 else if i.1 = 1 then 1 else 0
        else if hj : j.1 + 1 < d then P ⟨j.1 + 1, by omega⟩ -
          (if j.1 + 3 = d then P (Fin.last d) else 0) +
          (if j.1 + 2 = d then (2 * σ / a) • P (Fin.last d) else 0)
        else P 0 - if d = 2 then P (Fin.last d) else 0) := by
  rw [companionPencil_eq_comp, blockCyclicPerm_def, comp_mul_comp]; congr 1
  refine Matrix.ext fun i j ↦ ?_; rw [block_mul_blockCyclicPermBlocks, Matrix.of_apply]
  have hd0 : 0 < d := by omega
  let k₀ : Fin d := ⟨(j.1 + 1) % d, Nat.mod_lt _ hd0⟩
  change companionKBlocks P i k₀ - σ • companionMBlocks a P i k₀ = _
  by_cases hi : i.1 + 1 < d <;> by_cases hj : j.1 + 1 < d
  · rw [show k₀ = ⟨j.1 + 1, hj⟩ from Fin.ext (Nat.mod_eq_of_lt hj), companionSub_lt a P σ hi]
    simp only [hi, hj, ↓reduceIte]; by_cases hij : i = j
    · subst hij; rw [ite_eq_left_iff.mpr (absurd rfl), ite_eq_left_iff.mpr (absurd (Or.inr rfl)),
        ite_eq_right_iff.mpr (fun h ↦ absurd (congr_arg Fin.val h) (by simp)), sub_zero]
    · by_cases hi1 : i.1 = j.1 + 1
      · have hnot : ¬ ((j.1 + 1) + 1 = i.1 ∨ i.1 + 1 = j.1 + 1) := by omega
        rw [ite_eq_right_iff.mpr (absurd · hij), ite_eq_left_iff.mpr (absurd hi1),
          ite_eq_right_iff.mpr (absurd · hnot), ite_eq_left_iff.mpr (absurd (Fin.ext hi1)),
          ite_eq_right_iff.mpr (fun h ↦ by simp at h),
          ite_eq_left_iff.mpr (absurd (show (⟨j.1 + 1, hj⟩ : Fin d).1 + 1 < d by dsimp; omega)),
          zero_sub, neg_smul]
      · have hne : i ≠ ⟨j.1 + 1, hj⟩ := fun h ↦ hi1 (congr_arg Fin.val h)
        by_cases hi2 : i.1 = j.1 + 2
        · rw [ite_eq_right_iff.mpr (absurd · hij), ite_eq_right_iff.mpr (absurd · hi1),
            ite_eq_left_iff.mpr (absurd hi2), ite_eq_left_iff.mpr (absurd (Or.inl (by omega))),
            ite_eq_right_iff.mpr (absurd · hne), sub_zero]
        · have hnot : ¬ ((j.1 + 1) + 1 = i.1 ∨ i.1 + 1 = j.1 + 1) := by
            have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega
          rw [ite_eq_right_iff.mpr (absurd · hij), ite_eq_right_iff.mpr (absurd · hi1),
            ite_eq_right_iff.mpr (absurd · hi2), ite_eq_right_iff.mpr (absurd · hnot),
            ite_eq_right_iff.mpr (absurd · hne), sub_zero]
  · rw [show k₀ = ⟨0, hd0⟩ from Fin.ext (by have := j.isLt; simp [k₀, show j.1 + 1 = d by omega]),
      companionSub_lt a P σ hi]; simp only [hi, hj, ↓reduceIte]; by_cases hi0 : i.1 = 0
    · have hnot : ¬ ((0 : ℕ) + 1 = i.1 ∨ i.1 + 1 = 0) := by omega
      rw [ite_eq_left_iff.mpr (absurd hi0), ite_eq_right_iff.mpr (absurd · hnot),
        ite_eq_left_iff.mpr (absurd (Fin.ext hi0)), zero_sub, neg_smul]
    · have hne : i ≠ ⟨0, hd0⟩ := fun h ↦ hi0 (congr_arg Fin.val h)
      by_cases hi1 : i.1 = 1
      · rw [ite_eq_right_iff.mpr (absurd · hi0), ite_eq_left_iff.mpr (absurd hi1),
          ite_eq_left_iff.mpr (absurd (Or.inl hi1.symm)),
          ite_eq_right_iff.mpr (absurd · hne), sub_zero]
      · have hnot : ¬ ((0 : ℕ) + 1 = i.1 ∨ i.1 + 1 = 0) := by omega
        rw [ite_eq_right_iff.mpr (absurd · hi0), ite_eq_right_iff.mpr (absurd · hi1),
          ite_eq_right_iff.mpr (absurd · hnot), ite_eq_right_iff.mpr (absurd · hne), sub_zero]
  · rw [show k₀ = ⟨j.1 + 1, hj⟩ from Fin.ext (Nat.mod_eq_of_lt hj), companionKBlocks_apply,
      companionMBlocks_apply, show (⟨j.1 + 1, hj⟩ : Fin d).castSucc = ⟨j.1 + 1, by omega⟩ from rfl]
    simp only [hi, hj, ↓reduceIte, ↓reduceDIte]; by_cases hj2 : j.1 + 2 = d
    · have heq : i = ⟨j.1 + 1, hj⟩ := Fin.ext (by have := i.isLt; simp; omega)
      simp [hj2, heq, show (j.1 + 1) + 2 ≠ d by omega, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 1; ring
    · have hne : i ≠ ⟨j.1 + 1, hj⟩ := fun h ↦ hj2 (by
        have hval : i.1 = j.1 + 1 := congr_arg Fin.val h; have := i.isLt; omega)
      simp [hj2, hne, show ((j.1 + 1) + 2 = d) ↔ (j.1 + 3 = d) by omega]
  · rw [show k₀ = ⟨0, hd0⟩ from Fin.ext (by have := j.isLt; simp [k₀, show j.1 + 1 = d by omega]),
      companionKBlocks_apply, companionMBlocks_apply]
    have hne : i ≠ ⟨0, hd0⟩ := fun h ↦ by have := congr_arg Fin.val h; simp at this; omega
    simp only [hi, hj, ↓reduceIte, ↓reduceDIte, hne, show ((0 : Fin d).castSucc) = (0 : Fin (d + 1))
      from rfl, zero_add, smul_zero, sub_zero]
    by_cases hd2 : d = 2
    · subst hd2; simp
    · simp [hd2, show 2 ≠ d from fun h ↦ hd2 h.symm]

private lemma chebMatrixPoly_split_last {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) : chebMatrixPoly a P σ = P 0 +
      (∑ k : Fin d, if _ : k.1 + 1 < d then chebyshevTau a (k.1 + 1) σ • P ⟨k.1 + 1, by omega⟩
        else 0) + chebyshevTau a d σ • P (Fin.last d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [chebMatrixPoly_def, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_zero, chebyshevTau_zero, one_smul, Fin.castSucc_zero, Fin.val_succ,
    Fin.val_last, Fin.castSucc_succ]
  refine congrArg (· + chebyshevTau a (m + 2) σ • P (Fin.last (m + 2))) (congrArg (P 0 + ·) ?_)
  symm; let f : Fin (m + 2) → Matrix (Fin n) (Fin n) K := fun k ↦
    if _ : k.1 + 1 < m + 2 then chebyshevTau a (k.1 + 1) σ • P ⟨k.1 + 1, by omega⟩ else 0
  change ∑ k : Fin (m + 2), f k = _; rw [Fin.sum_univ_castSucc, show f (Fin.last (m + 1)) = 0
    from by simp only [f, Fin.val_last]; exact dite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [f, Fin.val_castSucc,
    show k.1 + 1 < m + 2 by omega, ↓reduceDIte]
  rw [show (⟨k.1 + 1, by omega⟩ : Fin (m + 2 + 1)) = k.castSucc.succ from Fin.ext (by simp)]

private lemma sum_ite_last_cheb {d n : ℕ} (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (c : ℕ → K) {m : ℕ} (hm : m < d) (hm1 : 1 ≤ m) :
    (∑ k : Fin d, if _ : k.1 + 1 < d ∧ k.1 + (m + 1) = d then (c (k.1 + 1)) • P (Fin.last d)
      else 0) = (c (d - m)) • P (Fin.last d) := by
  simpa [show (⟨d - (m + 1), by omega⟩ : Fin d).1 + 1 = d - m by dsimp; omega] using
    sum_ite_eq_single_fin (⟨d - (m + 1), by omega⟩ : Fin d)
      (fun k ↦ k.1 + 1 < d ∧ k.1 + (m + 1) = d) (fun k ↦ (c (k.1 + 1)) • P (Fin.last d))
      (fun k ↦ ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by subst h; dsimp; omega⟩)

private lemma blockL_mul_blockU_last_last {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) {i j : Fin d}
    (hi : ¬ i.1 + 1 < d) (hj : ¬ j.1 + 1 < d) : (∑ k : Fin d, if _ : k.1 + 1 < d then
        blockLBlocks a P σ i k * ((-chebyshevTau a (k.1 + 1) σ) • 1) else 0) +
      blockLBlocks a P σ i j = P 0 - if d = 2 then P (Fin.last d) else 0 := by
  have hterm (k : Fin d) : (if _ : k.1 + 1 < d then blockLBlocks a P σ i k *
        ((-chebyshevTau a (k.1 + 1) σ) • 1) else 0) =
      -(if _ : k.1 + 1 < d then chebyshevTau a (k.1 + 1) σ • P ⟨k.1 + 1, by omega⟩ else 0) +
      (if _ : k.1 + 1 < d ∧ k.1 + 3 = d then chebyshevTau a (k.1 + 1) σ • P (Fin.last d) else 0) -
      (if _ : k.1 + 1 < d ∧ k.1 + 2 = d then
        ((2 * σ / a) * chebyshevTau a (k.1 + 1) σ) • P (Fin.last d) else 0) := by
    refine Matrix.ext fun r s ↦ ?_; by_cases hk : k.1 + 1 < d
    · rw [blockLBlocks_row_last a P σ hi k]; simp only [hk, ↓reduceDIte, Matrix.mul_smul,
        Matrix.mul_one, true_and, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul]
      by_cases hk3 : k.1 + 3 = d <;> by_cases hk2 : k.1 + 2 = d <;>
        first | omega | (simp [hk3, hk2]; ring) | simp [hk3, hk2]
    · simp [hk]
  let S := ∑ k : Fin d, if _ : k.1 + 1 < d then chebyshevTau a (k.1 + 1) σ •
    P ⟨k.1 + 1, by omega⟩ else 0
  have hLlast : blockLBlocks a P σ i j = chebMatrixPoly a P σ := by
    rw [blockLBlocks_row_last a P σ hi j, dite_eq_right_iff.mpr (absurd · hj)]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hLlast, chebMatrixPoly_split_last hd, sum_ite_last_cheb P (fun m ↦ (2 * σ / a) *
    chebyshevTau a m σ) (by omega) (le_refl 1)]; change (-S + _ - _) + (P 0 + S + _) = _
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hrec := chebyshevTau_succ_succ a 0 σ; simp only [Nat.zero_add, chebyshevTau_zero] at hrec
    have htau : chebyshevTau a 2 σ • P (Fin.last 2) - ((2 * σ / a) * chebyshevTau a 1 σ) •
        P (Fin.last 2) = -P (Fin.last 2) := by
      rw [hrec, sub_smul, one_smul, show (2 / a * σ * chebyshevTau a 1 σ) =
        2 * σ / a * chebyshevTau a 1 σ by ring]; abel
    rw [show (∑ k : Fin 2, if _ : k.1 + 1 < 2 ∧ k.1 + 3 = 2 then chebyshevTau a (k.1 + 1) σ •
        P (Fin.last 2) else 0) = 0 from Finset.sum_eq_zero fun k _ ↦ by simp,
      ite_eq_left_iff.mpr (absurd rfl), show (2 - 1 : ℕ) = 1 from rfl,
      show (-S + 0 - (2 * σ / a * chebyshevTau a 1 σ) • P (Fin.last 2)) + (P 0 + S +
        chebyshevTau a 2 σ • P (Fin.last 2)) = P 0 + (chebyshevTau a 2 σ • P (Fin.last 2) -
        ((2 * σ / a) * chebyshevTau a 1 σ) • P (Fin.last 2)) by abel, htau, ← sub_eq_add_neg]
  · have hrec := chebyshevTau_succ_succ a (d - 2) σ
    rw [show d - 2 + 1 = d - 1 by omega, show d - 2 + 2 = d by omega] at hrec
    have htau : chebyshevTau a (d - 2) σ • P (Fin.last d) - (2 * σ / a * chebyshevTau a (d - 1) σ) •
        P (Fin.last d) + chebyshevTau a d σ • P (Fin.last d) = 0 := by
      rw [hrec, ← sub_smul, ← add_smul, show chebyshevTau a (d - 2) σ - 2 * σ / a *
        chebyshevTau a (d - 1) σ + (2 / a * σ * chebyshevTau a (d - 1) σ -
        chebyshevTau a (d - 2) σ) = 0 by ring, zero_smul]
    rw [sum_ite_last_cheb P (fun m ↦ chebyshevTau a m σ) (by omega) (by omega),
      ite_eq_right_iff.mpr (absurd · (by omega)), sub_zero,
      show (-S + chebyshevTau a (d - 2) σ • P (Fin.last d) - (2 * σ / a * chebyshevTau a (d - 1) σ)
        • P (Fin.last d)) + (P 0 + S + chebyshevTau a d σ • P (Fin.last d)) = P 0 +
        (chebyshevTau a (d - 2) σ • P (Fin.last d) - (2 * σ / a * chebyshevTau a (d - 1) σ) •
        P (Fin.last d) + chebyshevTau a d σ • P (Fin.last d)) by abel, htau, add_zero]

/-- Block LU factorization $L_\sigma U_\sigma = (K - \sigma M)\Pi$ for all $d \ge 2$. -/
theorem blockL_mul_blockU {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) :
    blockL a P σ * blockU a σ = (companionK P - σ • companionM a P) * blockCyclicPerm := by
  rw [blockL_def, blockU_def, comp_mul_comp, companionPencil_mul_blockCyclicPerm_eq hd]
  congr 1; refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_apply, Matrix.of_apply]
  by_cases hj : j.1 + 1 < d
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [blockUBlocks_apply, ↓reduceIte, Matrix.mul_one, blockLBlocks_apply]
      by_cases hi : i.1 + 1 < d <;> simp [hi, hj]
    · intro k _ hkj; simp [blockUBlocks_apply, hkj, show ¬ (k.1 + 1 < d ∧ j.1 + 1 = d) by omega]
  · have hj_eq : j.1 + 1 = d := by have := j.isLt; omega
    have hUcol (k : Fin d) : (blockUBlocks a σ k j : Matrix (Fin n) (Fin n) K) =
        if k.1 + 1 < d then (-chebyshevTau a (k.1 + 1) σ) • 1 else 1 := by
      by_cases hk : k.1 + 1 < d
      · simp [blockUBlocks_apply, show k ≠ j from fun h ↦ by subst h; omega, hk, hj_eq]
      · simp [show k = j from Fin.ext (by have := k.isLt; omega), blockUBlocks_apply, hj]
    by_cases hi : i.1 + 1 < d
    · simp only [hi, ↓reduceIte, hj]; simp_rw [hUcol]; rw [blockLBlocks_row_lt_sum a P σ hi]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte, Nat.lt_irrefl, ↓reduceDIte, add_zero, show (0 : ℕ) + 1 < d by
          omega, Nat.zero_add, chebyshevTau_one, show ¬ 1 < (0 : ℕ) by omega]
      · by_cases hi1 : i.1 = 1
        · have hrec := chebyshevTau_succ_succ a 0 σ; simp only [Nat.zero_add, chebyshevTau_zero]
            at hrec
          simp only [↓reduceIte, hi1, Nat.zero_lt_one, ↓reduceDIte, Nat.lt_irrefl, add_zero,
            show (1 : ℕ) + 1 < d by omega, show (0 : ℕ) + 1 < d by omega, smul_smul, ← add_smul,
            show (1 : ℕ) ≠ 0 by omega]
          rw [show -chebyshevTau a (1 + 1) σ + -(2 * σ / a) * -chebyshevTau a 1 σ = 1 by
            rw [show (1 : ℕ) + 1 = 2 by rfl, hrec]; ring, one_smul]
        · have hrec := chebyshevTau_succ_succ a (i.1 - 1) σ
          rw [show i.1 - 1 + 1 = i.1 by omega, show i.1 - 1 + 2 = i.1 + 1 by omega] at hrec
          simp only [hi0, hi1, ↓reduceIte, show 0 < i.1 by omega, show 1 < i.1 by omega,
            ↓reduceDIte, hi, show (⟨i.1 - 1, by omega⟩ : Fin d).1 + 1 < d by simp; omega,
            show (⟨i.1 - 2, by omega⟩ : Fin d).1 + 1 < d by simp; omega, smul_smul, ← add_smul]
          rw [show -chebyshevTau a (i.1 + 1) σ + -(2 * σ / a) * -chebyshevTau a ((⟨i.1 - 1,
              by omega⟩ : Fin d).1 + 1) σ + -chebyshevTau a ((⟨i.1 - 2, by omega⟩ : Fin d).1 + 1)
              σ = 0 by simp only [show i.1 - 1 + 1 = i.1 by omega, show i.1 - 2 + 1 = i.1 - 1 by
                omega, hrec]; ring, zero_smul]
    · simp only [hi, ↓reduceIte, hj, ↓reduceDIte]
      have hsplit : (∑ k : Fin d, blockLBlocks a P σ i k * blockUBlocks a σ k j) = (∑ k : Fin d,
          if _ : k.1 + 1 < d then blockLBlocks a P σ i k * ((-chebyshevTau a (k.1 + 1) σ) • 1)
          else 0) + blockLBlocks a P σ i j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), show blockLBlocks a P σ i j *
            blockUBlocks a σ j j = blockLBlocks a P σ i j by simp [blockUBlocks_apply], add_comm]
        congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          dite_eq_right_iff.mpr (absurd · hj), zero_add]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt : k.1 + 1 < d := by have := k.isLt; have := (Finset.mem_erase.mp hk).1; omega
        rw [dite_eq_left_iff.mpr (absurd hklt), hUcol k, ite_eq_left_iff.mpr (absurd hklt)]
      rw [hsplit]; exact blockL_mul_blockU_last_last hd a P σ hi hj

end Factorization

section InversesAndTriangularity
variable {K : Type*} [Field K]

private def blockLastColUnit {d n : ℕ} (c : ℕ → K) :
    Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K) := Matrix.of fun i j : Fin d ↦
  if i = j then 1 else if i.1 + 1 < d ∧ j.1 + 1 = d then (c i.1) • 1 else 0

private lemma blockLastColUnit_mul {d n : ℕ} (c₁ c₂ : ℕ → K) (hsum : ∀ k, c₁ k + c₂ k = 0) :
    (blockLastColUnit c₁ : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K)) *
        blockLastColUnit c₂ = 1 := by
  refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_apply]; by_cases hi : i.1 + 1 < d
  · by_cases hj : j.1 + 1 < d
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [blockLastColUnit, Matrix.one_apply, show ¬ (i.1 + 1 < d ∧ j.1 + 1 = d) by omega]
      · intro k _ hkj; simp [blockLastColUnit, hkj, show ¬ (k.1 + 1 < d ∧ j.1 + 1 = d) by omega]
    · have hij : i ≠ j := fun h ↦ by subst h; omega
      rw [sum_finset_eq_add_two Finset.univ (Finset.mem_univ i) (Finset.mem_univ j) hij]
      · simp only [blockLastColUnit, Matrix.of_apply, hij, ↓reduceIte, hi, show j.1 + 1 = d by
          have := j.isLt; omega, and_self, Matrix.one_mul, Matrix.mul_one, ← add_smul,
          add_comm (c₂ i.1), hsum, zero_smul, Matrix.one_apply_ne hij]
      · intro k _ hki hkj; simp [blockLastColUnit, hki.symm, show ¬ (i.1 + 1 < d ∧ k.1 + 1 = d)
          from fun h ↦ hkj (Fin.ext (by have := j.isLt; omega))]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · by_cases hij : i = j <;> simp [blockLastColUnit, Matrix.one_apply, hij,
        show ¬ (i.1 + 1 < d ∧ j.1 + 1 = d) from fun h ↦ hi h.1]
    · intro k _ hki; simp [blockLastColUnit, hki.symm, show ¬ (i.1 + 1 < d ∧ k.1 + 1 = d) from
        fun h ↦ hi h.1]

/-- $U_\sigma U_\sigma^{-1} = I_{dn}$. -/
@[simp] theorem blockU_mul_blockUInv {d n : ℕ} (a σ : K) :
    (blockU a σ : Matrix (Fin d × Fin n) (Fin d × Fin n) K) * blockUInv a σ = 1 := by
  rw [blockU_def, blockUInv_def, comp_mul_comp]
  exact (blockLastColUnit_mul (fun k ↦ -chebyshevTau a (k + 1) σ)
    (fun k ↦ chebyshevTau a (k + 1) σ) (fun k ↦ neg_add_cancel _)) ▸ comp_one_eq
/-- $U_\sigma^{-1} U_\sigma = I_{dn}$. -/
@[simp] theorem blockUInv_mul_blockU {d n : ℕ} (a σ : K) :
    (blockUInv a σ : Matrix (Fin d × Fin n) (Fin d × Fin n) K) * blockU a σ = 1 :=
  mul_eq_one_comm.mp (blockU_mul_blockUInv a σ)
/-- $U_\sigma$ is unconditionally invertible with inverse `blockUInv a σ`. -/
theorem isUnit_blockU {d n : ℕ} (a σ : K) :
    IsUnit (blockU a σ : Matrix (Fin d × Fin n) (Fin d × Fin n) K) :=
  ⟨⟨blockU a σ, blockUInv a σ, blockU_mul_blockUInv a σ, blockUInv_mul_blockU a σ⟩, rfl⟩
/-- `blockUInv a σ` equals `(blockU a σ)⁻¹`. -/
theorem blockUInv_eq_inv {d n : ℕ} (a σ : K) : (blockUInv a σ : Matrix (Fin d × Fin n)
    (Fin d × Fin n) K) = (blockU a σ)⁻¹ := (Matrix.inv_eq_right_inv (blockU_mul_blockUInv a σ)).symm
private lemma blockUBlocks_isUpperTriangular {d n : ℕ} (a σ : K) :
    (blockUBlocks a σ : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K)).IsUpperTriangular := by
  intro i j hij; simp [blockUBlocks_apply, show i ≠ j from fun h ↦ by
      subst h; exact lt_irrefl _ hij,
    show ¬ (i.1 + 1 < d ∧ j.1 + 1 = d) from fun h ↦ by have : j.1 < i.1 := hij; omega]
/-- $U_\sigma$ is block upper triangular. -/
theorem blockU_blockTriangular {d n : ℕ} (a σ : K) : (blockU a σ : Matrix (Fin d × Fin n)
    (Fin d × Fin n) K).BlockTriangular (fun p ↦ p.1) := (blockUBlocks_isUpperTriangular a σ).comp
/-- $\det(U_\sigma) = 1$. -/
@[simp] theorem det_blockU {d n : ℕ} (a σ : K) :
    (blockU a σ : Matrix (Fin d × Fin n) (Fin d × Fin n) K).det = 1 := by
  rw [blockU_def, det_comp_of_isUpperTriangular _ (blockUBlocks_isUpperTriangular a σ)]
  exact Finset.prod_eq_one fun i _ ↦ by simp [blockUBlocks_apply]

private lemma blockL_T_mul_Tinv {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) {i j : Fin d} (hi : i.1 + 1 < d) :
    (∑ k : Fin d, blockLBlocks a P σ i k * (if j.1 ≤ k.1 then
        (chebyshevU a (k.1 - j.1) σ) • (1 : Matrix (Fin n) (Fin n) K) else 0)) =
      if i = j then 1 else 0 := by
  rw [blockLBlocks_row_lt_sum a P σ hi]; dsimp only; by_cases hij_lt : i.1 < j.1
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hij_lt))]
    split_ifs <;> first | omega | simp
  · by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, le_refl, tsub_self, chebyshevU_zero, one_smul]
      split_ifs <;> first | omega | simp
    · by_cases hj1 : j.1 + 1 = i.1
      · simp only [hij, ↓reduceIte]; split_ifs <;> first | omega |
          (rw [show i.1 - j.1 = 1 by omega, show i.1 - 1 - j.1 = 0 by omega, chebyshevU_one,
            chebyshevU_zero, smul_smul]; simp only [add_zero, ← add_smul];
            rw [show 2 * σ / a + -(2 * σ / a) * 1 = 0 by ring, zero_smul])
      · have h1 : 1 < i.1 := by have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega
        have hrec := chebyshevU_succ_succ a (i.1 - 2 - j.1) σ
        rw [show i.1 - 2 - j.1 + 1 = i.1 - 1 - j.1 by omega,
          show i.1 - 2 - j.1 + 2 = i.1 - j.1 by omega] at hrec
        simp only [hij, ↓reduceIte, show 0 < i.1 by omega, ↓reduceDIte, h1, show j.1 ≤ i.1 by omega,
          show j.1 ≤ i.1 - 1 by omega, show j.1 ≤ i.1 - 2 by omega, smul_smul, ← add_smul]
        rw [show chebyshevU a (i.1 - j.1) σ + -(2 * σ / a) * chebyshevU a (i.1 - 1 - j.1) σ +
          chebyshevU a (i.1 - 2 - j.1) σ = 0 by rw [hrec]; ring, zero_smul]

private lemma blockLBlocks_mul_blockLInvBlocks {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ)) :
    blockLBlocks a P σ * blockLInvBlocks a P σ = 1 := by
  have hdet : IsUnit (chebMatrixPoly a P σ).det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_apply]
  by_cases hi : i.1 + 1 < d <;> by_cases hj : j.1 + 1 < d
  · have hsub : (∑ k : Fin d, blockLBlocks a P σ i k * blockLInvBlocks a P σ k j) = ∑ k : Fin d,
        blockLBlocks a P σ i k * (if j.1 ≤ k.1 then (chebyshevU a (k.1 - j.1) σ) • 1 else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases hk : k.1 + 1 < d
        · simp [blockLInvBlocks_apply, hk]
        · rw [blockLBlocks_row_lt_col_last a P σ hi hk, Matrix.zero_mul, Matrix.zero_mul]
    rw [hsub, blockL_T_mul_Tinv a P σ hi, Matrix.one_apply]
  · rw [Matrix.one_apply_ne (show i ≠ j from fun h ↦ hj (h ▸ hi))]; refine Finset.sum_eq_zero
      fun k _ ↦ ?_; by_cases hk : k.1 + 1 < d
    · simp [blockLInvBlocks_apply, hk, show ¬ j.1 ≤ k.1 by have := j.isLt; omega]
    · rw [blockLBlocks_row_lt_col_last a P σ hi hk, Matrix.zero_mul]
  · rw [Matrix.one_apply_ne (show i ≠ j from fun h ↦ hi (h ▸ hj)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hself : blockLBlocks a P σ i i * blockLInvBlocks a P σ i j = -(∑ k : Fin d,
        if k.1 + 1 < d ∧ j.1 ≤ k.1 then (chebyshevU a (k.1 - j.1) σ) • blockLBlocks a P σ i k
        else 0) := by
      rw [blockLBlocks_row_last a P σ hi i, dite_eq_right_iff.mpr (absurd · hi),
        blockLInvBlocks_apply, ite_eq_right_iff.mpr (absurd · hi), ite_eq_left_iff.mpr (absurd hj),
        Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mul]
    have hrest : (∑ k ∈ Finset.univ.erase i, blockLBlocks a P σ i k * blockLInvBlocks a P σ k j) =
        ∑ k : Fin d, if k.1 + 1 < d ∧ j.1 ≤ k.1 then
          (chebyshevU a (k.1 - j.1) σ) • blockLBlocks a P σ i k else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi), zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k.1 + 1 < d := by
        have := k.isLt; have := (Finset.mem_erase.mp hk).1; have := i.isLt; omega
      simp only [blockLInvBlocks_apply, hklt, ↓reduceIte]; by_cases hjk : j.1 ≤ k.1 <;>
        simp [hjk, hklt]
    rw [hself, hrest, neg_add_cancel]
  · have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    subst hij; simp only [Matrix.one_apply_eq]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [blockLBlocks_row_last a P σ hi i, dite_eq_right_iff.mpr (absurd · hi),
        blockLInvBlocks_apply, ite_eq_right_iff.mpr (absurd · hi),
        ite_eq_right_iff.mpr (absurd · hi), Matrix.mul_nonsing_inv _ hdet]
    · intro k _ hki; have hklt : k.1 + 1 < d := by have := k.isLt; have := i.isLt; omega
      simp [blockLInvBlocks_apply, hklt, show ¬ i.1 ≤ k.1 by have := i.isLt; omega]

/-- $L_\sigma L_\sigma^{-1} = I_{dn}$ whenever $P(\sigma)$ is invertible. -/
theorem blockL_mul_blockLInv {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (σ : K) (hP : IsUnit (chebMatrixPoly a P σ)) : blockL a P σ * blockLInv a P σ = 1 := by
  rw [blockL_def, blockLInv_def, comp_mul_comp, blockLBlocks_mul_blockLInvBlocks a P σ hP,
    comp_one_eq]
/-- $L_\sigma^{-1} L_\sigma = I_{dn}$ whenever $P(\sigma)$ is invertible. -/
theorem blockLInv_mul_blockL {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (σ : K) (hP : IsUnit (chebMatrixPoly a P σ)) : blockLInv a P σ * blockL a P σ = 1 :=
  mul_eq_one_comm.mp (blockL_mul_blockLInv a P σ hP)
/-- `blockLInv a P σ` equals `(blockL a P σ)⁻¹` whenever $P(\sigma)$ is invertible. -/
theorem blockLInv_eq_inv {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (σ : K) (hP : IsUnit (chebMatrixPoly a P σ)) : blockLInv a P σ = (blockL a P σ)⁻¹ :=
  (Matrix.inv_eq_right_inv (blockL_mul_blockLInv a P σ hP)).symm
private lemma blockLBlocks_isLowerTriangular {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) :
    (blockLBlocks a P σ).IsLowerTriangular := by
  intro i j hij; have hij' : i.1 < j.1 := OrderDual.toDual_lt_toDual.mp hij
  rw [blockLBlocks_row_lt a P σ (by have := j.isLt; omega) j]
  simp [show i ≠ j from fun h ↦ by subst h; exact lt_irrefl _ hij',
    show i.1 ≠ j.1 + 1 by omega, show i.1 ≠ j.1 + 2 by omega]
/-- $L_\sigma$ is block lower triangular. -/
theorem blockL_blockTriangular {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (σ : K) : (blockL a P σ).BlockTriangular (fun p ↦ OrderDual.toDual p.1) :=
  (blockLBlocks_isLowerTriangular a P σ).comp
/-- $\det(L_\sigma) = \det(P(\sigma))$ for all $d \ge 1$. -/
theorem det_blockL {d n : ℕ} (hd : 1 ≤ d) (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (σ : K) : (blockL a P σ).det = (chebMatrixPoly a P σ).det := by
  rw [blockL_def, det_comp_of_isLowerTriangular _ (blockLBlocks_isLowerTriangular a P σ)]
  let iLast : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  rw [Finset.prod_eq_single_of_mem iLast (Finset.mem_univ _)]
  · have hnot : ¬ iLast.1 + 1 < d := by simp [iLast]; omega
    rw [blockLBlocks_row_last a P σ hnot iLast, dite_eq_right_iff.mpr (absurd · hnot)]
  · intro i _ hi_ne; have hlt : i.1 + 1 < d := by
      have := i.isLt; have hne : i.1 ≠ d - 1 := fun h ↦ hi_ne (Fin.ext (by simp [iLast, h])); omega
    rw [blockLBlocks_row_lt a P σ hlt i]; simp
/-- For $d \ge 1$, $L_\sigma$ is invertible if and only if $P(\sigma)$ is invertible. -/
theorem isUnit_blockL_iff_isUnit_chebMatrixPoly {d n : ℕ} (hd : 1 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) :
    IsUnit (blockL a P σ) ↔ IsUnit (chebMatrixPoly a P σ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_blockL hd]

/-- Factored matrix inverse identity $(K - \sigma M)^{-1} = \Pi U_\sigma^{-1} L_\sigma^{-1}$
for $d \ge 2$. -/
theorem companionPencil_inv_eq {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K)
    (hσ : IsUnit (companionK P - σ • companionM a P)) :
    (companionK P - σ • companionM a P)⁻¹ = blockCyclicPerm * blockUInv a σ * blockLInv a P σ := by
  have hP := (isUnit_companionPencil_iff_isUnit_chebMatrixPoly hd a P σ).mp hσ
  refine Matrix.inv_eq_right_inv ?_
  calc (companionK P - σ • companionM a P) * (blockCyclicPerm * blockUInv a σ * blockLInv a P σ)
      = ((companionK P - σ • companionM a P) * blockCyclicPerm) *
          (blockUInv a σ * blockLInv a P σ) := by simp only [Matrix.mul_assoc]
    _ = blockL a P σ * ((blockU a σ * blockUInv a σ) * blockLInv a P σ) := by
        rw [← blockL_mul_blockU hd]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [blockU_mul_blockUInv, Matrix.one_mul, blockL_mul_blockLInv a P σ hP]
/-- Shift-and-invert preconditioner action $(K - \sigma M)^{-1} y =
\Pi U_\sigma^{-1} L_\sigma^{-1} y$ for $d \ge 2$. -/
theorem companionPencil_inv_mulVec {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K)
    (hσ : IsUnit (companionK P - σ • companionM a P)) (y : Fin d × Fin n → K) :
    (companionK P - σ • companionM a P)⁻¹ *ᵥ y =
      blockCyclicPerm *ᵥ (blockUInv a σ *ᵥ (blockLInv a P σ *ᵥ y)) := by
  rw [companionPencil_inv_eq hd a P σ hσ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
/-- Adjoint shift-and-invert preconditioner action $(K - \sigma M)^{-T} y =
L_\sigma^{-T} U_\sigma^{-T} \Pi^{\top} y$ for $d \ge 2$. -/
theorem companionPencil_inv_transpose_mulVec {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K)
    (hσ : IsUnit (companionK P - σ • companionM a P)) (y : Fin d × Fin n → K) :
    (companionK P - σ • companionM a P)⁻¹ᵀ *ᵥ y =
      (blockLInv a P σ)ᵀ *ᵥ ((blockUInv a σ)ᵀ *ᵥ (blockCyclicPermᵀ *ᵥ y)) := by
  rw [companionPencil_inv_eq hd a P σ hσ, Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mulVec_mulVec]
/-- Equivalent form $((K - \sigma M)^{\top})^{-1} y = L_\sigma^{-T} U_\sigma^{-T} \Pi^{\top} y$
for $d \ge 2$. -/
theorem companionPencil_transpose_inv_mulVec {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K)
    (hσ : IsUnit (companionK P - σ • companionM a P)) (y : Fin d × Fin n → K) :
    ((companionK P - σ • companionM a P)ᵀ)⁻¹ *ᵥ y =
      (blockLInv a P σ)ᵀ *ᵥ ((blockUInv a σ)ᵀ *ᵥ (blockCyclicPermᵀ *ᵥ y)) := by
  rw [← Matrix.transpose_nonsing_inv, companionPencil_inv_transpose_mulVec hd a P σ hσ y]

end InversesAndTriangularity

section ForwardBackwardSubstitutions
variable {K : Type*} [Field K]

/-- Explicit backward-substitution action of $U_\sigma^{-1}$ on blocks `i` with `i + 1 < d`. -/
theorem blockUInv_mulVec_lt {d n : ℕ} (a σ : K) (y : Fin d × Fin n → K) {i : Fin d}
    (hi : i.1 + 1 < d) (r : Fin n) : (blockUInv a σ *ᵥ y) (i, r) =
      y (i, r) + chebyshevTau a (i.1 + 1) σ * y (⟨d - 1, by omega⟩, r) := by
  rw [blockUInv_def, comp_mulVec_block]; let iLast : Fin d := ⟨d - 1, by omega⟩
  have hil : i ≠ iLast := fun h ↦ by have := congr_arg Fin.val h; simp [iLast] at this; omega
  rw [sum_finset_eq_add_two Finset.univ (Finset.mem_univ i) (Finset.mem_univ iLast) hil]
  · simp [iLast, blockUInvBlocks_apply, hil, hi, show (d - 1) + 1 = d by omega,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul]
  · intro k _ hki hkl; simp [blockUInvBlocks_apply, hki.symm, show ¬ (i.1 + 1 < d ∧ k.1 + 1 = d)
      from fun h ↦ hkl (Fin.ext (by have := k.isLt; have := h.2; simp [iLast]; omega))]
/-- Explicit action of $U_\sigma^{-1}$ on the last block `d - 1`. -/
theorem blockUInv_mulVec_last {d n : ℕ} (a σ : K) (y : Fin d × Fin n → K) {i : Fin d}
    (hi : ¬ i.1 + 1 < d) (r : Fin n) : (blockUInv a σ *ᵥ y) (i, r) = y (i, r) := by
  rw [blockUInv_def, comp_mulVec_block, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [blockUInvBlocks_apply]
  · intro k _ hki; simp [blockUInvBlocks_apply, hki.symm, show ¬ (i.1 + 1 < d ∧ k.1 + 1 = d) from
      fun h ↦ hi h.1]
/-- Characterization `U_σ *ᵥ z = y ↔ z = U_σ⁻¹ *ᵥ y`. -/
theorem blockU_mulVec_eq_iff {d n : ℕ} (a σ : K) (z y : Fin d × Fin n → K) :
    blockU a σ *ᵥ z = y ↔ z = blockUInv a σ *ᵥ y :=
  ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, blockUInv_mul_blockU, Matrix.one_mulVec],
   fun h ↦ by rw [h, Matrix.mulVec_mulVec, blockU_mul_blockUInv, Matrix.one_mulVec]⟩
/-- Explicit action of $U_\sigma^{-T}$ on blocks `i` with `i + 1 < d`. -/
theorem blockUInv_transpose_mulVec_lt {d n : ℕ} (a σ : K) (y : Fin d × Fin n → K) {i : Fin d}
    (hi : i.1 + 1 < d) (r : Fin n) : ((blockUInv a σ)ᵀ *ᵥ y) (i, r) = y (i, r) := by
  rw [blockUInv_def, comp_transpose_mulVec_block, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [blockUInvBlocks_apply]
  · intro k _ hki; simp [blockUInvBlocks_apply, hki, show ¬ (k.1 + 1 < d ∧ i.1 + 1 = d) by omega]
/-- Explicit action of $U_\sigma^{-T}$ on the last block `d - 1`. -/
theorem blockUInv_transpose_mulVec_last {d n : ℕ} (a σ : K) (y : Fin d × Fin n → K) {i : Fin d}
    (hi : ¬ i.1 + 1 < d) (r : Fin n) : ((blockUInv a σ)ᵀ *ᵥ y) (i, r) =
      y (i, r) + ∑ k : Fin d, if k.1 + 1 < d then chebyshevTau a (k.1 + 1) σ * y (k, r)
        else 0 := by
  rw [blockUInv_def, comp_transpose_mulVec_block, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    show ((blockUInvBlocks a σ i i)ᵀ *ᵥ fun s ↦ y (i, s)) r = y (i, r) by
      simp [blockUInvBlocks_apply]]; congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right_iff.mpr (absurd · hi), zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; have hki : k ≠ i := (Finset.mem_erase.mp hk).1
  simp [blockUInvBlocks_apply, hki, show k.1 + 1 < d by have := k.isLt; omega,
    show i.1 + 1 = d by have := i.isLt; omega, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul]
/-- Characterization `U_σᵀ *ᵥ w = y ↔ w = U_σ⁻¹ᵀ *ᵥ y`. -/
theorem blockU_transpose_mulVec_eq_iff {d n : ℕ} (a σ : K) (w y : Fin d × Fin n → K) :
    (blockU a σ)ᵀ *ᵥ w = y ↔ w = (blockUInv a σ)ᵀ *ᵥ y := by
  have h1 : (blockUInv a σ : Matrix (Fin d × Fin n) (Fin d × Fin n) K)ᵀ * (blockU a σ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, blockU_mul_blockUInv, Matrix.transpose_one]
  have h2 : (blockU a σ : Matrix (Fin d × Fin n) (Fin d × Fin n) K)ᵀ * (blockUInv a σ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, blockUInv_mul_blockU, Matrix.transpose_one]
  exact ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec],
    fun h ↦ by rw [h, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]⟩

/-- Recursive prefix step for forward substitution on $L_\sigma z = y$. -/
noncomputable def blockLForwardStep {d n : ℕ} (a σ : K) (y : Fin d × Fin n → K) : ℕ → Fin n → K
  | 0 => fun r ↦ if h : 0 < d then y (⟨0, h⟩, r) else 0
  | 1 => fun r ↦ if h : 1 < d then y (⟨1, h⟩, r) + (2 * σ / a) * blockLForwardStep a σ y 0 r
      else 0
  | k + 2 => fun r ↦ if h : k + 2 < d then y (⟨k + 2, h⟩, r) +
      (2 * σ / a) * blockLForwardStep a σ y (k + 1) r - blockLForwardStep a σ y k r else 0

/-- Constructive forward substitution solve for $L_\sigma z = y$. -/
noncomputable def blockLForwardSolve {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (y : Fin d × Fin n → K) :
    Fin d × Fin n → K := fun p ↦ if p.1.1 + 1 < d then blockLForwardStep a σ y p.1.1 p.2
  else ((chebMatrixPoly a P σ)⁻¹ *ᵥ fun r ↦ y (p.1, r) - ∑ j : Fin d, if j.1 + 1 < d then
    (blockLBlocks a P σ p.1 j *ᵥ blockLForwardStep a σ y j.1) r else 0) p.2
/-- Definitional expansion of `blockLForwardSolve`. -/
theorem blockLForwardSolve_def {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (y : Fin d × Fin n → K) :
    blockLForwardSolve a P σ y = fun p ↦ if p.1.1 + 1 < d then blockLForwardStep a σ y p.1.1 p.2
      else ((chebMatrixPoly a P σ)⁻¹ *ᵥ fun r ↦ y (p.1, r) - ∑ j : Fin d, if j.1 + 1 < d then
        (blockLBlocks a P σ p.1 j *ᵥ blockLForwardStep a σ y j.1) r else 0) p.2 := rfl

private lemma blockL_mulVec_of_forwardRec {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (z y : Fin d × Fin n → K)
    (h0 : ∀ r, z (⟨0, by omega⟩, r) = y (⟨0, by omega⟩, r)) (h1 : 3 ≤ d → ∀ r,
      z (⟨1, by omega⟩, r) = y (⟨1, by omega⟩, r) + (2 * σ / a) * z (⟨0, by omega⟩, r))
    (hsucc : ∀ (k : ℕ) (hk : k + 3 < d) (r : Fin n), z (⟨k + 2, by omega⟩, r) =
      y (⟨k + 2, by omega⟩, r) + (2 * σ / a) * z (⟨k + 1, by omega⟩, r) - z (⟨k, by omega⟩, r))
    (hlast : ∀ r, (∑ j : Fin d, if j.1 + 1 < d then
        (blockLBlocks a P σ ⟨d - 1, by omega⟩ j *ᵥ fun s ↦ z (j, s)) r else 0) +
        (chebMatrixPoly a P σ *ᵥ fun s ↦ z (⟨d - 1, by omega⟩, s)) r = y (⟨d - 1, by omega⟩, r)) :
    blockL a P σ *ᵥ z = y := by
  ext ⟨i, r⟩; rw [blockL_def, comp_mulVec_block]; by_cases hi : i.1 + 1 < d
  · rw [blockLBlocks_row_lt_mulVec a P σ hi]; rcases Nat.lt_trichotomy i.1 1 with hi0 | hi1 | hi2
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); simp [hi_eq, h0 r]
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [show 0 < i.1 by omega, ↓reduceDIte, show ¬ 1 < i.1 by omega, add_zero]
      rw [show (⟨i.1 - 1, by omega⟩ : Fin d) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
        congrArg (fun j : Fin d ↦ z (j, r)) hi_eq, congrArg (fun j : Fin d ↦ y (j, r)) hi_eq,
        h1 (by omega) r]; ring
    · have hsucc_i := hsucc (i.1 - 2) (by omega) r
      rw [show (⟨i.1 - 2 + 2, by omega⟩ : Fin d) = i from Fin.ext (by dsimp; omega),
        show (⟨i.1 - 2 + 1, by omega⟩ : Fin d) = ⟨i.1 - 1, by omega⟩ from
          Fin.ext (by dsimp; omega)] at hsucc_i
      simp only [show 0 < i.1 by omega, ↓reduceDIte, show 1 < i.1 by omega, hsucc_i]; ring
  · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), show (blockLBlocks a P σ i i *ᵥ fun s ↦
      z (i, s)) r = (chebMatrixPoly a P σ *ᵥ fun s ↦ z (⟨d - 1, by omega⟩, s)) r from by
        rw [blockLBlocks_row_last a P σ hi i, dite_eq_right_iff.mpr (absurd · hi)]
        exact congrArg (fun x : Fin d ↦ (chebMatrixPoly a P σ *ᵥ fun s ↦ z (x, s)) r) hi_eq,
      show (∑ j ∈ Finset.univ.erase i, (blockLBlocks a P σ i j *ᵥ fun s ↦ z (j, s)) r) =
        ∑ j : Fin d, if j.1 + 1 < d then (blockLBlocks a P σ ⟨d - 1, by omega⟩ j *ᵥ fun s ↦
          z (j, s)) r else 0 from by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right_iff.mpr (absurd · hi),
          zero_add]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : j.1 + 1 < d := by have := j.isLt; have := (Finset.mem_erase.mp hj).1; omega
        rw [ite_eq_left_iff.mpr (absurd hjlt)]
        exact congrArg (fun x : Fin d ↦ (blockLBlocks a P σ x j *ᵥ fun s ↦ z (j, s)) r) hi_eq,
      add_comm, congrArg (fun x : Fin d ↦ y (x, r)) hi_eq]; exact hlast r

/-- `blockLForwardSolve a P σ y` satisfies `blockL a P σ *ᵥ z = y` whenever $P(\sigma)$ is
invertible. -/
theorem blockL_mulVec_blockLForwardSolve {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ))
    (y : Fin d × Fin n → K) : blockL a P σ *ᵥ blockLForwardSolve a P σ y = y := by
  have hdet : IsUnit (chebMatrixPoly a P σ).det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  by_cases hd2 : 2 ≤ d
  · refine blockL_mulVec_of_forwardRec hd2 a P σ _ y (fun r ↦ by simp [blockLForwardSolve_def,
      blockLForwardStep, show 0 < d by omega, show (0 : ℕ) + 1 < d by omega]) (fun hd3 r ↦ by
      simp [blockLForwardSolve_def, blockLForwardStep, show (1 : ℕ) + 1 < d by omega,
        show (0 : ℕ) + 1 < d by omega, show 0 < d by omega]) (fun k hk r ↦ by
      simp [blockLForwardSolve_def, blockLForwardStep, show k + 2 + 1 < d by omega,
        show k + 1 + 1 < d by omega, show k + 1 < d by omega]) fun r ↦ ?_
    have hvec : (fun s ↦ blockLForwardSolve a P σ y (⟨d - 1, by omega⟩, s)) =
        (chebMatrixPoly a P σ)⁻¹ *ᵥ fun r ↦ y (⟨d - 1, by omega⟩, r) - ∑ j : Fin d,
          if j.1 + 1 < d then (blockLBlocks a P σ ⟨d - 1, by omega⟩ j *ᵥ
            blockLForwardStep a σ y j.1) r else 0 := by
      ext s; simp [blockLForwardSolve_def, show ¬ (d - 1 + 1 < d) by omega]
    have hsum : (∑ j : Fin d, if j.1 + 1 < d then (blockLBlocks a P σ ⟨d - 1, by omega⟩ j *ᵥ
          fun s ↦ blockLForwardSolve a P σ y (j, s)) r else 0) =
        ∑ j : Fin d, if j.1 + 1 < d then (blockLBlocks a P σ ⟨d - 1, by omega⟩ j *ᵥ
          blockLForwardStep a σ y j.1) r else 0 := Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j.1 + 1 < d
      · simp [hj, show (fun s ↦ blockLForwardSolve a P σ y (j, s)) = blockLForwardStep a σ y j.1
          from by ext s; simp [blockLForwardSolve_def, hj]]
      · simp [hj]
    rw [hvec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, hsum,
      add_sub_cancel]
  · ext ⟨i, r⟩; have hd1 : d = 1 := by have := i.isLt; omega
    subst hd1; have hi0 : i = 0 := Fin.ext (by omega); subst hi0
    rw [blockL_def, comp_mulVec_block, Fin.sum_univ_one]
    have hvec : (fun s ↦ blockLForwardSolve a P σ y (0, s)) =
        (chebMatrixPoly a P σ)⁻¹ *ᵥ fun r ↦ y (0, r) := by ext s; simp [blockLForwardSolve_def]
    rw [blockLBlocks_row_last a P σ (by simp) 0, dite_eq_right_iff.mpr (by simp), hvec,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- The recursive forward-substitution map `blockLForwardSolve` computes $L_\sigma^{-1} y$. -/
theorem blockLForwardSolve_eq_blockLInv_mulVec {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ))
    (y : Fin d × Fin n → K) : blockLForwardSolve a P σ y = blockLInv a P σ *ᵥ y := by
  have hmul := congrArg (blockLInv a P σ *ᵥ ·) (blockL_mulVec_blockLForwardSolve a P σ hP y)
  rwa [Matrix.mulVec_mulVec, blockLInv_mul_blockL a P σ hP, Matrix.one_mulVec] at hmul

/-- Characterization `L_σ *ᵥ z = y ↔ z = L_σ⁻¹ *ᵥ y` when $P(\sigma)$ is invertible. -/
theorem blockL_mulVec_eq_iff {d n : ℕ} (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (σ : K) (hP : IsUnit (chebMatrixPoly a P σ)) (z y : Fin d × Fin n → K) :
    blockL a P σ *ᵥ z = y ↔ z = blockLInv a P σ *ᵥ y :=
  ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, blockLInv_mul_blockL a P σ hP, Matrix.one_mulVec],
   fun h ↦ by rw [h, Matrix.mulVec_mulVec, blockL_mul_blockLInv a P σ hP, Matrix.one_mulVec]⟩

/-- Explicit block-`0` forward-substitution formula for $L_\sigma^{-1} y$ (`2 ≤ d`). -/
theorem blockLInv_mulVec_zero {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ))
    (y : Fin d × Fin n → K) (r : Fin n) :
    (blockLInv a P σ *ᵥ y) (⟨0, by omega⟩, r) = y (⟨0, by omega⟩, r) := by
  rw [← blockLForwardSolve_eq_blockLInv_mulVec a P σ hP y]; simp [blockLForwardSolve_def,
    blockLForwardStep, show 0 < d by omega, show (0 : ℕ) + 1 < d by omega]

/-- Explicit block-`1` forward-substitution formula for $L_\sigma^{-1} y$ (`3 ≤ d`). -/
theorem blockLInv_mulVec_one {d n : ℕ} (hd : 3 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ))
    (y : Fin d × Fin n → K) (r : Fin n) : (blockLInv a P σ *ᵥ y) (⟨1, by omega⟩, r) =
      y (⟨1, by omega⟩, r) + (2 * σ / a) * (blockLInv a P σ *ᵥ y) (⟨0, by omega⟩, r) := by
  rw [← blockLForwardSolve_eq_blockLInv_mulVec a P σ hP y]; simp [blockLForwardSolve_def,
    blockLForwardStep, show (1 : ℕ) + 1 < d by omega, show (0 : ℕ) + 1 < d by omega,
    show 0 < d by omega]

/-- Explicit forward-substitution recurrence for block `k + 2` of $L_\sigma^{-1} y$
(`k + 3 < d`). -/
theorem blockLInv_mulVec_succ_succ {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ))
    (y : Fin d × Fin n → K) {k : ℕ} (hk : k + 3 < d) (r : Fin n) :
    (blockLInv a P σ *ᵥ y) (⟨k + 2, by omega⟩, r) = y (⟨k + 2, by omega⟩, r) +
      (2 * σ / a) * (blockLInv a P σ *ᵥ y) (⟨k + 1, by omega⟩, r) -
      (blockLInv a P σ *ᵥ y) (⟨k, by omega⟩, r) := by
  rw [← blockLForwardSolve_eq_blockLInv_mulVec a P σ hP y]; simp [blockLForwardSolve_def,
    blockLForwardStep, show k + 2 + 1 < d by omega, show k + 1 + 1 < d by omega,
    show k + 1 < d by omega]

/-- Explicit last-block formula for $L_\sigma^{-1} y$ via a single $P(\sigma)^{-1}$ solve
(`1 ≤ d`). -/
theorem blockLInv_mulVec_last {d n : ℕ} (hd : 1 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ))
    (y : Fin d × Fin n → K) : (fun r ↦ (blockLInv a P σ *ᵥ y) (⟨d - 1, by omega⟩, r)) =
      (chebMatrixPoly a P σ)⁻¹ *ᵥ fun r ↦ y (⟨d - 1, by omega⟩, r) -
        ∑ j : Fin d, if j.1 + 1 < d then
          (blockLBlocks a P σ ⟨d - 1, by omega⟩ j *ᵥ fun s ↦ (blockLInv a P σ *ᵥ y) (j, s)) r
        else 0 := by
  rw [← blockLForwardSolve_eq_blockLInv_mulVec a P σ hP y]; ext r
  simp only [blockLForwardSolve_def, show ¬ (d - 1 + 1 < d) by omega, ↓reduceIte]; congr 2; ext s
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : j.1 + 1 < d <;> simp [hj]

/-- Uniqueness of forward-substitution solutions: any vector `z` satisfying the forward block
recurrences and last-row $P(\sigma)$ equation equals $L_\sigma^{-1} y$. -/
theorem eq_blockLInv_mulVec_of_forwardRec {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ))
    (z y : Fin d × Fin n → K) (h0 : ∀ r, z (⟨0, by omega⟩, r) = y (⟨0, by omega⟩, r))
    (h1 : 3 ≤ d → ∀ r, z (⟨1, by omega⟩, r) =
      y (⟨1, by omega⟩, r) + (2 * σ / a) * z (⟨0, by omega⟩, r))
    (hsucc : ∀ (k : ℕ) (hk : k + 3 < d) (r : Fin n), z (⟨k + 2, by omega⟩, r) =
      y (⟨k + 2, by omega⟩, r) + (2 * σ / a) * z (⟨k + 1, by omega⟩, r) - z (⟨k, by omega⟩, r))
    (hlast : ∀ r, (∑ j : Fin d, if j.1 + 1 < d then
        (blockLBlocks a P σ ⟨d - 1, by omega⟩ j *ᵥ fun s ↦ z (j, s)) r else 0) +
        (chebMatrixPoly a P σ *ᵥ fun s ↦ z (⟨d - 1, by omega⟩, s)) r = y (⟨d - 1, by omega⟩, r)) :
    z = blockLInv a P σ *ᵥ y :=
  (blockL_mulVec_eq_iff a P σ hP z y).mp
    (blockL_mulVec_of_forwardRec hd a P σ z y h0 h1 hsucc hlast)

/-- Recursive backward-substitution step for solving $L_\sigma^{\top} w = y$, indexed by reverse
offset `m = d - 1 - i`. -/
noncomputable def blockLTransposeBackStep {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (y : Fin d × Fin n → K) : ℕ → Fin n → K
  | 0 => fun r ↦ if h : 0 < d then ((chebMatrixPoly a P σ)⁻¹ᵀ *ᵥ fun s ↦
      y (⟨d - 1, by omega⟩, s)) r else 0
  | 1 => fun r ↦ if h : 1 < d then y (⟨d - 2, by omega⟩, r) - ((blockLBlocks a P σ ⟨d - 1,
      by omega⟩ ⟨d - 2, by omega⟩)ᵀ *ᵥ blockLTransposeBackStep a P σ y 0) r else 0
  | 2 => fun r ↦ if h : 2 < d then y (⟨d - 3, by omega⟩, r) + (2 * σ / a) *
      blockLTransposeBackStep a P σ y 1 r - ((blockLBlocks a P σ ⟨d - 1, by omega⟩
        ⟨d - 3, by omega⟩)ᵀ *ᵥ blockLTransposeBackStep a P σ y 0) r else 0
  | m + 3 => fun r ↦ if h : m + 3 < d then y (⟨d - 1 - (m + 3), by omega⟩, r) +
      (2 * σ / a) * blockLTransposeBackStep a P σ y (m + 2) r -
      blockLTransposeBackStep a P σ y (m + 1) r - ((blockLBlocks a P σ ⟨d - 1, by omega⟩
        ⟨d - 1 - (m + 3), by omega⟩)ᵀ *ᵥ blockLTransposeBackStep a P σ y 0) r else 0

/-- Constructive backward-substitution solve for $L_\sigma^{\top} w = y$. -/
noncomputable def blockLTransposeBackwardSolve {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (y : Fin d × Fin n → K) :
    Fin d × Fin n → K := fun p ↦ blockLTransposeBackStep a P σ y (d - 1 - p.1.1) p.2

/-- Definitional expansion of `blockLTransposeBackwardSolve`. -/
theorem blockLTransposeBackwardSolve_def {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (y : Fin d × Fin n → K) :
    blockLTransposeBackwardSolve a P σ y =
      fun p ↦ blockLTransposeBackStep a P σ y (d - 1 - p.1.1) p.2 := rfl

private lemma blockLBlocks_col_lt_sum {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) {i : Fin d} (hi : i.1 + 1 < d)
    (f : Fin d → Matrix (Fin n) (Fin n) K) : ∑ j : Fin d, f j * blockLBlocks a P σ j i = f i +
      (if _ : i.1 + 2 < d then (-(2 * σ / a)) • f ⟨i.1 + 1, by omega⟩ else 0) +
      (if _ : i.1 + 3 < d then f ⟨i.1 + 2, by omega⟩ else 0) +
      f ⟨d - 1, by omega⟩ * blockLBlocks a P σ ⟨d - 1, by omega⟩ i := by
  let iL : Fin d := ⟨d - 1, by omega⟩; let j1 : Fin d := ⟨i.1 + 1, hi⟩
  let j2 : Fin d := ⟨(i.1 + 2) % d, Nat.mod_lt _ (by omega)⟩
  have hiL : i ≠ iL := fun h ↦ by have := congr_arg Fin.val h; dsimp [iL] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iL), add_comm (f iL * _)]
  refine congrArg (· + f iL * blockLBlocks a P σ iL i) ?_
  rw [sum_finset_tridiag (Finset.univ.erase iL) (p₁ := i.1 + 2 < d) (p₂ := i.1 + 3 < d)
    (j₀ := i) (j₁ := j1) (j₂ := j2) (fun h ↦ by omega)
    (Finset.mem_erase.mpr ⟨hiL, Finset.mem_univ _⟩)
    (fun h ↦ ⟨Finset.mem_erase.mpr ⟨fun e ↦ by
        have := congr_arg Fin.val e; dsimp [j1, iL] at this; omega, Finset.mem_univ _⟩,
      fun e ↦ by have := congr_arg Fin.val e; dsimp [j1] at this; omega⟩)
    (fun h ↦ ⟨Finset.mem_erase.mpr ⟨fun e ↦ by
        have := congr_arg Fin.val e; dsimp [j2, iL] at this
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega, Finset.mem_univ _⟩,
      fun e ↦ by have := congr_arg Fin.val e; dsimp [j2] at this
                 rw [Nat.mod_eq_of_lt (by omega)] at this; omega,
      fun e ↦ by have := congr_arg Fin.val e; dsimp [j1, j2] at this
                 rw [Nat.mod_eq_of_lt (by omega)] at this; omega⟩)]
  · rw [show blockLBlocks a P σ i i = 1 from by rw [blockLBlocks_row_lt a P σ hi i]; simp,
      Matrix.mul_one]; congr 1
    · congr 1; split_ifs with h1
      · rw [show blockLBlocks a P σ j1 i = (-(2 * σ / a)) • 1 from by
          rw [blockLBlocks_row_lt a P σ h1 i]; simp [show j1 ≠ i from fun e ↦ by
            have := congr_arg Fin.val e; dsimp [j1] at this; omega, show j1.1 = i.1 + 1 from rfl],
          Matrix.mul_smul, Matrix.mul_one]
      · rfl
    · split_ifs with h2
      · have h1 : i.1 + 2 < d := by omega
        have hj2e : j2 = ⟨i.1 + 2, h1⟩ := Fin.ext (Nat.mod_eq_of_lt h1)
        rw [show blockLBlocks a P σ j2 i = 1 from by
          rw [hj2e, blockLBlocks_row_lt a P σ h2 i]; simp [show (⟨i.1 + 2, h1⟩ : Fin d) ≠ i from
            fun e ↦ by have := congr_arg Fin.val e; simp at this], Matrix.mul_one, hj2e]
      · rfl
  · intro j hj hji hj1 hj2
    have hneL : j.1 ≠ d - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext (by dsimp [iL]; omega))
    rw [blockLBlocks_row_lt a P σ (by have := j.isLt; omega) i]
    simp [hji, show j.1 ≠ i.1 + 1 from fun h ↦ hj1 (by omega) (Fin.ext h), show j.1 ≠ i.1 + 2 from
      fun h ↦ hj2 (by omega) (Fin.ext (by dsimp [j2]; rw [Nat.mod_eq_of_lt (by omega), h]))]

private lemma blockLBlocks_col_lt_mulVec {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) {i : Fin d} (hi : i.1 + 1 < d)
    (w : Fin d × Fin n → K) (r : Fin n) :
    (∑ j : Fin d, ((blockLBlocks a P σ j i)ᵀ *ᵥ fun s ↦ w (j, s)) r) = w (i, r) -
      (if h1 : i.1 + 2 < d then (2 * σ / a) * w (⟨i.1 + 1, by omega⟩, r) else 0) +
      (if h2 : i.1 + 3 < d then w (⟨i.1 + 2, by omega⟩, r) else 0) +
      ((blockLBlocks a P σ ⟨d - 1, by omega⟩ i)ᵀ *ᵥ fun s ↦ w (⟨d - 1, by omega⟩, s)) r := by
  have hM := congr_fun (congr_fun (blockLBlocks_col_lt_sum a P σ hi
    (fun j ↦ Matrix.of fun (_ : Fin n) s ↦ w (j, s))) r) r
  simp only [Matrix.sum_apply, Matrix.add_apply] at hM; simp_rw [transpose_mulVec_eq_row_mul, hM]
  split_ifs <;> simp <;> ring

/-- `blockLTransposeBackwardSolve a P σ y` satisfies `(blockL a P σ)ᵀ *ᵥ w = y` whenever
$P(\sigma)$ is invertible. -/
theorem blockL_transpose_mulVec_blockLTransposeBackwardSolve {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ))
    (y : Fin d × Fin n → K) : (blockL a P σ)ᵀ *ᵥ blockLTransposeBackwardSolve a P σ y = y := by
  have hdetT := Matrix.isUnit_det_transpose _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)
  ext ⟨i, r⟩; rw [blockL_def, comp_transpose_mulVec_block]
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let iLast : Fin d := ⟨d - 1, by omega⟩
  have hnot_last : ¬ iLast.1 + 1 < d := by simp [iLast]; omega
  rcases hcase : d - 1 - i.1 with _ | _ | _ | k
  · have hi_eq : i = iLast := Fin.ext (by dsimp [iLast]; have := i.isLt; omega)
    subst hi_eq; rw [Finset.sum_eq_single_of_mem iLast (Finset.mem_univ _)]
    · have hvec : (fun s ↦ blockLTransposeBackwardSolve a P σ y (iLast, s)) =
          (chebMatrixPoly a P σ)⁻¹ᵀ *ᵥ fun s ↦ y (iLast, s) := by
        ext s; simp [blockLTransposeBackwardSolve_def, iLast, blockLTransposeBackStep, hd]
      rw [blockLBlocks_row_last a P σ hnot_last iLast, dite_eq_right_iff.mpr (absurd · hnot_last),
        hvec, Matrix.transpose_nonsing_inv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT,
        Matrix.one_mulVec]
    · intro j _ hj; rw [blockLBlocks_row_lt a P σ (by have := j.isLt; simp [iLast] at hj; omega)
        iLast]; simp [hj, show j.1 ≠ iLast.1 + 1 by simp [iLast]; omega,
        show j.1 ≠ iLast.1 + 2 by simp [iLast]; omega]
  · have hilt : i.1 + 1 < d := by omega
    rw [blockLBlocks_col_lt_mulVec a P σ hilt]; simp only [show ¬ i.1 + 2 < d by omega,
      show ¬ i.1 + 3 < d by omega, ↓reduceDIte, sub_zero, add_zero]
    rw [show blockLTransposeBackwardSolve a P σ y (i, r) = y (i, r) - ((blockLBlocks a P σ
      ⟨d - 1, by omega⟩ i)ᵀ *ᵥ fun s ↦ blockLTransposeBackwardSolve a P σ y (⟨d - 1, by omega⟩,
      s)) r from by simp [blockLTransposeBackwardSolve_def, hcase, blockLTransposeBackStep,
      show 1 < d by omega, (Fin.ext (by dsimp; omega) : (⟨d - 2, by omega⟩ : Fin d) = i)]]; ring
  · have hilt : i.1 + 1 < d := by omega
    have h1_lt : i.1 + 2 < d := by omega
    rw [blockLBlocks_col_lt_mulVec a P σ hilt]; simp only [h1_lt, show ¬ i.1 + 3 < d by omega,
      ↓reduceDIte, add_zero]
    rw [show blockLTransposeBackwardSolve a P σ y (i, r) = y (i, r) + (2 * σ / a) *
      blockLTransposeBackwardSolve a P σ y (⟨i.1 + 1, hilt⟩, r) - ((blockLBlocks a P σ ⟨d - 1,
      by omega⟩ i)ᵀ *ᵥ fun s ↦ blockLTransposeBackwardSolve a P σ y (⟨d - 1, by omega⟩, s)) r from
      by simp [blockLTransposeBackwardSolve_def, hcase, show d - 1 - (i.1 + 1) = 1 by omega,
        blockLTransposeBackStep, show 2 < d by omega, (Fin.ext (by dsimp; omega) :
        (⟨d - 3, by omega⟩ : Fin d) = i), (Fin.ext (by dsimp; omega) :
        (⟨d - 2, by omega⟩ : Fin d) = ⟨i.1 + 1, hilt⟩)]]; ring
  · have hilt : i.1 + 1 < d := by omega
    have h1_lt : i.1 + 2 < d := by omega
    have h2_lt : i.1 + 3 < d := by omega
    rw [blockLBlocks_col_lt_mulVec a P σ hilt]; simp only [h1_lt, h2_lt, ↓reduceDIte]
    rw [show blockLTransposeBackwardSolve a P σ y (i, r) = y (i, r) + (2 * σ / a) *
      blockLTransposeBackwardSolve a P σ y (⟨i.1 + 1, hilt⟩, r) - blockLTransposeBackwardSolve a P σ
      y (⟨i.1 + 2, h1_lt⟩, r) - ((blockLBlocks a P σ ⟨d - 1, by omega⟩ i)ᵀ *ᵥ fun s ↦
      blockLTransposeBackwardSolve a P σ y (⟨d - 1, by omega⟩, s)) r from by
      simp [blockLTransposeBackwardSolve_def, hcase, show d - 1 - (i.1 + 1) = k + 2 by omega,
        show d - 1 - (i.1 + 2) = k + 1 by omega, blockLTransposeBackStep, show k + 3 < d by omega,
        (Fin.ext (by dsimp; omega) : (⟨d - 1 - (k + 3), by omega⟩ : Fin d) = i)]]; ring

/-- The recursive backward-substitution map `blockLTransposeBackwardSolve` computes
$L_\sigma^{-T} y$. -/
theorem blockLTransposeBackwardSolve_eq_blockLInv_transpose_mulVec {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ))
    (y : Fin d × Fin n → K) : blockLTransposeBackwardSolve a P σ y = (blockLInv a P σ)ᵀ *ᵥ y := by
  have hinv : (blockLInv a P σ)ᵀ * (blockL a P σ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, blockL_mul_blockLInv a P σ hP, Matrix.transpose_one]
  have hmul := congrArg ((blockLInv a P σ)ᵀ *ᵥ ·)
    (blockL_transpose_mulVec_blockLTransposeBackwardSolve a P σ hP y)
  rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at hmul
/-- Characterization `L_σᵀ *ᵥ w = y ↔ w = L_σ⁻¹ᵀ *ᵥ y` when $P(\sigma)$ is invertible. -/
theorem blockL_transpose_mulVec_eq_iff {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ))
    (w y : Fin d × Fin n → K) : (blockL a P σ)ᵀ *ᵥ w = y ↔ w = (blockLInv a P σ)ᵀ *ᵥ y := by
  have h1 : (blockLInv a P σ)ᵀ * (blockL a P σ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, blockL_mul_blockLInv a P σ hP, Matrix.transpose_one]
  have h2 : (blockL a P σ)ᵀ * (blockLInv a P σ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, blockLInv_mul_blockL a P σ hP, Matrix.transpose_one]
  exact ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec],
    fun h ↦ by rw [h, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]⟩
/-- Explicit last-block formula for $L_\sigma^{-T} y$ (`1 ≤ d`). -/
theorem blockLInv_transpose_mulVec_last {d n : ℕ} (hd : 1 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ))
    (y : Fin d × Fin n → K) : (fun r ↦ ((blockLInv a P σ)ᵀ *ᵥ y) (⟨d - 1, by omega⟩, r)) =
      (chebMatrixPoly a P σ)⁻¹ᵀ *ᵥ fun r ↦ y (⟨d - 1, by omega⟩, r) := by
  rw [← blockLTransposeBackwardSolve_eq_blockLInv_transpose_mulVec a P σ hP y]
  ext r; simp [blockLTransposeBackwardSolve_def, blockLTransposeBackStep, show 0 < d by omega]
/-- Explicit block-`(d - 2)` backward-substitution formula for $L_\sigma^{-T} y$ (`2 ≤ d`). -/
theorem blockLInv_transpose_mulVec_sub_two {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ))
    (y : Fin d × Fin n → K) (r : Fin n) : ((blockLInv a P σ)ᵀ *ᵥ y) (⟨d - 2, by omega⟩, r) =
      y (⟨d - 2, by omega⟩, r) - ((blockLBlocks a P σ ⟨d - 1, by omega⟩ ⟨d - 2, by omega⟩)ᵀ *ᵥ
        fun s ↦ ((blockLInv a P σ)ᵀ *ᵥ y) (⟨d - 1, by omega⟩, s)) r := by
  rw [← blockLTransposeBackwardSolve_eq_blockLInv_transpose_mulVec a P σ hP y]
  simp [blockLTransposeBackwardSolve_def, show d - 1 - (d - 2) = 1 by omega,
    blockLTransposeBackStep, show 1 < d by omega]
/-- Explicit block-`(d - 3)` backward-substitution formula for $L_\sigma^{-T} y$ (`3 ≤ d`). -/
theorem blockLInv_transpose_mulVec_sub_three {d n : ℕ} (hd : 3 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ))
    (y : Fin d × Fin n → K) (r : Fin n) : ((blockLInv a P σ)ᵀ *ᵥ y) (⟨d - 3, by omega⟩, r) =
      y (⟨d - 3, by omega⟩, r) + (2 * σ / a) * ((blockLInv a P σ)ᵀ *ᵥ y) (⟨d - 2, by omega⟩, r) -
      ((blockLBlocks a P σ ⟨d - 1, by omega⟩ ⟨d - 3, by omega⟩)ᵀ *ᵥ
        fun s ↦ ((blockLInv a P σ)ᵀ *ᵥ y) (⟨d - 1, by omega⟩, s)) r := by
  rw [← blockLTransposeBackwardSolve_eq_blockLInv_transpose_mulVec a P σ hP y]
  simp [blockLTransposeBackwardSolve_def, show d - 1 - (d - 3) = 2 by omega,
    show d - 1 - (d - 2) = 1 by omega, blockLTransposeBackStep, show 2 < d by omega]
/-- Explicit backward-substitution recurrence for block `d - 1 - (k + 3)` of $L_\sigma^{-T} y$
(`k + 3 < d`). -/
theorem blockLInv_transpose_mulVec_sub_add_three {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) (hP : IsUnit (chebMatrixPoly a P σ))
    (y : Fin d × Fin n → K) {k : ℕ} (hk : k + 3 < d) (r : Fin n) :
    ((blockLInv a P σ)ᵀ *ᵥ y) (⟨d - 1 - (k + 3), by omega⟩, r) =
      y (⟨d - 1 - (k + 3), by omega⟩, r) + (2 * σ / a) *
        ((blockLInv a P σ)ᵀ *ᵥ y) (⟨d - 1 - (k + 2), by omega⟩, r) -
        ((blockLInv a P σ)ᵀ *ᵥ y) (⟨d - 1 - (k + 1), by omega⟩, r) -
        ((blockLBlocks a P σ ⟨d - 1, by omega⟩ ⟨d - 1 - (k + 3), by omega⟩)ᵀ *ᵥ
          fun s ↦ ((blockLInv a P σ)ᵀ *ᵥ y) (⟨d - 1, by omega⟩, s)) r := by
  rw [← blockLTransposeBackwardSolve_eq_blockLInv_transpose_mulVec a P σ hP y]
  simp [blockLTransposeBackwardSolve_def, show d - 1 - (d - 1 - (k + 3)) = k + 3 by omega,
    show d - 1 - (d - 1 - (k + 2)) = k + 2 by omega,
    show d - 1 - (d - 1 - (k + 1)) = k + 1 by omega, blockLTransposeBackStep, hk]

end ForwardBackwardSubstitutions

section SourceErrataCounterexamples

private lemma errata_entry_contradiction {d : ℕ} (hd : 2 ≤ d) (a σ : ℝ)
    (P : Fin (d + 1) → Matrix (Fin 1) (Fin 1) ℝ) (i0 j0 : Fin d) (hi0 : ¬ i0.1 + 1 < d)
    (hj0 : j0.1 + 1 < d) (B : Matrix (Fin 1) (Fin 1) ℝ)
    (hneq : B 0 0 ≠ blockLBlocks a P σ i0 j0 0 0) :
    Matrix.comp (Fin d) (Fin d) (Fin 1) (Fin 1) ℝ (Matrix.of fun i j : Fin d ↦
        if i.1 = i0.1 ∧ j.1 = j0.1 then B else blockLBlocks a P σ i j) * blockU a σ ≠
      (companionK P - σ • companionM a P) * blockCyclicPerm ∧
    Matrix.comp (Fin d) (Fin d) (Fin 1) (Fin 1) ℝ (Matrix.of fun i j : Fin d ↦
        if i.1 = i0.1 ∧ j.1 = j0.1 then B else ((companionKBlocks P - σ • companionMBlocks a P) *
          (blockCyclicPermBlocks : Matrix (Fin d) (Fin d) (Matrix (Fin 1) (Fin 1) ℝ))) i j) ≠
      (companionK P - σ • companionM a P) * blockCyclicPerm := by
  have hRHS : ((companionK P - σ • companionM a P) * (blockCyclicPerm : Matrix (Fin d × Fin 1)
      (Fin d × Fin 1) ℝ)) (i0, 0) (j0, 0) = blockLBlocks a P σ i0 j0 0 0 := by
    rw [← blockL_mul_blockU hd, blockL_def, blockU_def, comp_mul_comp, Matrix.comp_apply,
      Matrix.mul_apply, Finset.sum_eq_single_of_mem j0 (Finset.mem_univ _)]
    · simp [blockUBlocks_apply]
    · intro k _ hk; simp [blockUBlocks_apply, hk, show ¬ (k.1 + 1 < d ∧ j0.1 + 1 = d) by omega]
  constructor
  · intro heq; have hLHS := congr_fun (congr_fun heq (i0, 0)) (j0, 0); rw [hRHS, Matrix.mul_apply]
      at hLHS
    have hUcol : ∀ q : Fin d × Fin 1, blockU a σ q (j0, 0) = if q = (j0, 0) then 1 else 0 := by
      intro ⟨k, s⟩; fin_cases s; by_cases hk : k = j0
      · subst hk; simp [blockU_apply, blockUBlocks_apply]
      · simp [blockU_apply, blockUBlocks_apply, hk, show ¬ (k.1 + 1 < d ∧ j0.1 + 1 = d) by omega]
    simp_rw [hUcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ] at hLHS
    simp only [↓reduceIte, Matrix.comp_apply, Matrix.of_apply, and_self] at hLHS; exact hneq hLHS
  · intro heq; have hLHS := congr_fun (congr_fun heq (i0, 0)) (j0, 0); rw [hRHS] at hLHS
    simp only [Matrix.comp_apply, Matrix.of_apply, and_self, ↓reduceIte] at hLHS; exact hneq hLHS

private lemma chebPoly_errata_three (P : Fin 4 → Matrix (Fin 1) (Fin 1) ℝ) :
    chebMatrixPoly 2 P 1 0 0 =
      P 0 0 0 + (1 / 2) * P 1 0 0 - (1 / 2) * P 2 0 0 - P 3 0 0 := by
  have ht1 : chebyshevTau (2 : ℝ) 1 1 = 1 / 2 := by rw [chebyshevTau_one]
  have ht2 : chebyshevTau (2 : ℝ) 2 1 = -1 / 2 := by rw [chebyshevTau_two]; norm_num
  have ht3 : chebyshevTau (2 : ℝ) 3 1 = -1 := by rw [chebyshevTau_succ_succ, ht2, ht1]; norm_num
  rw [chebMatrixPoly_apply, Fin.sum_univ_four]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 from rfl, chebyshevTau_zero, ht1, ht2, ht3]; simp; ring

private lemma chebPoly_errata_four (P : Fin 5 → Matrix (Fin 1) (Fin 1) ℝ) :
    chebMatrixPoly 2 P 1 0 0 =
      P 0 0 0 + (1 / 2) * P 1 0 0 - (1 / 2) * P 2 0 0 - P 3 0 0 - (1 / 2) * P 4 0 0 := by
  have ht1 : chebyshevTau (2 : ℝ) 1 1 = 1 / 2 := by rw [chebyshevTau_one]
  have ht2 : chebyshevTau (2 : ℝ) 2 1 = -1 / 2 := by rw [chebyshevTau_two]; norm_num
  have ht3 : chebyshevTau (2 : ℝ) 3 1 = -1 := by rw [chebyshevTau_succ_succ, ht2, ht1]; norm_num
  have ht4 : chebyshevTau (2 : ℝ) 4 1 = -1 / 2 := by rw [chebyshevTau_succ_succ, ht3, ht2]; norm_num
  rw [chebMatrixPoly_apply, Fin.sum_univ_five]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl, chebyshevTau_zero, ht1, ht2,
    ht3, ht4]; simp; ring

/-- Counterexample on `Fin 3 × Fin 1` over `ℝ` (`d = 3`, `n = 1`): replacing the `(2, 0)` block
`P_1 - P_3` of $L_\sigma$ or $(K - \sigma M)\Pi$ by `-P_3 + Q` breaks both identities. -/
theorem exists_wrong_lastRow_permutation_fin_three :
    ∃ (a σ : ℝ) (P : Fin 4 → Matrix (Fin 1) (Fin 1) ℝ),
      0 < a ∧ σ ∈ Set.Ioo (-a) a ∧ σ ≠ 0 ∧ (∀ ℓ : Fin 4, P ℓ ≠ 0) ∧
        IsUnit (chebMatrixPoly a P σ) ∧ IsUnit (companionK P - σ • companionM a P) ∧
        ∀ Q : Matrix (Fin 1) (Fin 1) ℝ, Q = 0 ∨ Q = P (Fin.last 3) →
          Matrix.comp (Fin 3) (Fin 3) (Fin 1) (Fin 1) ℝ (Matrix.of fun i j : Fin 3 ↦
              if i.1 = 2 ∧ j.1 = 0 then -P (Fin.last 3) + Q else blockLBlocks a P σ i j) *
            blockU a σ ≠ (companionK P - σ • companionM a P) * blockCyclicPerm ∧
          Matrix.comp (Fin 3) (Fin 3) (Fin 1) (Fin 1) ℝ (Matrix.of fun i j : Fin 3 ↦
              if i.1 = 2 ∧ j.1 = 0 then -P (Fin.last 3) + Q else ((companionKBlocks P -
                σ • companionMBlocks a P) * (blockCyclicPermBlocks :
                  Matrix (Fin 3) (Fin 3) (Matrix (Fin 1) (Fin 1) ℝ))) i j) ≠
            (companionK P - σ • companionM a P) * blockCyclicPerm := by
  let P : Fin 4 → Matrix (Fin 1) (Fin 1) ℝ := fun ℓ ↦
    Matrix.of fun _ _ ↦ if ℓ.1 = 0 then 4 else if ℓ.1 = 1 then 2 else 1
  have hPunit : IsUnit (chebMatrixPoly (2 : ℝ) P 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, chebPoly_errata_three]; simp [P]; norm_num
  refine ⟨2, 1, P, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    fun ℓ h0 ↦ by have h00 := congr_fun (congr_fun h0 0) 0; fin_cases ℓ <;> simp [P] at h00,
    hPunit, (isUnit_companionPencil_iff_isUnit_chebMatrixPoly (by omega) 2 P 1).mpr hPunit,
    fun Q hQ ↦ errata_entry_contradiction (by omega) 2 1 P ⟨2, by omega⟩ ⟨0, by omega⟩
      (by decide) (by decide) (-P (Fin.last 3) + Q) (by
        rcases hQ with rfl | rfl <;> simp [blockLBlocks_apply, P] <;> norm_num)⟩

/-- Counterexample on `Fin 4 × Fin 1` over `ℝ` (`d = 4`, `n = 1`): using `-P_4 + Q` at `(3, 1)`
breaks both $L_\sigma U_\sigma = (K - \sigma M)\Pi$ and $(K - \sigma M)\Pi$. -/
theorem exists_wrong_lastRow_permutation_fin_four :
    ∃ (a σ : ℝ) (P : Fin 5 → Matrix (Fin 1) (Fin 1) ℝ),
      0 < a ∧ σ ∈ Set.Ioo (-a) a ∧ σ ≠ 0 ∧ (∀ ℓ : Fin 5, P ℓ ≠ 0) ∧
        IsUnit (chebMatrixPoly a P σ) ∧ IsUnit (companionK P - σ • companionM a P) ∧
        ∀ Q : Matrix (Fin 1) (Fin 1) ℝ, Q = 0 ∨ Q = P (Fin.last 4) →
          Matrix.comp (Fin 4) (Fin 4) (Fin 1) (Fin 1) ℝ (Matrix.of fun i j : Fin 4 ↦
              if i.1 = 3 ∧ j.1 = 1 then -P (Fin.last 4) + Q else blockLBlocks a P σ i j) *
            blockU a σ ≠ (companionK P - σ • companionM a P) * blockCyclicPerm ∧
          Matrix.comp (Fin 4) (Fin 4) (Fin 1) (Fin 1) ℝ (Matrix.of fun i j : Fin 4 ↦
              if i.1 = 3 ∧ j.1 = 1 then -P (Fin.last 4) + Q else ((companionKBlocks P -
                σ • companionMBlocks a P) * (blockCyclicPermBlocks :
                  Matrix (Fin 4) (Fin 4) (Matrix (Fin 1) (Fin 1) ℝ))) i j) ≠
            (companionK P - σ • companionM a P) * blockCyclicPerm := by
  let P : Fin 5 → Matrix (Fin 1) (Fin 1) ℝ := fun ℓ ↦
    Matrix.of fun _ _ ↦ if ℓ.1 = 0 then 4 else if ℓ.1 = 2 then 2 else 1
  have hPunit : IsUnit (chebMatrixPoly (2 : ℝ) P 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, chebPoly_errata_four]; simp [P]; norm_num
  refine ⟨2, 1, P, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    fun ℓ h0 ↦ by have h00 := congr_fun (congr_fun h0 0) 0; fin_cases ℓ <;> simp [P] at h00,
    hPunit, (isUnit_companionPencil_iff_isUnit_chebMatrixPoly (by omega) 2 P 1).mpr hPunit,
    fun Q hQ ↦ errata_entry_contradiction (by omega) 2 1 P ⟨3, by omega⟩ ⟨1, by omega⟩
      (by decide) (by decide) (-P (Fin.last 4) + Q) (by
        rcases hQ with rfl | rfl <;> simp [blockLBlocks_apply, P] <;> norm_num)⟩

end SourceErrataCounterexamples

section NonDegenerateWitness

private def witnessP32 (ℓ : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  if ℓ.1 = 0 then Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 4 else 1) else
    (if j = 0 then 0 else 4)
  else if ℓ.1 = 1 then Matrix.of fun i j ↦ if i = j then 0 else 2
  else if ℓ.1 = 2 then Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 2
  else Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else 1

private lemma chebyshevTau_witness_half (ℓ : ℕ) (hℓ : ℓ ≤ 3) : chebyshevTau (2 : ℝ) ℓ (1 / 2) =
    match ℓ with | 0 => 1 | 1 => 1 / 4 | 2 => -7 / 8 | _ => -11 / 16 := by
  rcases ℓ with _ | _ | _ | _ | k
  · simp
  · simp; norm_num
  · rw [chebyshevTau_two]; norm_num
  · rw [chebyshevTau_succ_succ, chebyshevTau_two, chebyshevTau_one]; norm_num
  · omega

private lemma isUnit_witnessP32_half : IsUnit (chebMatrixPoly 2 witnessP32 (1 / 2)) := by
  have hE (r s : Fin 2) : chebMatrixPoly 2 witnessP32 (1 / 2) r s =
      1 * witnessP32 0 r s + (1 / 4) * witnessP32 1 r s + (-7 / 8) * witnessP32 2 r s +
        (-11 / 16) * witnessP32 3 r s := by
    rw [chebMatrixPoly_apply, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
      chebyshevTau_witness_half 0 (by omega), chebyshevTau_witness_half 1 (by omega),
      chebyshevTau_witness_half 2 (by omega), chebyshevTau_witness_half 3 (by omega)]
  have hdet : (chebMatrixPoly 2 witnessP32 (1 / 2)).det = 885 / 256 := by
    rw [Matrix.det_fin_two, hE, hE, hE, hE]; simp [witnessP32]; norm_num
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet]; norm_num

/-- Joint non-degenerate witness on `Fin 3 × Fin 2` over `ℝ` (`d = 3`, `n = 2`, `a = 2`,
`σ = 1/2`), verifying all hypotheses and main identities: $P_3 \neq 0$, $\sigma \neq 0$,
$\sigma \in (-a, a)$, Chebyshev interpolation, block LU factorization, both shift-and-invert
preconditioner formulas, and agreement with the recursive forward/backward solves. -/
theorem exists_nondegenerate_blockLU_preconditioner_witness :
    ∃ (a σ : ℝ) (P : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 3 × Fin 2 → ℝ),
      0 < a ∧ σ ∈ Set.Ioo (-a) a ∧ σ ≠ 0 ∧ P (Fin.last 3) ≠ 0 ∧ y ≠ 0 ∧
        IsChebyshevInterpolant a (chebMatrixPoly a P) P (chebyshevNode a 3) ∧
        IsUnit (chebMatrixPoly a P σ) ∧ IsUnit (companionK P - σ • companionM a P) ∧
        blockL a P σ * blockU a σ = (companionK P - σ • companionM a P) * blockCyclicPerm ∧
        (companionK P - σ • companionM a P)⁻¹ *ᵥ y =
          blockCyclicPerm *ᵥ (blockUInv a σ *ᵥ (blockLInv a P σ *ᵥ y)) ∧
        (companionK P - σ • companionM a P)⁻¹ᵀ *ᵥ y =
          (blockLInv a P σ)ᵀ *ᵥ ((blockUInv a σ)ᵀ *ᵥ (blockCyclicPermᵀ *ᵥ y)) ∧
        (companionK P - σ • companionM a P) *ᵥ
          (blockCyclicPerm *ᵥ (blockUInv a σ *ᵥ (blockLForwardSolve a P σ y))) = y ∧
        (companionK P - σ • companionM a P)ᵀ *ᵥ
          (blockLTransposeBackwardSolve a P σ
            ((blockUInv a σ)ᵀ *ᵥ (blockCyclicPermᵀ *ᵥ y))) = y := by
  let y : Fin 3 × Fin 2 → ℝ := fun p ↦ if p.1.1 = 2 ∧ p.2 = 0 then 3 else 1
  have hPunit := isUnit_witnessP32_half
  have hKunit := (isUnit_companionPencil_iff_isUnit_chebMatrixPoly (by omega) 2 witnessP32
    (1 / 2)).mpr hPunit
  have hdetK := (Matrix.isUnit_iff_isUnit_det _).mp hKunit
  have hdetKT := Matrix.isUnit_det_transpose _ hdetK
  refine ⟨2, 1 / 2, witnessP32, y, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    fun h0 ↦ by have h00 := congr_fun (congr_fun h0 0) 0; simp [witnessP32] at h00,
    fun h0 ↦ by have := congr_fun h0 (⟨0, by omega⟩, 0); simp [y] at this,
    ⟨fun j ↦ chebyshevTau_chebyshevNode (by norm_num) (by omega) j,
      chebyshevNode_injective (by norm_num) 3, fun _ ↦ rfl⟩, hPunit, hKunit,
    blockL_mul_blockU (by omega) 2 witnessP32 (1 / 2),
    companionPencil_inv_mulVec (by omega) 2 witnessP32 (1 / 2) hKunit y,
    companionPencil_inv_transpose_mulVec (by omega) 2 witnessP32 (1 / 2) hKunit y, ?_, ?_⟩
  · rw [blockLForwardSolve_eq_blockLInv_mulVec 2 witnessP32 (1 / 2) hPunit y,
      ← companionPencil_inv_mulVec (by omega) 2 witnessP32 (1 / 2) hKunit y,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetK, Matrix.one_mulVec]
  · rw [blockLTransposeBackwardSolve_eq_blockLInv_transpose_mulVec 2 witnessP32 (1 / 2) hPunit _,
      ← companionPencil_transpose_inv_mulVec (by omega) 2 witnessP32 (1 / 2) hKunit y,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetKT, Matrix.one_mulVec]

end NonDegenerateWitness

end Papers.arxiv_2212_04295
