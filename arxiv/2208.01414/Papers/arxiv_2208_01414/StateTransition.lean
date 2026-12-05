module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianliang Zhang, Feiqi Deng, Peng Shi,
   "Non-fragile Finite-time Stabilization for Discrete Mean-field Stochastic Systems",
   arXiv:2208.01414v1 (2022-08-02), https://arxiv.org/abs/2208.01414. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockTrace
public import Papers.arxiv_2208_01414.StabilityDefs

import Mathlib.Probability.Independence.Integration

/-!
# State Transition Matrices and Second-Moment Transition Identities

This module develops the Kronecker mixed-product property, canonical path-product and recursive
state transition matrices (`psiBlock`, `phiVarBlock`, `phiBlock`, and `(l, k)` wrappers `psiSTM`,
`phiVarSTM`, `phiSTM`), forward-backward equivalence, digit-reversal permutation conjugation, and
mean-square transition identities for linear discrete stochastic systems with Bernoulli parameters
from Sections 2 and 3 of Tianliang Zhang, Feiqi Deng, and Peng Shi, *Non-fragile Finite-time
Stabilization for Discrete Mean-field Stochastic Systems* (`ss.tex`,
`arXiv:2208.01414v1`).

## Main declarations

- `Papers.arxiv_2208_01414.kronecker_mixed_product`
- `Papers.arxiv_2208_01414.stepBlocks`, `Papers.arxiv_2208_01414.stepStack`,
  `Papers.arxiv_2208_01414.eOuter`, `Papers.arxiv_2208_01414.eInner`,
  `Papers.arxiv_2208_01414.baseFourEquiv`, `Papers.arxiv_2208_01414.revFourPerm`
- `Papers.arxiv_2208_01414.pathMatrix`, `Papers.arxiv_2208_01414.pathMatrix_cons`,
  `Papers.arxiv_2208_01414.psiBlock`, `Papers.arxiv_2208_01414.phiVarBlock`,
  `Papers.arxiv_2208_01414.phiBlock`, `Papers.arxiv_2208_01414.psiSTM`,
  `Papers.arxiv_2208_01414.phiVarSTM`, `Papers.arxiv_2208_01414.phiSTM`
- `Papers.arxiv_2208_01414.psiBlock_eq_pathMatrix`,
  `Papers.arxiv_2208_01414.phiVarBlock_eq_pathMatrix`,
  `Papers.arxiv_2208_01414.phiVarBlock_eq_psiBlock`,
  `Papers.arxiv_2208_01414.phiVarSTM_eq_psiSTM`,
  `Papers.arxiv_2208_01414.phiBlock_eq_pathMatrix`,
  `Papers.arxiv_2208_01414.phiBlock_eq_reindex_psiBlock`,
  `Papers.arxiv_2208_01414.phiBlock_transpose_mul_one_kronecker_mul`,
  `Papers.arxiv_2208_01414.phiSTM_transpose_mul_one_kronecker_mul`
- `Papers.arxiv_2208_01414.augLinearStepBlocks`,
  `Papers.arxiv_2208_01414.augStepBlocks`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augLinearState_succ`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augLinearState_add_eq_psiBlock`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augLinearState_add_eq_phiBlock`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augLinearState_eq_psiSTM`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augLinearState_eq_phiSTM`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augLinearState_self_eq_psiSTM`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augLinearState_self_eq_phiSTM`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augState_eq_psiSTM`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augState_eq_phiSTM`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augState_self_eq_psiSTM`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augState_self_eq_phiSTM`

## Source correspondence

- Lemma 2.1: `Papers.arxiv_2208_01414.kronecker_mixed_product`.
- Section 3 STM definitions & Lemma 3.1:
  `Papers.arxiv_2208_01414.psiBlock`, `Papers.arxiv_2208_01414.phiVarBlock`,
  `Papers.arxiv_2208_01414.phiBlock`, `Papers.arxiv_2208_01414.psiSTM`,
  `Papers.arxiv_2208_01414.phiVarSTM`, `Papers.arxiv_2208_01414.phiSTM`,
  `Papers.arxiv_2208_01414.phiVarBlock_eq_psiBlock`,
  `Papers.arxiv_2208_01414.phiVarSTM_eq_psiSTM`,
  `Papers.arxiv_2208_01414.phiBlock_eq_reindex_psiBlock`,
  `Papers.arxiv_2208_01414.phiBlock_transpose_mul_one_kronecker_mul`.
- Lemma 3.2:
  `Papers.arxiv_2208_01414.integral_dotProduct_augLinearState_succ`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augLinearState_add_eq_psiBlock`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augLinearState_self_eq_psiSTM`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augLinearState_self_eq_phiSTM`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augState_self_eq_psiSTM`,
  `Papers.arxiv_2208_01414.integral_dotProduct_augState_self_eq_phiSTM`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_01414

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped MatrixOrder ENNReal Kronecker

/-! ### Kronecker mixed-product property and step blocks -/

/-- **Mixed-product property of Kronecker products**:
`(F ⊗ₖ G) * (H ⊗ₖ M) = (F * H) ⊗ₖ (G * M)`. -/
theorem kronecker_mixed_product {α β γ δ ε ζ R : Type*} [Fintype β] [Fintype ε] [CommSemiring R]
    (F : Matrix α β R) (G : Matrix δ ε R) (H : Matrix β γ R) (M : Matrix ε ζ R) :
    (F ⊗ₖ G) * (H ⊗ₖ M) = (F * H) ⊗ₖ (G * M) :=
  (Matrix.mul_kronecker_mul F H G M).symm

/-- The four weighted single-step transition blocks
`[√ᾱ (A₁ + A₂), √(1 - ᾱ) A₁, √ᾱ (C₁ + C₂), √(1 - ᾱ) C₁]` for a step with Bernoulli parameter
`αBar`. -/
noncomputable def stepBlocks {ι : Type*} (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ) (αBar : ℝ) :
    Fin 4 → Matrix ι ι ℝ :=
  ![Real.sqrt αBar • (A₁ + A₂), Real.sqrt (1 - αBar) • A₁,
    Real.sqrt αBar • (C₁ + C₂), Real.sqrt (1 - αBar) • C₁]

/-- Definitional equation for `stepBlocks`. -/
theorem stepBlocks_def {ι : Type*} (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ) (αBar : ℝ) :
    stepBlocks A₁ A₂ C₁ C₂ αBar =
      ![Real.sqrt αBar • (A₁ + A₂), Real.sqrt (1 - αBar) • A₁,
        Real.sqrt αBar • (C₁ + C₂), Real.sqrt (1 - αBar) • C₁] :=
  rfl

@[simp]
theorem stepBlocks_zero {ι : Type*} (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ) (αBar : ℝ) :
    stepBlocks A₁ A₂ C₁ C₂ αBar 0 = Real.sqrt αBar • (A₁ + A₂) := rfl

@[simp]
theorem stepBlocks_one {ι : Type*} (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ) (αBar : ℝ) :
    stepBlocks A₁ A₂ C₁ C₂ αBar 1 = Real.sqrt (1 - αBar) • A₁ := rfl

@[simp]
theorem stepBlocks_two {ι : Type*} (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ) (αBar : ℝ) :
    stepBlocks A₁ A₂ C₁ C₂ αBar 2 = Real.sqrt αBar • (C₁ + C₂) := rfl

@[simp]
theorem stepBlocks_three {ι : Type*} (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ) (αBar : ℝ) :
    stepBlocks A₁ A₂ C₁ C₂ αBar 3 = Real.sqrt (1 - αBar) • C₁ := rfl

/-- Vertical block-column stacking of four `ι × ι` step matrices into a `(Fin 4 × ι) × ι`
matrix. -/
def stepStack {ι : Type*} (B : Fin 4 → Matrix ι ι ℝ) : Matrix (Fin 4 × ι) ι ℝ :=
  of fun (b, i) j ↦ B b i j

/-- Definitional equation for `stepStack`. -/
theorem stepStack_def {ι : Type*} (B : Fin 4 → Matrix ι ι ℝ) :
    stepStack B = of fun (b, i) j ↦ B b i j := rfl

@[simp, grind =]
theorem stepStack_apply {ι : Type*} (B : Fin 4 → Matrix ι ι ℝ) (b : Fin 4) (i j : ι) :
    stepStack B (b, i) j = B b i j := rfl

/-! ### Canonical base-4 index equivalences and digit reversal -/

/-- Outer product index equivalence `Fin 4 × Fin (4 ^ m) ≃ Fin (4 ^ (m + 1))`
mapping `(b, q)` to `q + 4 ^ m * b`. -/
def eOuter (m : ℕ) : Fin 4 × Fin (4 ^ m) ≃ Fin (4 ^ (m + 1)) :=
  finProdFinEquiv.trans (finCongr (by ring))

/-- Definitional equation for `eOuter`. -/
theorem eOuter_def (m : ℕ) : eOuter m = finProdFinEquiv.trans (finCongr (by ring)) := rfl

@[simp]
theorem eOuter_apply_val (m : ℕ) (b : Fin 4) (q : Fin (4 ^ m)) :
    ((eOuter m (b, q) : Fin (4 ^ (m + 1))) : ℕ) = q.val + 4 ^ m * b.val := rfl

/-- Inner product index equivalence `Fin (4 ^ m) × Fin 4 ≃ Fin (4 ^ (m + 1))`
mapping `(q, b)` to `b + 4 * q`. -/
def eInner (m : ℕ) : Fin (4 ^ m) × Fin 4 ≃ Fin (4 ^ (m + 1)) :=
  finProdFinEquiv.trans (finCongr (by ring))

/-- Definitional equation for `eInner`. -/
theorem eInner_def (m : ℕ) : eInner m = finProdFinEquiv.trans (finCongr (by ring)) := rfl

@[simp]
theorem eInner_apply_val (m : ℕ) (q : Fin (4 ^ m)) (b : Fin 4) :
    ((eInner m (q, b) : Fin (4 ^ (m + 1))) : ℕ) = b.val + 4 * q.val := rfl

/-- Mixed associativity between outer and inner base-4 indexings. -/
theorem eInner_eOuter_assoc (m : ℕ) (b₀ : Fin 4) (q : Fin (4 ^ m)) (b : Fin 4) :
    eInner (m + 1) (eOuter m (b₀, q), b) = eOuter (m + 1) (b₀, eInner m (q, b)) := by
  ext
  simp only [eInner_apply_val, eOuter_apply_val]
  ring

/-- Big-endian base-4 digit equivalence `Fin (4 ^ m) ≃ (Fin m → Fin 4)`. -/
def baseFourEquiv : (m : ℕ) → Fin (4 ^ m) ≃ (Fin m → Fin 4)
  | 0 =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ ⟨0, by simp⟩
      left_inv := fun p ↦ by
        ext
        have h := p.isLt
        simp only [pow_zero, Nat.lt_one_iff] at h
        exact h.symm
      right_inv := fun f ↦ Subsingleton.elim _ _ }
  | m + 1 =>
    (eOuter m).symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin 4)) (baseFourEquiv m)).trans
        (Fin.consEquiv (fun _ ↦ Fin 4)))

private lemma fin_pow_zero_eq (p : Fin (4 ^ 0)) : p = ⟨0, by simp⟩ := by
  ext
  have h := p.isLt
  simp only [pow_zero, Nat.lt_one_iff] at h
  exact h

/-- Base-4 digit equivalence at exponent `0` evaluates to `Fin.elim0`. -/
theorem baseFourEquiv_zero (p : Fin (4 ^ 0)) :
    baseFourEquiv 0 p = Fin.elim0 := rfl

@[simp]
theorem baseFourEquiv_eOuter (m : ℕ) (b : Fin 4) (q : Fin (4 ^ m)) :
    baseFourEquiv (m + 1) (eOuter m (b, q)) = Fin.cons b (baseFourEquiv m q) := by
  simp [baseFourEquiv]

@[simp]
theorem baseFourEquiv_symm_cons (m : ℕ) (b : Fin 4) (f : Fin m → Fin 4) :
    (baseFourEquiv (m + 1)).symm (Fin.cons b f) = eOuter m (b, (baseFourEquiv m).symm f) :=
  (baseFourEquiv (m + 1)).symm_apply_eq.mpr (by simp)

private lemma fin_cons_snoc {n : ℕ} {α : Type*} (a : α) (f : Fin n → α) (b : α) :
    Fin.cons (α := fun _ ↦ α) a (Fin.snoc (α := fun _ ↦ α) f b) =
      Fin.snoc (α := fun _ ↦ α) (Fin.cons (α := fun _ ↦ α) a f) b := by
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, ← Fin.castSucc_zero, Fin.snoc_castSucc, Fin.cons_zero]
  | succ j =>
    cases j using Fin.lastCases with
    | cast j' =>
      rw [Fin.cons_succ, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.cons_succ]
    | last =>
      rw [Fin.cons_succ, Fin.snoc_last, Fin.succ_last, Fin.snoc_last]

@[simp]
theorem baseFourEquiv_eInner :
    ∀ (m : ℕ) (q : Fin (4 ^ m)) (b : Fin 4),
      baseFourEquiv (m + 1) (eInner m (q, b)) = Fin.snoc (baseFourEquiv m q) b
  | 0, q, b => by
    obtain rfl := fin_pow_zero_eq q
    have heq : eInner 0 (⟨0, by simp⟩, b) = eOuter 0 (b, ⟨0, by simp⟩) := by
      rw [Fin.ext_iff, eInner_apply_val, eOuter_apply_val]
      simp
    rw [heq, baseFourEquiv_eOuter]
    funext i
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    rw [Fin.cons_zero, show (0 : Fin (0 + 1)) = Fin.last 0 from rfl, Fin.snoc_last]
  | m + 1, q, b => by
    obtain ⟨⟨b₀, q'⟩, rfl⟩ := (eOuter m).surjective q
    rw [eInner_eOuter_assoc, baseFourEquiv_eOuter, baseFourEquiv_eInner m q' b,
      baseFourEquiv_eOuter]
    exact fin_cons_snoc b₀ (baseFourEquiv m q') b

@[simp]
theorem baseFourEquiv_symm_snoc (m : ℕ) (f : Fin m → Fin 4) (b : Fin 4) :
    (baseFourEquiv (m + 1)).symm (Fin.snoc f b) = eInner m ((baseFourEquiv m).symm f, b) :=
  (baseFourEquiv (m + 1)).symm_apply_eq.mpr (by simp)

/-- Digit-reversal permutation on `Fin (4 ^ m)` induced by `Fin.rev` on base-4 expansions. -/
def revFourPerm (m : ℕ) : Equiv.Perm (Fin (4 ^ m)) where
  toFun p := (baseFourEquiv m).symm ((baseFourEquiv m p) ∘ Fin.rev)
  invFun p := (baseFourEquiv m).symm ((baseFourEquiv m p) ∘ Fin.rev)
  left_inv p := by simp [Function.comp_def]
  right_inv p := by simp [Function.comp_def]

/-- Definitional evaluation of `revFourPerm`. -/
theorem revFourPerm_def (m : ℕ) (p : Fin (4 ^ m)) :
    revFourPerm m p = (baseFourEquiv m).symm ((baseFourEquiv m p) ∘ Fin.rev) := rfl

@[simp]
theorem revFourPerm_symm (m : ℕ) : (revFourPerm m).symm = revFourPerm m := rfl

@[simp]
theorem baseFourEquiv_revFourPerm (m : ℕ) (p : Fin (4 ^ m)) :
    baseFourEquiv m (revFourPerm m p) = (baseFourEquiv m p) ∘ Fin.rev :=
  (baseFourEquiv m).apply_symm_apply _

@[simp]
theorem revFourPerm_eOuter (m : ℕ) (b : Fin 4) (q : Fin (4 ^ m)) :
    revFourPerm (m + 1) (eOuter m (b, q)) = eInner m (revFourPerm m q, b) := by
  apply (baseFourEquiv (m + 1)).injective
  simp [Fin.cons_comp_rev]

@[simp]
theorem revFourPerm_eInner (m : ℕ) (q : Fin (4 ^ m)) (b : Fin 4) :
    revFourPerm (m + 1) (eInner m (q, b)) = eOuter m (b, revFourPerm m q) := by
  apply (baseFourEquiv (m + 1)).injective
  simp [Fin.snoc_comp_rev]

/-! ### Path matrix products and the three state transition constructions -/

section PathAndSTM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical time-ordered matrix product along a branch path `f : Fin m → Fin 4` starting at
time `k`: `B (k + m - 1) (f (m - 1)) * ⋯ * B k (f 0)`. -/
def pathMatrix (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) :
    (m : ℕ) → (Fin m → Fin 4) → Matrix ι ι ℝ
  | 0, _ => 1
  | m + 1, f => B (k + m) (f (Fin.last m)) * pathMatrix B k m (Fin.init f)

@[simp]
theorem pathMatrix_zero (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) (f : Fin 0 → Fin 4) :
    pathMatrix B k 0 f = 1 := rfl

/-- Definitional step equation for `pathMatrix`. -/
theorem pathMatrix_succ (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k m : ℕ) (f : Fin (m + 1) → Fin 4) :
    pathMatrix B k (m + 1) f = B (k + m) (f (Fin.last m)) * pathMatrix B k m (Fin.init f) := rfl

@[simp]
theorem pathMatrix_snoc (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k m : ℕ) (f : Fin m → Fin 4)
    (b : Fin 4) :
    pathMatrix B k (m + 1) (Fin.snoc f b) = B (k + m) b * pathMatrix B k m f := by
  rw [pathMatrix_succ, Fin.snoc_last, Fin.init_snoc]

private lemma fin_init_cons {m : ℕ} {α : Type*} (b : α) (f : Fin (m + 1) → α) :
    Fin.init (Fin.cons (α := fun _ ↦ α) b f) = Fin.cons (α := fun _ ↦ α) b (Fin.init f) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [Fin.init]
  | succ j =>
    dsimp only [Fin.init]
    rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
    rfl

/-- Splitting the earliest time step out of `pathMatrix`:
`pathMatrix B k (m + 1) (Fin.cons b f) = pathMatrix B (k + 1) m f * B k b`. -/
@[simp]
theorem pathMatrix_cons (B : ℕ → Fin 4 → Matrix ι ι ℝ) :
    ∀ (k m : ℕ) (b : Fin 4) (f : Fin m → Fin 4),
      pathMatrix B k (m + 1) (Fin.cons b f) = pathMatrix B (k + 1) m f * B k b
  | k, 0, b, f => by simp [pathMatrix_succ]
  | k, m + 1, b, f => by
    have hadd : k + (m + 1) = (k + 1) + m := by ring
    rw [pathMatrix_succ, ← Fin.succ_last, Fin.cons_succ, fin_init_cons,
      pathMatrix_cons B k m b (Fin.init f), ← Matrix.mul_assoc, hadd, ← pathMatrix_succ]

/-- Backward-recursive state transition matrix `ψ_{k+m, k}` on `Fin (4 ^ m) × ι`. -/
def psiBlock (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) :
    (m : ℕ) → Matrix (Fin (4 ^ m) × ι) ι ℝ
  | 0 => of fun (_, i) j ↦ (1 : Matrix ι ι ℝ) i j
  | m + 1 =>
    reindex ((eOuter m).prodCongr (Equiv.refl ι)) (Equiv.refl ι)
      (of fun ((b, q), i) j ↦ (psiBlock B (k + 1) m * B k b) (q, i) j)

/-- Entrywise evaluation of `psiBlock B k 0`. -/
theorem psiBlock_zero_apply (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ)
    (p : Fin (4 ^ 0)) (i j : ι) :
    psiBlock B k 0 (p, i) j = (1 : Matrix ι ι ℝ) i j := rfl

/-- Definitional step equation for `psiBlock`. -/
theorem psiBlock_succ (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k m : ℕ) :
    psiBlock B k (m + 1) =
      reindex ((eOuter m).prodCongr (Equiv.refl ι)) (Equiv.refl ι)
        (of fun ((b, q), i) j ↦ (psiBlock B (k + 1) m * B k b) (q, i) j) := rfl

@[simp]
theorem psiBlock_succ_eOuter (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k m : ℕ) (b : Fin 4)
    (q : Fin (4 ^ m)) (i j : ι) :
    psiBlock B k (m + 1) (eOuter m (b, q), i) j = (psiBlock B (k + 1) m * B k b) (q, i) j := by
  rw [psiBlock_succ, reindex_apply, submatrix_apply]; simp

/-- Forward-recursive state transition matrix `φ_{k+m, k}` constructed via `1 ⊗ₖ stepStack`. -/
def phiVarBlock (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) :
    (m : ℕ) → Matrix (Fin (4 ^ m) × ι) ι ℝ
  | 0 => psiBlock B k 0
  | m + 1 =>
    reindex
      ((Equiv.prodAssoc (Fin (4 ^ m)) (Fin 4) ι).symm.trans ((eInner m).prodCongr (Equiv.refl ι)))
      (Equiv.refl ι)
      (((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ stepStack (B (k + m))) * phiVarBlock B k m)

/-- Base case `m = 0` for `phiVarBlock`. -/
theorem phiVarBlock_zero (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) :
    phiVarBlock B k 0 = psiBlock B k 0 := rfl

/-- Definitional step equation for `phiVarBlock`. -/
theorem phiVarBlock_succ (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k m : ℕ) :
    phiVarBlock B k (m + 1) =
      reindex
        ((Equiv.prodAssoc (Fin (4 ^ m)) (Fin 4) ι).symm.trans
          ((eInner m).prodCongr (Equiv.refl ι)))
        (Equiv.refl ι)
        (((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ stepStack (B (k + m))) *
          phiVarBlock B k m) := rfl

@[simp]
theorem phiVarBlock_succ_eInner (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k m : ℕ)
    (q : Fin (4 ^ m)) (b : Fin 4) (i j : ι) :
    phiVarBlock B k (m + 1) (eInner m (q, b), i) j =
      ∑ u : ι, B (k + m) b i u * phiVarBlock B k m (q, u) j := by
  rw [phiVarBlock_succ, reindex_apply, submatrix_apply]
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply, Equiv.prodAssoc_apply,
    Prod.map_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    stepStack_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]; simp

/-- Alternative forward-recursive state transition matrix `ϕ_{k+m, k}` with outer branch-index
ordering. -/
def phiBlock (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) :
    (m : ℕ) → Matrix (Fin (4 ^ m) × ι) ι ℝ
  | 0 => psiBlock B k 0
  | m + 1 =>
    reindex ((eOuter m).prodCongr (Equiv.refl ι)) (Equiv.refl ι)
      (of fun ((b, q), i) j ↦
        (((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ B (k + m) b) * phiBlock B k m) (q, i) j)

/-- Base case `m = 0` for `phiBlock`. -/
theorem phiBlock_zero (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) :
    phiBlock B k 0 = psiBlock B k 0 := rfl

/-- Definitional step equation for `phiBlock`. -/
theorem phiBlock_succ (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k m : ℕ) :
    phiBlock B k (m + 1) =
      reindex ((eOuter m).prodCongr (Equiv.refl ι)) (Equiv.refl ι)
        (of fun ((b, q), i) j ↦
          (((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ B (k + m) b) *
            phiBlock B k m) (q, i) j) := rfl

@[simp]
theorem phiBlock_succ_eOuter (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k m : ℕ)
    (b : Fin 4) (q : Fin (4 ^ m)) (i j : ι) :
    phiBlock B k (m + 1) (eOuter m (b, q), i) j =
      ∑ u : ι, B (k + m) b i u * phiBlock B k m (q, u) j := by
  rw [phiBlock_succ, reindex_apply, submatrix_apply]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Prod.map_apply, Equiv.symm_apply_apply, of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]; simp

/-- Entrywise identification of `psiBlock B k m` with `pathMatrix` along `baseFourEquiv m`. -/
theorem psiBlock_eq_pathMatrix (B : ℕ → Fin 4 → Matrix ι ι ℝ) :
    ∀ (k m : ℕ) (p : Fin (4 ^ m)) (i j : ι),
      psiBlock B k m (p, i) j = pathMatrix B k m (baseFourEquiv m p) i j
  | k, 0, p, i, j => by rw [psiBlock_zero_apply, pathMatrix_zero]
  | k, m + 1, p, i, j => by
    obtain ⟨⟨b, q⟩, rfl⟩ := (eOuter m).surjective p
    rw [psiBlock_succ_eOuter, baseFourEquiv_eOuter, pathMatrix_cons]
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [psiBlock_eq_pathMatrix B (k + 1) m q i u]

/-- Entrywise identification of `phiVarBlock B k m` with `pathMatrix` along `baseFourEquiv m`. -/
theorem phiVarBlock_eq_pathMatrix (B : ℕ → Fin 4 → Matrix ι ι ℝ) :
    ∀ (k m : ℕ) (p : Fin (4 ^ m)) (i j : ι),
      phiVarBlock B k m (p, i) j = pathMatrix B k m (baseFourEquiv m p) i j
  | k, 0, p, i, j => by rw [phiVarBlock_zero, psiBlock_zero_apply, pathMatrix_zero]
  | k, m + 1, p, i, j => by
    obtain ⟨⟨q, b⟩, rfl⟩ := (eInner m).surjective p
    rw [phiVarBlock_succ_eInner, baseFourEquiv_eInner, pathMatrix_snoc]
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [phiVarBlock_eq_pathMatrix B k m q u j]

/-- **Forward-backward STM equivalence**: `phiVarBlock B k m = psiBlock B k m`. -/
theorem phiVarBlock_eq_psiBlock (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k m : ℕ) :
    phiVarBlock B k m = psiBlock B k m := by
  ext ⟨p, i⟩ j
  rw [phiVarBlock_eq_pathMatrix, psiBlock_eq_pathMatrix]

/-- Entrywise identification of `phiBlock B k m` with `pathMatrix` along reversed base-4 digits. -/
theorem phiBlock_eq_pathMatrix (B : ℕ → Fin 4 → Matrix ι ι ℝ) :
    ∀ (k m : ℕ) (p : Fin (4 ^ m)) (i j : ι),
      phiBlock B k m (p, i) j = pathMatrix B k m ((baseFourEquiv m p) ∘ Fin.rev) i j
  | k, 0, p, i, j => by rw [phiBlock_zero, psiBlock_zero_apply, pathMatrix_zero]
  | k, m + 1, p, i, j => by
    obtain ⟨⟨b, q⟩, rfl⟩ := (eOuter m).surjective p
    rw [phiBlock_succ_eOuter, baseFourEquiv_eOuter, Fin.cons_comp_rev, pathMatrix_snoc]
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [phiBlock_eq_pathMatrix B k m q u j]

/-- `phiBlock B k m` is obtained from `psiBlock B k m` by permuting outer blocks via
`revFourPerm m`. -/
theorem phiBlock_eq_reindex_psiBlock (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k m : ℕ) :
    phiBlock B k m =
      reindex ((revFourPerm m).prodCongr (Equiv.refl ι)) (Equiv.refl ι) (psiBlock B k m) := by
  ext ⟨p, i⟩ j
  rw [reindex_apply, submatrix_apply]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, revFourPerm_symm, Equiv.refl_symm,
    Equiv.refl_apply, Prod.map_apply]
  rw [phiBlock_eq_pathMatrix, psiBlock_eq_pathMatrix, baseFourEquiv_revFourPerm]

omit [DecidableEq ι] in
private lemma one_kronecker_mul_apply {r : Type*} [Fintype r] [DecidableEq r]
    (Q : Matrix ι ι ℝ) (M : Matrix (r × ι) ι ℝ) (p : r) (u j : ι) :
    (((1 : Matrix r r ℝ) ⊗ₖ Q) * M) (p, u) j = ∑ v : ι, Q u v * M (p, v) j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_comm]; simp

omit [DecidableEq ι] in
private lemma transpose_mul_one_kronecker_mul_apply {r : Type*} [Fintype r] [DecidableEq r]
    (M : Matrix (r × ι) ι ℝ) (Q : Matrix ι ι ℝ) (i j : ι) :
    (Mᵀ * ((1 : Matrix r r ℝ) ⊗ₖ Q) * M) i j =
      ∑ p : r, ∑ u : ι, M (p, u) i * ∑ v : ι, Q u v * M (p, v) j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Fintype.sum_prod_type, transpose_apply, one_kronecker_mul_apply]

omit [DecidableEq ι] in
private lemma reindex_transpose_mul_one_kronecker_mul {r₁ r₂ : Type*} [Fintype r₁]
    [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂] (e : r₁ ≃ r₂)
    (M : Matrix (r₁ × ι) ι ℝ) (Q : Matrix ι ι ℝ) :
    (reindex (e.prodCongr (Equiv.refl ι)) (Equiv.refl ι) M)ᵀ *
        ((1 : Matrix r₂ r₂ ℝ) ⊗ₖ Q) *
        reindex (e.prodCongr (Equiv.refl ι)) (Equiv.refl ι) M =
      Mᵀ * ((1 : Matrix r₁ r₁ ℝ) ⊗ₖ Q) * M := by
  ext i j
  rw [transpose_mul_one_kronecker_mul_apply, transpose_mul_one_kronecker_mul_apply]
  refine Fintype.sum_equiv e.symm _ _ fun p ↦ ?_
  simp [reindex_apply, Prod.map_apply]

/-- Quadratic conjugation invariance between `phiBlock` and `psiBlock` against `1 ⊗ₖ Q`. -/
theorem phiBlock_transpose_mul_one_kronecker_mul (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k m : ℕ)
    (Q : Matrix ι ι ℝ) :
    (phiBlock B k m)ᵀ * ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Q) * phiBlock B k m =
      (psiBlock B k m)ᵀ * ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Q) * psiBlock B k m := by
  rw [phiBlock_eq_reindex_psiBlock]
  exact reindex_transpose_mul_one_kronecker_mul (revFourPerm m) (psiBlock B k m) Q

/-- Two-time wrapper `ψ_{l, k} = psiBlock B k (l - k)`. -/
def psiSTM (B : ℕ → Fin 4 → Matrix ι ι ℝ) (l k : ℕ) : Matrix (Fin (4 ^ (l - k)) × ι) ι ℝ :=
  psiBlock B k (l - k)

/-- Definitional equation for `psiSTM`. -/
theorem psiSTM_def (B : ℕ → Fin 4 → Matrix ι ι ℝ) (l k : ℕ) :
    psiSTM B l k = psiBlock B k (l - k) := rfl

/-- Two-time wrapper `φ_{l, k} = phiVarBlock B k (l - k)`. -/
def phiVarSTM (B : ℕ → Fin 4 → Matrix ι ι ℝ) (l k : ℕ) :
    Matrix (Fin (4 ^ (l - k)) × ι) ι ℝ :=
  phiVarBlock B k (l - k)

/-- Definitional equation for `phiVarSTM`. -/
theorem phiVarSTM_def (B : ℕ → Fin 4 → Matrix ι ι ℝ) (l k : ℕ) :
    phiVarSTM B l k = phiVarBlock B k (l - k) := rfl

/-- Two-time wrapper `ϕ_{l, k} = phiBlock B k (l - k)`. -/
def phiSTM (B : ℕ → Fin 4 → Matrix ι ι ℝ) (l k : ℕ) : Matrix (Fin (4 ^ (l - k)) × ι) ι ℝ :=
  phiBlock B k (l - k)

/-- Definitional equation for `phiSTM`. -/
theorem phiSTM_def (B : ℕ → Fin 4 → Matrix ι ι ℝ) (l k : ℕ) :
    phiSTM B l k = phiBlock B k (l - k) := rfl

private lemma psiBlock_eq_one_of_eq_zero (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) {m : ℕ}
    (hm : m = 0) (p : Fin (4 ^ m)) (i j : ι) :
    psiBlock B k m (p, i) j = (1 : Matrix ι ι ℝ) i j := by
  subst hm
  rw [psiBlock_zero_apply]

/-- Diagonal identity `ψ_{k, k}` as a reindexing of `psiBlock B k 0`. -/
theorem psiSTM_self (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) :
    psiSTM B k k =
      reindex ((finCongr (by simp)).prodCongr (Equiv.refl ι)) (Equiv.refl ι) (psiBlock B k 0) := by
  ext ⟨p, i⟩ j
  simp only [psiSTM_def, reindex_apply, submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
  rw [psiBlock_eq_one_of_eq_zero B k (Nat.sub_self k), psiBlock_zero_apply]

@[simp]
theorem psiSTM_self_apply (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ)
    (p : Fin (4 ^ (k - k))) (i j : ι) :
    psiSTM B k k (p, i) j = (1 : Matrix ι ι ℝ) i j := by
  rw [psiSTM_self, reindex_apply, submatrix_apply]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Prod.map_apply]
  rw [psiBlock_zero_apply]

/-- Forward Kronecker-product and backward-stacked state transition matrices coincide:
`φ_{l, k} = ψ_{l, k}` for all `l, k : ℕ`. -/
theorem phiVarSTM_eq_psiSTM (B : ℕ → Fin 4 → Matrix ι ι ℝ) (l k : ℕ) :
    phiVarSTM B l k = psiSTM B l k :=
  phiVarBlock_eq_psiBlock B k (l - k)

/-- Diagonal identity `φ_{k, k}` as a reindexing of `psiBlock B k 0`. -/
theorem phiVarSTM_self (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) :
    phiVarSTM B k k =
      reindex ((finCongr (by simp)).prodCongr (Equiv.refl ι)) (Equiv.refl ι) (psiBlock B k 0) := by
  rw [phiVarSTM_eq_psiSTM, psiSTM_self]

@[simp]
theorem phiVarSTM_self_apply (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ)
    (p : Fin (4 ^ (k - k))) (i j : ι) :
    phiVarSTM B k k (p, i) j = (1 : Matrix ι ι ℝ) i j := by
  rw [phiVarSTM_eq_psiSTM, psiSTM_self_apply]

/-- Permutation equivalence `ϕ_{l, k}` vs `ψ_{l, k}` via `revFourPerm (l - k)`. -/
theorem phiSTM_eq_reindex_psiSTM (B : ℕ → Fin 4 → Matrix ι ι ℝ) (l k : ℕ) :
    phiSTM B l k =
      reindex ((revFourPerm (l - k)).prodCongr (Equiv.refl ι)) (Equiv.refl ι) (psiSTM B l k) :=
  phiBlock_eq_reindex_psiBlock B k (l - k)

@[simp]
theorem phiSTM_self_apply (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ)
    (p : Fin (4 ^ (k - k))) (i j : ι) :
    phiSTM B k k (p, i) j = (1 : Matrix ι ι ℝ) i j := by
  rw [phiSTM_eq_reindex_psiSTM, reindex_apply, submatrix_apply]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, revFourPerm_symm, Equiv.refl_symm,
    Equiv.refl_apply, Prod.map_apply]
  rw [psiSTM_self_apply]

/-- Diagonal identity `ϕ_{k, k}` as a reindexing of `psiBlock B k 0`. -/
theorem phiSTM_self (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) :
    phiSTM B k k =
      reindex ((finCongr (by simp)).prodCongr (Equiv.refl ι)) (Equiv.refl ι) (psiBlock B k 0) := by
  ext ⟨p, i⟩ j
  rw [phiSTM_self_apply, reindex_apply, submatrix_apply]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Prod.map_apply]
  rw [psiBlock_zero_apply]

/-- Quadratic conjugation invariance between `phiSTM` and `psiSTM` against `1 ⊗ₖ Q`. -/
theorem phiSTM_transpose_mul_one_kronecker_mul (B : ℕ → Fin 4 → Matrix ι ι ℝ) (l k : ℕ)
    (Q : Matrix ι ι ℝ) :
    (phiSTM B l k)ᵀ * ((1 : Matrix (Fin (4 ^ (l - k))) (Fin (4 ^ (l - k))) ℝ) ⊗ₖ Q) *
        phiSTM B l k =
      (psiSTM B l k)ᵀ * ((1 : Matrix (Fin (4 ^ (l - k))) (Fin (4 ^ (l - k))) ℝ) ⊗ₖ Q) *
        psiSTM B l k :=
  phiBlock_transpose_mul_one_kronecker_mul B k (l - k) Q

end PathAndSTM

/-! ### Mean-square state transition identities (Lemma 3.2) -/

/-- Sequence of step blocks for an abstract linear stochastic system with Bernoulli coefficients
`A₁, A₂, C₁, C₂ : Fin T → Matrix ι ι ℝ`, padded with identity blocks for `k ≥ T`. -/
noncomputable def augLinearStepBlocks {ι : Type*} [DecidableEq ι] {T : ℕ}
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (αBar : ℝ) (k : ℕ) : Fin 4 → Matrix ι ι ℝ :=
  if hk : k < T then
    stepBlocks (A₁ ⟨k, hk⟩) (A₂ ⟨k, hk⟩) (C₁ ⟨k, hk⟩) (C₂ ⟨k, hk⟩) αBar
  else fun _ ↦ 1

/-- Definitional equation for `augLinearStepBlocks`. -/
theorem augLinearStepBlocks_def {ι : Type*} [DecidableEq ι] {T : ℕ}
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (αBar : ℝ) (k : ℕ) :
    augLinearStepBlocks A₁ A₂ C₁ C₂ αBar k =
      if hk : k < T then
        stepBlocks (A₁ ⟨k, hk⟩) (A₂ ⟨k, hk⟩) (C₁ ⟨k, hk⟩) (C₂ ⟨k, hk⟩) αBar
      else fun _ ↦ 1 := rfl

/-- Value of `augLinearStepBlocks` for active steps `k < T`. -/
theorem augLinearStepBlocks_of_lt {ι : Type*} [DecidableEq ι] {T : ℕ}
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (αBar : ℝ) {k : ℕ} (hk : k < T) :
    augLinearStepBlocks A₁ A₂ C₁ C₂ αBar k =
      stepBlocks (A₁ ⟨k, hk⟩) (A₂ ⟨k, hk⟩) (C₁ ⟨k, hk⟩) (C₂ ⟨k, hk⟩) αBar :=
  dite_eq_left hk

/-- Value of `augLinearStepBlocks` for frozen steps `k ≥ T`. -/
theorem augLinearStepBlocks_of_le {ι : Type*} [DecidableEq ι] {T : ℕ}
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (αBar : ℝ) {k : ℕ} (hk : T ≤ k) :
    augLinearStepBlocks A₁ A₂ C₁ C₂ αBar k = fun _ ↦ 1 :=
  dite_eq_right (not_lt.mpr hk)

/-- Step blocks associated with the closed-loop LDMFS augmented system matrices. -/
noncomputable def augStepBlocks {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ) (k : ℕ) :
    Fin 4 → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  augLinearStepBlocks (augA₁ plant ctrl F αBar) (augA₂ plant F)
    (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) αBar k

/-- Definitional equation for `augStepBlocks`. -/
theorem augStepBlocks_def {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ) (k : ℕ) :
    augStepBlocks plant ctrl F αBar k =
      augLinearStepBlocks (augA₁ plant ctrl F αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) αBar k := rfl

section Lemma32

private lemma measurable_alpha_mulVec {ι : Type*} [Fintype ι] (M₁ M₂ : Matrix ι ι ℝ) :
    Measurable (fun p : (ι → ℝ) × ℝ ↦ (M₁ + p.2 • M₂) *ᵥ p.1) := by
  have hrew : (fun p : (ι → ℝ) × ℝ ↦ (M₁ + p.2 • M₂) *ᵥ p.1) =
      fun p ↦ M₁ *ᵥ p.1 + p.2 • (M₂ *ᵥ p.1) := by
    ext p i; simp [add_mulVec, smul_mulVec]
  rw [hrew]
  exact (measurable_mulVec M₁ measurable_fst).add
    (measurable_snd.smul (measurable_mulVec M₂ measurable_fst))

private lemma measurable_dotProduct_mulVec {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    (Q : Matrix ι ι ℝ) {f g : Ω → ι → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ f ω ⬝ᵥ (Q *ᵥ g ω)) := by
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp (measurable_mulVec Q hg))

private lemma memLp_two_alpha_mulVec {ι : Type*} [Fintype ι] {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (noise : BernoulliWhiteNoise Ω P T) (k' : Fin T)
    (M₁ M₂ : Matrix ι ι ℝ) {z : Ω → ι → ℝ} (hz_meas : Measurable z) (hz_mem : MemLp z 2 P) :
    MemLp (fun ω ↦ (M₁ + noise.α k' ω • M₂) *ᵥ z ω) 2 P := by
  have hrew : (fun ω ↦ (M₁ + noise.α k' ω • M₂) *ᵥ z ω) =
      fun ω ↦ M₁ *ᵥ z ω + noise.α k' ω • (M₂ *ᵥ z ω) := by
    ext ω i; simp [add_mulVec, smul_mulVec]
  rw [hrew]
  refine (memLp_two_mulVec M₁ hz_mem).add ((memLp_two_mulVec M₂ hz_mem).of_le_mul (c := 1) ?_ ?_)
  · exact ((noise.α_measurable k').smul (measurable_mulVec M₂ hz_meas)).aestronglyMeasurable
  · refine Eventually.of_forall fun ω ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (noise.α_nonneg k' ω), one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (noise.α_le_one k' ω)

private lemma dotProduct_scaled_mulVec {ι : Type*} [Fintype ι] (c : ℝ) (M Q : Matrix ι ι ℝ)
    (v : ι → ℝ) :
    v ⬝ᵥ (((c • M)ᵀ * Q * (c • M)) *ᵥ v) = (c * c) * ((M *ᵥ v) ⬝ᵥ (Q *ᵥ (M *ᵥ v))) := by
  have h1 : (c • M)ᵀ * Q * (c • M) = (c * c) • (Mᵀ * Q * M) := by
    simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h1, smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma integral_bernoulli_quad {ι : Type*} [Fintype ι] {T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (noise : BernoulliWhiteNoise Ω P T) (z₀ : ι → ℝ)
    {k : ℕ} (hk : k < T) (M₁ M₂ Q : Matrix ι ι ℝ) :
    let k' : Fin T := ⟨k, hk⟩
    let z := augLinearState A₁ A₂ C₁ C₂ noise z₀ k
    ∫ ω, ((M₁ + noise.α k' ω • M₂) *ᵥ z ω) ⬝ᵥ
        (Q *ᵥ ((M₁ + noise.α k' ω • M₂) *ᵥ z ω)) ∂P =
      ∫ ω, z ω ⬝ᵥ (((Real.sqrt noise.αBar • (M₁ + M₂))ᵀ * Q *
          (Real.sqrt noise.αBar • (M₁ + M₂)) +
          (Real.sqrt (1 - noise.αBar) • M₁)ᵀ * Q *
            (Real.sqrt (1 - noise.αBar) • M₁)) *ᵥ z ω) ∂P := by
  dsimp only
  let k' : Fin T := ⟨k, hk⟩
  let z := augLinearState A₁ A₂ C₁ C₂ noise z₀ k
  have hz_meas : Measurable z := augLinearState_measurable A₁ A₂ C₁ C₂ noise z₀ k
  have hz_mem : MemLp z 2 P := augLinearState_memLp_two A₁ A₂ C₁ C₂ noise z₀ k
  let q₁ : Ω → ℝ := fun ω ↦ ((M₁ + M₂) *ᵥ z ω) ⬝ᵥ (Q *ᵥ ((M₁ + M₂) *ᵥ z ω))
  let q₀ : Ω → ℝ := fun ω ↦ (M₁ *ᵥ z ω) ⬝ᵥ (Q *ᵥ (M₁ *ᵥ z ω))
  have hq_int : ∀ M : Matrix ι ι ℝ,
      Integrable (fun ω ↦ (M *ᵥ z ω) ⬝ᵥ (Q *ᵥ (M *ᵥ z ω))) P := fun M ↦
    integrable_dotProduct_mulVec_of_memLp_two Q (memLp_two_mulVec _ hz_mem)
      (memLp_two_mulVec _ hz_mem)
  have hq_meas : ∀ M : Matrix ι ι ℝ, Measurable (fun v : ι → ℝ ↦ (M *ᵥ v) ⬝ᵥ (Q *ᵥ (M *ᵥ v))) :=
    fun M ↦ measurable_dotProduct_mulVec Q (measurable_mulVec M measurable_id)
      (measurable_mulVec M measurable_id)
  have hα_ind : IndepFun (noise.α k') z P := indepFun_α_augLinearState A₁ A₂ C₁ C₂ noise z₀ k'
  have hind₁ : IndepFun (noise.α k') q₁ P := hα_ind.comp measurable_id (hq_meas (M₁ + M₂))
  have hind₀ : IndepFun (fun ω ↦ 1 - noise.α k' ω) q₀ P :=
    hα_ind.comp (measurable_const.sub measurable_id) (hq_meas M₁)
  have hpt : ∀ ω, ((M₁ + noise.α k' ω • M₂) *ᵥ z ω) ⬝ᵥ
      (Q *ᵥ ((M₁ + noise.α k' ω • M₂) *ᵥ z ω)) =
      noise.α k' ω * q₁ ω + (1 - noise.α k' ω) * q₀ ω := fun ω ↦ by
    rcases noise.α_zero_or_one k' ω with h | h <;> simp [q₁, q₀, h]
  have hint_prod₁ : Integrable (fun ω ↦ noise.α k' ω * q₁ ω) P :=
    hind₁.integrable_mul (noise.α_integrable k') (hq_int (M₁ + M₂))
  have hint_prod₀ : Integrable (fun ω ↦ (1 - noise.α k' ω) * q₀ ω) P :=
    hind₀.integrable_mul ((integrable_const 1).sub (noise.α_integrable k')) (hq_int M₁)
  have hsplit : ∫ ω, ((M₁ + noise.α k' ω • M₂) *ᵥ z ω) ⬝ᵥ
      (Q *ᵥ ((M₁ + noise.α k' ω • M₂) *ᵥ z ω)) ∂P =
      noise.αBar * (∫ ω, q₁ ω ∂P) + (1 - noise.αBar) * (∫ ω, q₀ ω ∂P) := by
    simp_rw [hpt]
    rw [integral_add hint_prod₁ hint_prod₀,
      hind₁.integral_fun_mul_eq_mul_integral (noise.α_measurable k').aestronglyMeasurable
        ((hq_meas (M₁ + M₂)).comp hz_meas).aestronglyMeasurable,
      hind₀.integral_fun_mul_eq_mul_integral
        (measurable_const.sub (noise.α_measurable k')).aestronglyMeasurable
        ((hq_meas M₁).comp hz_meas).aestronglyMeasurable,
      noise.α_integral_eq k', noise.one_sub_α_integral_eq k']
  have h1 : ∀ ω, noise.αBar * q₁ ω = z ω ⬝ᵥ (((Real.sqrt noise.αBar • (M₁ + M₂))ᵀ * Q *
      (Real.sqrt noise.αBar • (M₁ + M₂))) *ᵥ z ω) := fun ω ↦ by
    rw [dotProduct_scaled_mulVec, Real.mul_self_sqrt noise.αBar_nonneg]
  have h0 : ∀ ω, (1 - noise.αBar) * q₀ ω = z ω ⬝ᵥ (((Real.sqrt (1 - noise.αBar) • M₁)ᵀ * Q *
      (Real.sqrt (1 - noise.αBar) • M₁)) *ᵥ z ω) := fun ω ↦ by
    rw [dotProduct_scaled_mulVec, Real.mul_self_sqrt (sub_nonneg.mpr noise.αBar_le_one)]
  rw [hsplit, ← integral_const_mul, ← integral_const_mul]
  simp_rw [h1, h0]
  rw [← integral_add
    (dotProduct_mulVec_augLinearState_integrable A₁ A₂ C₁ C₂ noise z₀ _ k)
    (dotProduct_mulVec_augLinearState_integrable A₁ A₂ C₁ C₂ noise z₀ _ k)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← dotProduct_add, ← add_mulVec]

/-- **One-step mean-square transition identity**: for `k < T` and any matrix `Q`,
`E[z_{k+1}ᵀ Q z_{k+1}] = E[z_kᵀ (∑ b : Fin 4, B_{k,b}ᵀ Q B_{k,b}) z_k]`. -/
theorem integral_dotProduct_augLinearState_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (noise : BernoulliWhiteNoise Ω P T) (z₀ : ι → ℝ)
    {k : ℕ} (hk : k < T) (Q : Matrix ι ι ℝ) :
    ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + 1) ω ⬝ᵥ
        (Q *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + 1) ω) ∂P =
      ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω ⬝ᵥ
        ((∑ b : Fin 4,
          (augLinearStepBlocks A₁ A₂ C₁ C₂ noise.αBar k b)ᵀ * Q *
            augLinearStepBlocks A₁ A₂ C₁ C₂ noise.αBar k b) *ᵥ
          augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ∂P := by
  let k' : Fin T := ⟨k, hk⟩
  let z := augLinearState A₁ A₂ C₁ C₂ noise z₀ k
  let u : Ω → ι → ℝ := fun ω ↦ (A₁ k' + noise.α k' ω • A₂ k') *ᵥ z ω
  let v : Ω → ι → ℝ := fun ω ↦ (C₁ k' + noise.α k' ω • C₂ k') *ᵥ z ω
  have hz_meas : Measurable z := augLinearState_measurable A₁ A₂ C₁ C₂ noise z₀ k
  have hz_mem : MemLp z 2 P := augLinearState_memLp_two A₁ A₂ C₁ C₂ noise z₀ k
  have hu_mem : MemLp u 2 P := memLp_two_alpha_mulVec noise k' (A₁ k') (A₂ k') hz_meas hz_mem
  have hv_mem : MemLp v 2 P := memLp_two_alpha_mulVec noise k' (C₁ k') (C₂ k') hz_meas hz_mem
  have h1_int : Integrable (fun ω ↦ u ω ⬝ᵥ (Q *ᵥ u ω)) P :=
    integrable_dotProduct_mulVec_of_memLp_two Q hu_mem hu_mem
  have h4_int : Integrable (fun ω ↦ v ω ⬝ᵥ (Q *ᵥ v ω)) P :=
    integrable_dotProduct_mulVec_of_memLp_two Q hv_mem hv_mem
  have hcross_int : Integrable (fun ω ↦ u ω ⬝ᵥ (Q *ᵥ v ω) + v ω ⬝ᵥ (Q *ᵥ u ω)) P :=
    (integrable_dotProduct_mulVec_of_memLp_two Q hu_mem hv_mem).add
      (integrable_dotProduct_mulVec_of_memLp_two Q hv_mem hu_mem)
  let Φ_cross : (ι → ℝ) × ℝ → ℝ := fun p ↦
    ((A₁ k' + p.2 • A₂ k') *ᵥ p.1) ⬝ᵥ (Q *ᵥ ((C₁ k' + p.2 • C₂ k') *ᵥ p.1)) +
      ((C₁ k' + p.2 • C₂ k') *ᵥ p.1) ⬝ᵥ (Q *ᵥ ((A₁ k' + p.2 • A₂ k') *ᵥ p.1))
  let Φ_v : (ι → ℝ) × ℝ → ℝ := fun p ↦
    ((C₁ k' + p.2 • C₂ k') *ᵥ p.1) ⬝ᵥ (Q *ᵥ ((C₁ k' + p.2 • C₂ k') *ᵥ p.1))
  have hmu := measurable_alpha_mulVec (A₁ k') (A₂ k')
  have hmv := measurable_alpha_mulVec (C₁ k') (C₂ k')
  have hΦ_cross_meas : Measurable Φ_cross :=
    (measurable_dotProduct_mulVec Q hmu hmv).add (measurable_dotProduct_mulVec Q hmv hmu)
  have hΦ_v_meas : Measurable Φ_v := measurable_dotProduct_mulVec Q hmv hmv
  have hind_w : IndepFun (noise.w k') (fun ω ↦ (z ω, noise.α k' ω)) P :=
    indepFun_w_prod_augLinearState_α A₁ A₂ C₁ C₂ noise z₀ k'
  have hind_cross : IndepFun (noise.w k') (fun ω ↦ u ω ⬝ᵥ (Q *ᵥ v ω) + v ω ⬝ᵥ (Q *ᵥ u ω)) P :=
    hind_w.comp measurable_id hΦ_cross_meas
  have hind_v : IndepFun (fun ω ↦ (noise.w k' ω) ^ 2) (fun ω ↦ v ω ⬝ᵥ (Q *ᵥ v ω)) P :=
    hind_w.comp (measurable_id.pow_const 2) hΦ_v_meas
  have h_wcross_int :
      Integrable (fun ω ↦ noise.w k' ω * (u ω ⬝ᵥ (Q *ᵥ v ω) + v ω ⬝ᵥ (Q *ᵥ u ω))) P :=
    hind_cross.integrable_mul (noise.w_integrable k') hcross_int
  have h_wsq_int : Integrable (fun ω ↦ (noise.w k' ω) ^ 2 * (v ω ⬝ᵥ (Q *ᵥ v ω))) P :=
    hind_v.integrable_mul (noise.w_sq_integrable k') h4_int
  have h_12_int : Integrable (fun ω ↦
      u ω ⬝ᵥ (Q *ᵥ u ω) + noise.w k' ω * (u ω ⬝ᵥ (Q *ᵥ v ω) + v ω ⬝ᵥ (Q *ᵥ u ω))) P :=
    h1_int.add h_wcross_int
  have h_exp : ∀ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + 1) ω ⬝ᵥ
      (Q *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + 1) ω) =
      (u ω ⬝ᵥ (Q *ᵥ u ω) + noise.w k' ω * (u ω ⬝ᵥ (Q *ᵥ v ω) + v ω ⬝ᵥ (Q *ᵥ u ω))) +
        (noise.w k' ω) ^ 2 * (v ω ⬝ᵥ (Q *ᵥ v ω)) := fun ω ↦ by
    rw [augLinearState_succ_of_lt A₁ A₂ C₁ C₂ noise z₀ hk ω, augLinearStep_def]
    change (u ω + noise.w k' ω • v ω) ⬝ᵥ (Q *ᵥ (u ω + noise.w k' ω • v ω)) = _
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  have h_split : ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + 1) ω ⬝ᵥ
      (Q *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + 1) ω) ∂P =
      (∫ ω, u ω ⬝ᵥ (Q *ᵥ u ω) ∂P) + ∫ ω, v ω ⬝ᵥ (Q *ᵥ v ω) ∂P := by
    simp_rw [h_exp]
    rw [integral_add h_12_int h_wsq_int, integral_add h1_int h_wcross_int,
      hind_cross.integral_fun_mul_eq_mul_integral (noise.w_measurable k').aestronglyMeasurable
        (hΦ_cross_meas.comp (hz_meas.prodMk (noise.α_measurable k'))).aestronglyMeasurable,
      hind_v.integral_fun_mul_eq_mul_integral
        ((noise.w_measurable k').pow_const 2).aestronglyMeasurable
        (hΦ_v_meas.comp (hz_meas.prodMk (noise.α_measurable k'))).aestronglyMeasurable,
      noise.w_integral_zero k', noise.w_sq_integral_one k', zero_mul, add_zero, one_mul]
  rw [h_split,
    integral_bernoulli_quad A₁ A₂ C₁ C₂ noise z₀ hk (A₁ k') (A₂ k') Q,
    integral_bernoulli_quad A₁ A₂ C₁ C₂ noise z₀ hk (C₁ k') (C₂ k') Q,
    ← integral_add (dotProduct_mulVec_augLinearState_integrable A₁ A₂ C₁ C₂ noise z₀ _ k)
      (dotProduct_mulVec_augLinearState_integrable A₁ A₂ C₁ C₂ noise z₀ _ k)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [k']
  rw [← dotProduct_add, ← add_mulVec]
  congr 2
  rw [Fin.sum_univ_four, augLinearStepBlocks_of_lt A₁ A₂ C₁ C₂ noise.αBar hk]
  simp [add_assoc]

private lemma dotProduct_one_kronecker_mulVec {r ι : Type*} [Fintype r] [DecidableEq r]
    [Fintype ι] (M : Matrix (r × ι) ι ℝ) (Q : Matrix ι ι ℝ) (v : ι → ℝ) :
    (M *ᵥ v) ⬝ᵥ (((1 : Matrix r r ℝ) ⊗ₖ Q) *ᵥ (M *ᵥ v)) =
      v ⬝ᵥ ((Mᵀ * ((1 : Matrix r r ℝ) ⊗ₖ Q) * M) *ᵥ v) := by
  symm; rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec]

private lemma psiBlock_transpose_mul_one_kronecker_mul_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k m : ℕ) (Q : Matrix ι ι ℝ) :
    (psiBlock B k (m + 1))ᵀ * ((1 : Matrix (Fin (4 ^ (m + 1))) (Fin (4 ^ (m + 1))) ℝ) ⊗ₖ Q) *
        psiBlock B k (m + 1) =
      ∑ b : Fin 4,
        (B k b)ᵀ * ((psiBlock B (k + 1) m)ᵀ *
          ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Q) * psiBlock B (k + 1) m) * B k b := by
  ext i j
  rw [transpose_mul_one_kronecker_mul_apply]
  have hrhs : ∀ b : Fin 4,
      ((B k b)ᵀ * ((psiBlock B (k + 1) m)ᵀ *
          ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Q) * psiBlock B (k + 1) m) *
        B k b) i j =
      ∑ q : Fin (4 ^ m), ∑ u : ι,
        (psiBlock B (k + 1) m * B k b) (q, u) i *
          ∑ v : ι, Q u v * (psiBlock B (k + 1) m * B k b) (q, v) j := fun b ↦ by
    have hassoc :
        (B k b)ᵀ * ((psiBlock B (k + 1) m)ᵀ *
            ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Q) * psiBlock B (k + 1) m) * B k b =
        (psiBlock B (k + 1) m * B k b)ᵀ *
          ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Q) *
          (psiBlock B (k + 1) m * B k b) := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hassoc, transpose_mul_one_kronecker_mul_apply]
  simp_rw [Matrix.sum_apply, hrhs]
  refine (Fintype.sum_equiv (eOuter m).symm
    (fun p ↦ ∑ u : ι, psiBlock B k (m + 1) (p, u) i *
      ∑ v : ι, Q u v * psiBlock B k (m + 1) (p, v) j)
    (fun bq ↦ ∑ u : ι, psiBlock B k (m + 1) (eOuter m bq, u) i *
      ∑ v : ι, Q u v * psiBlock B k (m + 1) (eOuter m bq, v) j)
    fun p ↦ by simp).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [psiBlock_succ_eOuter]

private lemma integral_dotProduct_augLinearState_add_eq_psiBlock_aux {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (noise : BernoulliWhiteNoise Ω P T) (z₀ : ι → ℝ) :
    ∀ (m k : ℕ), k + m ≤ T → ∀ (Q : Matrix ι ι ℝ),
      let B := augLinearStepBlocks A₁ A₂ C₁ C₂ noise.αBar
      ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + m) ω ⬝ᵥ
          (Q *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + m) ω) ∂P =
        ∫ ω, (psiBlock B k m *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ⬝ᵥ
          (((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Q) *ᵥ
            (psiBlock B k m *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω)) ∂P
  | 0, k, _, Q => by
    dsimp only
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [add_zero, dotProduct_one_kronecker_mulVec]
    congr 2
    ext i j
    rw [transpose_mul_one_kronecker_mul_apply]
    have huniv : (Finset.univ : Finset (Fin (4 ^ 0))) = {⟨0, by simp⟩} := by
      ext p; simp [fin_pow_zero_eq p]
    rw [huniv, Finset.sum_singleton]
    simp only [psiBlock_zero_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | m + 1, k, hkm, Q => by
    dsimp only
    have hk : k < T := lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos m)) hkm
    have hk1m : (k + 1) + m ≤ T := by lia
    have hstep : k + (m + 1) = (k + 1) + m := by ring
    rw [hstep, integral_dotProduct_augLinearState_add_eq_psiBlock_aux A₁ A₂ C₁ C₂ noise z₀
      m (k + 1) hk1m Q]
    simp_rw [dotProduct_one_kronecker_mulVec]
    rw [integral_dotProduct_augLinearState_succ A₁ A₂ C₁ C₂ noise z₀ hk,
      ← psiBlock_transpose_mul_one_kronecker_mul_succ]

/-- **Multi-step mean-square transition identity** (`psiBlock`): for `k + m ≤ T` and any matrix `Q`,
`E[z_{k+m}ᵀ Q z_{k+m}] = E[(ψ_{k+m, k} z_k)ᵀ (1 ⊗ₖ Q) (ψ_{k+m, k} z_k)]`. -/
theorem integral_dotProduct_augLinearState_add_eq_psiBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (noise : BernoulliWhiteNoise Ω P T) (z₀ : ι → ℝ)
    {k m : ℕ} (hkm : k + m ≤ T) (Q : Matrix ι ι ℝ) :
    let B := augLinearStepBlocks A₁ A₂ C₁ C₂ noise.αBar
    ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + m) ω ⬝ᵥ
        (Q *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + m) ω) ∂P =
      ∫ ω, (psiBlock B k m *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ⬝ᵥ
        (((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Q) *ᵥ
          (psiBlock B k m *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω)) ∂P :=
  integral_dotProduct_augLinearState_add_eq_psiBlock_aux A₁ A₂ C₁ C₂ noise z₀ m k hkm Q

/-- **Multi-step mean-square transition identity** (`phiBlock`): for `k + m ≤ T` and any `Q`,
`E[z_{k+m}ᵀ Q z_{k+m}] = E[(ϕ_{k+m, k} z_k)ᵀ (1 ⊗ₖ Q) (ϕ_{k+m, k} z_k)]`. -/
theorem integral_dotProduct_augLinearState_add_eq_phiBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (noise : BernoulliWhiteNoise Ω P T) (z₀ : ι → ℝ)
    {k m : ℕ} (hkm : k + m ≤ T) (Q : Matrix ι ι ℝ) :
    let B := augLinearStepBlocks A₁ A₂ C₁ C₂ noise.αBar
    ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + m) ω ⬝ᵥ
        (Q *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ (k + m) ω) ∂P =
      ∫ ω, (phiBlock B k m *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ⬝ᵥ
        (((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Q) *ᵥ
          (phiBlock B k m *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω)) ∂P := by
  dsimp only
  rw [integral_dotProduct_augLinearState_add_eq_psiBlock A₁ A₂ C₁ C₂ noise z₀ hkm Q]
  simp_rw [dotProduct_one_kronecker_mulVec, phiBlock_transpose_mul_one_kronecker_mul]

/-- Weighted `psiSTM` second-moment propagation: for `k ≤ l ≤ T` and any weight matrix `Q`,
`E[z_lᵀ Q z_l] = E[(ψ_{l,k} z_k)ᵀ (1 ⊗ₖ Q) (ψ_{l,k} z_k)]`. -/
theorem integral_dotProduct_augLinearState_eq_psiSTM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (noise : BernoulliWhiteNoise Ω P T) (z₀ : ι → ℝ)
    {k l : ℕ} (hkl : k ≤ l) (hlT : l ≤ T) (Q : Matrix ι ι ℝ) :
    let B := augLinearStepBlocks A₁ A₂ C₁ C₂ noise.αBar
    ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ l ω ⬝ᵥ
        (Q *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ l ω) ∂P =
      ∫ ω, (psiSTM B l k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ⬝ᵥ
        (((1 : Matrix (Fin (4 ^ (l - k))) (Fin (4 ^ (l - k))) ℝ) ⊗ₖ Q) *ᵥ
          (psiSTM B l k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω)) ∂P := by
  dsimp only
  have hadd : k + (l - k) = l := Nat.add_sub_cancel' hkl
  have hkm : k + (l - k) ≤ T := hadd.le.trans hlT
  have h := integral_dotProduct_augLinearState_add_eq_psiBlock A₁ A₂ C₁ C₂ noise z₀ hkm Q
  simpa only [hadd, psiSTM_def] using h

/-- Weighted `phiSTM` second-moment propagation: for `k ≤ l ≤ T` and any weight matrix `Q`,
`E[z_lᵀ Q z_l] = E[(ϕ_{l,k} z_k)ᵀ (1 ⊗ₖ Q) (ϕ_{l,k} z_k)]`. -/
theorem integral_dotProduct_augLinearState_eq_phiSTM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (noise : BernoulliWhiteNoise Ω P T) (z₀ : ι → ℝ)
    {k l : ℕ} (hkl : k ≤ l) (hlT : l ≤ T) (Q : Matrix ι ι ℝ) :
    let B := augLinearStepBlocks A₁ A₂ C₁ C₂ noise.αBar
    ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ l ω ⬝ᵥ
        (Q *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ l ω) ∂P =
      ∫ ω, (phiSTM B l k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ⬝ᵥ
        (((1 : Matrix (Fin (4 ^ (l - k))) (Fin (4 ^ (l - k))) ℝ) ⊗ₖ Q) *ᵥ
          (phiSTM B l k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω)) ∂P := by
  dsimp only
  rw [integral_dotProduct_augLinearState_eq_psiSTM A₁ A₂ C₁ C₂ noise z₀ hkl hlT Q]
  simp_rw [dotProduct_one_kronecker_mulVec, phiSTM_transpose_mul_one_kronecker_mul]

/-- Unweighted `psiSTM` second-moment propagation: for `k ≤ l ≤ T`,
`E[‖z_l‖²] = E[‖ψ_{l,k} z_k‖²]`. -/
theorem integral_dotProduct_augLinearState_self_eq_psiSTM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (noise : BernoulliWhiteNoise Ω P T) (z₀ : ι → ℝ)
    {k l : ℕ} (hkl : k ≤ l) (hlT : l ≤ T) :
    let B := augLinearStepBlocks A₁ A₂ C₁ C₂ noise.αBar
    ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ l ω ⬝ᵥ
        augLinearState A₁ A₂ C₁ C₂ noise z₀ l ω ∂P =
      ∫ ω, (psiSTM B l k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ⬝ᵥ
        (psiSTM B l k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ∂P := by
  simpa only [Matrix.one_mulVec, Matrix.one_kronecker_one] using
    integral_dotProduct_augLinearState_eq_psiSTM A₁ A₂ C₁ C₂ noise z₀ hkl hlT 1

/-- Unweighted `phiSTM` second-moment propagation: for `k ≤ l ≤ T`,
`E[‖z_l‖²] = E[‖ϕ_{l,k} z_k‖²]`. -/
theorem integral_dotProduct_augLinearState_self_eq_phiSTM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (noise : BernoulliWhiteNoise Ω P T) (z₀ : ι → ℝ)
    {k l : ℕ} (hkl : k ≤ l) (hlT : l ≤ T) :
    let B := augLinearStepBlocks A₁ A₂ C₁ C₂ noise.αBar
    ∫ ω, augLinearState A₁ A₂ C₁ C₂ noise z₀ l ω ⬝ᵥ
        augLinearState A₁ A₂ C₁ C₂ noise z₀ l ω ∂P =
      ∫ ω, (phiSTM B l k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ⬝ᵥ
        (phiSTM B l k *ᵥ augLinearState A₁ A₂ C₁ C₂ noise z₀ k ω) ∂P := by
  simpa only [Matrix.one_mulVec, Matrix.one_kronecker_one] using
    integral_dotProduct_augLinearState_eq_phiSTM A₁ A₂ C₁ C₂ noise z₀ hkl hlT 1

private lemma augStepBlocks_eq {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ) :
    augStepBlocks plant ctrl F αBar =
      augLinearStepBlocks (augA₁ plant ctrl F αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) αBar :=
  funext (augStepBlocks_def plant ctrl F αBar)

/-- Weighted `psiSTM` second-moment propagation specialized to the augmented state `augState`. -/
theorem integral_dotProduct_augState_eq_psiSTM {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ)
    {k l : ℕ} (hkl : k ≤ l) (hlT : l ≤ T) (Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    let B := augStepBlocks plant ctrl F noise.αBar
    ∫ ω, augState plant ctrl F noise ξ l ω ⬝ᵥ
        (Q *ᵥ augState plant ctrl F noise ξ l ω) ∂P =
      ∫ ω, (psiSTM B l k *ᵥ augState plant ctrl F noise ξ k ω) ⬝ᵥ
        (((1 : Matrix (Fin (4 ^ (l - k))) (Fin (4 ^ (l - k))) ℝ) ⊗ₖ Q) *ᵥ
          (psiSTM B l k *ᵥ augState plant ctrl F noise ξ k ω)) ∂P := by
  simp only [augState_eq_augLinearState, augStepBlocks_eq]
  exact integral_dotProduct_augLinearState_eq_psiSTM (augA₁ plant ctrl F noise.αBar)
    (augA₂ plant F) (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise (Sum.elim ξ 0) hkl hlT Q

/-- Weighted `phiSTM` second-moment propagation specialized to the augmented state `augState`. -/
theorem integral_dotProduct_augState_eq_phiSTM {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ)
    {k l : ℕ} (hkl : k ≤ l) (hlT : l ≤ T) (Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    let B := augStepBlocks plant ctrl F noise.αBar
    ∫ ω, augState plant ctrl F noise ξ l ω ⬝ᵥ
        (Q *ᵥ augState plant ctrl F noise ξ l ω) ∂P =
      ∫ ω, (phiSTM B l k *ᵥ augState plant ctrl F noise ξ k ω) ⬝ᵥ
        (((1 : Matrix (Fin (4 ^ (l - k))) (Fin (4 ^ (l - k))) ℝ) ⊗ₖ Q) *ᵥ
          (phiSTM B l k *ᵥ augState plant ctrl F noise ξ k ω)) ∂P := by
  simp only [augState_eq_augLinearState, augStepBlocks_eq]
  exact integral_dotProduct_augLinearState_eq_phiSTM (augA₁ plant ctrl F noise.αBar)
    (augA₂ plant F) (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise (Sum.elim ξ 0) hkl hlT Q

/-- Unweighted `psiSTM` second-moment propagation specialized to the augmented state `augState`. -/
theorem integral_dotProduct_augState_self_eq_psiSTM {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ)
    {k l : ℕ} (hkl : k ≤ l) (hlT : l ≤ T) :
    let B := augStepBlocks plant ctrl F noise.αBar
    ∫ ω, augState plant ctrl F noise ξ l ω ⬝ᵥ augState plant ctrl F noise ξ l ω ∂P =
      ∫ ω, (psiSTM B l k *ᵥ augState plant ctrl F noise ξ k ω) ⬝ᵥ
        (psiSTM B l k *ᵥ augState plant ctrl F noise ξ k ω) ∂P := by
  simp only [augState_eq_augLinearState, augStepBlocks_eq]
  exact integral_dotProduct_augLinearState_self_eq_psiSTM (augA₁ plant ctrl F noise.αBar)
    (augA₂ plant F) (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise (Sum.elim ξ 0) hkl hlT

/-- Unweighted `phiSTM` second-moment propagation specialized to the augmented state `augState`. -/
theorem integral_dotProduct_augState_self_eq_phiSTM {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (noise : BernoulliWhiteNoise Ω P T) (ξ : Fin n → ℝ)
    {k l : ℕ} (hkl : k ≤ l) (hlT : l ≤ T) :
    let B := augStepBlocks plant ctrl F noise.αBar
    ∫ ω, augState plant ctrl F noise ξ l ω ⬝ᵥ augState plant ctrl F noise ξ l ω ∂P =
      ∫ ω, (phiSTM B l k *ᵥ augState plant ctrl F noise ξ k ω) ⬝ᵥ
        (phiSTM B l k *ᵥ augState plant ctrl F noise ξ k ω) ∂P := by
  simp only [augState_eq_augLinearState, augStepBlocks_eq]
  exact integral_dotProduct_augLinearState_self_eq_phiSTM (augA₁ plant ctrl F noise.αBar)
    (augA₂ plant F) (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise (Sum.elim ξ 0) hkl hlT

end Lemma32

end Papers.arxiv_2208_01414
