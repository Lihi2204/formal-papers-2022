module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Price, Kasper Peeters, Marija
   Zamaklar, "Hiding canonicalisation in tensor computer algebra", arXiv:2208.11946,
   https://arxiv.org/abs/2208.11946. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2208_11946.Defs
public import Papers.arxiv_2208_11946.TensorIdentities
public import Papers.arxiv_2208_11946.YoungProjectors

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex Hook Tableaux, Covariant Derivatives, and Dimension-Dependent Identities

This module formalizes the complex hook-tableau Young projections, covariant-derivative Riemann
identity, trace cyclicity, and dimension-dependent Lovelock/Schouten identities from Sections 2.6.4,
3.1, and 3.2 of Dominic Price, Kasper Peeters, and Marija Zamaklar, *"Hiding canonicalisation in
tensor computer algebra"* (`arXiv:2208.11946`):

* **Complex hook tableaux and covariant derivatives** (Section 2.6.4):
  `hook_3_1_bianchi_and_paper_counterexample` (`main.tex:801-807`),
  `hook_3_2_second_bianchi_and_paper_counterexample` (`main.tex:811-817, 829`), the `Invar2`
  second-covariant-derivative cubic identity (`covDeriv2_riemann_cubic_identity`, `main.tex:847`),
  and its unconditional non-vacuity witness (`covDeriv2RiemannTensor_nonvacuity_witness`).
* **Trace cyclicity & dimension-dependent identities** (Sections 3.1–3.2, Eqs. (33)–(36)):
  `trace_mul_cyclic`, general vanishing of `n`-index antisymmetrization in `d < n` dimensions
  (`antisymmetrization_eq_zero_of_lt`), exact 5-index Lovelock expansion
  (`lovelock_five_index_expansion`), and the `d ≤ 4` cubic Riemann identity
  (`riemann_cubic_dim_le_four`).
-/

public section

namespace Papers.arxiv_2208_11946

open scoped BigOperators
open TauCeti

/-! ### Section 2.6.4: Complex Hook Tableaux & Second Covariant Derivative Identities -/

section ComplexHookTableaux

/-- Unnormalised Young symmetrizer constructed directly from a computable coordinate map
`pos : Fin n → ℕ × ℕ` via `tableauCoeff`. -/
noncomputable def youngProjectorOfPos {n : ℕ} (pos : Fin n → ℕ × ℕ) :
    MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  ∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.single σ (tableauCoeff pos σ : ℚ)

/-- Coefficient of `σ` in `youngProjectorOfPos pos`. -/
theorem coeff_youngProjectorOfPos {n : ℕ} (pos : Fin n → ℕ × ℕ) (σ : Equiv.Perm (Fin n)) :
    (youngProjectorOfPos pos).coeff σ = (tableauCoeff pos σ : ℚ) := by
  rw [youngProjectorOfPos, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single σ]
  · simp
  · intro τ _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ σ) h

private theorem actTensor4_sum_three_eq_zero {ι : Type*} (pos : Fin 4 → ℕ × ℕ)
    (τ₁ τ₂ τ₃ : Equiv.Perm (Fin 4))
    (hzero : ∀ σ : Equiv.Perm (Fin 4),
      tableauCoeff pos (σ * τ₁) + tableauCoeff pos (σ * τ₂) + tableauCoeff pos (σ * τ₃) = 0)
    (T : ι → ι → ι → ι → ℚ) (a b c d : ι) :
    actTensor4 (youngProjectorOfPos pos) T
      (![a, b, c, d] (τ₁ 0)) (![a, b, c, d] (τ₁ 1))
      (![a, b, c, d] (τ₁ 2)) (![a, b, c, d] (τ₁ 3)) +
    actTensor4 (youngProjectorOfPos pos) T
      (![a, b, c, d] (τ₂ 0)) (![a, b, c, d] (τ₂ 1))
      (![a, b, c, d] (τ₂ 2)) (![a, b, c, d] (τ₂ 3)) +
    actTensor4 (youngProjectorOfPos pos) T
      (![a, b, c, d] (τ₃ 0)) (![a, b, c, d] (τ₃ 1))
      (![a, b, c, d] (τ₃ 2)) (![a, b, c, d] (τ₃ 3)) = 0 := by
  rw [actTensor4_comp_perm, actTensor4_comp_perm, actTensor4_comp_perm]
  simp only [coeff_youngProjectorOfPos, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hz : (tableauCoeff pos (σ * τ₁) : ℚ) + (tableauCoeff pos (σ * τ₂) : ℚ) +
      (tableauCoeff pos (σ * τ₃) : ℚ) = 0 := by exact_mod_cast hzero σ
  set val := T (![a, b, c, d] (σ.symm 0)) (![a, b, c, d] (σ.symm 1))
    (![a, b, c, d] (σ.symm 2)) (![a, b, c, d] (σ.symm 3))
  calc (tableauCoeff pos (σ * τ₁) : ℚ) * val + (tableauCoeff pos (σ * τ₂) : ℚ) * val +
        (tableauCoeff pos (σ * τ₃) : ℚ) * val
      = ((tableauCoeff pos (σ * τ₁) : ℚ) + (tableauCoeff pos (σ * τ₂) : ℚ) +
          (tableauCoeff pos (σ * τ₃) : ℚ)) * val := by ring
    _ = 0 := by rw [hz, zero_mul]

/-- **Hook tableau `(3, 1)` identities & formalization note (`main.tex:801-807`, Eqs. (20)–(21))**:
1. For the printed tableau `[[0, 1, 3], [2]]` (row `{0, 1, 3}`, column `{0, 2}`), the cyclic
   Bianchi identity fixing slot `3` (`T_{a b c d} + T_{b c a d} + T_{c a b d} = 0`) vanishes
   identically under `P⁺`.
2. By contrast, Eq. (21) (`T_{a b c d} + T_{a c d b} + T_{a d b c} = 0`, fixing slot `0`) does NOT
   vanish under `P⁺([[0, 1, 3], [2]])` (witnessed on a basis indicator tensor over `Fin 4`).
3. Relabelling the column to `{1, 2}` (`[[1, 0, 3], [2]]`) makes Eq. (21) hold identically. -/
theorem hook_3_1_bianchi_and_paper_counterexample :
    let pos013_2 : Fin 4 → ℕ × ℕ := ![(0, 0), (0, 1), (1, 0), (0, 2)]
    let pos103_2 : Fin 4 → ℕ × ℕ := ![(0, 1), (0, 0), (1, 0), (0, 2)]
    (∀ {ι : Type*} (T : ι → ι → ι → ι → ℚ) (a b c d : ι),
      actTensor4 (youngProjectorOfPos pos013_2) T a b c d +
        actTensor4 (youngProjectorOfPos pos013_2) T b c a d +
        actTensor4 (youngProjectorOfPos pos013_2) T c a b d = 0) ∧
    (∃ (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℚ),
      actTensor4 (youngProjectorOfPos pos013_2) T 0 1 2 3 +
        actTensor4 (youngProjectorOfPos pos013_2) T 0 2 3 1 +
        actTensor4 (youngProjectorOfPos pos013_2) T 0 3 1 2 ≠ 0) ∧
    (∀ {ι : Type*} (T : ι → ι → ι → ι → ℚ) (a b c d : ι),
      actTensor4 (youngProjectorOfPos pos103_2) T a b c d +
        actTensor4 (youngProjectorOfPos pos103_2) T a c d b +
        actTensor4 (youngProjectorOfPos pos103_2) T a d b c = 0) := by
  intro pos013_2 pos103_2
  refine ⟨?_, ?_, ?_⟩
  · intro ι T a b c d
    have h := actTensor4_sum_three_eq_zero pos013_2 1 c[0, 1, 2] c[0, 2, 1] (by decide) T a b c d
    have hv1 : (1 : Equiv.Perm (Fin 4)) 0 = 0 ∧ (1 : Equiv.Perm (Fin 4)) 1 = 1 ∧
        (1 : Equiv.Perm (Fin 4)) 2 = 2 ∧ (1 : Equiv.Perm (Fin 4)) 3 = 3 := by decide
    have hv2 : (c[0, 1, 2] : Equiv.Perm (Fin 4)) 0 = 1 ∧ (c[0, 1, 2] : Equiv.Perm (Fin 4)) 1 = 2 ∧
        (c[0, 1, 2] : Equiv.Perm (Fin 4)) 2 = 0 ∧ (c[0, 1, 2] : Equiv.Perm (Fin 4)) 3 = 3 := by
      decide
    have hv3 : (c[0, 2, 1] : Equiv.Perm (Fin 4)) 0 = 2 ∧ (c[0, 2, 1] : Equiv.Perm (Fin 4)) 1 = 0 ∧
        (c[0, 2, 1] : Equiv.Perm (Fin 4)) 2 = 1 ∧ (c[0, 2, 1] : Equiv.Perm (Fin 4)) 3 = 3 := by
      decide
    simpa only [hv1, hv2, hv3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] using h
  · let T0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℚ := fun i j k l ↦
      if i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3 then 1 else 0
    refine ⟨T0, ?_⟩
    have hval : ∀ τ : Equiv.Perm (Fin 4),
        actTensor4 (youngProjectorOfPos pos013_2) T0 (τ 0) (τ 1) (τ 2) (τ 3) =
          (tableauCoeff pos013_2 τ : ℚ) := by
      intro τ
      have hact := actTensor4_comp_perm (youngProjectorOfPos pos013_2) T0 id τ
      simp only [id_eq] at hact
      rw [hact, Finset.sum_eq_single (1 : Equiv.Perm (Fin 4))]
      · have h1s : (1 : Equiv.Perm (Fin 4)).symm = 1 := rfl
        simp [h1s, coeff_youngProjectorOfPos, T0]
      · intro σ _ hne
        simp only [T0]
        have hnot : ¬ (σ.symm 0 = 0 ∧ σ.symm 1 = 1 ∧ σ.symm 2 = 2 ∧ σ.symm 3 = 3) := by
          rintro ⟨h0, h1, h2, h3⟩
          apply hne
          have hsymm : σ.symm = 1 := Equiv.ext fun i ↦ by fin_cases i <;> assumption
          have h1s : (1 : Equiv.Perm (Fin 4)).symm = 1 := rfl
          exact Equiv.symm_bijective.injective (hsymm.trans h1s.symm)
        simp only [hnot, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ (1 : Equiv.Perm (Fin 4))) h
    have h1 := hval 1
    have h2 := hval c[1, 2, 3]
    have h3 := hval c[1, 3, 2]
    have hc1 : tableauCoeff pos013_2 1 = 1 := by decide
    have hc2 : tableauCoeff pos013_2 c[1, 2, 3] = 0 := by decide
    have hc3 : tableauCoeff pos013_2 c[1, 3, 2] = 0 := by decide
    have hv1 : (1 : Equiv.Perm (Fin 4)) 0 = 0 ∧ (1 : Equiv.Perm (Fin 4)) 1 = 1 ∧
        (1 : Equiv.Perm (Fin 4)) 2 = 2 ∧ (1 : Equiv.Perm (Fin 4)) 3 = 3 := by decide
    have hv2 : (c[1, 2, 3] : Equiv.Perm (Fin 4)) 0 = 0 ∧ (c[1, 2, 3] : Equiv.Perm (Fin 4)) 1 = 2 ∧
        (c[1, 2, 3] : Equiv.Perm (Fin 4)) 2 = 3 ∧ (c[1, 2, 3] : Equiv.Perm (Fin 4)) 3 = 1 := by
      decide
    have hv3 : (c[1, 3, 2] : Equiv.Perm (Fin 4)) 0 = 0 ∧ (c[1, 3, 2] : Equiv.Perm (Fin 4)) 1 = 3 ∧
        (c[1, 3, 2] : Equiv.Perm (Fin 4)) 2 = 1 ∧ (c[1, 3, 2] : Equiv.Perm (Fin 4)) 3 = 2 := by
      decide
    simp only [hv1, hv2, hv3, hc1, hc2, hc3, Int.cast_one, Int.cast_zero] at h1 h2 h3
    rw [h1, h2, h3]
    norm_num
  · intro ι T a b c d
    have h := actTensor4_sum_three_eq_zero pos103_2 1 c[1, 2, 3] c[1, 3, 2] (by decide) T a b c d
    have hv1 : (1 : Equiv.Perm (Fin 4)) 0 = 0 ∧ (1 : Equiv.Perm (Fin 4)) 1 = 1 ∧
        (1 : Equiv.Perm (Fin 4)) 2 = 2 ∧ (1 : Equiv.Perm (Fin 4)) 3 = 3 := by decide
    have hv2 : (c[1, 2, 3] : Equiv.Perm (Fin 4)) 0 = 0 ∧ (c[1, 2, 3] : Equiv.Perm (Fin 4)) 1 = 2 ∧
        (c[1, 2, 3] : Equiv.Perm (Fin 4)) 2 = 3 ∧ (c[1, 2, 3] : Equiv.Perm (Fin 4)) 3 = 1 := by
      decide
    have hv3 : (c[1, 3, 2] : Equiv.Perm (Fin 4)) 0 = 0 ∧ (c[1, 3, 2] : Equiv.Perm (Fin 4)) 1 = 3 ∧
        (c[1, 3, 2] : Equiv.Perm (Fin 4)) 2 = 1 ∧ (c[1, 3, 2] : Equiv.Perm (Fin 4)) 3 = 2 := by
      decide
    simpa only [hv1, hv2, hv3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] using h

private theorem actTensor5_sum_three_eq_zero {ι : Type*} (pos : Fin 5 → ℕ × ℕ)
    (τ₁ τ₂ τ₃ : Equiv.Perm (Fin 5))
    (hzero : ∀ σ : Equiv.Perm (Fin 5),
      tableauCoeff pos (σ * τ₁) + tableauCoeff pos (σ * τ₂) + tableauCoeff pos (σ * τ₃) = 0)
    (T : ι → ι → ι → ι → ι → ℚ) (x0 x1 x2 x3 x4 : ι) :
    actTensor5 (youngProjectorOfPos pos) T
      (![x0, x1, x2, x3, x4] (τ₁ 0)) (![x0, x1, x2, x3, x4] (τ₁ 1))
      (![x0, x1, x2, x3, x4] (τ₁ 2)) (![x0, x1, x2, x3, x4] (τ₁ 3))
      (![x0, x1, x2, x3, x4] (τ₁ 4)) +
    actTensor5 (youngProjectorOfPos pos) T
      (![x0, x1, x2, x3, x4] (τ₂ 0)) (![x0, x1, x2, x3, x4] (τ₂ 1))
      (![x0, x1, x2, x3, x4] (τ₂ 2)) (![x0, x1, x2, x3, x4] (τ₂ 3))
      (![x0, x1, x2, x3, x4] (τ₂ 4)) +
    actTensor5 (youngProjectorOfPos pos) T
      (![x0, x1, x2, x3, x4] (τ₃ 0)) (![x0, x1, x2, x3, x4] (τ₃ 1))
      (![x0, x1, x2, x3, x4] (τ₃ 2)) (![x0, x1, x2, x3, x4] (τ₃ 3))
      (![x0, x1, x2, x3, x4] (τ₃ 4)) = 0 := by
  rw [actTensor5_comp_perm, actTensor5_comp_perm, actTensor5_comp_perm]
  simp only [coeff_youngProjectorOfPos, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hq : (tableauCoeff pos (σ * τ₁) : ℚ) + (tableauCoeff pos (σ * τ₂) : ℚ) +
      (tableauCoeff pos (σ * τ₃) : ℚ) = 0 := by exact_mod_cast hzero σ
  set val := T (![x0, x1, x2, x3, x4] (σ.symm 0)) (![x0, x1, x2, x3, x4] (σ.symm 1))
    (![x0, x1, x2, x3, x4] (σ.symm 2)) (![x0, x1, x2, x3, x4] (σ.symm 3))
    (![x0, x1, x2, x3, x4] (σ.symm 4))
  calc (tableauCoeff pos (σ * τ₁) : ℚ) * val + (tableauCoeff pos (σ * τ₂) : ℚ) * val +
        (tableauCoeff pos (σ * τ₃) : ℚ) * val
      = ((tableauCoeff pos (σ * τ₁) : ℚ) + (tableauCoeff pos (σ * τ₂) : ℚ) +
          (tableauCoeff pos (σ * τ₃) : ℚ)) * val := by ring
    _ = 0 := by rw [hq, zero_mul]

private theorem actTensor5_sum_four_eq_zero {ι : Type*} (pos : Fin 5 → ℕ × ℕ)
    (τ₁ τ₂ τ₃ τ₄ : Equiv.Perm (Fin 5))
    (hzero : ∀ σ : Equiv.Perm (Fin 5),
      tableauCoeff pos (σ * τ₁) + tableauCoeff pos (σ * τ₂) +
        tableauCoeff pos (σ * τ₃) + tableauCoeff pos (σ * τ₄) = 0)
    (T : ι → ι → ι → ι → ι → ℚ) (x0 x1 x2 x3 x4 : ι) :
    actTensor5 (youngProjectorOfPos pos) T
      (![x0, x1, x2, x3, x4] (τ₁ 0)) (![x0, x1, x2, x3, x4] (τ₁ 1))
      (![x0, x1, x2, x3, x4] (τ₁ 2)) (![x0, x1, x2, x3, x4] (τ₁ 3))
      (![x0, x1, x2, x3, x4] (τ₁ 4)) +
    actTensor5 (youngProjectorOfPos pos) T
      (![x0, x1, x2, x3, x4] (τ₂ 0)) (![x0, x1, x2, x3, x4] (τ₂ 1))
      (![x0, x1, x2, x3, x4] (τ₂ 2)) (![x0, x1, x2, x3, x4] (τ₂ 3))
      (![x0, x1, x2, x3, x4] (τ₂ 4)) +
    actTensor5 (youngProjectorOfPos pos) T
      (![x0, x1, x2, x3, x4] (τ₃ 0)) (![x0, x1, x2, x3, x4] (τ₃ 1))
      (![x0, x1, x2, x3, x4] (τ₃ 2)) (![x0, x1, x2, x3, x4] (τ₃ 3))
      (![x0, x1, x2, x3, x4] (τ₃ 4)) +
    actTensor5 (youngProjectorOfPos pos) T
      (![x0, x1, x2, x3, x4] (τ₄ 0)) (![x0, x1, x2, x3, x4] (τ₄ 1))
      (![x0, x1, x2, x3, x4] (τ₄ 2)) (![x0, x1, x2, x3, x4] (τ₄ 3))
      (![x0, x1, x2, x3, x4] (τ₄ 4)) = 0 := by
  rw [actTensor5_comp_perm, actTensor5_comp_perm, actTensor5_comp_perm, actTensor5_comp_perm]
  simp only [coeff_youngProjectorOfPos, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hq : (tableauCoeff pos (σ * τ₁) : ℚ) + (tableauCoeff pos (σ * τ₂) : ℚ) +
      (tableauCoeff pos (σ * τ₃) : ℚ) + (tableauCoeff pos (σ * τ₄) : ℚ) = 0 := by
    exact_mod_cast hzero σ
  set val := T (![x0, x1, x2, x3, x4] (σ.symm 0)) (![x0, x1, x2, x3, x4] (σ.symm 1))
    (![x0, x1, x2, x3, x4] (σ.symm 2)) (![x0, x1, x2, x3, x4] (σ.symm 3))
    (![x0, x1, x2, x3, x4] (σ.symm 4))
  calc (tableauCoeff pos (σ * τ₁) : ℚ) * val + (tableauCoeff pos (σ * τ₂) : ℚ) * val +
        (tableauCoeff pos (σ * τ₃) : ℚ) * val + (tableauCoeff pos (σ * τ₄) : ℚ) * val
      = ((tableauCoeff pos (σ * τ₁) : ℚ) + (tableauCoeff pos (σ * τ₂) : ℚ) +
          (tableauCoeff pos (σ * τ₃) : ℚ) + (tableauCoeff pos (σ * τ₄) : ℚ)) * val := by ring
    _ = 0 := by rw [hq, zero_mul]

/-- **Hook tableau `(3, 2)` identities & formalization note (`main.tex:811-817, 829`,
Eqs. (22)–(23))**:
1. The printed tableau `[[1, 3, 0], [2, 4]]` (describing `∇_e R_{a b c d}` with slot 0 = `e` and
   slots 1..4 = `a, b, c, d`) satisfies the second Bianchi identity
   `T_{e a b c d} + T_{c a b d e} + T_{d a b e c} = 0` (repaired `main.tex:829`).
2. However, Eq. (23) (`T_{a b c d e} + T_{a b d e c} + T_{b a e c d} + T_{c a d b e} = 0`) does
   NOT vanish under `P⁺([[1, 3, 0], [2, 4]])`.
3. Under the relabelled tableau `[[1, 2, 0], [3, 4]]`, Eq. (23) holds identically. -/
theorem hook_3_2_second_bianchi_and_paper_counterexample :
    let pos130_24 : Fin 5 → ℕ × ℕ := ![(0, 2), (0, 0), (1, 0), (0, 1), (1, 1)]
    let pos120_34 : Fin 5 → ℕ × ℕ := ![(0, 2), (0, 0), (0, 1), (1, 0), (1, 1)]
    (∀ {ι : Type*} (T : ι → ι → ι → ι → ι → ℚ) (e a b c d : ι),
      actTensor5 (youngProjectorOfPos pos130_24) T e a b c d +
        actTensor5 (youngProjectorOfPos pos130_24) T c a b d e +
        actTensor5 (youngProjectorOfPos pos130_24) T d a b e c = 0) ∧
    (∃ (T : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℚ),
      actTensor5 (youngProjectorOfPos pos130_24) T 0 1 2 3 4 +
        actTensor5 (youngProjectorOfPos pos130_24) T 0 1 3 4 2 +
        actTensor5 (youngProjectorOfPos pos130_24) T 1 0 4 2 3 +
        actTensor5 (youngProjectorOfPos pos130_24) T 2 0 3 1 4 ≠ 0) ∧
    (∀ {ι : Type*} (T : ι → ι → ι → ι → ι → ℚ) (a b c d e : ι),
      actTensor5 (youngProjectorOfPos pos120_34) T a b c d e +
        actTensor5 (youngProjectorOfPos pos120_34) T a b d e c +
        actTensor5 (youngProjectorOfPos pos120_34) T b a e c d +
        actTensor5 (youngProjectorOfPos pos120_34) T c a d b e = 0) := by
  intro pos130_24 pos120_34
  refine ⟨?_, ?_, ?_⟩
  · intro ι T e a b c d
    let τ₁ : Equiv.Perm (Fin 5) := 1
    let τ₂ : Equiv.Perm (Fin 5) := c[0, 3, 4]
    let τ₃ : Equiv.Perm (Fin 5) := c[0, 4, 3]
    have hz : ∀ σ : Equiv.Perm (Fin 5),
        tableauCoeff pos130_24 (σ * τ₁) + tableauCoeff pos130_24 (σ * τ₂) +
          tableauCoeff pos130_24 (σ * τ₃) = 0 := by
      intro σ
      obtain ⟨i, π, rfl⟩ : ∃ (i : Fin 5) (π : Equiv.Perm (Fin 4)),
          σ = Equiv.Perm.decomposeFin.symm (i, π) :=
        ⟨(Equiv.Perm.decomposeFin σ).1, (Equiv.Perm.decomposeFin σ).2,
          (Equiv.Perm.decomposeFin.symm_apply_apply σ).symm⟩
      revert π
      fin_cases i <;> decide
    have h := actTensor5_sum_three_eq_zero pos130_24 τ₁ τ₂ τ₃ hz T e a b c d
    have hv1 : τ₁ 0 = 0 ∧ τ₁ 1 = 1 ∧ τ₁ 2 = 2 ∧ τ₁ 3 = 3 ∧ τ₁ 4 = 4 := by decide
    have hv2 : τ₂ 0 = 3 ∧ τ₂ 1 = 1 ∧ τ₂ 2 = 2 ∧ τ₂ 3 = 4 ∧ τ₂ 4 = 0 := by decide
    have hv3 : τ₃ 0 = 4 ∧ τ₃ 1 = 1 ∧ τ₃ 2 = 2 ∧ τ₃ 3 = 0 ∧ τ₃ 4 = 3 := by decide
    simpa only [hv1, hv2, hv3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] using h
  · let s0 : Equiv.Perm (Fin 5) := Equiv.swap 2 3
    let T0 : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℚ := fun i0 i1 i2 i3 i4 ↦
      if i0 = 0 ∧ i1 = 1 ∧ i2 = 3 ∧ i3 = 2 ∧ i4 = 4 then 1 else 0
    refine ⟨T0, ?_⟩
    have hval : ∀ τ : Equiv.Perm (Fin 5),
        actTensor5 (youngProjectorOfPos pos130_24) T0 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) =
          (tableauCoeff pos130_24 (s0 * τ) : ℚ) := by
      intro τ
      have hact := actTensor5_comp_perm (youngProjectorOfPos pos130_24) T0 id τ
      simp only [id_eq] at hact
      rw [hact, Finset.sum_eq_single s0]
      · have hs0 : s0.symm 0 = 0 ∧ s0.symm 1 = 1 ∧ s0.symm 2 = 3 ∧ s0.symm 3 = 2 ∧
            s0.symm 4 = 4 := by decide
        simp [coeff_youngProjectorOfPos, T0, hs0]
      · intro σ _ hne
        simp only [T0]
        have hnot : ¬ (σ.symm 0 = 0 ∧ σ.symm 1 = 1 ∧ σ.symm 2 = 3 ∧
            σ.symm 3 = 2 ∧ σ.symm 4 = 4) := by
          rintro ⟨h0, h1, h2, h3, h4⟩
          apply hne
          have hs0 : s0.symm 0 = 0 ∧ s0.symm 1 = 1 ∧ s0.symm 2 = 3 ∧ s0.symm 3 = 2 ∧
              s0.symm 4 = 4 := by decide
          have hsymm : σ.symm = s0.symm := Equiv.ext fun i ↦ by
            fin_cases i <;> simp [hs0, h0, h1, h2, h3, h4]
          exact Equiv.symm_bijective.injective hsymm
        simp only [hnot, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ s0) h
    let τ₁ : Equiv.Perm (Fin 5) := 1
    let τ₂ : Equiv.Perm (Fin 5) := c[2, 3, 4]
    let τ₃ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * c[2, 4, 3]
    let τ₄ : Equiv.Perm (Fin 5) := c[0, 2, 3, 1]
    have h1 := hval τ₁
    have h2 := hval τ₂
    have h3 := hval τ₃
    have h4 := hval τ₄
    have hc : tableauCoeff pos130_24 (s0 * τ₁) + tableauCoeff pos130_24 (s0 * τ₂) +
        tableauCoeff pos130_24 (s0 * τ₃) + tableauCoeff pos130_24 (s0 * τ₄) ≠ 0 := by decide
    have hv : (τ₁ 0, τ₁ 1, τ₁ 2, τ₁ 3, τ₁ 4) = (0, 1, 2, 3, 4) ∧
        (τ₂ 0, τ₂ 1, τ₂ 2, τ₂ 3, τ₂ 4) = (0, 1, 3, 4, 2) ∧
        (τ₃ 0, τ₃ 1, τ₃ 2, τ₃ 3, τ₃ 4) = (1, 0, 4, 2, 3) ∧
        (τ₄ 0, τ₄ 1, τ₄ 2, τ₄ 3, τ₄ 4) = (2, 0, 3, 1, 4) := by decide
    simp only [Prod.mk.injEq] at hv
    rw [hv.1.1, hv.1.2.1, hv.1.2.2.1, hv.1.2.2.2.1, hv.1.2.2.2.2] at h1
    rw [hv.2.1.1, hv.2.1.2.1, hv.2.1.2.2.1, hv.2.1.2.2.2.1, hv.2.1.2.2.2.2] at h2
    rw [hv.2.2.1.1, hv.2.2.1.2.1, hv.2.2.1.2.2.1, hv.2.2.1.2.2.2.1, hv.2.2.1.2.2.2.2] at h3
    rw [hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2] at h4
    rw [h1, h2, h3, h4]
    exact_mod_cast hc
  · intro ι T a b c d e
    let τ₁ : Equiv.Perm (Fin 5) := 1
    let τ₂ : Equiv.Perm (Fin 5) := c[2, 3, 4]
    let τ₃ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * c[2, 4, 3]
    let τ₄ : Equiv.Perm (Fin 5) := c[0, 2, 3, 1]
    have hz : ∀ σ : Equiv.Perm (Fin 5),
        tableauCoeff pos120_34 (σ * τ₁) + tableauCoeff pos120_34 (σ * τ₂) +
          tableauCoeff pos120_34 (σ * τ₃) + tableauCoeff pos120_34 (σ * τ₄) = 0 := by
      intro σ
      obtain ⟨i, π, rfl⟩ : ∃ (i : Fin 5) (π : Equiv.Perm (Fin 4)),
          σ = Equiv.Perm.decomposeFin.symm (i, π) :=
        ⟨(Equiv.Perm.decomposeFin σ).1, (Equiv.Perm.decomposeFin σ).2,
          (Equiv.Perm.decomposeFin.symm_apply_apply σ).symm⟩
      revert π
      fin_cases i <;> decide
    have h := actTensor5_sum_four_eq_zero pos120_34 τ₁ τ₂ τ₃ τ₄ hz T a b c d e
    have hv : (τ₁ 0, τ₁ 1, τ₁ 2, τ₁ 3, τ₁ 4) = (0, 1, 2, 3, 4) ∧
        (τ₂ 0, τ₂ 1, τ₂ 2, τ₂ 3, τ₂ 4) = (0, 1, 3, 4, 2) ∧
        (τ₃ 0, τ₃ 1, τ₃ 2, τ₃ 3, τ₃ 4) = (1, 0, 4, 2, 3) ∧
        (τ₄ 0, τ₄ 1, τ₄ 2, τ₄ 3, τ₄ 4) = (2, 0, 3, 1, 4) := by decide
    simp only [Prod.mk.injEq] at hv
    simpa only [hv.1.1, hv.1.2.1, hv.1.2.2.1, hv.1.2.2.2.1, hv.1.2.2.2.2,
      hv.2.1.1, hv.2.1.2.1, hv.2.1.2.2.1, hv.2.1.2.2.2.1, hv.2.1.2.2.2.2,
      hv.2.2.1.1, hv.2.2.1.2.1, hv.2.2.1.2.2.1, hv.2.2.1.2.2.2.1, hv.2.2.1.2.2.2.2,
      hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] using h

private theorem sum_fin9_relabel {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (σ : Equiv.Perm (Fin 9)) (g : (Fin 9 → ι) → R) :
    (∑ v : Fin 9 → ι, g (v ∘ σ)) = ∑ v : Fin 9 → ι, g v :=
  Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl ι)) _ _ (fun _ ↦ rfl)

private theorem sum_fin9_uncurry {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (g : ι → ι → ι → ι → ι → ι → ι → ι → ι → R) :
    (∑ x0, ∑ x1, ∑ x2, ∑ x3, ∑ x4, ∑ x5, ∑ x6, ∑ x7, ∑ x8,
      g x0 x1 x2 x3 x4 x5 x6 x7 x8) =
    ∑ v : Fin 9 → ι, g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) := by
  let e : ι × ι × ι × ι × ι × ι × ι × ι × ι ≃ (Fin 9 → ι) :=
    { toFun := fun ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8⟩ ↦
        ![x0, x1, x2, x3, x4, x5, x6, x7, x8]
      invFun := fun v ↦ (v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8)
      left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun v ↦ by funext j; fin_cases j <;> rfl }
  rw [← Fintype.sum_equiv e (fun x ↦ g x.1 x.2.1 x.2.2.1 x.2.2.2.1
      x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2) _
      (fun ⟨_, _, _, _, _, _, _, _, _⟩ ↦ rfl)]
  simp only [Fintype.sum_prod_type]

private def cdS0 {ι R : Type*} [Fintype ι] [CommRing R] (T : CovDeriv2RiemannTensor ι R) : R :=
  ∑ v : Fin 9 → ι,
    T.val (v 0) (v 1) (v 2) (v 3) (v 4) (v 0) *
    T.val (v 1) (v 4) (v 5) (v 6) (v 7) (v 8) *
    T.val (v 2) (v 5) (v 6) (v 8) (v 3) (v 7)

private def cdS1 {ι R : Type*} [Fintype ι] [CommRing R] (T : CovDeriv2RiemannTensor ι R) : R :=
  ∑ v : Fin 9 → ι,
    T.val (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) *
    T.val (v 0) (v 1) (v 5) (v 6) (v 7) (v 8) *
    T.val (v 2) (v 5) (v 6) (v 8) (v 3) (v 7)

private def cdS2 {ι R : Type*} [Fintype ι] [CommRing R] (T : CovDeriv2RiemannTensor ι R) : R :=
  ∑ v : Fin 9 → ι,
    T.val (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) *
    T.val (v 0) (v 1) (v 5) (v 6) (v 7) (v 8) *
    T.val (v 2) (v 3) (v 6) (v 8) (v 5) (v 7)

private def cdS3 {ι R : Type*} [Fintype ι] [CommRing R] (T : CovDeriv2RiemannTensor ι R) : R :=
  ∑ v : Fin 9 → ι,
    T.val (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) *
    T.val (v 0) (v 1) (v 5) (v 6) (v 7) (v 8) *
    T.val (v 2) (v 3) (v 5) (v 6) (v 8) (v 7)

private theorem covDeriv2_step1 {ι R : Type*} [Fintype ι] [CommRing R]
    (T : CovDeriv2RiemannTensor ι R) : 2 * cdS0 T + cdS1 T = 0 := by
  have h1a : (∑ v : Fin 9 → ι,
      T.val (v 1) (v 4) (v 2) (v 3) (v 0) (v 0) *
      T.val (v 1) (v 4) (v 5) (v 6) (v 7) (v 8) *
      T.val (v 2) (v 5) (v 6) (v 8) (v 3) (v 7)) = cdS1 T := by
    let σ : Equiv.Perm (Fin 9) := c[0, 4, 1]
    rw [cdS1, ← sum_fin9_relabel σ]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hs : σ 0 = 4 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧ σ 4 = 1 ∧ σ 5 = 5 ∧
        σ 6 = 6 ∧ σ 7 = 7 ∧ σ 8 = 8 := by decide
    simp only [Function.comp_apply, hs]
  have h1b : (∑ v : Fin 9 → ι,
      T.val (v 4) (v 0) (v 2) (v 3) (v 1) (v 0) *
      T.val (v 1) (v 4) (v 5) (v 6) (v 7) (v 8) *
      T.val (v 2) (v 5) (v 6) (v 8) (v 3) (v 7)) = cdS0 T := by
    let σ : Equiv.Perm (Fin 9) := Equiv.swap 1 4
    rw [cdS0, ← sum_fin9_relabel σ]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hs : σ 0 = 0 ∧ σ 1 = 4 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧ σ 4 = 1 ∧ σ 5 = 5 ∧
        σ 6 = 6 ∧ σ 7 = 7 ∧ σ 8 = 8 := by decide
    simp only [Function.comp_apply, hs]
    rw [T.antisymm_left (v 0) (v 1) (v 2) (v 3) (v 4) (v 0),
      T.antisymm_left (v 1) (v 4) (v 5) (v 6) (v 7) (v 8)]; ring
  have hsum : cdS0 T +
      (∑ v : Fin 9 → ι,
        T.val (v 1) (v 4) (v 2) (v 3) (v 0) (v 0) *
        T.val (v 1) (v 4) (v 5) (v 6) (v 7) (v 8) *
        T.val (v 2) (v 5) (v 6) (v 8) (v 3) (v 7)) +
      (∑ v : Fin 9 → ι,
        T.val (v 4) (v 0) (v 2) (v 3) (v 1) (v 0) *
        T.val (v 1) (v 4) (v 5) (v 6) (v 7) (v 8) *
        T.val (v 2) (v 5) (v 6) (v 8) (v 3) (v 7)) = 0 := by
    simp only [cdS0, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    calc _ = (T.val (v 0) (v 1) (v 2) (v 3) (v 4) (v 0) +
          T.val (v 1) (v 4) (v 2) (v 3) (v 0) (v 0) +
          T.val (v 4) (v 0) (v 2) (v 3) (v 1) (v 0)) *
          (T.val (v 1) (v 4) (v 5) (v 6) (v 7) (v 8) *
            T.val (v 2) (v 5) (v 6) (v 8) (v 3) (v 7)) := by ring
      _ = 0 := by rw [T.second_bianchi_left, zero_mul]
  rw [h1a, h1b] at hsum
  linear_combination hsum

private theorem covDeriv2_step2 {ι R : Type*} [Fintype ι] [CommRing R]
    (T : CovDeriv2RiemannTensor ι R) : 2 * cdS1 T - cdS2 T = 0 := by
  have h2a : (∑ v : Fin 9 → ι,
      T.val (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) *
      T.val (v 0) (v 1) (v 5) (v 6) (v 7) (v 8) *
      T.val (v 5) (v 3) (v 6) (v 8) (v 2) (v 7)) = cdS1 T := by
    let σ : Equiv.Perm (Fin 9) := Equiv.swap 2 3
    rw [cdS1, ← sum_fin9_relabel σ]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hs : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 3 ∧ σ 3 = 2 ∧ σ 4 = 4 ∧ σ 5 = 5 ∧
        σ 6 = 6 ∧ σ 7 = 7 ∧ σ 8 = 8 := by decide
    simp only [Function.comp_apply, hs]
    rw [T.antisymm_right (v 0) (v 1) (v 2) (v 3) (v 4) (v 4),
      T.antisymm_left (v 2) (v 5) (v 6) (v 8) (v 3) (v 7)]; ring
  have h2b : (∑ v : Fin 9 → ι,
      T.val (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) *
      T.val (v 0) (v 1) (v 5) (v 6) (v 7) (v 8) *
      T.val (v 3) (v 2) (v 6) (v 8) (v 5) (v 7)) = -cdS2 T := by
    simp only [cdS2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [T.antisymm_left (v 2) (v 3) (v 6) (v 8) (v 5) (v 7)]; ring
  have hsum : cdS1 T +
      (∑ v : Fin 9 → ι,
        T.val (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) *
        T.val (v 0) (v 1) (v 5) (v 6) (v 7) (v 8) *
        T.val (v 5) (v 3) (v 6) (v 8) (v 2) (v 7)) +
      (∑ v : Fin 9 → ι,
        T.val (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) *
        T.val (v 0) (v 1) (v 5) (v 6) (v 7) (v 8) *
        T.val (v 3) (v 2) (v 6) (v 8) (v 5) (v 7)) = 0 := by
    simp only [cdS1, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    calc _ = T.val (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) *
          T.val (v 0) (v 1) (v 5) (v 6) (v 7) (v 8) *
          (T.val (v 2) (v 5) (v 6) (v 8) (v 3) (v 7) +
            T.val (v 5) (v 3) (v 6) (v 8) (v 2) (v 7) +
            T.val (v 3) (v 2) (v 6) (v 8) (v 5) (v 7)) := by ring
      _ = 0 := by rw [T.second_bianchi_left, mul_zero]
  rw [h2a, h2b] at hsum
  linear_combination hsum

private theorem covDeriv2_step3 {ι R : Type*} [Fintype ι] [CommRing R]
    (T : CovDeriv2RiemannTensor ι R) : 2 * cdS2 T + cdS3 T = 0 := by
  have h3a : (∑ v : Fin 9 → ι,
      T.val (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) *
      T.val (v 0) (v 1) (v 5) (v 6) (v 7) (v 8) *
      T.val (v 2) (v 3) (v 8) (v 5) (v 6) (v 7)) = cdS2 T := by
    let σ : Equiv.Perm (Fin 9) := Equiv.swap 5 6
    rw [cdS2, ← sum_fin9_relabel σ]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hs : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧ σ 4 = 4 ∧ σ 5 = 6 ∧
        σ 6 = 5 ∧ σ 7 = 7 ∧ σ 8 = 8 := by decide
    simp only [Function.comp_apply, hs]
    rw [T.antisymm_right (v 0) (v 1) (v 5) (v 6) (v 7) (v 8),
      T.antisymm_right (v 2) (v 3) (v 6) (v 8) (v 5) (v 7)]; ring
  have hsum : cdS2 T +
      (∑ v : Fin 9 → ι,
        T.val (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) *
        T.val (v 0) (v 1) (v 5) (v 6) (v 7) (v 8) *
        T.val (v 2) (v 3) (v 8) (v 5) (v 6) (v 7)) + cdS3 T = 0 := by
    simp only [cdS2, cdS3, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    calc _ = T.val (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) *
          T.val (v 0) (v 1) (v 5) (v 6) (v 7) (v 8) *
          (T.val (v 2) (v 3) (v 6) (v 8) (v 5) (v 7) +
            T.val (v 2) (v 3) (v 8) (v 5) (v 6) (v 7) +
            T.val (v 2) (v 3) (v 5) (v 6) (v 8) (v 7)) := by ring
      _ = 0 := by rw [T.second_bianchi, mul_zero]
  rw [h3a] at hsum
  linear_combination hsum

/-- **Covariant-derivative Riemann cubic identity (Invar2)** (Section 2.6.4, `main.tex:847`):
for every six-index tensor `T : CovDeriv2RiemannTensor ι R` over any commutative ring `R` and any
finite index type `ι`,
`8 ∑ T_{a b c d ; e a} T_{b e f g ; h i} T_{c f g i ; d h} =
∑ T_{a b c d ; e e} T_{a b f g ; h i} T_{c d f g ; i h}`. -/
theorem covDeriv2_riemann_cubic_identity {ι R : Type*} [Fintype ι] [CommRing R]
    (T : CovDeriv2RiemannTensor ι R) :
    8 * (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι, ∑ i : ι,
      T.val a b c d e a * T.val b e f g h i * T.val c f g i d h) =
    ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι, ∑ i : ι,
      T.val a b c d e e * T.val a b f g h i * T.val c d f g i h := by
  have hL : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι, ∑ i : ι,
      T.val a b c d e a * T.val b e f g h i * T.val c f g i d h) = cdS0 T :=
    sum_fin9_uncurry (fun a b c d e f g h i ↦
      T.val a b c d e a * T.val b e f g h i * T.val c f g i d h)
  have hR : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι, ∑ i : ι,
      T.val a b c d e e * T.val a b f g h i * T.val c d f g i h) = cdS3 T :=
    sum_fin9_uncurry (fun a b c d e f g h i ↦
      T.val a b c d e e * T.val a b f g h i * T.val c d f g i h)
  rw [hL, hR]
  linear_combination 4 * covDeriv2_step1 T - 2 * covDeriv2_step2 T - covDeriv2_step3 T

/-- Unconditional non-degenerate witness for `CovDeriv2RiemannTensor` on `Fin 3` whose cubic
contraction in `covDeriv2_riemann_cubic_identity` is nonzero (`LHS = 1`, `RHS = 8`). -/
theorem covDeriv2RiemannTensor_nonvacuity_witness :
    ∃ T : CovDeriv2RiemannTensor (Fin 3) ℚ,
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3,
        ∑ g : Fin 3, ∑ h : Fin 3, ∑ i : Fin 3,
          T.val a b c d e e * T.val a b f g h i * T.val c d f g i h) = 8 := by
  let ω : Fin 3 → Fin 3 → ℚ := fun x y ↦
    (if x = 0 ∧ y = 1 then 1 else 0) - (if x = 1 ∧ y = 0 then 1 else 0)
  let δ0 : Fin 3 → ℚ := fun x ↦ if x = 0 then 1 else 0
  let T : CovDeriv2RiemannTensor (Fin 3) ℚ :=
    { val := fun a b c d e f ↦ ω a b * ω c d * δ0 e * δ0 f
      antisymm_left := fun a b c d e f ↦ by
        have h : ω b a = -ω a b := by fin_cases a <;> fin_cases b <;> simp [ω]
        rw [h]; ring
      pair_symm := fun a b c d e f ↦ by ring
      deriv_symm := fun a b c d e f ↦ by ring
      first_bianchi := fun a b c d e f ↦ by
        have h : ω a b * ω c d + ω a c * ω d b + ω a d * ω b c = 0 := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [ω]
        calc ω a b * ω c d * δ0 e * δ0 f + ω a c * ω d b * δ0 e * δ0 f +
              ω a d * ω b c * δ0 e * δ0 f
            = (ω a b * ω c d + ω a c * ω d b + ω a d * ω b c) * δ0 e * δ0 f := by ring
          _ = 0 := by rw [h, zero_mul, zero_mul]
      second_bianchi := fun a b c d e f ↦ by
        have h : ω c d * δ0 e + ω d e * δ0 c + ω e c * δ0 d = 0 := by
          fin_cases c <;> fin_cases d <;> fin_cases e <;> simp [ω, δ0]
        calc ω a b * ω c d * δ0 e * δ0 f + ω a b * ω d e * δ0 c * δ0 f +
              ω a b * ω e c * δ0 d * δ0 f
            = ω a b * (ω c d * δ0 e + ω d e * δ0 c + ω e c * δ0 d) * δ0 f := by ring
          _ = 0 := by rw [h, mul_zero, zero_mul] }
  refine ⟨T, ?_⟩
  have hω2 : (∑ a : Fin 3, ∑ b : Fin 3, ω a b * ω a b) = 2 := by
    simp [ω, Fin.sum_univ_three]; norm_num
  have hδ2 : (∑ e : Fin 3, δ0 e * δ0 e) = 1 := by simp [δ0]
  have hfact :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3,
        ∑ g : Fin 3, ∑ h : Fin 3, ∑ i : Fin 3,
          T.val a b c d e e * T.val a b f g h i * T.val c d f g i h) =
      (∑ a : Fin 3, ∑ b : Fin 3, ω a b * ω a b) *
      ((∑ c : Fin 3, ∑ d : Fin 3, ω c d * ω c d) *
      ((∑ e : Fin 3, δ0 e * δ0 e) *
      ((∑ f : Fin 3, ∑ g : Fin 3, ω f g * ω f g) *
      ((∑ h : Fin 3, δ0 h * δ0 h) *
      (∑ i : Fin 3, δ0 i * δ0 i))))) := by
    have hint : ∀ a b c d e f g h i : Fin 3,
        T.val a b c d e e * T.val a b f g h i * T.val c d f g i h =
          (ω a b * ω a b) * ((ω c d * ω c d) * ((δ0 e * δ0 e) *
            ((ω f g * ω f g) * ((δ0 h * δ0 h) * (δ0 i * δ0 i))))) := fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [T]; ring
    simp_rw [hint, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfact, hω2, hδ2]
  norm_num

end ComplexHookTableaux

/-! ### Sections 3.1 & 3.2: Trace Cyclicity & Dimension-Dependent Identities -/

section Extensions

/-- **Cyclic invariance of matrix trace** (Section 3.1, Eq. (33), `main.tex:1342`):
`Tr(A B C) = Tr(B C A) = Tr(C A B)`. -/
theorem trace_mul_cyclic {n R : Type*} [Fintype n] [CommSemiring R] (A B C : Matrix n n R) :
    Matrix.trace (A * B * C) = Matrix.trace (B * C * A) ∧
      Matrix.trace (B * C * A) = Matrix.trace (C * A * B) :=
  ⟨(Matrix.trace_mul_cycle B C A).symm, (Matrix.trace_mul_cycle C A B).symm⟩

/-- **Dimension-dependent antisymmetrization vanishing** (Section 3.2, Eq. (34),
`main.tex:1355-1359`): over ANY commutative ring `R`, antisymmetrizing any `n`-index tensor `F`
on an index set `ι` of cardinality `d < n` yields `0` identically. -/
theorem antisymmetrization_eq_zero_of_lt {ι R : Type*} [Fintype ι] [CommRing R] {n : ℕ}
    (hlt : Fintype.card ι < n) (F : (Fin n → ι) → R) (v : Fin n → ι) :
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * F (v ∘ σ) = 0 := by
  classical
  have hcard : Fintype.card ι < Fintype.card (Fin n) := by simpa using hlt
  obtain ⟨i, j, hne, hvij⟩ := Fintype.exists_ne_map_eq_of_card_lt v hcard
  set s : Equiv.Perm (Fin n) := Equiv.swap i j
  have hs_sign : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hne
  have hvs : v ∘ s = v := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [s, hvij]
    · by_cases hkj : k = j
      · subst hkj; simp [s, hvij]
      · simp [s, Equiv.swap_apply_of_ne_of_ne hki hkj]
  -- Pair even and odd permutations via `σ ↦ s * σ` (works over ANY commutative ring, even char 2!).
  rw [← Equiv.Perm.ofSign_disjUnion (α := Fin n), Finset.sum_disjUnion]
  have hbij : ∑ σ ∈ Equiv.Perm.ofSign (-1 : ℤˣ),
      ((Equiv.Perm.sign σ : ℤ) : R) * F (v ∘ σ) =
      -(∑ σ ∈ Equiv.Perm.ofSign (1 : ℤˣ),
        ((Equiv.Perm.sign σ : ℤ) : R) * F (v ∘ σ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun σ ↦ s * σ) (fun σ ↦ s * σ) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [Equiv.Perm.mem_ofSign] at hσ ⊢
      rw [Equiv.Perm.sign_mul, hs_sign, hσ]; decide
    · intro σ hσ
      rw [Equiv.Perm.mem_ofSign] at hσ ⊢
      rw [Equiv.Perm.sign_mul, hs_sign, hσ]; decide
    · intro σ _
      simp [s, ← mul_assoc]
    · intro σ _
      simp [s, ← mul_assoc]
    · intro σ hσ
      rw [Equiv.Perm.mem_ofSign] at hσ
      have hsign : Equiv.Perm.sign (s * σ) = 1 := by
        rw [Equiv.Perm.sign_mul, hs_sign, hσ]; decide
      have hcomp : v ∘ (s * σ) = v ∘ σ := by
        funext k
        change (v ∘ s) (σ k) = v (σ k)
        rw [hvs]
      rw [hσ, hsign, hcomp]
      simp
  rw [hbij, add_neg_cancel]

/-- **One-dimensional `n = 2` specialization** (Section 3.2, `main.tex:1360-1361`):
on a 1-dimensional index set, `F α β - F β α = 0`. -/
theorem antisymmetrization_two_dim_one {R : Type*} [CommRing R] (F : Fin 1 → Fin 1 → R)
    (α β : Fin 1) : F α β - F β α = 0 := by
  fin_cases α; fin_cases β; exact sub_self _

/-- One permutation summand in the 5-index Lovelock antisymmetrization `R^{ab}_{[ab} R^{cd}_{cd}
R^e_{e]}` (Section 3.2, Eq. (36), `main.tex:1369`). -/
private def lovelockTerm {ι R : Type*} [Fintype ι] [CommRing R] (T : MonoRiemannTensor ι R)
    (σ : Equiv.Perm (Fin 5)) : R :=
  ∑ v : Fin 5 → ι, ((Equiv.Perm.sign σ : ℤ) : R) *
    (T.val (v 0) (v 1) (v (σ 0)) (v (σ 1)) *
      T.val (v 2) (v 3) (v (σ 2)) (v (σ 3)) *
      T.ricci (v 4) (v (σ 4)))

/-- The 4-element pair-swap subgroup `K = {1, (0 1), (2 3), (0 1)(2 3)} ≤ S₅`. -/
private def lovelockK : Fin 4 → Equiv.Perm (Fin 5)
  | 0 => 1
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 2 3
  | 3 => Equiv.swap 0 1 * Equiv.swap 2 3

private def lovelockP : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 1 3

private theorem lovelockTerm_mul_swap01 {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) (σ : Equiv.Perm (Fin 5)) :
    lovelockTerm T (σ * Equiv.swap 0 1) = lovelockTerm T σ := by
  unfold lovelockTerm
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hs : Equiv.Perm.sign (σ * Equiv.swap (0 : Fin 5) 1) = -Equiv.Perm.sign σ := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide)]; simp
  have hsw : Equiv.swap (0 : Fin 5) 1 0 = 1 ∧ Equiv.swap (0 : Fin 5) 1 1 = 0 ∧
      Equiv.swap (0 : Fin 5) 1 2 = 2 ∧ Equiv.swap (0 : Fin 5) 1 3 = 3 ∧
      Equiv.swap (0 : Fin 5) 1 4 = 4 := by decide
  have ha : (σ * Equiv.swap (0 : Fin 5) 1) 0 = σ 1 ∧ (σ * Equiv.swap (0 : Fin 5) 1) 1 = σ 0 ∧
      (σ * Equiv.swap (0 : Fin 5) 1) 2 = σ 2 ∧ (σ * Equiv.swap (0 : Fin 5) 1) 3 = σ 3 ∧
      (σ * Equiv.swap (0 : Fin 5) 1) 4 = σ 4 := by
    simp [Equiv.Perm.mul_apply, hsw]
  rw [hs, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2,
    T.antisymm_right (v 0) (v 1) (v (σ 0)) (v (σ 1))]
  simp only [Units.val_neg, Int.cast_neg]
  ring

private theorem lovelockTerm_mul_swap23 {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) (σ : Equiv.Perm (Fin 5)) :
    lovelockTerm T (σ * Equiv.swap 2 3) = lovelockTerm T σ := by
  unfold lovelockTerm
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hs : Equiv.Perm.sign (σ * Equiv.swap (2 : Fin 5) 3) = -Equiv.Perm.sign σ := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide)]; simp
  have hsw : Equiv.swap (2 : Fin 5) 3 0 = 0 ∧ Equiv.swap (2 : Fin 5) 3 1 = 1 ∧
      Equiv.swap (2 : Fin 5) 3 2 = 3 ∧ Equiv.swap (2 : Fin 5) 3 3 = 2 ∧
      Equiv.swap (2 : Fin 5) 3 4 = 4 := by decide
  have ha : (σ * Equiv.swap (2 : Fin 5) 3) 0 = σ 0 ∧ (σ * Equiv.swap (2 : Fin 5) 3) 1 = σ 1 ∧
      (σ * Equiv.swap (2 : Fin 5) 3) 2 = σ 3 ∧ (σ * Equiv.swap (2 : Fin 5) 3) 3 = σ 2 ∧
      (σ * Equiv.swap (2 : Fin 5) 3) 4 = σ 4 := by
    simp [Equiv.Perm.mul_apply, hsw]
  rw [hs, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2,
    T.antisymm_right (v 2) (v 3) (v (σ 2)) (v (σ 3))]
  simp only [Units.val_neg, Int.cast_neg]
  ring

private theorem lovelockTerm_inv {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) (σ : Equiv.Perm (Fin 5)) :
    lovelockTerm T σ⁻¹ = lovelockTerm T σ := by
  unfold lovelockTerm
  let e : (Fin 5 → ι) ≃ (Fin 5 → ι) := Equiv.arrowCongr σ (Equiv.refl ι)
  refine Fintype.sum_equiv e _ _ fun v ↦ ?_
  have hv : ∀ k : Fin 5, e v k = v (σ.symm k) := fun _ ↦ rfl
  have hvσ : ∀ k : Fin 5, e v (σ k) = v k := fun k ↦ by simp [hv]
  have hinv_apply : ∀ k : Fin 5, (σ⁻¹) k = σ.symm k := fun _ ↦ rfl
  simp only [hvσ, hv, hinv_apply, Equiv.Perm.sign_inv]
  rw [T.pair_symm (v (σ.symm 0)) (v (σ.symm 1)) (v 0) (v 1),
    T.pair_symm (v (σ.symm 2)) (v (σ.symm 3)) (v 2) (v 3),
    T.ricci_symm (v (σ.symm 4)) (v 4)]

private theorem lovelockTerm_swap01_mul {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) (σ : Equiv.Perm (Fin 5)) :
    lovelockTerm T (Equiv.swap 0 1 * σ) = lovelockTerm T σ := by
  rw [← lovelockTerm_inv, mul_inv_rev, Equiv.swap_inv, lovelockTerm_mul_swap01, lovelockTerm_inv]

private theorem lovelockTerm_swap23_mul {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) (σ : Equiv.Perm (Fin 5)) :
    lovelockTerm T (Equiv.swap 2 3 * σ) = lovelockTerm T σ := by
  rw [← lovelockTerm_inv, mul_inv_rev, Equiv.swap_inv, lovelockTerm_mul_swap23, lovelockTerm_inv]

private theorem lovelockTerm_conj_P {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) (σ : Equiv.Perm (Fin 5)) :
    lovelockTerm T (lovelockP * σ * lovelockP) = lovelockTerm T σ := by
  unfold lovelockTerm
  let e : (Fin 5 → ι) ≃ (Fin 5 → ι) := Equiv.arrowCongr lovelockP (Equiv.refl ι)
  refine Fintype.sum_equiv e _ _ fun v ↦ ?_
  have hPinv : lovelockP.symm = lovelockP := by decide
  have hP4 : lovelockP 4 = 4 := by decide
  have hP0123 : lovelockP 0 = 2 ∧ lovelockP 1 = 3 ∧ lovelockP 2 = 0 ∧ lovelockP 3 = 1 := by decide
  have hs : Equiv.Perm.sign (lovelockP * σ * lovelockP) = Equiv.Perm.sign σ := by
    have hPs : Equiv.Perm.sign lovelockP = 1 := by decide
    simp [Equiv.Perm.sign_mul, hPs]
  have hv : ∀ k : Fin 5, e v k = v (lovelockP k) := fun k ↦ by
    change v (lovelockP.symm k) = v (lovelockP k)
    rw [hPinv]
  have hconj : ∀ k : Fin 5, (lovelockP * σ * lovelockP) k = lovelockP (σ (lovelockP k)) :=
    fun _ ↦ rfl
  simp only [hs, hconj, hv, hP0123, hP4]
  ring

private theorem lovelockTerm_orbit {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) (r : Equiv.Perm (Fin 5)) (kL kR : Fin 4) (bp bi : Bool) :
    let x := if bi then r⁻¹ else r
    let y := if bp then lovelockP * x * lovelockP else x
    lovelockTerm T (lovelockK kL * y * lovelockK kR) = lovelockTerm T r := by
  intro x y
  have hR : ∀ τ : Equiv.Perm (Fin 5), lovelockTerm T (τ * lovelockK kR) = lovelockTerm T τ := by
    intro τ
    fin_cases kR
    · simp [lovelockK]
    · exact lovelockTerm_mul_swap01 T τ
    · exact lovelockTerm_mul_swap23 T τ
    · simp only [lovelockK, ← mul_assoc]
      rw [lovelockTerm_mul_swap23, lovelockTerm_mul_swap01]
  have hL : ∀ τ : Equiv.Perm (Fin 5), lovelockTerm T (lovelockK kL * τ) = lovelockTerm T τ := by
    intro τ
    fin_cases kL
    · simp [lovelockK]
    · exact lovelockTerm_swap01_mul T τ
    · exact lovelockTerm_swap23_mul T τ
    · simp only [lovelockK, mul_assoc]
      rw [lovelockTerm_swap01_mul, lovelockTerm_swap23_mul]
  rw [hR, hL]
  have hy : lovelockTerm T y = lovelockTerm T x := by
    cases bp
    · rfl
    · exact lovelockTerm_conj_P T x
  rw [hy]
  cases bi
  · rfl
  · exact lovelockTerm_inv T r

private def lovelockR0 : Equiv.Perm (Fin 5) := 1
private def lovelockR1 : Equiv.Perm (Fin 5) := lovelockP
private def lovelockR2 : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * c[1, 3, 4]
private def lovelockR3 : Equiv.Perm (Fin 5) := Equiv.swap 3 4
private def lovelockR4 : Equiv.Perm (Fin 5) := Equiv.swap 1 2
private def lovelockR5 : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 3 4
private def lovelockR6 : Equiv.Perm (Fin 5) := c[1, 2, 3, 4]

private def lovelockRep : Fin 7 → Equiv.Perm (Fin 5)
  | 0 => lovelockR0
  | 1 => lovelockR1
  | 2 => lovelockR2
  | 3 => lovelockR3
  | 4 => lovelockR4
  | 5 => lovelockR5
  | 6 => lovelockR6

private def lovelockBlk (x : Fin 5) : Bool := decide (2 ≤ x.val)

private def lovelockPartner : Fin 5 → Fin 5
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 4

private def lovelockConjK : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 3

private def lovelockMakeK (b01 b23 : Bool) : Fin 4 :=
  match b01, b23 with
  | false, false => 0
  | true, false => 1
  | false, true => 2
  | true, true => 3

private def lovelockClassify (σ : Equiv.Perm (Fin 5)) : Fin 7 :=
  if σ 4 = 4 then
    if !lovelockBlk (σ 0) && !lovelockBlk (σ 1) then 0
    else if lovelockBlk (σ 0) && lovelockBlk (σ 1) then 1
    else 4
  else
    let p := σ 4
    let q := σ.symm 4
    if lovelockBlk p == lovelockBlk q then
      if σ (lovelockPartner q) = lovelockPartner p then 3 else 5
    else
      if σ (lovelockPartner q) = lovelockPartner p then 2 else 6

private def lovelockWitness (σ : Equiv.Perm (Fin 5)) : Fin 4 × Fin 4 × Bool :=
  match lovelockClassify σ with
  | 0 => (lovelockMakeK (decide (σ 0 = 1)) (decide (σ 2 = 3)), 0, false)
  | 1 => (lovelockMakeK (decide (σ 2 = 1)) (decide (σ 0 = 3)), 0, false)
  | 4 =>
      let kR := lovelockMakeK (lovelockBlk (σ 0)) (lovelockBlk (σ 2))
      let s1 := σ * lovelockK kR
      let kL := lovelockMakeK (decide (s1 0 = 1)) (decide (s1 1 = 3))
      (kL, kR, false)
  | 3 =>
      let bp := !lovelockBlk (σ 4)
      let s0 := if bp then lovelockP * σ * lovelockP else σ
      let kR : Fin 4 := if s0 2 = 4 then 2 else 0
      let s1 := s0 * lovelockK kR
      let kL := lovelockMakeK (decide (s1 0 = 1)) (decide (s1 4 = 2))
      (if bp then lovelockConjK kL else kL, if bp then lovelockConjK kR else kR, bp)
  | 5 =>
      let bp := !lovelockBlk (σ 4)
      let s0 := if bp then lovelockP * σ * lovelockP else σ
      let kR := lovelockMakeK (lovelockBlk (s0 0)) (decide (s0 2 = 4))
      let s1 := s0 * lovelockK kR
      let kL := lovelockMakeK (decide (s1 0 = 1)) (decide (s1 4 = 2))
      (if bp then lovelockConjK kL else kL, if bp then lovelockConjK kR else kR, bp)
  | 2 =>
      let bp := lovelockBlk (σ 4)
      let s0 := if bp then lovelockP * σ * lovelockP else σ
      let kR : Fin 4 := if s0 2 = 4 then 2 else 0
      let s1 := s0 * lovelockK kR
      let kL := lovelockMakeK (decide (s1 4 = 0)) (decide (s1 0 = 3))
      (if bp then lovelockConjK kL else kL, if bp then lovelockConjK kR else kR, bp)
  | 6 =>
      let bp := lovelockBlk (σ 4)
      let s0 := if bp then lovelockP * σ * lovelockP else σ
      let kR := lovelockMakeK (lovelockBlk (s0 0)) (decide (s0 2 = 4))
      let s1 := s0 * lovelockK kR
      let kL := lovelockMakeK (decide (s1 4 = 0)) (decide (s1 1 = 3))
      (if bp then lovelockConjK kL else kL, if bp then lovelockConjK kR else kR, bp)

private theorem lovelockWitness_spec (σ : Equiv.Perm (Fin 5)) :
    let w := lovelockWitness σ
    let r := lovelockRep (lovelockClassify σ)
    let y := if w.2.2 then lovelockP * r * lovelockP else r
    lovelockK w.1 * y * lovelockK w.2.1 = σ := by
  obtain ⟨i, π, rfl⟩ : ∃ (i : Fin 5) (π : Equiv.Perm (Fin 4)),
      σ = Equiv.Perm.decomposeFin.symm (i, π) :=
    ⟨(Equiv.Perm.decomposeFin σ).1, (Equiv.Perm.decomposeFin σ).2,
      (Equiv.Perm.decomposeFin.symm_apply_apply σ).symm⟩
  revert π
  fin_cases i <;> decide

private theorem lovelockTerm_eq_rep {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) (σ : Equiv.Perm (Fin 5)) :
    lovelockTerm T σ = lovelockTerm T (lovelockRep (lovelockClassify σ)) := by
  have hspec := lovelockWitness_spec σ
  dsimp only at hspec
  conv_lhs => rw [← hspec]
  exact lovelockTerm_orbit T (lovelockRep (lovelockClassify σ))
    (lovelockWitness σ).1 (lovelockWitness σ).2.1 (lovelockWitness σ).2.2 false

private def lovelockFiberCard (i : Fin 5) (k : Fin 7) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦
    lovelockClassify (Equiv.Perm.decomposeFin.symm (i, π)) = k).card

private theorem sum_lovelockFiberCard :
    (∑ i : Fin 5, lovelockFiberCard i 0) = 4 ∧
    (∑ i : Fin 5, lovelockFiberCard i 1) = 4 ∧
    (∑ i : Fin 5, lovelockFiberCard i 2) = 16 ∧
    (∑ i : Fin 5, lovelockFiberCard i 3) = 16 ∧
    (∑ i : Fin 5, lovelockFiberCard i 4) = 16 ∧
    (∑ i : Fin 5, lovelockFiberCard i 5) = 32 ∧
    (∑ i : Fin 5, lovelockFiberCard i 6) = 32 := by
  have h0 : ∀ i : Fin 5, lovelockFiberCard i 0 = ![2, 2, 0, 0, 0] i := by
    intro i; fin_cases i <;> decide
  have h1 : ∀ i : Fin 5, lovelockFiberCard i 1 = ![0, 0, 2, 2, 0] i := by
    intro i; fin_cases i <;> decide
  have h2 : ∀ i : Fin 5, lovelockFiberCard i 2 = ![0, 0, 6, 6, 4] i := by
    intro i; fin_cases i <;> decide
  have h3 : ∀ i : Fin 5, lovelockFiberCard i 3 = ![6, 6, 0, 0, 4] i := by
    intro i; fin_cases i <;> decide
  have h4 : ∀ i : Fin 5, lovelockFiberCard i 4 = ![4, 4, 4, 4, 0] i := by
    intro i; fin_cases i <;> decide
  have h5 : ∀ i : Fin 5, lovelockFiberCard i 5 = ![4, 4, 8, 8, 8] i := by
    intro i; fin_cases i <;> decide
  have h6 : ∀ i : Fin 5, lovelockFiberCard i 6 = ![8, 8, 4, 4, 8] i := by
    intro i; fin_cases i <;> decide
  simp [h0, h1, h2, h3, h4, h5, h6, Fin.sum_univ_five]

private theorem sum_lovelockTerm_eq_orbits {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) :
    ∑ σ : Equiv.Perm (Fin 5), lovelockTerm T σ =
      4 * lovelockTerm T lovelockR0 + 4 * lovelockTerm T lovelockR1 +
      16 * lovelockTerm T lovelockR2 + 16 * lovelockTerm T lovelockR3 +
      16 * lovelockTerm T lovelockR4 + 32 * lovelockTerm T lovelockR5 +
      32 * lovelockTerm T lovelockR6 := by
  have hstep1 : ∑ σ : Equiv.Perm (Fin 5), lovelockTerm T σ =
      ∑ i : Fin 5, ∑ π : Equiv.Perm (Fin 4),
        lovelockTerm T (lovelockRep (lovelockClassify (Equiv.Perm.decomposeFin.symm (i, π)))) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv Equiv.Perm.decomposeFin _ _ fun σ ↦ ?_
    simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using lovelockTerm_eq_rep T σ
  rw [hstep1]
  have hfib : ∀ i : Fin 5,
      (∑ π : Equiv.Perm (Fin 4),
        lovelockTerm T (lovelockRep (lovelockClassify (Equiv.Perm.decomposeFin.symm (i, π))))) =
      ∑ k : Fin 7, (lovelockFiberCard i k : R) * lovelockTerm T (lovelockRep k) := by
    intro i
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun π : Equiv.Perm (Fin 4) ↦ lovelockClassify (Equiv.Perm.decomposeFin.symm (i, π)))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2],
      Finset.sum_const, nsmul_eq_mul, lovelockFiberCard]
  simp_rw [hfib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Nat.cast_sum]
  have h7 : ∀ f : Fin 7 → R, ∑ j : Fin 7, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := fun f ↦ by
    simp [Fin.sum_univ_succ, add_assoc]
  rw [h7]
  have hc := sum_lovelockFiberCard
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2]
  simp [lovelockRep]

private theorem sum_fin5_uncurry {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (g : ι → ι → ι → ι → ι → R) :
    (∑ v : Fin 5 → ι, g (v 0) (v 1) (v 2) (v 3) (v 4)) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι, g a b c d e := by
  let e5 : ι × ι × ι × ι × ι ≃ (Fin 5 → ι) :=
    { toFun := fun ⟨a, b, c, d, e⟩ ↦ ![a, b, c, d, e]
      invFun := fun v ↦ (v 0, v 1, v 2, v 3, v 4)
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun v ↦ by funext j; fin_cases j <;> rfl }
  rw [← Fintype.sum_equiv e5 (fun x ↦ g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) _
    (fun ⟨_, _, _, _, _⟩ ↦ rfl)]
  simp only [Fintype.sum_prod_type]

private theorem sum_val_diag_eq_scalarCurvature {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) :
    ∑ a : ι, ∑ b : ι, T.val a b a b = T.scalarCurvature := by
  rw [T.scalarCurvature_eq_sum_ricci, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ (T.ricci_apply b b).symm

private theorem lovelockTerm_r0 {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) :
    lovelockTerm T lovelockR0 = T.scalarCurvature ^ 3 := by
  unfold lovelockTerm
  have hs : Equiv.Perm.sign lovelockR0 = 1 := by decide
  have hv : lovelockR0 0 = 0 ∧ lovelockR0 1 = 1 ∧ lovelockR0 2 = 2 ∧
      lovelockR0 3 = 3 ∧ lovelockR0 4 = 4 := by decide
  simp only [hs, hv, Units.val_one, Int.cast_one, one_mul]
  rw [sum_fin5_uncurry (fun a b c d e ↦ T.val a b a b * T.val c d c d * T.ricci e e)]
  have hfact :
      (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι,
        T.val a b a b * T.val c d c d * T.ricci e e) =
      (∑ a : ι, ∑ b : ι, T.val a b a b) *
      (∑ c : ι, ∑ d : ι, T.val c d c d) *
      (∑ e : ι, T.ricci e e) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfact, sum_val_diag_eq_scalarCurvature, ← T.scalarCurvature_eq_sum_ricci]
  ring

private theorem lovelockTerm_r1 {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) :
    lovelockTerm T lovelockR1 =
      T.scalarCurvature *
        ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, T.val a b c d * T.val a b c d := by
  unfold lovelockTerm
  have hs : Equiv.Perm.sign lovelockR1 = 1 := by decide
  have hv : lovelockR1 0 = 2 ∧ lovelockR1 1 = 3 ∧ lovelockR1 2 = 0 ∧
      lovelockR1 3 = 1 ∧ lovelockR1 4 = 4 := by decide
  simp only [hs, hv, Units.val_one, Int.cast_one, one_mul]
  rw [sum_fin5_uncurry (fun a b c d e ↦ T.val a b c d * T.val c d a b * T.ricci e e)]
  have hfact :
      (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι,
        T.val a b c d * T.val c d a b * T.ricci e e) =
      (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, T.val a b c d * T.val a b c d) *
        (∑ e : ι, T.ricci e e) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
      Finset.sum_congr rfl fun e _ ↦ ?_
    rw [T.pair_symm a b c d]
  rw [hfact, ← T.scalarCurvature_eq_sum_ricci, mul_comm]

private theorem lovelockTerm_r2 {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) :
    lovelockTerm T lovelockR2 =
      -(∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι,
        T.ricci a b * T.val b c d e * T.val a c d e) := by
  unfold lovelockTerm
  have hs : Equiv.Perm.sign lovelockR2 = -1 := by decide
  have hv : lovelockR2 0 = 2 ∧ lovelockR2 1 = 3 ∧ lovelockR2 2 = 0 ∧
      lovelockR2 3 = 4 ∧ lovelockR2 4 = 1 := by decide
  simp only [hs, hv, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  rw [Finset.sum_neg_distrib]
  congr 1
  -- Relabel `Fin 5 → ι` via `σ : 0↦2, 1↦1, 2↦3, 3↦4, 4↦0`, mapping `(a,b,c,d,e)` to `(c,b,d,e,a)`.
  let σ : Equiv.Perm (Fin 5) :=
    { toFun := ![2, 1, 3, 4, 0]
      invFun := ![4, 1, 0, 2, 3]
      left_inv := by decide
      right_inv := by decide }
  have hrel : (∑ v : Fin 5 → ι,
      T.val (v 0) (v 1) (v 2) (v 3) * T.val (v 2) (v 3) (v 0) (v 4) * T.ricci (v 4) (v 1)) =
      ∑ v : Fin 5 → ι,
        T.ricci (v 0) (v 1) * T.val (v 1) (v 2) (v 3) (v 4) * T.val (v 0) (v 2) (v 3) (v 4) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl ι)) _ _ fun v ↦ ?_
    have hσ : σ.symm 0 = 4 ∧ σ.symm 1 = 1 ∧ σ.symm 2 = 0 ∧ σ.symm 3 = 2 ∧ σ.symm 4 = 3 := by decide
    change T.val (v 0) (v 1) (v 2) (v 3) * T.val (v 2) (v 3) (v 0) (v 4) * T.ricci (v 4) (v 1) =
      T.ricci (v (σ.symm 0)) (v (σ.symm 1)) *
        T.val (v (σ.symm 1)) (v (σ.symm 2)) (v (σ.symm 3)) (v (σ.symm 4)) *
        T.val (v (σ.symm 0)) (v (σ.symm 2)) (v (σ.symm 3)) (v (σ.symm 4))
    simp only [hσ]
    rw [T.antisymm_left (v 0) (v 1) (v 2) (v 3),
      T.pair_symm (v 0) (v 4) (v 2) (v 3),
      T.antisymm_left (v 0) (v 4) (v 2) (v 3)]
    ring
  rw [hrel, sum_fin5_uncurry (fun a b c d e ↦ T.ricci a b * T.val b c d e * T.val a c d e)]

private theorem lovelockTerm_r3 {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) :
    lovelockTerm T lovelockR3 =
      -(T.scalarCurvature * ∑ a : ι, ∑ b : ι, T.ricci a b * T.ricci b a) := by
  unfold lovelockTerm
  have hs : Equiv.Perm.sign lovelockR3 = -1 := by decide
  have hv : lovelockR3 0 = 0 ∧ lovelockR3 1 = 1 ∧ lovelockR3 2 = 2 ∧
      lovelockR3 3 = 4 ∧ lovelockR3 4 = 3 := by decide
  simp only [hs, hv, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [sum_fin5_uncurry (fun a b c d e ↦ T.val a b a b * T.val c d c e * T.ricci e d)]
  have hfact :
      (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι,
        T.val a b a b * T.val c d c e * T.ricci e d) =
      (∑ a : ι, ∑ b : ι, T.val a b a b) *
        (∑ d : ι, ∑ e : ι, (∑ c : ι, T.val c d c e) * T.ricci e d) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    conv_rhs => arg 2; ext d; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
      Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hfact, sum_val_diag_eq_scalarCurvature]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← T.ricci_apply d e]

private theorem lovelockTerm_r4 {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) :
    lovelockTerm T lovelockR4 =
      -(T.scalarCurvature * ∑ a : ι, ∑ b : ι, T.ricci a b * T.ricci b a) := by
  unfold lovelockTerm
  have hs : Equiv.Perm.sign lovelockR4 = -1 := by decide
  have hv : lovelockR4 0 = 0 ∧ lovelockR4 1 = 2 ∧ lovelockR4 2 = 1 ∧
      lovelockR4 3 = 3 ∧ lovelockR4 4 = 4 := by decide
  simp only [hs, hv, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [sum_fin5_uncurry (fun a b c d e ↦ T.val a b a c * T.val c d b d * T.ricci e e)]
  have hfact :
      (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι,
        T.val a b a c * T.val c d b d * T.ricci e e) =
      (∑ e : ι, T.ricci e e) *
        ∑ b : ι, ∑ c : ι, (∑ a : ι, T.val a b a c) * (∑ d : ι, T.val d c d b) := by
    conv_lhs =>
      arg 2; ext a; arg 2; ext b; arg 2; ext c; arg 2; ext d; rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    rw [mul_comm]
    congr 1
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext b; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [T.swap_both d c d b]
  rw [hfact, ← T.scalarCurvature_eq_sum_ricci]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← T.ricci_apply b c, ← T.ricci_apply c b]

private theorem lovelockTerm_r5 {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) :
    lovelockTerm T lovelockR5 =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, T.ricci a c * T.ricci b d * T.val a b c d := by
  unfold lovelockTerm
  have hs : Equiv.Perm.sign lovelockR5 = 1 := by decide
  have hv : lovelockR5 0 = 0 ∧ lovelockR5 1 = 2 ∧ lovelockR5 2 = 1 ∧
      lovelockR5 3 = 4 ∧ lovelockR5 4 = 3 := by decide
  simp only [hs, hv, Units.val_one, Int.cast_one, one_mul]
  rw [sum_fin5_uncurry (fun a b c d e ↦ T.val a b a c * T.val c d b e * T.ricci e d)]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2; ext b; rw [Finset.sum_comm]
    arg 2; ext c; rw [Finset.sum_comm]
    arg 2; ext d; rw [Finset.sum_comm]
  have hsum_a : ∀ b c d e : ι,
      (∑ a : ι, T.val a b a c * T.val c d b e * T.ricci e d) =
        T.ricci b c * T.ricci e d * T.val c d b e := fun b c d e ↦ by
    rw [T.ricci_apply b c, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hsum_a]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [T.ricci_symm c a, T.ricci_symm d b]

private theorem lovelockTerm_r6 {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) :
    lovelockTerm T lovelockR6 =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, T.ricci a b * T.ricci b c * T.ricci c a := by
  unfold lovelockTerm
  have hs : Equiv.Perm.sign lovelockR6 = -1 := by decide
  have hv : lovelockR6 0 = 0 ∧ lovelockR6 1 = 2 ∧ lovelockR6 2 = 3 ∧
      lovelockR6 3 = 4 ∧ lovelockR6 4 = 1 := by decide
  simp only [hs, hv, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  rw [sum_fin5_uncurry (fun a b c d e ↦ -(T.val a b a c * T.val c d d e * T.ricci e b))]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2; ext b; rw [Finset.sum_comm]
    arg 2; ext c; rw [Finset.sum_comm]
    arg 2; ext d; rw [Finset.sum_comm]
  have hsum_a : ∀ b c d e : ι,
      (∑ a : ι, -(T.val a b a c * T.val c d d e * T.ricci e b)) =
        T.ricci b c * T.val d c d e * T.ricci e b := fun b c d e ↦ by
    rw [T.ricci_apply b c, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [T.antisymm_left d c d e]; ring
  simp_rw [hsum_a]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [T.ricci_apply c e, Finset.mul_sum, Finset.sum_mul]

/-- **Exact 5-index Lovelock antisymmetrization expansion** (Section 3.2, Eq. (36),
`main.tex:1364-1370`): over ANY commutative ring `R` and ANY finite index type `ι`, for any
`T : MonoRiemannTensor ι R`,
`∑_{a,b,c,d,e} ∑_{σ ∈ S₅} sgn(σ) R_{ab, v(σ0)v(σ1)} R_{cd, v(σ2)v(σ3)} Ric_{e, v(σ4)} =
-16 I₁ + 4 I₂ + 32 I₃ + 32 I₄ - 32 I₅ + 4 I₆`. -/
theorem lovelock_five_index_expansion {ι R : Type*} [Fintype ι] [CommRing R]
    (T : MonoRiemannTensor ι R) :
    let I1 := ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι,
      T.ricci a b * T.val b c d e * T.val a c d e
    let I2 := T.scalarCurvature *
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, T.val a b c d * T.val a b c d
    let I3 := ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      T.ricci a c * T.ricci b d * T.val a b c d
    let I4 := ∑ a : ι, ∑ b : ι, ∑ c : ι, T.ricci a b * T.ricci b c * T.ricci c a
    let I5 := T.scalarCurvature * ∑ a : ι, ∑ b : ι, T.ricci a b * T.ricci b a
    let I6 := T.scalarCurvature ^ 3
    (∑ v : Fin 5 → ι, ∑ σ : Equiv.Perm (Fin 5),
      ((Equiv.Perm.sign σ : ℤ) : R) *
        (T.val (v 0) (v 1) (v (σ 0)) (v (σ 1)) *
          T.val (v 2) (v 3) (v (σ 2)) (v (σ 3)) *
          T.ricci (v 4) (v (σ 4)))) =
      -16 * I1 + 4 * I2 + 32 * I3 + 32 * I4 - 32 * I5 + 4 * I6 := by
  intro I1 I2 I3 I4 I5 I6
  rw [Finset.sum_comm]
  change ∑ σ : Equiv.Perm (Fin 5), lovelockTerm T σ = _
  rw [sum_lovelockTerm_eq_orbits, lovelockTerm_r0, lovelockTerm_r1, lovelockTerm_r2,
    lovelockTerm_r3, lovelockTerm_r4, lovelockTerm_r5, lovelockTerm_r6]
  ring

/-- **Dimension-dependent cubic Riemann identity in `d ≤ 4` dimensions** (Section 3.2, Eq. (35),
`main.tex:1363-1370`): for any finite index type `ι` with `Fintype.card ι ≤ 4` (in particular 4D
spacetime `Fin 4`) and any `T : MonoRiemannTensor ι ℚ`,
`R^a_b R^{b c d e} R_{a c d e} = (1/4) R R^{a b c d} R_{a b c d} + 2 R^{a c} R^{b d} R_{a b c d}
+ 2 R^a_b R^b_c R^c_a - 2 R R^a_b R^b_a + (1/4) R^3`. -/
theorem riemann_cubic_dim_le_four {ι : Type*} [Fintype ι] (hdim : Fintype.card ι ≤ 4)
    (T : MonoRiemannTensor ι ℚ) :
    (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι,
      T.ricci a b * T.val b c d e * T.val a c d e) =
    (1 / 4 : ℚ) * T.scalarCurvature *
      (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, T.val a b c d * T.val a b c d) +
    2 * (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, T.ricci a c * T.ricci b d * T.val a b c d) +
    2 * (∑ a : ι, ∑ b : ι, ∑ c : ι, T.ricci a b * T.ricci b c * T.ricci c a) -
    2 * T.scalarCurvature * (∑ a : ι, ∑ b : ι, T.ricci a b * T.ricci b a) +
    (1 / 4 : ℚ) * T.scalarCurvature ^ 3 := by
  have hexp := lovelock_five_index_expansion T
  have hzero : (∑ v : Fin 5 → ι, ∑ σ : Equiv.Perm (Fin 5),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        (T.val (v 0) (v 1) (v (σ 0)) (v (σ 1)) *
          T.val (v 2) (v 3) (v (σ 2)) (v (σ 3)) *
          T.ricci (v 4) (v (σ 4)))) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    exact antisymmetrization_eq_zero_of_lt (by omega : Fintype.card ι < 5)
      (fun w ↦ T.val (v 0) (v 1) (w 0) (w 1) * T.val (v 2) (v 3) (w 2) (w 3) * T.ricci (v 4) (w 4))
      v
  rw [hzero] at hexp
  linarith

end Extensions

end Papers.arxiv_2208_11946
