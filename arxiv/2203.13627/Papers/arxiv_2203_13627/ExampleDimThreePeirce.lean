module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Militaru, "On the structure and
   classification of Bernstein algebras", arXiv:2203.13627 (v3),
   https://arxiv.org/abs/2203.13627, DOI: https://doi.org/10.1142/s0219498825501774. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13627.ExampleDimThree
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Peirce Decomposition Types for the Three-Dimensional Non-Abelian 4-Algebra Example

This module formalizes Remark 2.15 from G. Militaru, *On the structure and classification of
Bernstein algebras* (`arXiv:2203.13627v3`):

* General Peirce subspaces `peirceU e = {x | 2 • (e * x) = x}` and `peirceV e = {x | e * x = 0}`
  in a commutative non-associative `k`-algebra, together with their containment in `baricKer ω`
  when `ω e = 1`.
* Verification that the three representative semidirect product Bernstein algebras
  `SemidirectBernstein k (ExDimThreeAlg k) (exDimThreeRepOp k i)` have rank and finrank `4`.
* Explicit computation of the Peirce subspaces `U_f` and `V_f` for `omega1` (Peirce type `(3, 1)`,
  with `U_f = span {e₁, e₃}` and `V_f = span {e₂}`) and `omega2` (Peirce type `(2, 2)`, with
  `U_f = span {e₁}` and `V_f = span {e₂, e₃}`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_13627

open NonAssocRing

/-! ### General Peirce Subspaces -/

section PeirceDecomposition

variable {k A : Type*} [Field k] [NonUnitalNonAssocCommRing A] [Module k A] [SMulCommClass k A A]

/-- The `1/2`-eigenspace (Peirce subspace) `U_e = {x ∈ A | 2 • (e * x) = x}` associated to an
element `e : A`. -/
def peirceU (e : A) : Submodule k A where
  carrier := {x : A | (2 : k) • (e * x) = x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (2 : k) • (e * (x + y)) = x + y
    change (2 : k) • (e * x) = x at hx
    change (2 : k) • (e * y) = y at hy
    rw [mul_add, smul_add, hx, hy]
  smul_mem' c {x} hx := by
    change (2 : k) • (e * (c • x)) = c • x
    change (2 : k) • (e * x) = x at hx
    rw [mul_smul_comm, smul_comm (2 : k) c, hx]

/-- Membership criterion for the Peirce subspace `peirceU e`. -/
@[simp]
theorem mem_peirceU {e x : A} :
    x ∈ (peirceU e : Submodule k A) ↔ (2 : k) • (e * x) = x :=
  Iff.rfl

/-- The `0`-eigenspace (Peirce subspace) `V_e = {x ∈ A | e * x = 0}` associated to an element
`e : A`. -/
def peirceV (e : A) : Submodule k A where
  carrier := {x : A | e * x = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change e * (x + y) = 0
    change e * x = 0 at hx
    change e * y = 0 at hy
    rw [mul_add, hx, hy, add_zero]
  smul_mem' c {x} hx := by
    change e * (c • x) = 0
    change e * x = 0 at hx
    rw [mul_smul_comm, hx, smul_zero]

/-- Membership criterion for the Peirce subspace `peirceV e`. -/
@[simp]
theorem mem_peirceV {e x : A} :
    x ∈ (peirceV e : Submodule k A) ↔ e * x = 0 :=
  Iff.rfl

/-- Any element of `peirceU e` lies in `baricKer ω` whenever `ω e = 1`. -/
theorem peirceU_subset_baricKer {e : A} {ω : A →ₙₐ[k] k}
    (hωe : ω e = 1) {x : A} (hx : x ∈ (peirceU e : Submodule k A)) :
    x ∈ baricKer ω := by
  rw [mem_baricKer]
  rw [mem_peirceU] at hx
  have hωx := congrArg ω hx
  rw [map_smul, map_mul, hωe, one_mul, smul_eq_mul] at hωx
  linear_combination hωx

/-- Any element of `peirceV e` lies in `baricKer ω` whenever `ω e = 1`. -/
theorem peirceV_subset_baricKer {e : A} {ω : A →ₙₐ[k] k}
    (hωe : ω e = 1) {x : A} (hx : x ∈ (peirceV e : Submodule k A)) :
    x ∈ baricKer ω := by
  rw [mem_baricKer]
  rw [mem_peirceV] at hx
  have hωx := congrArg ω hx
  rw [map_mul, hωe, one_mul, map_zero] at hωx
  exact hωx

end PeirceDecomposition

/-! ### Dimension and Peirce Types for Remark 2.15 -/

section ExDimThreePeirce

universe u

variable {k : Type u} [Field k]

/-- Each of the three representative 4-dimensional Bernstein algebras
`SemidirectBernstein k (ExDimThreeAlg k) (exDimThreeRepOp k i)` has `k`-rank `4`. -/
theorem rank_semidirect_exDimThree (i : Fin 3) :
    Module.rank k (SemidirectBernstein k (ExDimThreeAlg k) (exDimThreeRepOp k i)) = 4 := by
  rw [rank_semidirectBernstein, ExDimThreeAlg.rank_eq_three]
  rw [← Nat.cast_one, ← Nat.cast_ofNat (n := 3), ← Nat.cast_add]
  rfl

/-- Each of the three representative 4-dimensional Bernstein algebras
`SemidirectBernstein k (ExDimThreeAlg k) (exDimThreeRepOp k i)` has `k`-dimension `4`. -/
theorem finrank_semidirect_exDimThree (i : Fin 3) :
    Module.finrank k (SemidirectBernstein k (ExDimThreeAlg k) (exDimThreeRepOp k i)) = 4 :=
  Module.finrank_eq_of_rank_eq (by simpa using rank_semidirect_exDimThree (k := k) i)

private theorem mem_peirceU_distinguishedElem_iff [NeZero (2 : k)]
    (Ω : Module.End k (ExDimThreeAlg k)) (p : SemidirectBernstein k (ExDimThreeAlg k) Ω) :
    p ∈ (peirceU (SemidirectBernstein.distinguishedElem Ω) :
      Submodule k (SemidirectBernstein k (ExDimThreeAlg k) Ω)) ↔
      Ω p.fst = p.fst ∧ p.snd = 0 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  rw [mem_peirceU]
  constructor
  · intro hp
    have hfst := congrArg SemidirectBernstein.fst hp
    have hsnd := congrArg SemidirectBernstein.snd hp
    simp only [SemidirectBernstein.fst_smul, SemidirectBernstein.fst_mul,
      SemidirectBernstein.fst_distinguishedElem, SemidirectBernstein.snd_distinguishedElem,
      zero_mul, map_zero, smul_zero, add_zero, one_smul, zero_add, smul_smul,
      mul_inv_cancel₀ h2] at hfst
    simp only [SemidirectBernstein.snd_smul, SemidirectBernstein.snd_mul,
      SemidirectBernstein.snd_distinguishedElem, one_mul] at hsnd
    exact ⟨hfst, by linear_combination hsnd⟩
  · rintro ⟨hfst, hsnd⟩
    apply SemidirectBernstein.ext
    · simp only [SemidirectBernstein.fst_smul, SemidirectBernstein.fst_mul,
        SemidirectBernstein.fst_distinguishedElem, SemidirectBernstein.snd_distinguishedElem,
        zero_mul, map_zero, smul_zero, add_zero, one_smul, zero_add, smul_smul,
        mul_inv_cancel₀ h2]
      exact hfst
    · simp only [SemidirectBernstein.snd_smul, SemidirectBernstein.snd_mul,
        SemidirectBernstein.snd_distinguishedElem, hsnd, mul_zero]

private theorem mem_peirceV_distinguishedElem_iff [NeZero (2 : k)]
    (Ω : Module.End k (ExDimThreeAlg k)) (p : SemidirectBernstein k (ExDimThreeAlg k) Ω) :
    p ∈ (peirceV (SemidirectBernstein.distinguishedElem Ω) :
      Submodule k (SemidirectBernstein k (ExDimThreeAlg k) Ω)) ↔
      Ω p.fst = 0 ∧ p.snd = 0 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  rw [mem_peirceV]
  constructor
  · intro hp
    have hfst := congrArg SemidirectBernstein.fst hp
    have hsnd := congrArg SemidirectBernstein.snd hp
    simp only [SemidirectBernstein.fst_mul, SemidirectBernstein.fst_distinguishedElem,
      SemidirectBernstein.snd_distinguishedElem, zero_mul, map_zero, smul_zero, add_zero,
      one_smul, zero_add, SemidirectBernstein.fst_zero] at hfst
    simp only [SemidirectBernstein.snd_mul, SemidirectBernstein.snd_distinguishedElem,
      one_mul, SemidirectBernstein.snd_zero] at hsnd
    refine ⟨?_, hsnd⟩
    calc
      Ω p.fst = (1 : k) • Ω p.fst := (one_smul k _).symm
      _ = ((2 : k) * (2 : k)⁻¹) • Ω p.fst := by rw [mul_inv_cancel₀ h2]
      _ = (2 : k) • ((2 : k)⁻¹ • Ω p.fst) := mul_smul _ _ _
      _ = 0 := by rw [hfst, smul_zero]
  · rintro ⟨hfst, hsnd⟩
    apply SemidirectBernstein.ext
    · simp only [SemidirectBernstein.fst_mul, SemidirectBernstein.fst_distinguishedElem,
        SemidirectBernstein.snd_distinguishedElem, zero_mul, map_zero, smul_zero, add_zero,
        SemidirectBernstein.fst_zero, hfst]
    · simp only [SemidirectBernstein.snd_mul, SemidirectBernstein.snd_distinguishedElem,
        one_mul, SemidirectBernstein.snd_zero, hsnd]

private theorem finrank_span_single_basis (Ω : Module.End k (ExDimThreeAlg k)) (i : Fin 3) :
    Module.finrank k (Submodule.span k
      {SemidirectBernstein.basisElem Ω (ExDimThreeAlg.basis i)}) = 1 := by
  let B := SemidirectBernstein.basis Ω (ExDimThreeAlg.basis (k := k))
  let g : Fin 1 → Option (Fin 3) := fun _ => some i
  have hg : Function.Injective g := fun a b _ => Subsingleton.elim a b
  have hrange :
      Set.range (B ∘ g) = {SemidirectBernstein.basisElem Ω (ExDimThreeAlg.basis i)} := by
    ext x
    simp [g, B, eq_comm]
  rw [← hrange, finrank_span_eq_card (B.linearIndependent.comp g hg), Fintype.card_fin]

private theorem finrank_span_pair_basis (Ω : Module.End k (ExDimThreeAlg k))
    {i j : Fin 3} (hij : i ≠ j) :
    Module.finrank k (Submodule.span k
      {SemidirectBernstein.basisElem Ω (ExDimThreeAlg.basis i),
       SemidirectBernstein.basisElem Ω (ExDimThreeAlg.basis j)}) = 2 := by
  let B := SemidirectBernstein.basis Ω (ExDimThreeAlg.basis (k := k))
  let g : Fin 2 → Option (Fin 3) := fun t => if t = 0 then some i else some j
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [g]
  have hrange :
      Set.range (B ∘ g) =
        {SemidirectBernstein.basisElem Ω (ExDimThreeAlg.basis i),
         SemidirectBernstein.basisElem Ω (ExDimThreeAlg.basis j)} := by
    ext x
    simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      fin_cases t <;> [left; right] <;> simp [g, B]
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [g, B]⟩
      · exact ⟨1, by simp [g, B]⟩
  rw [← hrange, finrank_span_eq_card (B.linearIndependent.comp g hg), Fintype.card_fin]

/-- In `SemidirectBernstein k (ExDimThreeAlg k) omega1`, the Peirce `1/2`-subspace `U_f` equals
`span {e₁, e₃}`. -/
theorem peirceU_semidirect_omega1 [NeZero (2 : k)] :
    peirceU (SemidirectBernstein.distinguishedElem (omega1 (k := k))) =
      Submodule.span k
        {SemidirectBernstein.basisElem (omega1 (k := k)) ExDimThreeAlg.e1,
         SemidirectBernstein.basisElem (omega1 (k := k)) ExDimThreeAlg.e3} := by
  refine le_antisymm ?_ ?_
  · intro p hp
    obtain ⟨hfst, hsnd⟩ := (mem_peirceU_distinguishedElem_iff (omega1 (k := k)) p).mp hp
    have hc1 : p.fst.c1 = 0 := by simpa using (congrArg ExDimThreeAlg.c1 hfst).symm
    have hp_eq : p =
        p.fst.c0 • SemidirectBernstein.basisElem (omega1 (k := k)) ExDimThreeAlg.e1 +
          p.fst.c2 • SemidirectBernstein.basisElem (omega1 (k := k)) ExDimThreeAlg.e3 := by
      ext <;> simp [hc1, hsnd]
    rw [hp_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro p (rfl | rfl) <;>
      rw [SetLike.mem_coe, mem_peirceU_distinguishedElem_iff] <;>
      refine ⟨by ext <;> simp, by simp⟩

/-- In `SemidirectBernstein k (ExDimThreeAlg k) omega1`, the Peirce `0`-subspace `V_f` equals
`span {e₂}`. -/
theorem peirceV_semidirect_omega1 [NeZero (2 : k)] :
    peirceV (SemidirectBernstein.distinguishedElem (omega1 (k := k))) =
      Submodule.span k {SemidirectBernstein.basisElem (omega1 (k := k)) ExDimThreeAlg.e2} := by
  refine le_antisymm ?_ ?_
  · intro p hp
    obtain ⟨hfst, hsnd⟩ := (mem_peirceV_distinguishedElem_iff (omega1 (k := k)) p).mp hp
    have hc0 : p.fst.c0 = 0 := by simpa using congrArg ExDimThreeAlg.c0 hfst
    have hc2 : p.fst.c2 = 0 := by simpa using congrArg ExDimThreeAlg.c2 hfst
    have hp_eq : p =
        p.fst.c1 • SemidirectBernstein.basisElem (omega1 (k := k)) ExDimThreeAlg.e2 := by
      ext <;> simp [hc0, hc2, hsnd]
    rw [hp_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le]
    rintro p rfl
    rw [SetLike.mem_coe, mem_peirceV_distinguishedElem_iff]
    refine ⟨by ext <;> simp, by simp⟩

/-- The 4-dimensional Bernstein algebra `SemidirectBernstein k (ExDimThreeAlg k) omega1` has
Peirce type `(3, 1)` (Remark 2.15). -/
theorem peirceType_semidirect_omega1 [NeZero (2 : k)] :
    1 + Module.finrank k
        (peirceU (k := k) (SemidirectBernstein.distinguishedElem (omega1 (k := k)))) = 3 ∧
      Module.finrank k
        (peirceV (k := k) (SemidirectBernstein.distinguishedElem (omega1 (k := k)))) = 1 := by
  rw [peirceU_semidirect_omega1, peirceV_semidirect_omega1]
  rw [← ExDimThreeAlg.basis_zero (k := k), ← ExDimThreeAlg.basis_one (k := k),
    ← ExDimThreeAlg.basis_two (k := k)]
  rw [finrank_span_pair_basis (omega1 (k := k)) (by decide : (0 : Fin 3) ≠ 2),
    finrank_span_single_basis (omega1 (k := k)) 1]
  exact ⟨rfl, rfl⟩

/-- In `SemidirectBernstein k (ExDimThreeAlg k) omega2`, the Peirce `1/2`-subspace `U_f` equals
`span {e₁}`. -/
theorem peirceU_semidirect_omega2 [NeZero (2 : k)] :
    peirceU (SemidirectBernstein.distinguishedElem (omega2 (k := k))) =
      Submodule.span k {SemidirectBernstein.basisElem (omega2 (k := k)) ExDimThreeAlg.e1} := by
  refine le_antisymm ?_ ?_
  · intro p hp
    obtain ⟨hfst, hsnd⟩ := (mem_peirceU_distinguishedElem_iff (omega2 (k := k)) p).mp hp
    have hc1 : p.fst.c1 = 0 := by simpa using (congrArg ExDimThreeAlg.c1 hfst).symm
    have hc2 : p.fst.c2 = 0 := by simpa using (congrArg ExDimThreeAlg.c2 hfst).symm
    have hp_eq : p =
        p.fst.c0 • SemidirectBernstein.basisElem (omega2 (k := k)) ExDimThreeAlg.e1 := by
      ext <;> simp [hc1, hc2, hsnd]
    rw [hp_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le]
    rintro p rfl
    rw [SetLike.mem_coe, mem_peirceU_distinguishedElem_iff]
    refine ⟨by ext <;> simp, by simp⟩

/-- In `SemidirectBernstein k (ExDimThreeAlg k) omega2`, the Peirce `0`-subspace `V_f` equals
`span {e₂, e₃}`. -/
theorem peirceV_semidirect_omega2 [NeZero (2 : k)] :
    peirceV (SemidirectBernstein.distinguishedElem (omega2 (k := k))) =
      Submodule.span k
        {SemidirectBernstein.basisElem (omega2 (k := k)) ExDimThreeAlg.e2,
         SemidirectBernstein.basisElem (omega2 (k := k)) ExDimThreeAlg.e3} := by
  refine le_antisymm ?_ ?_
  · intro p hp
    obtain ⟨hfst, hsnd⟩ := (mem_peirceV_distinguishedElem_iff (omega2 (k := k)) p).mp hp
    have hc0 : p.fst.c0 = 0 := by simpa using congrArg ExDimThreeAlg.c0 hfst
    have hp_eq : p =
        p.fst.c1 • SemidirectBernstein.basisElem (omega2 (k := k)) ExDimThreeAlg.e2 +
          p.fst.c2 • SemidirectBernstein.basisElem (omega2 (k := k)) ExDimThreeAlg.e3 := by
      ext <;> simp [hc0, hsnd]
    rw [hp_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro p (rfl | rfl) <;>
      rw [SetLike.mem_coe, mem_peirceV_distinguishedElem_iff] <;>
      refine ⟨by ext <;> simp, by simp⟩

/-- The 4-dimensional Bernstein algebra `SemidirectBernstein k (ExDimThreeAlg k) omega2` has
Peirce type `(2, 2)` (Remark 2.15). -/
theorem peirceType_semidirect_omega2 [NeZero (2 : k)] :
    1 + Module.finrank k
        (peirceU (k := k) (SemidirectBernstein.distinguishedElem (omega2 (k := k)))) = 2 ∧
      Module.finrank k
        (peirceV (k := k) (SemidirectBernstein.distinguishedElem (omega2 (k := k)))) = 2 := by
  rw [peirceU_semidirect_omega2, peirceV_semidirect_omega2]
  rw [← ExDimThreeAlg.basis_zero (k := k), ← ExDimThreeAlg.basis_one (k := k),
    ← ExDimThreeAlg.basis_two (k := k)]
  rw [finrank_span_single_basis (omega2 (k := k)) 0,
    finrank_span_pair_basis (omega2 (k := k)) (by decide : (1 : Fin 3) ≠ 2)]
  exact ⟨rfl, rfl⟩

end ExDimThreePeirce

end Papers.arxiv_2203_13627
