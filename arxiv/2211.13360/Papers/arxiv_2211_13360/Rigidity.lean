module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Lopes, Manpreet Singh, "Constructing
   an infinite family of quandles from a quandle", arXiv:2211.13360,
   https://arxiv.org/abs/2211.13360. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13360.Classification
public import Papers.arxiv_2211_13360.InfFamilyPGL2

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarUnipotent

/-!
# Rigidity, Dihedral Embeddings, and Infinite-Type Conjectures for $\mathrm{GL}(2, \mathbb{C})$

Formalization of the second half of Section 6 and Section 7 of Pedro Lopes and Manpreet Singh,
*Constructing an infinite family of quandles from a quandle*, `arXiv:2211.13360`
(`document.tex`, lines 1365–1933), proved under standard Lean
axioms.

We construct non-commuting two-step stabilizer pairs in diagonalizable classes $M_{\mu_1, \mu_2}$
for $\mu_1 \ne \pm\mu_2$, prove the complete dichotomy for embedding the dihedral quandle
`Quandle.Dihedral 3` ($R_3$) into conjugacy-class subquandles of $\mathrm{GL}(2, \mathbb{C})$
(absent from $M_{\mu_1, \mu_2}$ for $\mu_1 \ne \pm\mu_2$ and from all $M_\mu$, present in every
$M_{\mu, -\mu}$), and record the infinite-type specializations of
`Quandle.InfiniteTypeIterNonIsoConjecture` to $M_{\mu_1, \mu_2}$, $M_\mu$,
$\mathrm{GL}(2, \mathbb{C})$, and $\mathrm{PGL}(2, \mathbb{C})$.

## Main declarations

- `exists_noncomm_pair_diagClass`, `exists_noncomm_pair_diagClass_of_ne_sq`: non-commuting pairs
  $A, B \in M_{\mu_1, \mu_2}$ ($\mu_1 \ne \pm\mu_2$) whose sequential action fixes
  `TauCeti.diagGL ![μ₁, μ₂]`.
- `not_exists_injective_dihedral_three_diagClass`,
  `not_exists_subquandle_equiv_dihedral_three_diagClass`,
  `not_exists_injective_dihedral_three_jordanClass`,
  `not_exists_subquandle_equiv_dihedral_three_jordanClass`: non-existence of `Quandle.Dihedral 3`
  embeddings into $M_{\mu_1, \mu_2}$ ($\mu_1 \ne \pm\mu_2$) and $M_\mu$.
- `dihedralThreeHom`, `injective_dihedralThreeHom`,
  `exists_injective_dihedral_three_diagClass_neg`,
  `exists_subquandle_equiv_dihedral_three_diagClass_neg`: explicit embedding of
  `Quandle.Dihedral 3` into every $M_{\mu, -\mu}$.
- `type_jordanClass_eq_top`, `type_conjN_gl2_eq_top`, `type_conjN_pgl2_eq_top`,
  `infiniteTypeIterNonIsoConjecture_diagClass`, `infiniteTypeIterNonIsoConjecture_jordanClass`,
  `infiniteTypeIterNonIsoConjecture_gl2`, `infiniteTypeIterNonIsoConjecture_pgl2`: infinite-type
  computations and conditional specializations of `Quandle.InfiniteTypeIterNonIsoConjecture`.

## Source correspondence

`document.tex`, Sections 6–7 (lines 1365–1933):
-  (`L1366–1465`): `exists_noncomm_pair_diagClass_of_ne_sq`.
-  (`L1467–1484`): `exists_noncomm_pair_diagClass`.
-  (`L1486–1731`): `not_exists_injective_dihedral_three_diagClass`,
  `not_exists_subquandle_equiv_dihedral_three_diagClass`,
  `not_exists_injective_dihedral_three_jordanClass`,
  `not_exists_subquandle_equiv_dihedral_three_jordanClass`.
-  (`L1734–1905`): `dihedralThreeHom`, `injective_dihedralThreeHom`,
  `exists_injective_dihedral_three_diagClass_neg`,
  `exists_subquandle_equiv_dihedral_three_diagClass_neg`.
-  Conjecture 7.1 (`L1910–1912`): `type_jordanClass_eq_top`,
  `type_conjN_gl2_eq_top`, `type_conjN_pgl2_eq_top`, `infiniteTypeIterNonIsoConjecture_diagClass`,
  `infiniteTypeIterNonIsoConjecture_jordanClass`, `infiniteTypeIterNonIsoConjecture_gl2`,
  `infiniteTypeIterNonIsoConjecture_pgl2`.

## Formalization notes

- Formalization note on  (`L1366–1465`): line 1462 of the
  proof deduces $fg \neq 0$ using $\lambda_1 \neq 1$, which is omitted from the lemma's hypothesis
  list at line 1367; the statement at line 1367 holds unconditionally as written, since the
  $\lambda_1 = 1$ case reduces to the $\lambda_1 \neq 1$ formula via scalar rescaling.
-/

public section

open scoped Quandles MatrixGroups

namespace Papers.arxiv_2211_13360

/-! ### Internal Commutation Helpers -/

section Helpers

private lemma conj_inv_eq_self_iff_commute {G : Type*} [Group G] {a b : G} :
    a⁻¹ * b * a = b ↔ Commute a b := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.eq.symm⟩

private lemma commute_conj {G : Type*} [Group G] (P : G) {a b : G} (h : Commute a b) :
    Commute (P * a * P⁻¹) (P * b * P⁻¹) := by
  change (P * a * P⁻¹) * (P * b * P⁻¹) = (P * b * P⁻¹) * (P * a * P⁻¹)
  calc
    (P * a * P⁻¹) * (P * b * P⁻¹) = P * (a * b) * P⁻¹ := by group
    _ = P * (b * a) * P⁻¹ := by rw [h.eq]
    _ = (P * b * P⁻¹) * (P * a * P⁻¹) := by group

private lemma commute_of_commute_conj {G : Type*} [Group G] (P : G) {a b : G}
    (h : Commute (P * a * P⁻¹) (P * b * P⁻¹)) : Commute a b := by
  have hc := commute_conj P⁻¹ h
  simpa [mul_assoc] using hc

private lemma subrack_act_eq_right_iff_commute {G : Type*} [Group G]
    {S : Subquandle (Quandle.ConjN (-1) G)} {x y : S} :
    x ◃ y = y ↔ Commute x.1.val y.1.val := by
  rw [Subtype.ext_iff, Subrack.coe_act, Quandle.ConjN.ext_iff, conjNNegOne_act_val,
    conj_inv_eq_self_iff_commute]

private lemma scalar_mul_diagGL_pair (k a b : ℂˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) k * TauCeti.diagGL ![a, b] =
      TauCeti.diagGL ![k * a, k * b] := by
  rw [← TauCeti.diagGL_const, ← map_mul]
  congr 1
  ext i
  fin_cases i <;> rfl

private lemma scalar_mul_mem_diagClass {μ₁ μ₂ : ℂˣ} (k : ℂˣ)
    {x : Quandle.ConjN (-1) (GL (Fin 2) ℂ)} (hx : x ∈ diagClass μ₁ μ₂) :
    Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) k * x.val) ∈
      diagClass (k * μ₁) (k * μ₂) := by
  rw [← diagClassScaleEquiv_apply μ₁ μ₂ k ⟨x, hx⟩]
  exact (diagClassScaleEquiv μ₁ μ₂ k ⟨x, hx⟩).2

end Helpers

/-! ### Non-Commuting Two-Step Stabilizer Pairs -/

section NonCommPairs

private lemma exists_noncomm_pair_diagClass_aux {μ₁ μ₂ : ℂˣ}
    (h₁₂ : μ₁ ≠ μ₂) (hneg : μ₁ ≠ -μ₂) (h₁ : μ₁ ≠ 1)
    (h₂_one : μ₂ ≠ 1) (h₂_neg : μ₂ ≠ -1) (hsq : μ₁ ≠ μ₂ ^ 2) :
    ∃ A ∈ diagClass μ₁ μ₂, ∃ B ∈ diagClass μ₁ μ₂,
      A.val * B.val ≠ B.val * A.val ∧
        B ◃ A ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]) =
          Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]) := by
  have hz_denom : (1 : ℂ) + (μ₂ : ℂ) ≠ 0 := fun h0 ↦
    h₂_neg (Units.ext (by simpa [Units.val_neg] using eq_neg_of_add_eq_zero_right h0))
  have hz₂ : (μ₂ : ℂ) ≠ 0 := μ₂.ne_zero
  let a : ℂ := ((μ₁ : ℂ) + (μ₂ : ℂ)) * (μ₂ : ℂ) / (1 + (μ₂ : ℂ))
  let d : ℂ := ((μ₁ : ℂ) + (μ₂ : ℂ)) / (1 + (μ₂ : ℂ))
  let f : ℂ := (μ₂ : ℂ) * ((μ₁ : ℂ) - 1) * ((μ₁ : ℂ) - (μ₂ : ℂ) ^ 2) / (1 + (μ₂ : ℂ)) ^ 2
  let MA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![a, -f * (μ₂ : ℂ)], ![-(1 : ℂ) / (μ₂ : ℂ), d]]
  let MB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![a, f], ![1, d]]
  have htrA : MA.trace = (μ₁ : ℂ) + (μ₂ : ℂ) := by
    simp only [MA, Matrix.trace_fin_two_of, a, d]; field_simp; ring
  have htrB : MB.trace = (μ₁ : ℂ) + (μ₂ : ℂ) := by
    simp only [MB, Matrix.trace_fin_two_of, a, d]; field_simp; ring
  have hdetA : MA.det = (μ₁ : ℂ) * (μ₂ : ℂ) := by
    simp only [MA, Matrix.det_fin_two_of, a, d, f]; field_simp; ring
  have hdetB : MB.det = (μ₁ : ℂ) * (μ₂ : ℂ) := by
    simp only [MB, Matrix.det_fin_two_of, a, d, f]; field_simp; ring
  have hdet_ne : (μ₁ : ℂ) * (μ₂ : ℂ) ≠ 0 := mul_ne_zero μ₁.ne_zero μ₂.ne_zero
  let gA : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero MA (hdetA.symm ▸ hdet_ne)
  let gB : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero MB (hdetB.symm ▸ hdet_ne)
  refine ⟨Quandle.ConjN.ofVal gA,
    mem_diagClass_iff.mpr (TauCeti.isConj_diagGL_of_trace_of_det h₁₂ htrA hdetA),
    Quandle.ConjN.ofVal gB,
    mem_diagClass_iff.mpr (TauCeti.isConj_diagGL_of_trace_of_det h₁₂ htrB hdetB), ?_, ?_⟩
  · intro hcomm
    have hmat : MA * MB = MB * MA := by
      simpa [Units.val_mul, gA, gB] using congrArg Units.val hcomm
    have h01 := congrFun₂ hmat 0 1
    simp only [MA, MB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
    have hlhs : a * f + (-f * (μ₂ : ℂ)) * d = 0 := by dsimp [a, d]; field_simp; ring
    have hrhs_eq : a * (-f * (μ₂ : ℂ)) + f * d =
        (μ₂ : ℂ) * ((μ₁ : ℂ) - 1) * ((μ₁ : ℂ) - (μ₂ : ℂ) ^ 2) *
          ((μ₁ : ℂ) + (μ₂ : ℂ)) * (1 - (μ₂ : ℂ)) / (1 + (μ₂ : ℂ)) ^ 2 := by
      dsimp [a, d, f]; field_simp; ring
    rw [hlhs, hrhs_eq] at h01
    have hnum_ne : (μ₂ : ℂ) * ((μ₁ : ℂ) - 1) * ((μ₁ : ℂ) - (μ₂ : ℂ) ^ 2) *
        ((μ₁ : ℂ) + (μ₂ : ℂ)) * (1 - (μ₂ : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz₂
        (sub_ne_zero.mpr fun h ↦ h₁ (Units.ext h)))
        (sub_ne_zero.mpr fun h ↦ hsq (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h))))
        (fun hs ↦ hneg (Units.ext (by simpa [Units.val_neg] using eq_neg_of_add_eq_zero_left hs))))
        (sub_ne_zero.mpr fun h ↦ h₂_one (Units.ext h.symm))
    exact div_ne_zero hnum_ne (pow_ne_zero 2 hz_denom) h01.symm
  · apply Quandle.ConjN.ext
    rw [conjNNegOne_act_val, conjNNegOne_act_val]
    have hab_diag : (gA * gB : GL (Fin 2) ℂ) ∈ TauCeti.diagonalTorus ℂ 2 := by
      rw [TauCeti.mem_diagonalTorus_iff]
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change (MA * MB) 0 1 = 0
        simp only [MA, MB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, a, d]
        field_simp; ring
      · change (MA * MB) 1 0 = 0
        simp only [MA, MB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, a, d]
        field_simp; ring
      · exact absurd rfl hij
    have hc : Commute (gA * gB) (TauCeti.diagGL ![μ₁, μ₂]) :=
      setLike_mul_comm hab_diag (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩)
    dsimp
    calc
      gB⁻¹ * (gA⁻¹ * TauCeti.diagGL ![μ₁, μ₂] * gA) * gB =
          (gA * gB)⁻¹ * ((gA * gB) * TauCeti.diagGL ![μ₁, μ₂]) := by rw [hc.eq]; group
      _ = TauCeti.diagGL ![μ₁, μ₂] := inv_mul_cancel_left _ _

/-- For any `μ₁, μ₂ : ℂˣ` with `μ₁ ≠ μ₂` and `μ₁ ≠ -μ₂`, there exist non-commuting elements
`A, B ∈ diagClass μ₁ μ₂` such that acting sequentially by `A` and `B` fixes
`TauCeti.diagGL ![μ₁, μ₂]`. -/
theorem exists_noncomm_pair_diagClass {μ₁ μ₂ : ℂˣ} (h₁₂ : μ₁ ≠ μ₂) (hneg : μ₁ ≠ -μ₂) :
    ∃ A ∈ diagClass μ₁ μ₂, ∃ B ∈ diagClass μ₁ μ₂,
      A.val * B.val ≠ B.val * A.val ∧
        B ◃ A ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]) =
          Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]) := by
  classical
  let _ : Infinite ℂˣ :=
    Infinite.of_injective
      (fun n : ℕ ↦ Units.mk0 ((n : ℂ) + 1) (by exact_mod_cast Nat.succ_ne_zero n))
      (fun _ _ h ↦ Nat.cast_injective (add_right_cancel (congrArg Units.val h)))
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({μ₁⁻¹, μ₂⁻¹, -μ₂⁻¹, μ₁ * (μ₂ ^ 2)⁻¹} : Finset ℂˣ)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  obtain ⟨hk₁, hk₂, hk₃, hk₄⟩ := hk
  have hμ_sq : k * μ₁ ≠ (k * μ₂) ^ 2 := fun h ↦ hk₄ <| by
    have hk_eq : μ₁ = k * μ₂ ^ 2 := mul_left_cancel (a := k)
      (h.trans (by rw [mul_pow, sq]; group))
    rw [hk_eq, mul_inv_cancel_right]
  obtain ⟨A', hA', B', hB', hne', hact'⟩ := exists_noncomm_pair_diagClass_aux
    (fun h ↦ h₁₂ (mul_left_cancel h))
    (fun h ↦ hneg (mul_left_cancel (by rwa [← mul_neg] at h)))
    (fun h ↦ hk₁ (eq_inv_of_mul_eq_one_left h))
    (fun h ↦ hk₂ (eq_inv_of_mul_eq_one_left h))
    (fun h ↦ hk₃ (mul_right_cancel (b := μ₂) (by rw [neg_mul, inv_mul_cancel, h])))
    hμ_sq
  let sInv := Matrix.GeneralLinearGroup.scalar (Fin 2) k⁻¹
  let A : Quandle.ConjN (-1) (GL (Fin 2) ℂ) := Quandle.ConjN.ofVal (sInv * A'.val)
  let B : Quandle.ConjN (-1) (GL (Fin 2) ℂ) := Quandle.ConjN.ofVal (sInv * B'.val)
  have hA : A ∈ diagClass μ₁ μ₂ := by
    have h := scalar_mul_mem_diagClass k⁻¹ hA'
    rwa [inv_mul_cancel_left, inv_mul_cancel_left] at h
  have hB : B ∈ diagClass μ₁ μ₂ := by
    have h := scalar_mul_mem_diagClass k⁻¹ hB'
    rwa [inv_mul_cancel_left, inv_mul_cancel_left] at h
  refine ⟨A, hA, B, hB, fun hcomm ↦ hne' ?_, ?_⟩
  · have hcA : sInv * A'.val = A'.val * sInv :=
      Matrix.GeneralLinearGroup.scalar_commute k⁻¹ A'.val
    have hcB : sInv * B'.val = B'.val * sInv :=
      Matrix.GeneralLinearGroup.scalar_commute k⁻¹ B'.val
    refine mul_left_cancel (a := sInv * sInv) ?_
    calc
      (sInv * sInv) * (A'.val * B'.val) = sInv * (sInv * A'.val) * B'.val := by group
      _ = sInv * (A'.val * sInv) * B'.val := by rw [hcA]
      _ = (sInv * A'.val) * (sInv * B'.val) := by group
      _ = (sInv * B'.val) * (sInv * A'.val) := hcomm
      _ = sInv * (B'.val * sInv) * A'.val := by group
      _ = sInv * (sInv * B'.val) * A'.val := by rw [← hcB]
      _ = (sInv * sInv) * (B'.val * A'.val) := by group
  · let e := diagClassScaleEquiv (k * μ₁) (k * μ₂) k⁻¹
    let D' : diagClass (k * μ₁) (k * μ₂) :=
      ⟨Quandle.ConjN.ofVal (TauCeti.diagGL ![k * μ₁, k * μ₂]), mem_diagClass_self _ _⟩
    have him := congrArg (fun z ↦ (e z).1)
      (Subtype.ext hact' : (⟨B', hB'⟩ : diagClass (k * μ₁) (k * μ₂)) ◃ ⟨A', hA'⟩ ◃ D' = D')
    rw [e.map_act, e.map_act] at him
    have heA : (e ⟨A', hA'⟩).1 = A := diagClassScaleEquiv_apply _ _ _ _
    have heB : (e ⟨B', hB'⟩).1 = B := diagClassScaleEquiv_apply _ _ _ _
    have heD : (e D').1 = Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]) :=
      Quandle.ConjN.ext <| by
        rw [diagClassScaleEquiv_apply, Quandle.ConjN.val_ofVal, Quandle.ConjN.val_ofVal,
          scalar_mul_diagGL_pair, inv_mul_cancel_left, inv_mul_cancel_left]
    simpa only [Subrack.coe_act, heA, heB, heD] using him

/-- Under `μ₁ ≠ μ₂`, `μ₂ ≠ 1`, `μ₂ ≠ -1`, `μ₁ ≠ -μ₂`, and `μ₁ ≠ μ₂ ^ 2`, there exist non-commuting
elements `A, B ∈ diagClass μ₁ μ₂` whose sequential action fixes `TauCeti.diagGL ![μ₁, μ₂]`. -/
theorem exists_noncomm_pair_diagClass_of_ne_sq {μ₁ μ₂ : ℂˣ}
    (h₁₂ : μ₁ ≠ μ₂) (h₂_one : μ₂ ≠ 1) (h₂_neg : μ₂ ≠ -1)
    (hneg : μ₁ ≠ -μ₂) (hsq : μ₁ ≠ μ₂ ^ 2) :
    ∃ A ∈ diagClass μ₁ μ₂, ∃ B ∈ diagClass μ₁ μ₂,
      A.val * B.val ≠ B.val * A.val ∧
        B ◃ A ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]) =
          Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]) := by
  by_cases h₁ : μ₁ = 1
  · exact exists_noncomm_pair_diagClass h₁₂ hneg
  · exact exists_noncomm_pair_diagClass_aux h₁₂ hneg h₁ h₂_one h₂_neg hsq

end NonCommPairs

/-! ### Dihedral $R_3$ Embedding Dichotomy -/

section DihedralDichotomy

private lemma exists_subquandle_equiv_iff_exists_injective {Q₁ Q₂ : Type*}
    [Quandle Q₁] [Quandle Q₂] :
    (∃ S : Subquandle Q₂, Nonempty (Q₁ ≃◃ S)) ↔ ∃ f : Q₁ →◃ Q₂, Function.Injective f :=
  ⟨fun ⟨S, ⟨e⟩⟩ ↦ ⟨S.subtype.comp e.toShelfHom, Subtype.val_injective.comp e.injective⟩,
   fun ⟨f, hf⟩ ↦ ⟨f.rackRange, ⟨ShelfEquiv.ofBijective
     ⟨fun x ↦ ⟨f x, ShelfHom.mem_rackRange.mpr ⟨x, rfl⟩⟩, fun {_ _} ↦ Subtype.ext f.map_act⟩
     ⟨fun _ _ hx ↦ hf (congrArg Subtype.val hx),
      fun ⟨_, hy⟩ ↦ let ⟨x, hx⟩ := ShelfHom.mem_rackRange.mp hy; ⟨x, Subtype.ext hx⟩⟩⟩⟩⟩

private lemma not_injective_dihedral_three_of_sq_centralizer
    {S : Subquandle (Quandle.ConjN (-1) (GL (Fin 2) ℂ))} {g₀ : GL (Fin 2) ℂ}
    (hcent : ∀ Y : GL (Fin 2) ℂ, Commute (g₀ ^ 2) Y → Commute g₀ Y)
    (f : Quandle.Dihedral 3 →◃ S) (hconj : IsConj (f (Quandle.Dihedral.ofZMod 0)).1.val g₀)
    (hf : Function.Injective f) : False := by
  let u₀ : Quandle.Dihedral 3 := Quandle.Dihedral.ofZMod 0
  let u₁ : Quandle.Dihedral 3 := Quandle.Dihedral.ofZMod 1
  let u₂ : Quandle.Dihedral 3 := Quandle.Dihedral.ofZMod 2
  have hu : u₀ ◃ u₀ ◃ u₁ = u₁ := Quandle.Dihedral.ext (by decide)
  have hsq_act := congrArg (fun z : S ↦ z.1.val) (congrArg f hu)
  rw [f.map_act, f.map_act, Subrack.coe_act, Subrack.coe_act,
    conjNNegOne_act_val, conjNNegOne_act_val] at hsq_act
  have hpow : (f u₀).1.val⁻¹ * ((f u₀).1.val⁻¹ * (f u₁).1.val * (f u₀).1.val) * (f u₀).1.val =
      ((f u₀).1.val ^ 2)⁻¹ * (f u₁).1.val * ((f u₀).1.val ^ 2) := by rw [sq]; group
  rw [hpow, conj_inv_eq_self_iff_commute] at hsq_act
  obtain ⟨P, hP⟩ := isConj_iff.mp hconj
  have hcP : Commute (g₀ ^ 2) (P * (f u₁).1.val * P⁻¹) := by
    rw [← hP, conj_pow]; exact commute_conj P hsq_act
  have hc01P : Commute (P * (f u₀).1.val * P⁻¹) (P * (f u₁).1.val * P⁻¹) := by
    rw [hP]; exact hcent _ hcP
  have hc01 : Commute (f u₀).1.val (f u₁).1.val := commute_of_commute_conj P hc01P
  have hu01 : u₀ ◃ u₁ = u₂ := Quandle.Dihedral.ext (by decide)
  have hf21 : f u₂ = f u₁ := by
    rw [← hu01, f.map_act]; exact subrack_act_eq_right_iff_commute.mpr hc01
  exact absurd (congrArg Quandle.Dihedral.toZMod (hf hf21) : (2 : ZMod 3) = 1) (by decide)

/-- For `μ₁, μ₂ : ℂˣ` with `μ₁ ≠ μ₂` and `μ₁ ≠ -μ₂`, there is no injective quandle homomorphism
from `Quandle.Dihedral 3` into `diagClass μ₁ μ₂`. -/
theorem not_exists_injective_dihedral_three_diagClass {μ₁ μ₂ : ℂˣ}
    (h₁₂ : μ₁ ≠ μ₂) (hneg : μ₁ ≠ -μ₂) :
    ¬ ∃ f : Quandle.Dihedral 3 →◃ diagClass μ₁ μ₂, Function.Injective f := by
  rintro ⟨f, hf⟩
  have hsq_ne : μ₁ ^ 2 ≠ μ₂ ^ 2 := fun hsq ↦ by
    have hv := congrArg Units.val hsq
    simp only [Units.val_pow_eq_pow_val] at hv
    have hval : ((μ₁ : ℂ) - (μ₂ : ℂ)) * ((μ₁ : ℂ) + (μ₂ : ℂ)) = 0 := by linear_combination hv
    rcases mul_eq_zero.mp hval with hm | hp
    · exact h₁₂ (Units.ext (sub_eq_zero.mp hm))
    · exact hneg (Units.ext (by simpa [Units.val_neg] using eq_neg_of_add_eq_zero_left hp))
  refine not_injective_dihedral_three_of_sq_centralizer (fun Y hcY ↦ ?_) f
    (mem_diagClass_iff.mp (f (Quandle.Dihedral.ofZMod 0)).2) hf
  have hmem : Y ∈ Subgroup.centralizer {TauCeti.diagGL ![μ₁ ^ 2, μ₂ ^ 2]} :=
    Subgroup.mem_centralizer_iff.mpr fun _ hd ↦ by
      rw [Set.mem_singleton_iff.mp hd, ← diagGL_pair_pow]; exact hcY
  rw [TauCeti.centralizer_diagGL (t := ![μ₁ ^ 2, μ₂ ^ 2]) hsq_ne] at hmem
  exact setLike_mul_comm (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩) hmem

/-- For `μ₁, μ₂ : ℂˣ` with `μ₁ ≠ μ₂` and `μ₁ ≠ -μ₂`, `Quandle.Dihedral 3` is not isomorphic to any
subquandle of `diagClass μ₁ μ₂`. -/
theorem not_exists_subquandle_equiv_dihedral_three_diagClass {μ₁ μ₂ : ℂˣ}
    (h₁₂ : μ₁ ≠ μ₂) (hneg : μ₁ ≠ -μ₂) :
    ¬ ∃ S : Subquandle (diagClass μ₁ μ₂), Nonempty (Quandle.Dihedral 3 ≃◃ S) := by
  rw [exists_subquandle_equiv_iff_exists_injective]
  exact not_exists_injective_dihedral_three_diagClass h₁₂ hneg

/-- For every `μ : ℂˣ`, there is no injective quandle homomorphism from `Quandle.Dihedral 3` into
`jordanClass μ`. -/
theorem not_exists_injective_dihedral_three_jordanClass (μ : ℂˣ) :
    ¬ ∃ f : Quandle.Dihedral 3 →◃ jordanClass μ, Function.Injective f := by
  rintro ⟨f, hf⟩
  have hJsq : TauCeti.jordanGL μ 1 ^ 2 = TauCeti.jordanGL (μ ^ 2) (2 * (μ : ℂ)) := by
    apply Units.ext
    rw [sq, Units.val_mul, TauCeti.coe_jordanGL, TauCeti.coe_jordanGL, Units.val_pow_eq_pow_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine not_injective_dihedral_three_of_sq_centralizer (fun Y hcY ↦ ?_) f
    (mem_jordanClass_iff.mp (f (Quandle.Dihedral.ofZMod 0)).2) hf
  have hmem : Y ∈ Subgroup.centralizer {TauCeti.jordanGL (μ ^ 2) (2 * (μ : ℂ))} :=
    Subgroup.mem_centralizer_iff.mpr fun _ hd ↦ by
      rw [Set.mem_singleton_iff.mp hd, ← hJsq]; exact hcY
  rw [TauCeti.centralizer_jordanGL
    (IsRegular.of_ne_zero (mul_ne_zero two_ne_zero μ.ne_zero)).left] at hmem
  exact setLike_mul_comm (TauCeti.jordanGL_mem_gl2ScalarUnipotent μ 1) hmem

/-- For every `μ : ℂˣ`, `Quandle.Dihedral 3` is not isomorphic to any subquandle of
`jordanClass μ`. -/
theorem not_exists_subquandle_equiv_dihedral_three_jordanClass (μ : ℂˣ) :
    ¬ ∃ S : Subquandle (jordanClass μ), Nonempty (Quandle.Dihedral 3 ≃◃ S) := by
  rw [exists_subquandle_equiv_iff_exists_injective]
  exact not_exists_injective_dihedral_three_jordanClass μ

private noncomputable def r3Mat (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 then Matrix.of ![![1, 0], ![0, -1]]
  else if k = 1 then Matrix.of ![![-1 / 2, 1], ![3 / 4, 1 / 2]]
  else Matrix.of ![![-1 / 2, -1], ![-3 / 4, 1 / 2]]

private lemma r3Mat_mul_self (z : ZMod 3) : r3Mat z.val * r3Mat z.val = 1 := by
  fin_cases z <;>
    (dsimp [ZMod.val]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [r3Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)

private noncomputable def r3GL (z : ZMod 3) : GL (Fin 2) ℂ :=
  ⟨r3Mat z.val, r3Mat z.val, r3Mat_mul_self z, r3Mat_mul_self z⟩

private lemma r3GL_mem_diagClass_one_neg_one (z : ZMod 3) :
    Quandle.ConjN.ofVal (r3GL z) ∈ diagClass 1 (-1) := by
  have hne : (1 : ℂˣ) ≠ -1 := fun h ↦ by
    have hv : (1 : ℂ) = -1 := congrArg Units.val h
    norm_num at hv
  refine mem_diagClass_iff.mpr (TauCeti.isConj_diagGL_of_trace_of_det hne ?_ ?_)
  · fin_cases z <;> (dsimp [r3GL, ZMod.val]; norm_num [r3Mat, Matrix.trace_fin_two_of])
  · fin_cases z <;> (dsimp [r3GL, ZMod.val]; norm_num [r3Mat, Matrix.det_fin_two_of])

private lemma zmod3_act_val (x y : ZMod 3) :
    (2 * x - y).val = (2 * x.val + 3 - y.val) % 3 := by
  fin_cases x <;> fin_cases y <;> decide

private lemma r3GL_conj (x y : ZMod 3) :
    (r3GL x)⁻¹ * r3GL y * r3GL x = r3GL (2 * x - y) := by
  apply Units.ext
  change r3Mat x.val * r3Mat y.val * r3Mat x.val = r3Mat (2 * x - y).val
  rw [zmod3_act_val]
  fin_cases x <;> fin_cases y <;>
    (dsimp [ZMod.val]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [r3Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)

/-- Explicit quandle embedding `Quandle.Dihedral 3 →◃ diagClass μ (-μ)` sending `0, 1, 2` to `μ`
times `diag(1, -1)`, `[[-1/2, 1], [3/4, 1/2]]`, and `[[-1/2, -1], [-3/4, 1/2]]`. -/
noncomputable def dihedralThreeHom (μ : ℂˣ) : Quandle.Dihedral 3 →◃ diagClass μ (-μ) :=
  ((diagClassScaleEquiv 1 (-1) μ).trans
    (diagClassCastEquiv (mul_one μ) (mul_neg_one μ))).toShelfHom.comp
    { toFun := fun x ↦ ⟨Quandle.ConjN.ofVal (r3GL (Quandle.Dihedral.toZMod x)),
        r3GL_mem_diagClass_one_neg_one (Quandle.Dihedral.toZMod x)⟩
      map_act' := fun {x y} ↦ Subtype.ext <| Quandle.ConjN.ext <| by
        rw [Subrack.coe_act, conjNNegOne_act_val, Quandle.Dihedral.toZMod_act]
        exact (r3GL_conj (Quandle.Dihedral.toZMod x) (Quandle.Dihedral.toZMod y)).symm }

/-- `dihedralThreeHom μ` is injective for every `μ : ℂˣ`. -/
theorem injective_dihedralThreeHom (μ : ℂˣ) : Function.Injective (dihedralThreeHom μ) := by
  refine ((diagClassScaleEquiv 1 (-1) μ).trans
    (diagClassCastEquiv (mul_one μ) (mul_neg_one μ))).injective.comp fun x y hxy ↦ ?_
  apply Quandle.Dihedral.ext
  have hmat : r3Mat (Quandle.Dihedral.toZMod x).val = r3Mat (Quandle.Dihedral.toZMod y).val :=
    congrArg (fun z : diagClass 1 (-1) ↦ (z.1.val : Matrix (Fin 2) (Fin 2) ℂ)) hxy
  generalize Quandle.Dihedral.toZMod x = a, Quandle.Dihedral.toZMod y = b at hmat ⊢
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | (exfalso; have h0 := congrFun₂ hmat 0 0; dsimp [ZMod.val] at h0; norm_num [r3Mat] at h0; done)
    | (exfalso; have h1 := congrFun₂ hmat 0 1; dsimp [ZMod.val] at h1; norm_num [r3Mat] at h1)

/-- For every `μ : ℂˣ`, there exists an injective quandle homomorphism from `Quandle.Dihedral 3`
into `diagClass μ (-μ)`. -/
theorem exists_injective_dihedral_three_diagClass_neg (μ : ℂˣ) :
    ∃ f : Quandle.Dihedral 3 →◃ diagClass μ (-μ), Function.Injective f :=
  ⟨dihedralThreeHom μ, injective_dihedralThreeHom μ⟩

/-- For every `μ : ℂˣ`, `diagClass μ (-μ)` contains a subquandle isomorphic to
`Quandle.Dihedral 3`. -/
theorem exists_subquandle_equiv_dihedral_three_diagClass_neg (μ : ℂˣ) :
    ∃ S : Subquandle (diagClass μ (-μ)), Nonempty (Quandle.Dihedral 3 ≃◃ S) :=
  exists_subquandle_equiv_iff_exists_injective.mpr
    (exists_injective_dihedral_three_diagClass_neg μ)

end DihedralDichotomy

/-! ### Section 7: Infinite-Type Iterated Quandles and Open Conjecture -/

section FutureWork

/-- For every `μ : ℂˣ`, `jordanClass μ` has infinite quandle type (`⊤`). -/
theorem type_jordanClass_eq_top (μ : ℂˣ) : Quandle.type (jordanClass μ) = ⊤ := by
  rw [jordanClass_def]
  exact type_glJordanSubquandle Nat.one_pos μ

/-- The right-conjugation quandle `Quandle.ConjN (-1) (GL (Fin 2) ℂ)` has infinite quandle type
(`⊤`). -/
theorem type_conjN_gl2_eq_top : Quandle.type (Quandle.ConjN (-1) (GL (Fin 2) ℂ)) = ⊤ :=
  type_conjN_gl2 Nat.one_pos

/-- The projective right-conjugation quandle `Quandle.ConjN (-1) PGL(2, ℂ)` has infinite quandle
type (`⊤`). -/
theorem type_conjN_pgl2_eq_top : Quandle.type (Quandle.ConjN (-1) PGL(2, ℂ)) = ⊤ :=
  type_conjN_pgl2 Nat.one_pos

/-- Under `Quandle.InfiniteTypeIterNonIsoConjecture`, whenever `(μ₂ : ℂ) / (μ₁ : ℂ)` is not a root
of unity, the positive iterates `Quandle.Iter m (diagClass μ₁ μ₂)` are pairwise non-isomorphic. -/
theorem infiniteTypeIterNonIsoConjecture_diagClass
    (hConj : Quandle.InfiniteTypeIterNonIsoConjecture.{0}) {μ₁ μ₂ : ℂˣ}
    (h : ¬ ∃ k : ℕ, 0 < k ∧ ((μ₂ : ℂ) / (μ₁ : ℂ)) ^ k = 1)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    IsEmpty (Quandle.Iter (m : ℤ) (diagClass μ₁ μ₂) ≃◃
      Quandle.Iter (n : ℤ) (diagClass μ₁ μ₂)) :=
  Quandle.infiniteTypeIterNonIsoConjecture_iff.mp hConj
    (diagClass μ₁ μ₂) (type_diagClass_eq_top h) m n hm hn hmn

/-- Under `Quandle.InfiniteTypeIterNonIsoConjecture`, for every `μ : ℂˣ`, the positive iterates
`Quandle.Iter m (jordanClass μ)` are pairwise non-isomorphic. -/
theorem infiniteTypeIterNonIsoConjecture_jordanClass
    (hConj : Quandle.InfiniteTypeIterNonIsoConjecture.{0}) (μ : ℂˣ)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    IsEmpty (Quandle.Iter (m : ℤ) (jordanClass μ) ≃◃ Quandle.Iter (n : ℤ) (jordanClass μ)) :=
  Quandle.infiniteTypeIterNonIsoConjecture_iff.mp hConj
    (jordanClass μ) (type_jordanClass_eq_top μ) m n hm hn hmn

/-- Under `Quandle.InfiniteTypeIterNonIsoConjecture`, the $m$-fold and $n$-fold right-conjugation
quandles `Quandle.ConjN (-m) (GL (Fin 2) ℂ)` and `Quandle.ConjN (-n) (GL (Fin 2) ℂ)` are
non-isomorphic for distinct positive integers `m ≠ n`. -/
theorem infiniteTypeIterNonIsoConjecture_gl2
    (hConj : Quandle.InfiniteTypeIterNonIsoConjecture.{0})
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    IsEmpty (Quandle.ConjN (-(m : ℤ)) (GL (Fin 2) ℂ) ≃◃
      Quandle.ConjN (-(n : ℤ)) (GL (Fin 2) ℂ)) :=
  ⟨fun e ↦ (Quandle.infiniteTypeIterNonIsoConjecture_iff.mp hConj
    (Quandle.ConjN (-1) (GL (Fin 2) ℂ)) type_conjN_gl2_eq_top m n hm hn hmn).false
      ((conjNIterEquiv (m : ℤ) (GL (Fin 2) ℂ)).trans
        (e.trans (conjNIterEquiv (n : ℤ) (GL (Fin 2) ℂ)).symm))⟩

/-- Under `Quandle.InfiniteTypeIterNonIsoConjecture`, the $m$-fold and $n$-fold right-conjugation
quandles `Quandle.ConjN (-m) PGL(2, ℂ)` and `Quandle.ConjN (-n) PGL(2, ℂ)` are non-isomorphic for
distinct positive integers `m ≠ n`. -/
theorem infiniteTypeIterNonIsoConjecture_pgl2
    (hConj : Quandle.InfiniteTypeIterNonIsoConjecture.{0})
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    IsEmpty (Quandle.ConjN (-(m : ℤ)) PGL(2, ℂ) ≃◃ Quandle.ConjN (-(n : ℤ)) PGL(2, ℂ)) :=
  ⟨fun e ↦ (Quandle.infiniteTypeIterNonIsoConjecture_iff.mp hConj
    (Quandle.ConjN (-1) PGL(2, ℂ)) type_conjN_pgl2_eq_top m n hm hn hmn).false
      ((conjNIterEquiv (m : ℤ) PGL(2, ℂ)).trans
        (e.trans (conjNIterEquiv (n : ℤ) PGL(2, ℂ)).symm))⟩

end FutureWork

end Papers.arxiv_2211_13360
