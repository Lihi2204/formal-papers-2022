module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.OrthogonalCharTwo.Basic

import PaperLib.LinearAlgebra.QuadraticForm.DicksonInvariant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Paper Basis and Even-Weight Permutation Models for $O_{2k}^\pm(2)$

This module formalizes the explicit quadratic models over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ used in
Sections 4 and 5.4 of `arXiv:2203.10801`:

1. The paper's symplectic-pair basis `v_1, ..., v_{2m}` (`paperBasisFormF2`, lines 193 & 221) and
   its isometric equivalences with `QuadraticForm.stdPlusZMod2` and `QuadraticForm.stdMinusZMod2`
   (`equivalent_paperBasisFormF2_stdPlusZMod2`, `equivalent_paperBasisFormF2_stdMinusZMod2`).
2. The elementary symmetric quadratic form `permSymmetricForm N` (`∑_{i < j} x_i x_j`), its
   even-weight hyperplane `permEvenSubspace N`, and restricted form `permEvenForm N`, together with
   its mod-`8` Arf/Dickson classification (`equivalent_permEvenForm_odd`) and explicit chain
   constructions (`isOrthChainF2_permSwapVec`, `exists_orthChainF2_permEvenForm_odd_add_one`).

## Main declarations

- `Papers.arxiv_2203_10801.paperBasisFormF2`
- `Papers.arxiv_2203_10801.equivalent_paperBasisFormF2_stdPlusZMod2`
- `Papers.arxiv_2203_10801.equivalent_paperBasisFormF2_stdMinusZMod2`
- `Papers.arxiv_2203_10801.permSymmetricForm`, `Papers.arxiv_2203_10801.permEvenSubspace`,
  `Papers.arxiv_2203_10801.permEvenForm`, `Papers.arxiv_2203_10801.permSwapVec`
- `Papers.arxiv_2203_10801.isOrthChainF2_permSwapVec`
- `Papers.arxiv_2203_10801.equivalent_permEvenForm_odd`
- `Papers.arxiv_2203_10801.exists_orthChainF2_permEvenForm_odd_add_one`

## Source correspondence

- `main.tex`:
  - Section 4 basis models for $O_n^+(2)$ and $O_n^-(2)$ (lines 193, 221):
    `paperBasisFormF2`, `equivalent_paperBasisFormF2_stdPlusZMod2`,
    `equivalent_paperBasisFormF2_stdMinusZMod2`.
  - Section 4 & Section 5.4 permutation models (lines 194–220, 299–305):
    `permSymmetricForm`, `permEvenSubspace`, `permEvenForm`, `equivalent_permEvenForm_odd`,
    `exists_orthChainF2_permEvenForm_odd_add_one`.

## Formalization Notes

None.
-/

public section

open QuadraticMap TauCeti.QuadraticMap

namespace Papers.arxiv_2203_10801

section PaperBasisAndPermutationForms

private lemma fact_prime_two_perm : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two_perm

/-- The paper's quadratic form on `Fin (2 * m) → ZMod 2` in the basis `v_1, ..., v_{2m}`
(`Pi.single i 1`, lines 193 & 221) with `Q(v_1) = ... = Q(v_{2m-1}) = 1`, `Q(v_{2m}) = qLast`,
and `(v_{2r-1}, v_{2r}) = 1`. -/
def paperBasisFormF2 (m : ℕ) (qLast : ZMod 2) :
    QuadraticForm (ZMod 2) (Fin (2 * m) → ZMod 2) :=
  ∑ r : Fin m,
    (QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) ⟨2 * r.1, by omega⟩ ⟨2 * r.1, by omega⟩ +
      QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) ⟨2 * r.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ +
      (if r.1 + 1 = m then qLast else 1) •
        QuadraticMap.proj (R := ZMod 2) (A := ZMod 2)
          ⟨2 * r.1 + 1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩)

/-- Evaluating `paperBasisFormF2 m qLast` on a coordinate vector `x`. -/
@[simp, grind =]
theorem paperBasisFormF2_apply {m : ℕ} (qLast : ZMod 2) (x : Fin (2 * m) → ZMod 2) :
    paperBasisFormF2 m qLast x =
      ∑ r : Fin m,
        (x ⟨2 * r.1, by omega⟩ * x ⟨2 * r.1, by omega⟩ +
          x ⟨2 * r.1, by omega⟩ * x ⟨2 * r.1 + 1, by omega⟩ +
          (if r.1 + 1 = m then qLast else 1) *
            (x ⟨2 * r.1 + 1, by omega⟩ * x ⟨2 * r.1 + 1, by omega⟩)) := by
  simp only [paperBasisFormF2, sum_apply, add_apply, smul_apply, QuadraticMap.proj_apply,
    smul_eq_mul]

/-- In the paper's basis `v_i = Pi.single i 1`, every basis vector `v_i` with `i < 2 * m - 1` has
`Q(v_i) = 1`, while `Q(v_{2m-1}) = qLast`. -/
theorem paperBasisFormF2_single {m : ℕ} (qLast : ZMod 2) (i : Fin (2 * m)) :
    paperBasisFormF2 m qLast (Pi.single i 1) = if i.1 + 1 = 2 * m then qLast else 1 := by
  rw [paperBasisFormF2_apply, Finset.sum_eq_single ⟨i.1 / 2, by omega⟩]
  · simp only [Pi.single_apply]
    by_cases hev : Even i.1
    · obtain ⟨r, hr⟩ := hev
      have h1 : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp; omega)
      have h2 : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * m)) ≠ i := fun h ↦ by
        have := Fin.mk.inj h; omega
      simp [h1, h2, show i.1 + 1 ≠ 2 * m by omega]
    · rw [Nat.not_even_iff_odd] at hev; obtain ⟨r, hr⟩ := hev
      have h1 : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * m)) ≠ i := fun h ↦ by
        have := Fin.mk.inj h; omega
      have h2 : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp; omega)
      simp [h1, h2, show i.1 / 2 + 1 = m ↔ i.1 + 1 = 2 * m by omega]
  · intro r _ hr; simp only [Pi.single_apply]
    have h1 : (⟨2 * r.1, by omega⟩ : Fin (2 * m)) ≠ i := fun h ↦ hr (Fin.ext (by
      have := Fin.mk.inj h; dsimp only [Fin.val_mk]; omega))
    have h2 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m)) ≠ i := fun h ↦ hr (Fin.ext (by
      have := Fin.mk.inj h; dsimp only [Fin.val_mk]; omega))
    simp [h1, h2]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- In the paper's basis `v_i = Pi.single i 1`, `(v_{2r-1}, v_{2r}) = 1` and all other pairs are
orthogonal. -/
theorem polarBilin_paperBasisFormF2_single {m : ℕ} (qLast : ZMod 2) (i j : Fin (2 * m)) :
    (paperBasisFormF2 m qLast).polarBilin (Pi.single i 1) (Pi.single j 1) =
      if i.1 / 2 = j.1 / 2 ∧ i ≠ j then 1 else 0 := by
  rw [polarBilin_apply_apply, QuadraticMap.polar, paperBasisFormF2_apply, paperBasisFormF2_apply,
    paperBasisFormF2_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  let ei : Fin (2 * m) → ZMod 2 := Pi.single i 1
  let ej : Fin (2 * m) → ZMod 2 := Pi.single j 1
  have hterm : ∀ r : Fin m,
      (((ei + ej) ⟨2 * r.1, by omega⟩ * (ei + ej) ⟨2 * r.1, by omega⟩ +
       (ei + ej) ⟨2 * r.1, by omega⟩ * (ei + ej) ⟨2 * r.1 + 1, by omega⟩ +
       (if r.1 + 1 = m then qLast else 1) *
        ((ei + ej) ⟨2 * r.1 + 1, by omega⟩ * (ei + ej) ⟨2 * r.1 + 1, by omega⟩)) -
      (ei ⟨2 * r.1, by omega⟩ * ei ⟨2 * r.1, by omega⟩ +
       ei ⟨2 * r.1, by omega⟩ * ei ⟨2 * r.1 + 1, by omega⟩ +
       (if r.1 + 1 = m then qLast else 1) *
        (ei ⟨2 * r.1 + 1, by omega⟩ * ei ⟨2 * r.1 + 1, by omega⟩)) -
      (ej ⟨2 * r.1, by omega⟩ * ej ⟨2 * r.1, by omega⟩ +
       ej ⟨2 * r.1, by omega⟩ * ej ⟨2 * r.1 + 1, by omega⟩ +
       (if r.1 + 1 = m then qLast else 1) *
        (ej ⟨2 * r.1 + 1, by omega⟩ * ej ⟨2 * r.1 + 1, by omega⟩))) =
      if r.1 = i.1 / 2 ∧ r.1 = j.1 / 2 ∧ i ≠ j then 1 else 0 := by
    intro r; simp only [ei, ej, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    by_cases h1i : 2 * r.1 = i.1 <;> by_cases h2i : 2 * r.1 + 1 = i.1 <;>
      by_cases h1j : 2 * r.1 = j.1 <;> by_cases h2j : 2 * r.1 + 1 = j.1 <;>
      simp only [h1i, h2i, h1j, h2j, ↓reduceIte] <;>
      rcases zmod2_cases qLast with rfl | rfl <;> split_ifs <;> first | omega | decide
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
  by_cases hcond : i.1 / 2 = j.1 / 2 ∧ i ≠ j
  · rw [ite_eq_left hcond, Finset.sum_eq_single ⟨i.1 / 2, by omega⟩]
    · exact ite_eq_left ⟨rfl, hcond.1, hcond.2⟩
    · exact fun r _ hr ↦ ite_eq_right fun h ↦ hr (Fin.ext h.1)
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  · rw [ite_eq_right hcond]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    exact ite_eq_right fun h ↦ hcond ⟨h.1.symm.trans h.2.1, h.2.2⟩

private def isometryEquivPaperBasisSucc (m : ℕ) (qLast : ZMod 2) :
    (paperBasisFormF2 (m + 1) qLast).IsometryEquiv
      ((paperBasisFormF2 m 1).prod (paperBasisFormF2 1 qLast)) where
  toLinearEquiv :=
    { toFun := fun x ↦ (fun i ↦ x ⟨i.1, by omega⟩, ![x ⟨2 * m, by omega⟩, x ⟨2 * m + 1, by omega⟩])
      invFun := fun p i ↦ if hi : i.1 < 2 * m then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - 2 * m, by omega⟩
      map_add' := fun _ _ ↦ Prod.ext rfl (by ext i; fin_cases i <;> rfl)
      map_smul' := fun _ _ ↦ Prod.ext rfl (by ext i; fin_cases i <;> rfl)
      left_inv := fun x ↦ funext fun i ↦ by
        dsimp; split_ifs with hi
        · rfl
        · rcases (show i.1 = 2 * m ∨ i.1 = 2 * m + 1 by omega) with h0 | h1
          · simp only [h0, Nat.sub_self]; exact congrArg x (Fin.ext h0.symm)
          · simp only [h1, show 2 * m + 1 - 2 * m = 1 by omega]
            exact congrArg x (Fin.ext h1.symm)
      right_inv := fun p ↦ Prod.ext (funext fun i ↦ by dsimp; simp)
        (by ext i; fin_cases i <;> simp) }
  map_app' x := by
    change paperBasisFormF2 m 1 (fun i ↦ x ⟨i.1, by omega⟩) +
      paperBasisFormF2 1 qLast ![x ⟨2 * m, by omega⟩, x ⟨2 * m + 1, by omega⟩] =
      paperBasisFormF2 (m + 1) qLast x
    rw [paperBasisFormF2_apply, paperBasisFormF2_apply, paperBasisFormF2_apply]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    conv_lhs => rhs; rw [Fin.sum_univ_one]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun r _ ↦ by
        have := r.isLt; simp [show r.1 ≠ m by omega])
      (by simp)

private lemma equivalent_paperBasisFormF2_one_zero :
    (paperBasisFormF2 1 0).Equivalent (QuadraticForm.stdPlusZMod2 1) :=
  ⟨{ toLinearEquiv :=
      { toFun := fun x ↦ ![x 0, x 0 + x 1], invFun := fun x ↦ ![x 0, x 0 + x 1]
        map_add' := fun _ _ ↦ by
          ext i; fin_cases i
          · simp
          · simp; ring
        map_smul' := fun _ _ ↦ by
          ext i; fin_cases i
          · simp
          · simp; ring
        left_inv := fun x ↦ by
          ext i; fin_cases i
          · simp
          · change (![x 0, x 0 + (x 0 + x 1)] : Fin 2 → ZMod 2) 1 = x 1
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        right_inv := fun x ↦ by
          ext i; fin_cases i
          · simp
          · change (![x 0, x 0 + (x 0 + x 1)] : Fin 2 → ZMod 2) 1 = x 1
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] }
     map_app' := fun x ↦ by
       change QuadraticForm.stdPlusZMod2 1 ![x 0, x 0 + x 1] = paperBasisFormF2 1 0 x
       rw [QuadraticForm.stdPlusZMod2_apply, paperBasisFormF2_apply,
         Fin.sum_univ_one, Fin.sum_univ_one]
       simp only [Fin.val_zero, Nat.mul_zero, zero_add, ↓reduceIte, zero_mul, add_zero]
       change x 0 * (x 0 + x 1) = x 0 * x 0 + x 0 * x 1
       ring }⟩

private lemma equivalent_paperBasisFormF2_one_one :
    (paperBasisFormF2 1 1).Equivalent (QuadraticForm.stdMinusZMod2 0) :=
  ⟨{ toLinearEquiv := LinearEquiv.refl (ZMod 2) (Fin 2 → ZMod 2)
     map_app' := fun x ↦ by
       change QuadraticForm.stdMinusZMod2 0 x = paperBasisFormF2 1 1 x
       rw [QuadraticForm.stdMinusZMod2_apply, paperBasisFormF2_apply, Fin.sum_univ_one]
       simp [_root_.sq] }⟩

private lemma equivalent_paperBasisFormF2_aux (m : ℕ) (hm : 1 ≤ m) :
    (if m % 2 = 0 then (paperBasisFormF2 m 1).Equivalent (QuadraticForm.stdPlusZMod2 m)
     else (paperBasisFormF2 m 1).Equivalent (QuadraticForm.stdMinusZMod2 (m - 1))) ∧
    (if m % 2 = 0 then (paperBasisFormF2 m 0).Equivalent (QuadraticForm.stdMinusZMod2 (m - 1))
     else (paperBasisFormF2 m 0).Equivalent (QuadraticForm.stdPlusZMod2 m)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h1 | hgt
    · have hm0 : m = 0 := by omega
      subst m
      simp only [show ¬ ((1 : ℕ) % 2 = 0) by decide, ↓reduceIte]
      exact ⟨equivalent_paperBasisFormF2_one_one, equivalent_paperBasisFormF2_one_zero⟩
    · obtain ⟨ih1, ih0⟩ := ih (by omega)
      have hstep1 : (paperBasisFormF2 (m + 1) 1).Equivalent
          ((paperBasisFormF2 m 1).prod (QuadraticForm.stdMinusZMod2 0)) :=
        (equivOfIso (isometryEquivPaperBasisSucc m 1)).trans
          ((QuadraticMap.Equivalent.refl _).prod equivalent_paperBasisFormF2_one_one)
      have hstep0 : (paperBasisFormF2 (m + 1) 0).Equivalent
          ((paperBasisFormF2 m 1).prod (QuadraticForm.stdPlusZMod2 1)) :=
        (equivOfIso (isometryEquivPaperBasisSucc m 0)).trans
          ((QuadraticMap.Equivalent.refl _).prod equivalent_paperBasisFormF2_one_zero)
      by_cases hev : m % 2 = 0
      · simp only [hev, ↓reduceIte, show ¬ (m + 1) % 2 = 0 by omega] at ih1 ih0 ⊢
        exact ⟨hstep1.trans ((ih1.prod (QuadraticMap.Equivalent.refl _)).trans
            ((equivOfIso (IsometryEquiv.prodComm _ _)).trans
              (equivOfIso (isometryEquivStdMinusProd m).symm))),
          hstep0.trans ((ih1.prod (QuadraticMap.Equivalent.refl _)).trans
            ((equivOfIso (IsometryEquiv.prodComm _ _)).trans
              (equivOfIso (isometryEquivStdPlusSucc m).symm)))⟩
      · simp only [hev, ↓reduceIte, show (m + 1) % 2 = 0 by omega] at ih1 ih0 ⊢
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩; rw [Nat.add_sub_cancel] at ih1
        refine ⟨hstep1.trans ((ih1.prod (QuadraticMap.Equivalent.refl _)).trans ?_),
          hstep0.trans ((ih1.prod (QuadraticMap.Equivalent.refl _)).trans ?_)⟩
        · exact (((equivOfIso (isometryEquivStdMinusProd j)).prod
              (QuadraticMap.Equivalent.refl (QuadraticForm.stdMinusZMod2 0))).trans
            ⟨IsometryEquiv.prodAssoc _ _ _⟩).trans <|
            (((QuadraticMap.Equivalent.refl (QuadraticForm.stdMinusZMod2 0)).prod
              ⟨IsometryEquiv.prodComm (QuadraticForm.stdPlusZMod2 j)
                (QuadraticForm.stdMinusZMod2 0)⟩).trans
              ⟨(IsometryEquiv.prodAssoc _ _ _).symm⟩).trans <|
            (((QuadraticForm.equivalent_stdMinusZero_prod_self.trans
              ⟨isometryEquivStdPlusSucc 1⟩).prod
              (QuadraticMap.Equivalent.refl (QuadraticForm.stdPlusZMod2 j))).trans
              ⟨IsometryEquiv.prodAssoc _ _ _⟩).trans <|
            (((QuadraticMap.Equivalent.refl (QuadraticForm.stdPlusZMod2 1)).prod
              ⟨(isometryEquivStdPlusSucc j).symm⟩).trans
              ⟨(isometryEquivStdPlusSucc (j + 1)).symm⟩)
        · exact (((equivOfIso (isometryEquivStdMinusProd j)).prod
              (QuadraticMap.Equivalent.refl (QuadraticForm.stdPlusZMod2 1))).trans
            ⟨IsometryEquiv.prodAssoc _ _ _⟩).trans <|
            (((QuadraticMap.Equivalent.refl (QuadraticForm.stdMinusZMod2 0)).prod
              ((equivOfIso (IsometryEquiv.prodComm (QuadraticForm.stdPlusZMod2 j)
                  (QuadraticForm.stdPlusZMod2 1))).trans
                ⟨(isometryEquivStdPlusSucc j).symm⟩)).trans
              ⟨(isometryEquivStdMinusProd (j + 1)).symm⟩)

/-- **Paper's `+`-type basis isometry** (line 193): for `1 ≤ k` (`n = 2 * k`), `paperBasisFormF2 k
(if k % 2 = 0 then 1 else 0)` (with `Q(v_1) = ... = Q(v_{n-1}) = 1` and `Q(v_n) = 1 ↔ 4 ∣ n`) is
equivalent to `QuadraticForm.stdPlusZMod2 k`. -/
theorem equivalent_paperBasisFormF2_stdPlusZMod2 {k : ℕ} (hk : 1 ≤ k) :
    (paperBasisFormF2 k (if k % 2 = 0 then 1 else 0)).Equivalent
      (QuadraticForm.stdPlusZMod2 k) := by
  obtain ⟨h1, h0⟩ := equivalent_paperBasisFormF2_aux k hk
  by_cases hev : k % 2 = 0 <;> simp only [hev, ↓reduceIte] at h1 h0 ⊢ <;> assumption

/-- **Paper's `-`-type basis isometry** (line 221): for every `k : ℕ` (`n = 2 * k + 2`),
`paperBasisFormF2 (k + 1) (if k % 2 = 0 then 1 else 0)` (with `Q(v_1) = ... = Q(v_{n-1}) = 1` and
`Q(v_n) = 1 ↔ n % 4 = 2`) is equivalent to `QuadraticForm.stdMinusZMod2 k`. -/
theorem equivalent_paperBasisFormF2_stdMinusZMod2 (k : ℕ) :
    (paperBasisFormF2 (k + 1) (if k % 2 = 0 then 1 else 0)).Equivalent
      (QuadraticForm.stdMinusZMod2 k) := by
  obtain ⟨h1, h0⟩ := equivalent_paperBasisFormF2_aux (k + 1) (by omega)
  by_cases hev : k % 2 = 0
  · simp only [show ¬ (k + 1) % 2 = 0 by omega, ↓reduceIte] at h1; simpa [hev] using h1
  · simp only [show (k + 1) % 2 = 0 by omega, ↓reduceIte] at h0; simpa [hev] using h0

lemma equivalent_of_basis_eq {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] {Q₁ : QuadraticForm (ZMod 2) V₁}
    {Q₂ : QuadraticForm (ZMod 2) V₂} {n : ℕ}
    (b₁ : Module.Basis (Fin n) (ZMod 2) V₁) (b₂ : Module.Basis (Fin n) (ZMod 2) V₂)
    (hQ : ∀ i, Q₁ (b₁ i) = Q₂ (b₂ i))
    (hB : ∀ i j, i ≠ j → Q₁.polarBilin (b₁ i) (b₁ j) = Q₂.polarBilin (b₂ i) (b₂ j)) :
    Q₁.Equivalent Q₂ := by
  let e : V₁ ≃ₗ[ZMod 2] V₂ := b₁.equiv b₂ (Equiv.refl (Fin n))
  refine ⟨{ toLinearEquiv := e, map_app' := fun x ↦ ?_ }⟩
  have hsum_val : ∀ (s : Finset (Fin n)) (c : Fin n → ZMod 2),
      Q₂ (∑ i ∈ s, c i • b₂ i) = Q₁ (∑ i ∈ s, c i • b₁ i) := by
    intro s c; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticMap.map_add Q₂,
        QuadraticMap.map_add Q₁, QuadraticMap.map_smul, QuadraticMap.map_smul, hQ a, ih,
        ← polarBilin_apply_apply, ← polarBilin_apply_apply,
        map_sum (Q₂.polarBilin (c a • b₂ a)), map_sum (Q₁.polarBilin (c a • b₁ a))]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, hB a i hai]
  have h1 : e x = ∑ i : Fin n, b₁.repr x i • b₂ i := by
    conv_lhs => rw [← b₁.sum_repr x]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, Module.Basis.equiv_apply, Equiv.refl_apply]
  change Q₂ (e x) = Q₁ x
  rw [h1]; nth_rw 2 [← b₁.sum_repr x]
  exact hsum_val Finset.univ (b₁.repr x)

/-- The symmetric quadratic form `Q_sym(x) = ∑_{i < j} x_i x_j` on `Fin N → ZMod 2`. -/
@[expose] def permSymmetricForm (N : ℕ) : QuadraticForm (ZMod 2) (Fin N → ZMod 2) :=
  ∑ i : Fin N, ∑ j : Fin N,
    if i.1 < j.1 then QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) i j else 0

@[simp, grind =]
theorem permSymmetricForm_apply {N : ℕ} (x : Fin N → ZMod 2) :
    permSymmetricForm N x = ∑ i : Fin N, ∑ j : Fin N, if i.1 < j.1 then x i * x j else 0 := by
  simp only [permSymmetricForm, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> rfl

/-- The even-weight hyperplane `{x : Fin N → ZMod 2 | ∑ i, x i = 0}` of `Fin N → ZMod 2`. -/
@[expose] def permEvenSubspace (N : ℕ) : Submodule (ZMod 2) (Fin N → ZMod 2) where
  carrier := {x | ∑ i : Fin N, x i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∑ i : Fin N, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    change ∑ i : Fin N, c * a i = 0
    rw [← Finset.mul_sum, ha, mul_zero]

@[simp, grind =]
theorem mem_permEvenSubspace_iff {N : ℕ} (x : Fin N → ZMod 2) :
    x ∈ permEvenSubspace N ↔ ∑ i : Fin N, x i = 0 := Iff.rfl

/-- Restriction of `permSymmetricForm N` to the even-weight hyperplane `permEvenSubspace N`. -/
@[expose] def permEvenForm (N : ℕ) : QuadraticForm (ZMod 2) (permEvenSubspace N) :=
  (permSymmetricForm N).restrict (permEvenSubspace N)

@[simp, grind =]
theorem permEvenForm_apply {N : ℕ} (x : permEvenSubspace N) :
    permEvenForm N x = permSymmetricForm N x.1 := rfl

lemma polarBilin_permSymmetricForm {N : ℕ} (x y : Fin N → ZMod 2) :
    (permSymmetricForm N).polarBilin x y =
      (∑ i : Fin N, x i) * (∑ j : Fin N, y j) + ∑ i : Fin N, x i * y i := by
  rw [polarBilin_apply_apply, QuadraticMap.polar, permSymmetricForm_apply,
    permSymmetricForm_apply, permSymmetricForm_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hdiag (i : Fin N) : x i * y i = ∑ j : Fin N, if j = i then x i * y i else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsplit : (∑ i : Fin N, x i) * (∑ j : Fin N, y j) + ∑ i : Fin N, x i * y i =
      ∑ i : Fin N, ∑ j : Fin N,
        ((if i.1 < j.1 then x i * y j else 0) + (if i.1 < j.1 then x j * y i else 0)) := by
    have hmul : (∑ i : Fin N, x i) * (∑ j : Fin N, y j) =
        (∑ i : Fin N, ∑ j : Fin N, if i.1 < j.1 then x i * y j else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if j.1 < i.1 then x i * y j else 0) +
        ∑ i : Fin N, x i * y i := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdiag i, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp
      · rcases lt_or_gt_of_ne (fun h ↦ hji (Fin.ext h)) with hlt | hgt
        · simp [hlt, hji, Nat.not_lt_of_gt hlt]
        · simp [hgt, hji, Nat.not_lt_of_gt hgt]
    have hswap : (∑ i : Fin N, ∑ j : Fin N, if j.1 < i.1 then x i * y j else 0) =
        ∑ i : Fin N, ∑ j : Fin N, if i.1 < j.1 then x j * y i else 0 := Finset.sum_comm
    rw [hmul, hswap, add_assoc, CharTwo.add_self_eq_zero, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
  rw [hsplit]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply]
  by_cases hij : i.1 < j.1
  · simp only [hij, ↓reduceIte]; ring
  · simp [hij]

lemma polarBilin_permEvenForm {N : ℕ} (x y : permEvenSubspace N) :
    (permEvenForm N).polarBilin x y = ∑ i : Fin N, x.1 i * y.1 i := by
  change (permSymmetricForm N).polarBilin x.1 y.1 = _
  rw [polarBilin_permSymmetricForm, x.2, zero_mul, zero_add]

/-- The adjacent swap vector `e_r + e_{r+1}` in `permEvenSubspace N`. -/
@[expose] def permSwapVec (N : ℕ) (r : Fin (N - 1)) : permEvenSubspace N :=
  ⟨fun i : Fin N ↦ (if i.1 = r.1 then 1 else 0) + (if i.1 = r.1 + 1 then 1 else 0), by
    change ∑ i : Fin N, ((if i.1 = r.1 then (1 : ZMod 2) else 0) +
      (if i.1 = r.1 + 1 then 1 else 0)) = 0
    rw [Finset.sum_add_distrib,
      show (∑ i : Fin N, if i.1 = r.1 then (1 : ZMod 2) else 0) = 1 by
        rw [Finset.sum_eq_single ⟨r.1, by omega⟩] <;> simp [Fin.ext_iff],
      show (∑ i : Fin N, if i.1 = r.1 + 1 then (1 : ZMod 2) else 0) = 1 by
        rw [Finset.sum_eq_single ⟨r.1 + 1, by omega⟩] <;> simp [Fin.ext_iff]]; decide⟩

@[simp, grind =]
theorem permSwapVec_apply {N : ℕ} (r : Fin (N - 1)) (i : Fin N) :
    (permSwapVec N r).1 i =
      (if i.1 = r.1 then 1 else 0) + (if i.1 = r.1 + 1 then 1 else 0) := rfl

lemma permEvenForm_permSwapVec {N : ℕ} (r : Fin (N - 1)) :
    permEvenForm N (permSwapVec N r) = 1 := by
  change permSymmetricForm N (permSwapVec N r).1 = 1
  rw [permSymmetricForm_apply, Finset.sum_eq_single ⟨r.1, by omega⟩]
  · rw [Finset.sum_eq_single ⟨r.1 + 1, by omega⟩]
    · simp
    · intro j _ hj; have hj1 : j.1 ≠ r.1 + 1 := fun h ↦ hj (Fin.ext h)
      simp only [permSwapVec_apply]; split_ifs <;> first | omega | decide
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro i _ hi; have hi0 : i.1 ≠ r.1 := fun h ↦ hi (Fin.ext h)
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [permSwapVec_apply]; split_ifs <;> first | omega | decide
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma polarBilin_permSwapVec {N : ℕ} (r s : Fin (N - 1)) (hrs : r ≠ s) :
    (permEvenForm N).polarBilin (permSwapVec N r) (permSwapVec N s) =
      if r.1 + 1 = s.1 ∨ s.1 + 1 = r.1 then 1 else 0 := by
  rw [polarBilin_permEvenForm]; have hrs_val : r.1 ≠ s.1 := fun h ↦ hrs (Fin.ext h)
  have hterm : ∀ i : Fin N, (permSwapVec N r).1 i * (permSwapVec N s).1 i =
      if (r.1 + 1 = s.1 ∧ i.1 = s.1) ∨ (s.1 + 1 = r.1 ∧ i.1 = r.1) then 1 else 0 := by
    intro i; simp only [permSwapVec_apply]
    by_cases hr0 : i.1 = r.1
    · rw [ite_eq_left hr0, ite_eq_right (show ¬ (i.1 = r.1 + 1) by omega),
        ite_eq_right (show ¬ (i.1 = s.1) by omega), add_zero, one_mul]
      by_cases hs1 : i.1 = s.1 + 1
      · rw [ite_eq_left hs1, zero_add, ite_eq_left (Or.inr ⟨by omega, hr0⟩)]
      · rw [ite_eq_right hs1, add_zero, ite_eq_right]
        rintro (⟨h1, h2⟩ | ⟨h1, _⟩) <;> omega
    · by_cases hr1 : i.1 = r.1 + 1
      · rw [ite_eq_right hr0, ite_eq_left hr1, zero_add, one_mul,
          ite_eq_right (show ¬ (i.1 = s.1 + 1) by omega), add_zero]
        by_cases hs0 : i.1 = s.1
        · rw [ite_eq_left hs0, ite_eq_left (Or.inl ⟨by omega, hs0⟩)]
        · rw [ite_eq_right hs0, ite_eq_right]
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
      · rw [ite_eq_right hr0, ite_eq_right hr1, add_zero, zero_mul, ite_eq_right]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
  simp_rw [hterm]
  by_cases hadj1 : r.1 + 1 = s.1
  · simp only [hadj1, true_or, true_and, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨s.1, by omega⟩]
    · simp
    · intro i _ hi; have : i.1 ≠ s.1 := fun h ↦ hi (Fin.ext h); simp [this]; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hadj2 : s.1 + 1 = r.1
    · simp only [hadj2, or_true, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨r.1, by omega⟩]
      · simp
      · intro i _ hi; have : i.1 ≠ r.1 := fun h ↦ hi (Fin.ext h); simp [this]; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hadj1, hadj2]

/-- For every `N ≥ 2`, the adjacent swap vectors `permSwapVec N` form an `IsOrthChainF2` of
length `N - 1` in `(permEvenSubspace N, permEvenForm N)`. -/
theorem isOrthChainF2_permSwapVec (N : ℕ) :
    IsOrthChainF2 (permEvenForm N) (permSwapVec N) := by
  refine ⟨permEvenForm_permSwapVec, fun r s hrs ↦ ?_, fun r s hrs ↦ ?_⟩
  · have h0 := congrFun (congrArg Subtype.val hrs) ⟨r.1, by omega⟩
    have h1 := congrFun (congrArg Subtype.val hrs) ⟨r.1 + 1, by omega⟩
    have := r.2; have := s.2; simp only [permSwapVec_apply] at h0 h1; by_contra hne
    have hrs_val : r.1 ≠ s.1 := fun h ↦ hne (Fin.ext h)
    split_ifs at h0 h1 <;> first | omega | exact absurd h0 (by decide) | exact absurd h1 (by decide)
  · have := r.2; have := s.2; rw [polarBilin_permSwapVec r s hrs]
    split_ifs with h <;> simp at * <;> omega

/-- Basis of `permEvenSubspace (2 * m + 1)` formed by the adjacent swap vectors `permSwapVec`. -/
noncomputable def permSwapBasis (m : ℕ) (hm : 1 ≤ m) :
    Module.Basis (Fin (2 * m)) (ZMod 2) (permEvenSubspace (2 * m + 1)) := by
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have hfinrank : Module.finrank (ZMod 2) (permEvenSubspace (2 * m + 1)) = 2 * m := by
    let φ : (Fin (2 * m + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x ↦ ∑ i : Fin (2 * m + 1), x i
        map_add' := fun _ _ ↦ Finset.sum_add_distrib
        map_smul' := fun _ _ ↦ by simp [← Finset.mul_sum] }
    have htop : LinearMap.range φ = ⊤ :=
      eq_top_iff.mpr fun c _ ↦ ⟨Pi.single ⟨0, by omega⟩ c, by simp [φ]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [htop, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrn
    change 1 + Module.finrank (ZMod 2) (permEvenSubspace (2 * m + 1)) = 2 * m + 1 at hrn; omega
  have hli : LinearIndependent (ZMod 2) (permSwapVec (2 * m + 1)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc_val : ∀ idx : Fin (2 * m + 1),
        ∑ r : Fin (2 * m + 1 - 1), c r * (permSwapVec (2 * m + 1) r).1 idx = 0 := fun idx ↦ by
      have h : (∑ r, c r • permSwapVec (2 * m + 1) r : permEvenSubspace _).1 idx = 0 :=
        congrFun (congrArg Subtype.val hc) idx
      rw [Submodule.coe_sum, Finset.sum_apply] at h
      exact h
    have hzero : ∀ k (hk : k < 2 * m), c ⟨k, hk⟩ = 0 := by
      intro k; induction k with
      | zero =>
        intro hk; have h0 := hc_val ⟨0, by omega⟩
        rw [Finset.sum_eq_single ⟨0, hk⟩] at h0
        · simp only [permSwapVec_apply, ↓reduceIte,
            show ¬ ((0 : ℕ) = 0 + 1) by omega, add_zero, mul_one] at h0
          exact h0
        · intro r _ hr; have := r.2
          have hr0 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
          rw [permSwapVec_apply]; dsimp only
          rw [ite_eq_right (show ¬ (0 = r.1) from hr0.symm),
            ite_eq_right (by omega), add_zero, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      | succ k ih =>
        intro hk; have hk0 := hc_val ⟨k + 1, by omega⟩
        rw [Finset.sum_eq_single ⟨k + 1, hk⟩] at hk0
        · simp only [permSwapVec_apply, ↓reduceIte,
            show ¬ (k + 1 = k + 1 + 1) by omega, add_zero, mul_one] at hk0
          exact hk0
        · intro r _ hr; have := r.2; by_cases hrk : r.1 = k
          · rw [show r = ⟨k, by omega⟩ from Fin.ext hrk, ih (by omega), zero_mul]
          · have hrk1 : r.1 ≠ k + 1 := fun h ↦ hr (Fin.ext h)
            rw [permSwapVec_apply]; dsimp only
            rw [ite_eq_right (show ¬ (k + 1 = r.1) from hrk1.symm),
              ite_eq_right (by omega), add_zero, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    exact fun r ↦ hzero r.1 r.2
  exact basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfinrank])

lemma permSwapBasis_apply (m : ℕ) (hm : 1 ≤ m) (i : Fin (2 * m)) :
    permSwapBasis m hm i = permSwapVec (2 * m + 1) i := by
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  dsimp only [permSwapBasis]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i

lemma polarBilin_permEvenForm_nondegenerate (m : ℕ) :
    (permEvenForm (2 * m + 1)).polarBilin.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticForm.isAlt_polarBilin (permEvenForm (2 * m + 1))).isRefl).mpr fun x hx ↦ ?_
  have heq_const : ∀ r : Fin (2 * m), x.1 ⟨r.1, by omega⟩ = x.1 ⟨r.1 + 1, by omega⟩ := by
    intro r; have := r.2; have h0 := hx (permSwapVec (2 * m + 1) r)
    rw [polarBilin_permEvenForm] at h0; simp only [permSwapVec_apply] at h0
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero] at h0
    rw [Finset.sum_eq_single (⟨r.1, by omega⟩ : Fin (2 * m + 1))
        (fun b _ hb ↦ by simp [show b.1 ≠ r.1 from fun h ↦ hb (Fin.ext h)]) (by simp),
      Finset.sum_eq_single (⟨r.1 + 1, by omega⟩ : Fin (2 * m + 1))
        (fun b _ hb ↦ by simp [show b.1 ≠ r.1 + 1 from fun h ↦ hb (Fin.ext h)]) (by simp)] at h0
    have h1 := congrArg (· + x.1 ⟨r.1 + 1, by omega⟩) h0
    simpa [add_assoc, CharTwo.add_self_eq_zero] using h1
  have hall_eq : ∀ i : Fin (2 * m + 1), x.1 i = x.1 ⟨0, by omega⟩ := by
    intro i; obtain ⟨k, hk⟩ := i
    induction k with
    | zero => rfl
    | succ k ih => exact (heq_const ⟨k, by omega⟩).symm.trans (ih (by omega))
  have hodd_sum : x.1 ⟨0, by omega⟩ = 0 := by
    have h1 : (∑ i : Fin (2 * m + 1), x.1 i) = (2 * m + 1 : ZMod 2) * x.1 ⟨0, by omega⟩ := by
      simp [hall_eq]
    rw [x.2, show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add, one_mul] at h1; exact h1.symm
  ext i; rw [hall_eq i, hodd_sum]; rfl

private def permEvenAdjVec (m : ℕ) : ℕ → permEvenSubspace (2 * m + 1)
  | 0 => if h : 0 < 2 * m then permSwapVec (2 * m + 1) ⟨0, h⟩ else 0
  | r + 1 =>
    if h : 2 * (r + 1) < 2 * m then
      permSwapVec (2 * m + 1) ⟨2 * (r + 1), h⟩ + permEvenAdjVec m r
    else 0

private lemma polarBilin_permEvenAdjVec_permSwapVec (m r : ℕ) (hr : r < m) (k : Fin (2 * m)) :
    (permEvenForm (2 * m + 1)).polarBilin
      (permEvenAdjVec m r) (permSwapVec (2 * m + 1) k) =
      if k.1 = 2 * r + 1 then 1 else 0 := by
  induction r with
  | zero =>
    have h0 : 0 < 2 * m := by omega
    simp only [permEvenAdjVec, h0, ↓reduceDIte]
    by_cases hk0 : k = ⟨0, h0⟩
    · subst hk0; rw [QuadraticForm.isAlt_polarBilin]; simp
    · rw [polarBilin_permSwapVec _ _ (Ne.symm hk0)]; dsimp only
      have hk_ne0 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      by_cases hk1 : k.1 = 1
      · rw [ite_eq_left (Or.inl (by omega)), ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ r ih =>
    have h2 : 2 * (r + 1) < 2 * m := by omega
    simp only [permEvenAdjVec, h2, ↓reduceDIte, map_add, LinearMap.add_apply, ih (by omega)]
    by_cases hk2 : k = ⟨2 * (r + 1), h2⟩
    · subst hk2; rw [QuadraticForm.isAlt_polarBilin]
      dsimp only; simp [show ¬ (2 * (r + 1) = 2 * r + 1) by omega]
    · rw [polarBilin_permSwapVec _ _ (Ne.symm hk2)]; dsimp only
      have hk_ne2 : k.1 ≠ 2 * (r + 1) := fun h ↦ hk2 (Fin.ext h)
      by_cases hk1 : k.1 = 2 * r + 1
      · simp only [hk1, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, or_true, ↓reduceIte,
          show 2 * r + 1 ≠ 2 * (r + 1) + 1 by omega]
        decide
      · by_cases hk3 : k.1 = 2 * (r + 1) + 1
        · simp only [hk3, true_or, ↓reduceIte, show 2 * (r + 1) + 1 ≠ 2 * r + 1 by omega]
          decide
        · simp [hk1, hk3, show ¬ (2 * (r + 1) + 1 = k.1 ∨ k.1 + 1 = 2 * (r + 1)) by omega]

private lemma polarBilin_permEvenAdjVec_self (m r s : ℕ) (hr : r < m) (hs : s < m) :
    (permEvenForm (2 * m + 1)).polarBilin
      (permEvenAdjVec m r) (permEvenAdjVec m s) = 0 := by
  induction s with
  | zero =>
    have h0 : 0 < 2 * m := by omega
    simp only [permEvenAdjVec, h0, ↓reduceDIte, polarBilin_permEvenAdjVec_permSwapVec m r hr]
    exact ite_eq_right (by omega)
  | succ s ih =>
    have h2 : 2 * (s + 1) < 2 * m := by omega
    simp only [permEvenAdjVec, h2, ↓reduceDIte, map_add,
      polarBilin_permEvenAdjVec_permSwapVec m r hr, ih (by omega), add_zero]
    exact ite_eq_right (by omega)

private lemma permEvenForm_permEvenAdjVec (m r : ℕ) (hr : r < m) :
    permEvenForm (2 * m + 1) (permEvenAdjVec m r) = if Even r then 1 else 0 := by
  induction r with
  | zero =>
    have h0 : 0 < 2 * m := by omega
    simp only [permEvenAdjVec, h0, ↓reduceDIte, show Even 0 by decide, ↓reduceIte]
    exact permEvenForm_permSwapVec ⟨0, h0⟩
  | succ r ih =>
    have h2 : 2 * (r + 1) < 2 * m := by omega
    simp only [permEvenAdjVec, h2, ↓reduceDIte, QuadraticMap.map_add,
      permEvenForm_permSwapVec, ih (by omega), ← polarBilin_apply_apply]
    rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply,
      polarBilin_permEvenAdjVec_permSwapVec m r (by omega)]
    simp only [show ¬ (2 * (r + 1) = 2 * r + 1) by omega, ↓reduceIte, add_zero, Nat.even_add_one]
    by_cases hev : Even r <;> simp [hev, CharTwo.add_self_eq_zero]

private def sympPairVec (m : ℕ) (j : Fin (2 * m)) : permEvenSubspace (2 * m + 1) :=
  if Even j.1 then permEvenAdjVec m (j.1 / 2)
  else permSwapVec (2 * m + 1) ⟨2 * (j.1 / 2) + 1, by have := j.2; omega⟩

private lemma linearIndependent_sympPairVec (m : ℕ) :
    LinearIndependent (ZMod 2) (sympPairVec m) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hjlt : j.1 < 2 * m := j.2
  by_cases hjev : Even j.1
  · have hjev_mod : j.1 % 2 = 0 := Nat.even_iff.mp hjev
    have hpair := congrArg (fun x ↦ (permEvenForm (2 * m + 1)).polarBilin x
      (permSwapVec (2 * m + 1) ⟨2 * (j.1 / 2) + 1, by omega⟩)) hc
    rw [map_zero, LinearMap.zero_apply, map_sum, LinearMap.sum_apply,
      Finset.sum_eq_single j] at hpair
    · simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, sympPairVec, hjev,
        ↓reduceIte, polarBilin_permEvenAdjVec_permSwapVec m (j.1 / 2) (by omega),
        mul_one] at hpair
      exact hpair
    · intro i _ hij; have hilt : i.1 < 2 * m := i.2
      rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
      suffices horth : (permEvenForm (2 * m + 1)).polarBilin (sympPairVec m i)
          (permSwapVec (2 * m + 1) ⟨2 * (j.1 / 2) + 1, by omega⟩) = 0 by rw [horth, mul_zero]
      dsimp only [sympPairVec]; split_ifs with hiev
      · have hiev_mod : i.1 % 2 = 0 := Nat.even_iff.mp hiev
        rw [polarBilin_permEvenAdjVec_permSwapVec m (i.1 / 2) (by omega)]
        have hne : i.1 / 2 ≠ j.1 / 2 := fun h ↦ hij (Fin.ext (by omega))
        dsimp only; split_ifs <;> first | omega | rfl
      · have hiev_mod : i.1 % 2 ≠ 0 := fun h ↦ hiev (Nat.even_iff.mpr h)
        by_cases heq : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * m)) =
            ⟨2 * (j.1 / 2) + 1, by omega⟩
        · rw [heq, QuadraticForm.isAlt_polarBilin]
        · rw [polarBilin_permSwapVec _ _ heq]; dsimp only; split_ifs <;> first | omega | rfl
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · have hjev_mod : j.1 % 2 ≠ 0 := fun h ↦ hjev (Nat.even_iff.mpr h)
    have hpair := congrArg (fun x ↦ (permEvenForm (2 * m + 1)).polarBilin
      (permEvenAdjVec m (j.1 / 2)) x) hc
    rw [map_zero, map_sum, Finset.sum_eq_single j] at hpair
    · simp only [map_smul, smul_eq_mul, sympPairVec, hjev, ↓reduceIte,
        polarBilin_permEvenAdjVec_permSwapVec m (j.1 / 2) (by omega), mul_one] at hpair
      exact hpair
    · intro i _ hij; have hilt : i.1 < 2 * m := i.2
      rw [map_smul, smul_eq_mul]
      suffices horth : (permEvenForm (2 * m + 1)).polarBilin (permEvenAdjVec m (j.1 / 2))
          (sympPairVec m i) = 0 by rw [horth, mul_zero]
      dsimp only [sympPairVec]; split_ifs with hiev
      · exact polarBilin_permEvenAdjVec_self m (j.1 / 2) (i.1 / 2) (by omega) (by omega)
      · have hiev_mod : i.1 % 2 ≠ 0 := fun h ↦ hiev (Nat.even_iff.mpr h)
        rw [polarBilin_permEvenAdjVec_permSwapVec m (j.1 / 2) (by omega)]
        have hne : i.1 / 2 ≠ j.1 / 2 := fun h ↦ hij (Fin.ext (by omega))
        dsimp only; split_ifs <;> first | omega | rfl
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private noncomputable def sympPairBasis (m : ℕ) (hm : 1 ≤ m) :
    Module.Basis (Fin (2 * m)) (ZMod 2) (permEvenSubspace (2 * m + 1)) := by
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  exact basisOfLinearIndependentOfCardEqFinrank (linearIndependent_sympPairVec m) (by
    rw [Fintype.card_fin]; have h1 := Module.finrank_eq_card_basis (permSwapBasis m hm)
    rwa [Fintype.card_fin, eq_comm] at h1)

private lemma sympPairBasis_apply (m : ℕ) (hm : 1 ≤ m) (j : Fin (2 * m)) :
    sympPairBasis m hm j = sympPairVec m j := by
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  dsimp only [sympPairBasis]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) j

private lemma equivalent_permEvenForm_zero :
    (permEvenForm 1).Equivalent (QuadraticForm.stdPlusZMod2 0) := by
  have hsub1 : Subsingleton (permEvenSubspace 1) :=
    ⟨fun x y ↦ Subtype.ext (funext fun i ↦ by
      fin_cases i
      have hx0 : x.1 0 = 0 := by
        have h : ∑ i : Fin 1, x.1 i = 0 := x.2
        rwa [Fin.sum_univ_one] at h
      have hy0 : y.1 0 = 0 := by
        have h : ∑ i : Fin 1, y.1 i = 0 := y.2
        rwa [Fin.sum_univ_one] at h
      exact hx0.trans hy0.symm)⟩
  have hsub0 : Subsingleton (Fin (2 * 0) → ZMod 2) :=
    ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  exact ⟨{ toLinearEquiv := LinearEquiv.ofSubsingleton _ _
           map_app' := fun x ↦ by
             rw [Subsingleton.elim x 0,
               Subsingleton.elim ((LinearEquiv.ofSubsingleton _ _).toFun 0) 0,
               map_zero, map_zero] }⟩

private lemma equivalent_permEvenForm_one :
    (permEvenForm 3).Equivalent (QuadraticForm.stdMinusZMod2 0) := by
  let b0 : Module.Basis (Fin 2) (ZMod 2) (Fin 2 → ZMod 2) := Pi.basisFun (ZMod 2) (Fin 2)
  refine equivalent_of_basis_eq (sympPairBasis 1 le_rfl) b0 (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · rw [sympPairBasis_apply 1 le_rfl i]; simp only [b0, Pi.basisFun_apply]
    fin_cases i <;> decide
  · rw [sympPairBasis_apply 1 le_rfl i, sympPairBasis_apply 1 le_rfl j]
    simp only [b0, Pi.basisFun_apply]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private theorem equivalent_permEvenForm_succ_succ (m : ℕ) (hm : 1 ≤ m) :
    (permEvenForm (2 * (m + 2) + 1)).Equivalent
      ((QuadraticForm.stdMinusZMod2 1).prod (permEvenForm (2 * m + 1))) := by
  let vecs : Fin (4 + 2 * m) → permEvenSubspace (2 * (m + 2) + 1) := fun j ↦
    if j.1 = 0 then permEvenAdjVec (m + 2) 0
    else if j.1 = 1 then permSwapVec (2 * (m + 2) + 1) ⟨1, by omega⟩
    else if j.1 = 2 then permEvenAdjVec (m + 2) 1
    else if j.1 = 3 then
      permEvenAdjVec (m + 2) 1 + permSwapVec (2 * (m + 2) + 1) ⟨3, by omega⟩
    else sympPairVec (m + 2) ⟨j.1, by have := j.2; omega⟩
  have hli : LinearIndependent (ZMod 2) vecs := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hrest : ∀ j : Fin (4 + 2 * m), j.1 ≠ 3 → c j = 0 := by
      intro j hj3
      have hc' : ∑ i : Fin (4 + 2 * m),
          (if i.1 = 2 then c ⟨2, by omega⟩ + c ⟨3, by omega⟩ else c i) •
            sympPairVec (m + 2) ⟨i.1, by have := i.2; omega⟩ = 0 := by
        rw [← hc]
        have h3 : (∑ i ∈ (Finset.univ.erase ⟨2, by omega⟩).erase ⟨3, by omega⟩,
            (if i.1 = 2 then c ⟨2, by omega⟩ + c ⟨3, by omega⟩ else c i) •
              sympPairVec (m + 2) ⟨i.1, by have := i.2; omega⟩) =
            ∑ i ∈ (Finset.univ.erase ⟨2, by omega⟩).erase ⟨3, by omega⟩, c i • vecs i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi2 : i.1 ≠ 2 :=
            fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
          have hi3 : i.1 ≠ 3 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi2]
          congr 1; dsimp only [vecs]
          by_cases hi0 : i.1 = 0
          · simp [hi0, sympPairVec]
          · by_cases hi1 : i.1 = 1
            · simp [hi1, sympPairVec]
            · simp [hi0, hi1, hi2, hi3]
        have hne32 : (⟨3, by omega⟩ : Fin (4 + 2 * m)) ≠ ⟨2, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨2, by omega⟩ : Fin (4 + 2 * m))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨hne32, Finset.mem_univ (⟨3, by omega⟩ : Fin (4 + 2 * m))⟩),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ c i • vecs i)
            (Finset.mem_univ (⟨2, by omega⟩ : Fin (4 + 2 * m))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨hne32, Finset.mem_univ (⟨3, by omega⟩ : Fin (4 + 2 * m))⟩), h3]
        simp only [vecs, sympPairVec, show ¬ ((2 : ℕ) = 0) by omega, show ¬ ((2 : ℕ) = 1) by omega,
          show ¬ ((3 : ℕ) = 0) by omega, show ¬ ((3 : ℕ) = 1) by omega,
          show ¬ ((3 : ℕ) = 2) by omega, ↓reduceIte, show Even 2 by decide,
          show ¬ Even 3 by decide]
        module
      let eqv := finCongr (show 2 * (m + 2) = 4 + 2 * m by omega)
      have hc'' : ∑ k : Fin (2 * (m + 2)),
          (if k.1 = 2 then c ⟨2, by omega⟩ + c ⟨3, by omega⟩ else c (eqv k)) •
            sympPairVec (m + 2) k = 0 := by
        rw [← hc', ← Equiv.sum_comp eqv]
        exact Finset.sum_congr rfl fun k _ ↦ rfl
      have hcoeff := Fintype.linearIndependent_iff.mp (linearIndependent_sympPairVec (m + 2)) _ hc''
        ⟨j.1, by have := j.2; omega⟩
      have hjeqv : eqv ⟨j.1, by have := j.2; omega⟩ = j := Fin.ext rfl
      rw [hjeqv] at hcoeff
      by_cases hj2 : j.1 = 2
      · have h30 : c ⟨3, by omega⟩ = 0 := by
          have h := Fintype.linearIndependent_iff.mp (linearIndependent_sympPairVec (m + 2)) _ hc''
            ⟨3, by omega⟩
          simpa [eqv] using h
        rw [show j = ⟨2, by omega⟩ from Fin.ext hj2]
        simpa [hj2, h30] using hcoeff
      · simpa [hj2] using hcoeff
    intro j
    by_cases hj3 : j.1 = 3
    · rw [show j = ⟨3, by omega⟩ from Fin.ext hj3]
      rw [Finset.sum_eq_single ⟨3, by omega⟩ (fun i _ hi ↦ by
        rw [hrest i (fun h ↦ hi (Fin.ext h)), zero_smul]) (by simp)] at hc
      have h3ne : vecs ⟨3, by omega⟩ ≠ 0 := fun h ↦ by
        have hp := congrArg ((permEvenForm (2 * (m + 2) + 1)).polarBilin
          (permEvenAdjVec (m + 2) 1)) h
        rw [map_zero] at hp; dsimp only [vecs] at hp
        simp only [show ¬ ((3 : ℕ) = 0) by omega, show ¬ ((3 : ℕ) = 1) by omega,
          show ¬ ((3 : ℕ) = 2) by omega, ↓reduceIte, map_add,
          polarBilin_permEvenAdjVec_self (m + 2) 1 1 (by omega) (by omega), zero_add,
          polarBilin_permEvenAdjVec_permSwapVec (m + 2) 1 (by omega)] at hp
        exact one_ne_zero hp
      exact (smul_eq_zero.mp hc).resolve_right h3ne
    · exact hrest j hj3
  have : Nonempty (Fin (4 + 2 * m)) := ⟨⟨0, by omega⟩⟩
  let bNew := basisOfLinearIndependentOfCardEqFinrank hli (by
    rw [Fintype.card_fin]
    have h1 := Module.finrank_eq_card_basis (permSwapBasis (m + 2) (by omega))
    rw [Fintype.card_fin] at h1; omega)
  let eIdx : Fin 4 ⊕ Fin (2 * m) ≃ Fin (4 + 2 * m) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let bProd := ((Pi.basisFun (ZMod 2) (Fin 4)).prod (sympPairBasis m hm)).reindex eIdx
  have hbProd_lt : ∀ {j : ℕ} (hj : j < 4),
      bProd ⟨j, by omega⟩ = (Pi.single ⟨j, hj⟩ 1, 0) := by
    intro j hj
    rw [Module.Basis.reindex_apply, show eIdx.symm ⟨j, by omega⟩ = Sum.inl ⟨j, hj⟩ from
      eIdx.injective (by ext; simp [eIdx])]
    simp [Module.Basis.prod_apply, Pi.basisFun_apply]
  have hbProd_ge : ∀ {j : ℕ} (hj4 : ¬ j < 4) (hj : j < 4 + 2 * m),
      bProd ⟨j, hj⟩ = (0, sympPairVec m ⟨j - 4, by omega⟩) := by
    intro j hj4 hj
    rw [Module.Basis.reindex_apply, show eIdx.symm ⟨j, hj⟩ = Sum.inr ⟨j - 4, by omega⟩ from
      eIdx.injective (by ext; simp [eIdx]; omega)]
    simp [Module.Basis.prod_apply, sympPairBasis_apply]
  have hbNew_apply : ∀ j : Fin (4 + 2 * m), bNew j = vecs j :=
    fun j ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) j
  have hQ_match : ∀ j : Fin (4 + 2 * m),
      permEvenForm (2 * (m + 2) + 1) (bNew j) =
        ((QuadraticForm.stdMinusZMod2 1).prod (permEvenForm (2 * m + 1))) (bProd j) := by
    intro j; have hjlt := j.2; rw [hbNew_apply]
    by_cases hj : j.1 < 4
    · rw [hbProd_lt hj]; dsimp only [vecs]
      rcases j with ⟨jv, _⟩; interval_cases jv
      · simp only [↓reduceIte, permEvenForm_permEvenAdjVec (m + 2) 0 (by omega),
          show Even 0 by decide]
        have : (⟨0, hj⟩ : Fin 4) = 0 := rfl
        rw [this]; simp only [QuadraticMap.prod_apply, map_zero, add_zero]; decide
      · simp only [show ¬ ((1 : ℕ) = 0) by omega, ↓reduceIte, permEvenForm_permSwapVec]
        have : (⟨1, hj⟩ : Fin 4) = 1 := rfl
        rw [this]; simp only [QuadraticMap.prod_apply, map_zero, add_zero]; decide
      · simp only [show ¬ ((2 : ℕ) = 0) by omega, show ¬ ((2 : ℕ) = 1) by omega, ↓reduceIte,
          permEvenForm_permEvenAdjVec (m + 2) 1 (by omega), show ¬ Even 1 by decide]
        have : (⟨2, hj⟩ : Fin 4) = 2 := rfl
        rw [this]; simp only [QuadraticMap.prod_apply, map_zero, add_zero]; decide
      · simp only [show ¬ ((3 : ℕ) = 0) by omega, show ¬ ((3 : ℕ) = 1) by omega,
          show ¬ ((3 : ℕ) = 2) by omega, ↓reduceIte, QuadraticMap.map_add,
          permEvenForm_permEvenAdjVec (m + 2) 1 (by omega), show ¬ Even 1 by decide,
          permEvenForm_permSwapVec, ← polarBilin_apply_apply,
          polarBilin_permEvenAdjVec_permSwapVec (m + 2) 1 (by omega),
          QuadraticMap.prod_apply, map_zero, add_zero]
        have : (⟨3, hj⟩ : Fin 4) = 3 := rfl
        rw [this]; decide
    · rw [hbProd_ge hj hjlt]
      change permEvenForm (2 * (m + 2) + 1) (vecs j) =
        ((QuadraticForm.stdMinusZMod2 1).prod (permEvenForm (2 * m + 1)))
          (0, sympPairVec m ⟨j.1 - 4, by omega⟩)
      dsimp only [vecs, sympPairVec]
      simp only [show ¬ (j.1 = 0) by omega, show ¬ (j.1 = 1) by omega,
        show ¬ (j.1 = 2) by omega, show ¬ (j.1 = 3) by omega, ↓reduceIte,
        QuadraticMap.prod_apply, map_zero, zero_add]
      by_cases hjev : Even j.1
      · have hjev_mod : j.1 % 2 = 0 := Nat.even_iff.mp hjev
        have hjev_sub : Even (j.1 - 4) := Nat.even_iff.mpr (by omega)
        have hjev' : Even ((j.1 - 4) / 2) ↔ Even (j.1 / 2) := by
          simp only [Nat.even_iff]; omega
        simp only [hjev, hjev_sub, ↓reduceIte]
        rw [permEvenForm_permEvenAdjVec (m + 2) (j.1 / 2) (by omega),
          permEvenForm_permEvenAdjVec m ((j.1 - 4) / 2) (by omega)]
        by_cases hj2 : Even (j.1 / 2)
        · rw [ite_eq_left hj2, ite_eq_left (hjev'.mpr hj2)]
        · rw [ite_eq_right hj2, ite_eq_right (fun h ↦ hj2 (hjev'.mp h))]
      · have hjev_mod : j.1 % 2 ≠ 0 := fun h ↦ hjev (Nat.even_iff.mpr h)
        have hjodd' : ¬ Even (j.1 - 4) := fun h ↦ by have := Nat.even_iff.mp h; omega
        simp only [hjev, hjodd', ↓reduceIte, permEvenForm_permSwapVec]
  have hB_match : ∀ i j : Fin (4 + 2 * m), i ≠ j →
      (permEvenForm (2 * (m + 2) + 1)).polarBilin (bNew i) (bNew j) =
        ((QuadraticForm.stdMinusZMod2 1).prod (permEvenForm (2 * m + 1))).polarBilin
          (bProd i) (bProd j) := by
    suffices hlt_case : ∀ i j : Fin (4 + 2 * m), i.1 < j.1 →
        (permEvenForm (2 * (m + 2) + 1)).polarBilin (bNew i) (bNew j) =
          ((QuadraticForm.stdMinusZMod2 1).prod (permEvenForm (2 * m + 1))).polarBilin
            (bProd i) (bProd j) by
      intro i j hij; rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with h | h
      · exact hlt_case i j h
      · rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply, hlt_case j i h,
          polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply]
    intro i j hij; have hilt := i.2; have hjlt := j.2
    rw [hbNew_apply i, hbNew_apply j]
    have horth_low_high : ∀ {a b : ℕ} (ha : a < 4) (hb4 : ¬ b < 4) (hb : b < 4 + 2 * m),
        (permEvenForm (2 * (m + 2) + 1)).polarBilin
          (vecs ⟨a, by omega⟩) (vecs ⟨b, hb⟩) = 0 := by
      intro a b ha hb4 hb
      dsimp only [vecs, sympPairVec]
      have hb_not : b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 2 ∧ b ≠ 3 := ⟨by omega, by omega, by omega, by omega⟩
      simp only [hb_not.1, hb_not.2.1, hb_not.2.2.1, hb_not.2.2.2, ↓reduceIte]
      by_cases hbev : Even b
      · simp only [hbev, ↓reduceIte]
        interval_cases a
        · simp only [↓reduceIte]
          exact polarBilin_permEvenAdjVec_self (m + 2) 0 (b / 2) (by omega) (by omega)
        · simp only [show ¬ ((1 : ℕ) = 0) by omega, ↓reduceIte]
          rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply,
            polarBilin_permEvenAdjVec_permSwapVec (m + 2) (b / 2) (by omega)]
          exact ite_eq_right (by dsimp only; omega)
        · simp only [show ¬ ((2 : ℕ) = 0) by omega, show ¬ ((2 : ℕ) = 1) by omega, ↓reduceIte]
          exact polarBilin_permEvenAdjVec_self (m + 2) 1 (b / 2) (by omega) (by omega)
        · simp only [show ¬ ((3 : ℕ) = 0) by omega, show ¬ ((3 : ℕ) = 1) by omega,
            show ¬ ((3 : ℕ) = 2) by omega, ↓reduceIte, map_add, LinearMap.add_apply,
            polarBilin_permEvenAdjVec_self (m + 2) 1 (b / 2) (by omega) (by omega), zero_add]
          rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply,
            polarBilin_permEvenAdjVec_permSwapVec (m + 2) (b / 2) (by omega)]
          exact ite_eq_right (by dsimp only; omega)
      · simp only [hbev, ↓reduceIte]
        interval_cases a
        · simp only [↓reduceIte]
          rw [polarBilin_permEvenAdjVec_permSwapVec (m + 2) 0 (by omega)]
          dsimp only; split_ifs <;> first | omega | rfl
        · simp only [show ¬ ((1 : ℕ) = 0) by omega, ↓reduceIte]
          rw [polarBilin_permSwapVec _ _ (fun h ↦ by have := Fin.mk.inj h; omega)]
          dsimp only; split_ifs <;> first | omega | rfl
        · simp only [show ¬ ((2 : ℕ) = 0) by omega, show ¬ ((2 : ℕ) = 1) by omega, ↓reduceIte]
          rw [polarBilin_permEvenAdjVec_permSwapVec (m + 2) 1 (by omega)]
          dsimp only; split_ifs <;> first | omega | rfl
        · simp only [show ¬ ((3 : ℕ) = 0) by omega, show ¬ ((3 : ℕ) = 1) by omega,
            show ¬ ((3 : ℕ) = 2) by omega, ↓reduceIte, map_add, LinearMap.add_apply,
            polarBilin_permEvenAdjVec_permSwapVec (m + 2) 1 (by omega)]
          simp only [show ¬ (2 * (b / 2) + 1 = 3) by omega, ↓reduceIte, zero_add]
          rw [polarBilin_permSwapVec _ _ (fun h ↦ by have := Fin.mk.inj h; omega)]
          dsimp only; split_ifs <;> first | omega | rfl
    by_cases hj4 : j.1 < 4
    · have hi4 : i.1 < 4 := by omega
      rw [hbProd_lt hi4, hbProd_lt hj4]
      change (permEvenForm (2 * (m + 2) + 1)).polarBilin (vecs i) (vecs j) =
        ((QuadraticForm.stdMinusZMod2 1).prod (permEvenForm (2 * m + 1))).polarBilin
          (Pi.single ⟨i.1, hi4⟩ 1, 0) (Pi.single ⟨j.1, hj4⟩ 1, 0)
      simp only [polarBilin_prod_apply, map_zero, add_zero]
      rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
      interval_cases iv <;> interval_cases jv <;> try omega
      · dsimp only [vecs]
        simp only [↓reduceIte, Nat.reduceEqDiff,
          polarBilin_permEvenAdjVec_permSwapVec (m + 2) 0 (by omega),
          Nat.reduceMul, Nat.reduceAdd]
        have h0 : (⟨0, hi4⟩ : Fin 4) = 0 := rfl; have h1 : (⟨1, hj4⟩ : Fin 4) = 1 := rfl
        rw [h0, h1]; decide
      · dsimp only [vecs]
        simp only [↓reduceIte, Nat.reduceEqDiff,
          polarBilin_permEvenAdjVec_self (m + 2) 0 1 (by omega) (by omega)]
        have h0 : (⟨0, hi4⟩ : Fin 4) = 0 := rfl; have h2 : (⟨2, hj4⟩ : Fin 4) = 2 := rfl
        rw [h0, h2]; decide
      · dsimp only [vecs]
        simp only [↓reduceIte, Nat.reduceEqDiff, map_add,
          polarBilin_permEvenAdjVec_self (m + 2) 0 1 (by omega) (by omega),
          polarBilin_permEvenAdjVec_permSwapVec (m + 2) 0 (by omega),
          Nat.reduceMul, Nat.reduceAdd, add_zero]
        have h0 : (⟨0, hi4⟩ : Fin 4) = 0 := rfl; have h3 : (⟨3, hj4⟩ : Fin 4) = 3 := rfl
        rw [h0, h3]; decide
      · dsimp only [vecs]
        simp only [↓reduceIte, Nat.reduceEqDiff]
        rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply,
          polarBilin_permEvenAdjVec_permSwapVec (m + 2) 1 (by omega)]
        simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
        have h1 : (⟨1, hi4⟩ : Fin 4) = 1 := rfl; have h2 : (⟨2, hj4⟩ : Fin 4) = 2 := rfl
        rw [h1, h2]; decide
      · dsimp only [vecs]
        simp only [↓reduceIte, Nat.reduceEqDiff, map_add]
        have hne13 : (⟨1, by omega⟩ : Fin (2 * (m + 2) + 1 - 1)) ≠ ⟨3, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp only; omega)
        rw [polarBilin_apply_apply, polar_comm (permEvenForm (2 * (m + 2) + 1)),
          ← polarBilin_apply_apply, polarBilin_permEvenAdjVec_permSwapVec (m + 2) 1 (by omega),
          polarBilin_permSwapVec _ _ hne13]
        simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, or_self,
          ↓reduceIte, add_zero]
        have h1 : (⟨1, hi4⟩ : Fin 4) = 1 := rfl; have h3 : (⟨3, hj4⟩ : Fin 4) = 3 := rfl
        rw [h1, h3]; decide
      · dsimp only [vecs]
        simp only [↓reduceIte, Nat.reduceEqDiff, map_add,
          polarBilin_permEvenAdjVec_self (m + 2) 1 1 (by omega) (by omega), zero_add,
          polarBilin_permEvenAdjVec_permSwapVec (m + 2) 1 (by omega),
          Nat.reduceMul, Nat.reduceAdd]
        have h2 : (⟨2, hi4⟩ : Fin 4) = 2 := rfl; have h3 : (⟨3, hj4⟩ : Fin 4) = 3 := rfl
        rw [h2, h3]; decide
    · by_cases hi4 : i.1 < 4
      · rw [hbProd_lt hi4, hbProd_ge hj4 hjlt]
        change (permEvenForm (2 * (m + 2) + 1)).polarBilin (vecs i) (vecs j) =
          ((QuadraticForm.stdMinusZMod2 1).prod (permEvenForm (2 * m + 1))).polarBilin
            (Pi.single ⟨i.1, hi4⟩ 1, 0) (0, sympPairVec m ⟨j.1 - 4, by omega⟩)
        simp only [polarBilin_prod_apply, map_zero, LinearMap.zero_apply, add_zero]
        exact horth_low_high hi4 hj4 hjlt
      · rw [hbProd_ge hi4 hilt, hbProd_ge hj4 hjlt]
        change (permEvenForm (2 * (m + 2) + 1)).polarBilin (vecs i) (vecs j) =
          ((QuadraticForm.stdMinusZMod2 1).prod (permEvenForm (2 * m + 1))).polarBilin
            (0, sympPairVec m ⟨i.1 - 4, by omega⟩) (0, sympPairVec m ⟨j.1 - 4, by omega⟩)
        dsimp only [vecs, sympPairVec]
        simp only [show ¬ (i.1 = 0) by omega, show ¬ (i.1 = 1) by omega,
          show ¬ (i.1 = 2) by omega, show ¬ (i.1 = 3) by omega,
          show ¬ (j.1 = 0) by omega, show ¬ (j.1 = 1) by omega,
          show ¬ (j.1 = 2) by omega, show ¬ (j.1 = 3) by omega, ↓reduceIte,
          polarBilin_prod_apply, map_zero, zero_add]
        by_cases hiev : Even i.1 <;> by_cases hjev : Even j.1
        · have hiev_mod : i.1 % 2 = 0 := Nat.even_iff.mp hiev
          have hjev_mod : j.1 % 2 = 0 := Nat.even_iff.mp hjev
          have hiev' : Even (i.1 - 4) := Nat.even_iff.mpr (by omega)
          have hjev' : Even (j.1 - 4) := Nat.even_iff.mpr (by omega)
          rw [ite_eq_left hiev, ite_eq_left hjev, ite_eq_left hiev', ite_eq_left hjev',
            polarBilin_permEvenAdjVec_self (m + 2) _ _ (by omega) (by omega),
            polarBilin_permEvenAdjVec_self m _ _ (by omega) (by omega)]
        · have hiev_mod : i.1 % 2 = 0 := Nat.even_iff.mp hiev
          have hjev_mod : j.1 % 2 ≠ 0 := fun h ↦ hjev (Nat.even_iff.mpr h)
          have hiev' : Even (i.1 - 4) := Nat.even_iff.mpr (by omega)
          have hjev' : ¬ Even (j.1 - 4) := fun h ↦ by have := Nat.even_iff.mp h; omega
          rw [ite_eq_left hiev, ite_eq_right hjev, ite_eq_left hiev', ite_eq_right hjev',
            polarBilin_permEvenAdjVec_permSwapVec (m + 2) (i.1 / 2) (by omega),
            polarBilin_permEvenAdjVec_permSwapVec m ((i.1 - 4) / 2) (by omega)]
          dsimp only; split_ifs <;> first | omega | rfl
        · have hiev_mod : i.1 % 2 ≠ 0 := fun h ↦ hiev (Nat.even_iff.mpr h)
          have hjev_mod : j.1 % 2 = 0 := Nat.even_iff.mp hjev
          have hiev' : ¬ Even (i.1 - 4) := fun h ↦ by have := Nat.even_iff.mp h; omega
          have hjev' : Even (j.1 - 4) := Nat.even_iff.mpr (by omega)
          rw [ite_eq_right hiev, ite_eq_left hjev, ite_eq_right hiev', ite_eq_left hjev',
            polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply,
            polarBilin_permEvenAdjVec_permSwapVec (m + 2) (j.1 / 2) (by omega),
            polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply,
            polarBilin_permEvenAdjVec_permSwapVec m ((j.1 - 4) / 2) (by omega)]
          dsimp only; split_ifs <;> first | omega | rfl
        · have hiev_mod : i.1 % 2 ≠ 0 := fun h ↦ hiev (Nat.even_iff.mpr h)
          have hjev_mod : j.1 % 2 ≠ 0 := fun h ↦ hjev (Nat.even_iff.mpr h)
          have hiev' : ¬ Even (i.1 - 4) := fun h ↦ by have := Nat.even_iff.mp h; omega
          have hjev' : ¬ Even (j.1 - 4) := fun h ↦ by have := Nat.even_iff.mp h; omega
          have hne1 : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * (m + 2) + 1 - 1)) ≠
              ⟨2 * (j.1 / 2) + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
          have hne2 : (⟨2 * ((i.1 - 4) / 2) + 1, by omega⟩ : Fin (2 * m + 1 - 1)) ≠
              ⟨2 * ((j.1 - 4) / 2) + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
          rw [ite_eq_right hiev, ite_eq_right hjev, ite_eq_right hiev', ite_eq_right hjev',
            polarBilin_permSwapVec _ _ hne1, polarBilin_permSwapVec _ _ hne2]
          dsimp only; split_ifs <;> first | omega | rfl
  exact equivalent_of_basis_eq bNew bProd hQ_match hB_match

lemma equivalent_stdPlus_prod_stdPlus {a b : ℕ} :
    ((QuadraticForm.stdPlusZMod2 a).prod (QuadraticForm.stdPlusZMod2 b)).Equivalent
      (QuadraticForm.stdPlusZMod2 (a + b)) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    let _ : Subsingleton (Fin (2 * 0) → ZMod 2) := ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
    refine ⟨{ toLinearEquiv :=
                { toFun := fun p ↦ p.2, invFun := fun y ↦ (0, y)
                  map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
                  left_inv := fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
                  right_inv := fun _ ↦ rfl }
              map_app' := fun p ↦ ?_ }⟩
    change QuadraticForm.stdPlusZMod2 b p.2 =
      QuadraticForm.stdPlusZMod2 0 p.1 + QuadraticForm.stdPlusZMod2 b p.2
    rw [Subsingleton.elim p.1 0, map_zero, zero_add]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ((equivOfIso (isometryEquivStdPlusSucc a)).prod
      (QuadraticMap.Equivalent.refl (QuadraticForm.stdPlusZMod2 b))).trans <|
      ((equivOfIso prodAssocEquiv).trans
        ((QuadraticMap.Equivalent.refl (QuadraticForm.stdPlusZMod2 1)).prod ih)).trans
      (equivOfIso (isometryEquivStdPlusSucc (a + b)).symm)

lemma equivalent_stdMinus_prod_stdPlus {a b : ℕ} :
    ((QuadraticForm.stdMinusZMod2 a).prod (QuadraticForm.stdPlusZMod2 b)).Equivalent
      (QuadraticForm.stdMinusZMod2 (a + b)) :=
  ((equivOfIso (isometryEquivStdMinusProd a)).prod
    (QuadraticMap.Equivalent.refl (QuadraticForm.stdPlusZMod2 b))).trans <|
    ((equivOfIso prodAssocEquiv).trans
      ((QuadraticMap.Equivalent.refl (QuadraticForm.stdMinusZMod2 0)).prod
        equivalent_stdPlus_prod_stdPlus)).trans
    (equivOfIso (isometryEquivStdMinusProd (a + b)).symm)

private lemma equivalent_stdMinusOne_prod_stdMinusZero :
    ((QuadraticForm.stdMinusZMod2 1).prod (QuadraticForm.stdMinusZMod2 0)).Equivalent
      (QuadraticForm.stdPlusZMod2 3) :=
  ((equivOfIso (isometryEquivStdMinusProd 1)).prod
    (QuadraticMap.Equivalent.refl (QuadraticForm.stdMinusZMod2 0))).trans <|
    (QuadraticMap.Equivalent.trans ⟨IsometryEquiv.prodAssoc _ _ _⟩
      ((QuadraticMap.Equivalent.refl (QuadraticForm.stdMinusZMod2 0)).prod
        (equivOfIso (IsometryEquiv.prodComm _ _)))).trans <|
    (QuadraticMap.Equivalent.trans ⟨(IsometryEquiv.prodAssoc _ _ _).symm⟩
      (QuadraticForm.equivalent_stdMinusZero_prod_self.prod
        (QuadraticMap.Equivalent.refl (QuadraticForm.stdPlusZMod2 1)))).trans
    (equivalent_stdPlus_prod_stdPlus (a := 2) (b := 1))

private lemma equivalent_stdMinusOne_prod_stdMinusOne :
    ((QuadraticForm.stdMinusZMod2 1).prod (QuadraticForm.stdMinusZMod2 1)).Equivalent
      (QuadraticForm.stdPlusZMod2 4) := by
  have h1 : ((QuadraticForm.stdMinusZMod2 1).prod (QuadraticForm.stdMinusZMod2 1)).Equivalent
      (((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdPlusZMod2 1)).prod
        ((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdPlusZMod2 1))) :=
    (equivOfIso (isometryEquivStdMinusProd 1)).prod (equivOfIso (isometryEquivStdMinusProd 1))
  have h2 : (((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdPlusZMod2 1)).prod
        ((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdPlusZMod2 1))).Equivalent
      ((QuadraticForm.stdMinusZMod2 0).prod
        ((QuadraticForm.stdPlusZMod2 1).prod
          ((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdPlusZMod2 1)))) :=
    ⟨IsometryEquiv.prodAssoc _ _ _⟩
  have hmid : ((QuadraticForm.stdPlusZMod2 1).prod
        ((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdPlusZMod2 1))).Equivalent
      ((QuadraticForm.stdMinusZMod2 0).prod
        ((QuadraticForm.stdPlusZMod2 1).prod (QuadraticForm.stdPlusZMod2 1))) :=
    QuadraticMap.Equivalent.trans ⟨(IsometryEquiv.prodAssoc _ _ _).symm⟩
      (((equivOfIso (IsometryEquiv.prodComm _ _)).prod (QuadraticMap.Equivalent.refl _)).trans
        ⟨IsometryEquiv.prodAssoc (QuadraticForm.stdMinusZMod2 0)
          (QuadraticForm.stdPlusZMod2 1) (QuadraticForm.stdPlusZMod2 1)⟩)
  have h3 : ((QuadraticForm.stdMinusZMod2 0).prod
        ((QuadraticForm.stdMinusZMod2 0).prod
          ((QuadraticForm.stdPlusZMod2 1).prod (QuadraticForm.stdPlusZMod2 1)))).Equivalent
      (((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdMinusZMod2 0)).prod
        ((QuadraticForm.stdPlusZMod2 1).prod (QuadraticForm.stdPlusZMod2 1))) :=
    ⟨(IsometryEquiv.prodAssoc _ _ _).symm⟩
  exact h1.trans (h2.trans (((QuadraticMap.Equivalent.refl _).prod hmid).trans
    (h3.trans ((QuadraticForm.equivalent_stdMinusZero_prod_self.prod
      (equivalent_stdPlus_prod_stdPlus (a := 1) (b := 1))).trans
        (equivalent_stdPlus_prod_stdPlus (a := 2) (b := 2))))))

private theorem equivalent_permEvenForm_two :
    (permEvenForm 5).Equivalent (QuadraticForm.stdMinusZMod2 1) := by
  let b0 := Pi.basisFun (ZMod 2) (Fin 4)
  let vecs : Fin 4 → permEvenSubspace 5 := fun j ↦
    if j = 0 then permEvenAdjVec 2 0
    else if j = 1 then permSwapVec 5 1
    else if j = 2 then permEvenAdjVec 2 1
    else permEvenAdjVec 2 1 + permSwapVec 5 3
  have hli : LinearIndependent (ZMod 2) vecs := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0123 : c 0 • vecs 0 + c 1 • vecs 1 + c 2 • vecs 2 + c 3 • vecs 3 = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hc
    rcases zmod2_cases (c 0) with hc0 | hc0 <;> rcases zmod2_cases (c 1) with hc1 | hc1 <;>
      rcases zmod2_cases (c 2) with hc2 | hc2 <;> rcases zmod2_cases (c 3) with hc3 | hc3
    · intro i; fin_cases i <;> assumption
    all_goals
      exfalso
      have hval := congrArg Subtype.val h0123
      rw [hc0, hc1, hc2, hc3] at hval
      revert hval; decide
  have : Nonempty (Fin 4) := ⟨0⟩
  let bNew := basisOfLinearIndependentOfCardEqFinrank hli (by
    rw [Fintype.card_fin]
    have h1 := Module.finrank_eq_card_basis (permSwapBasis 2 (by omega))
    rw [Fintype.card_fin] at h1; exact h1.symm)
  have hbNew : ∀ j : Fin 4, bNew j = vecs j :=
    fun j ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) j
  refine equivalent_of_basis_eq bNew b0 (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · rw [hbNew i]; simp only [b0, Pi.basisFun_apply]; fin_cases i <;> decide
  · rw [hbNew i, hbNew j]; simp only [b0, Pi.basisFun_apply]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Isometry classification of `permEvenForm (2 * m + 1)` (`dim = 2 * m`) modulo `4` in `m`
(modulo `8` in dimension `n = 2 * m`). -/
theorem equivalent_permEvenForm_odd (m : ℕ) (hm : 1 ≤ m) :
    if m % 4 = 0 ∨ m % 4 = 3 then
      (permEvenForm (2 * m + 1)).Equivalent (QuadraticForm.stdPlusZMod2 m)
    else
      (permEvenForm (2 * m + 1)).Equivalent (QuadraticForm.stdMinusZMod2 (m - 1)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm4 : m < 4
    · interval_cases m
      · exact equivalent_permEvenForm_one
      · exact equivalent_permEvenForm_two
      · exact (equivalent_permEvenForm_succ_succ 1 le_rfl).trans
          (((QuadraticMap.Equivalent.refl _).prod equivalent_permEvenForm_one).trans
            equivalent_stdMinusOne_prod_stdMinusZero)
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 4 := ⟨m - 4, by omega⟩
      have hmod : (j + 4) % 4 = j % 4 := by omega
      have hplus4 {r : ℕ} : ((QuadraticForm.stdPlusZMod2 4).prod
          (QuadraticForm.stdPlusZMod2 r)).Equivalent (QuadraticForm.stdPlusZMod2 (r + 4)) := by
        rw [Nat.add_comm r 4]; exact equivalent_stdPlus_prod_stdPlus
      have hminus4 {r : ℕ} : ((QuadraticForm.stdPlusZMod2 4).prod
          (QuadraticForm.stdMinusZMod2 r)).Equivalent (QuadraticForm.stdMinusZMod2 (r + 4)) :=
        (equivOfIso (IsometryEquiv.prodComm _ _)).trans equivalent_stdMinus_prod_stdPlus
      by_cases hj0 : j = 0
      · subst j
        have hb0 : (permEvenForm 9).Equivalent (QuadraticForm.stdPlusZMod2 4) :=
          (equivalent_permEvenForm_succ_succ 2 (by omega)).trans
            (((QuadraticMap.Equivalent.refl _).prod equivalent_permEvenForm_two).trans
              equivalent_stdMinusOne_prod_stdMinusOne)
        simpa using hb0
      · have hper : (permEvenForm (2 * (j + 4) + 1)).Equivalent
            ((QuadraticForm.stdPlusZMod2 4).prod (permEvenForm (2 * j + 1))) :=
          (equivalent_permEvenForm_succ_succ (j + 2) (by omega)).trans <|
            ((QuadraticMap.Equivalent.refl _).prod
              (equivalent_permEvenForm_succ_succ j (by omega))).trans <|
            (QuadraticMap.Equivalent.trans ⟨(IsometryEquiv.prodAssoc _ _ _).symm⟩
              (equivalent_stdMinusOne_prod_stdMinusOne.prod (QuadraticMap.Equivalent.refl _)))
        have ihj := ih j (by omega) (by omega); simp only [hmod]; split_ifs at ihj ⊢ with hcond
        · exact (hper.trans ((QuadraticMap.Equivalent.refl _).prod ihj)).trans hplus4
        · exact (hper.trans ((QuadraticMap.Equivalent.refl _).prod ihj)).trans
            (hminus4.trans (by rw [show (j - 1) + 4 = j + 4 - 1 by omega]))

lemma polarBilin_isOrthChainF2_sum_even {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V} {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m ≤ n)
    {v : Fin n → V} (hv : IsOrthChainF2 Q v) (i : Fin (2 * m)) :
    Q.polarBilin (v ⟨i.1, by omega⟩) (∑ r : Fin m, v ⟨2 * r.1, by omega⟩) =
      if i.1 = 2 * m - 1 then 1 else 0 := by
  have hilt : i.1 < 2 * m := i.2; rw [map_sum (Q.polarBilin (v ⟨i.1, by omega⟩))]
  by_cases hev : Even i.1
  · obtain ⟨s, hs⟩ := hev; simp only [show i.1 ≠ 2 * m - 1 by omega, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_; have := r.2
    by_cases hrs : r.1 = s
    · rw [show (⟨2 * r.1, by omega⟩ : Fin n) = ⟨i.1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact QuadraticForm.isAlt_polarBilin Q _
    · exact (hv.2.2 _ _ (fun h ↦ hrs (by
        have hval := congrArg Fin.val h; dsimp at hval; omega))).mpr
        ⟨by dsimp only [Fin.val_mk]; omega, by dsimp only [Fin.val_mk]; omega⟩
  · rw [Nat.not_even_iff_odd] at hev; obtain ⟨s, hs⟩ := hev
    by_cases hslast : s = m - 1
    · simp only [show i.1 = 2 * m - 1 by omega, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
      · exact eq_one_of_ne_zero_zmod2 fun h0 ↦ by
          have hadj := ((hv.2.2 _ _ (fun h ↦ by
            have hval := congrArg Fin.val h; dsimp at hval; omega)).mp h0).2
          dsimp at hadj; omega
      · intro r _ hr; have := r.2
        have hr_ne : r.1 ≠ m - 1 := fun h ↦ hr (Fin.ext h)
        have hne_fin : (⟨2 * m - 1, by omega⟩ : Fin n) ≠ ⟨2 * r.1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp only; omega)
        exact (hv.2.2 _ _ hne_fin).mpr
          ⟨by dsimp only; omega, by dsimp only; omega⟩
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [show i.1 ≠ 2 * m - 1 by omega, ↓reduceIte]; have hslt : s + 1 < m := by omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨s, by omega⟩ : Fin m)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
          ⟨fun h ↦ by have hval := congrArg Fin.val h; dsimp at hval; omega,
           Finset.mem_univ (⟨s + 1, hslt⟩ : Fin m)⟩)]
      have hrem : (∑ r ∈ (Finset.univ.erase (⟨s, by omega⟩ : Fin m)).erase (⟨s + 1, hslt⟩ : Fin m),
          Q.polarBilin (v ⟨i.1, by omega⟩) (v ⟨2 * r.1, by omega⟩)) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_; have := r.2
        have hr0 : r.1 ≠ s :=
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Fin.ext h)
        have hr1 : r.1 ≠ s + 1 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
        exact (hv.2.2 _ _ (fun h ↦ hr0 (by
          have hval := congrArg Fin.val h; dsimp at hval; omega))).mpr
          ⟨by dsimp only [Fin.val_mk]; omega, by dsimp only [Fin.val_mk]; omega⟩
      rw [hrem, add_zero,
        show Q.polarBilin (v ⟨i.1, by omega⟩) (v ⟨2 * s, by omega⟩) = 1 from
          eq_one_of_ne_zero_zmod2 fun h0 ↦ by
            have hadj := ((hv.2.2 _ _ (fun h ↦ by
              have hval := congrArg Fin.val h; dsimp at hval; omega)).mp h0).2
            dsimp at hadj; omega,
        show Q.polarBilin (v ⟨i.1, by omega⟩) (v ⟨2 * (s + 1), by omega⟩) = 1 from
          eq_one_of_ne_zero_zmod2 fun h0 ↦ by
            have hadj := ((hv.2.2 _ _ (fun h ↦ by
              have hval := congrArg Fin.val h; dsimp at hval; omega)).mp h0).1
            dsimp at hadj; omega]; decide

lemma sum_stride2_permSwapVec_Q {r d : ℕ} (hd : d ≤ 1) (s : Finset (Fin r)) :
    permEvenForm (2 * r + 1) (∑ a ∈ s, permSwapVec (2 * r + 1) ⟨2 * a.1 + d, by omega⟩) =
      (s.card : ZMod 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have halt : a.1 < r := a.2
    rw [Finset.sum_insert ha, QuadraticMap.map_add (permEvenForm (2 * r + 1)),
      permEvenForm_permSwapVec, ih, ← polarBilin_apply_apply,
      map_sum ((permEvenForm (2 * r + 1)).polarBilin
        (permSwapVec (2 * r + 1) ⟨2 * a.1 + d, by omega⟩))]
    have horth : (∑ b ∈ s, (permEvenForm (2 * r + 1)).polarBilin
        (permSwapVec (2 * r + 1) ⟨2 * a.1 + d, by omega⟩)
        (permSwapVec (2 * r + 1) ⟨2 * b.1 + d, by omega⟩)) = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_; have hblt : b.1 < r := b.2
      have hab : a.1 ≠ b.1 := fun h ↦ ha ((Fin.ext h) ▸ hb)
      have hne : (⟨2 * a.1 + d, by omega⟩ : Fin (2 * r + 1 - 1)) ≠ ⟨2 * b.1 + d, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp only; omega)
      rw [polarBilin_permSwapVec _ _ hne]; dsimp only [Fin.val_mk]
      split_ifs <;> first | omega | rfl
    rw [horth, add_zero, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]

/-- When `m` is odd (`m % 2 = 1`, `3 ≤ m`), `permEvenForm (2 * m + 1)` admits an explicit
`IsOrthChainF2` of length `2 * m + 1` obtained by appending `w_extra = (1, ..., 1, 0)` to
`permSwapVec (2 * m + 1)`. -/
theorem exists_orthChainF2_permEvenForm_odd_add_one {m : ℕ} (hm3 : 3 ≤ m) (hmod : m % 2 = 1) :
    ∃ v : Fin (2 * m + 1) → permEvenSubspace (2 * m + 1),
      IsOrthChainF2 (permEvenForm (2 * m + 1)) v := by
  obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩; clear hmod
  let wExtra : permEvenSubspace (2 * (2 * t + 1) + 1) :=
    ∑ r : Fin (2 * t + 1), permSwapVec (2 * (2 * t + 1) + 1) ⟨2 * r.1, by omega⟩
  have hwQ : permEvenForm (2 * (2 * t + 1) + 1) wExtra = 1 := by
    have h1 := sum_stride2_permSwapVec_Q (r := 2 * t + 1) (d := 0) (by omega) Finset.univ
    simpa [wExtra, show (2 : ZMod 2) = 0 from rfl] using h1
  have hwB : ∀ i : Fin (2 * (2 * t + 1)),
      (permEvenForm (2 * (2 * t + 1) + 1)).polarBilin
        (permSwapVec (2 * (2 * t + 1) + 1) i) wExtra =
        if i.1 + 1 = 2 * (2 * t + 1) then 1 else 0 := fun i ↦ by
    have hilt : i.1 < 2 * (2 * t + 1) := i.2
    have h1 := polarBilin_isOrthChainF2_sum_even (by omega) le_rfl
      (isOrthChainF2_permSwapVec (2 * (2 * t + 1) + 1)) i
    simpa [wExtra, show i.1 = 2 * (2 * t + 1) - 1 ↔ i.1 + 1 = 2 * (2 * t + 1) by omega] using h1
  have hw_ne : ∀ i : Fin (2 * (2 * t + 1)),
      permSwapVec (2 * (2 * t + 1) + 1) i ≠ wExtra := fun i h ↦ by
    have hilt : i.1 < 2 * (2 * t + 1) := i.2
    have h0 := hwB i; rw [← h, QuadraticForm.isAlt_polarBilin] at h0; split_ifs at h0 with hadj
    · exact zero_ne_one h0
    · by_cases hi0 : i.1 = 0
      · let k : Fin (2 * (2 * t + 1)) := ⟨1, by omega⟩
        have hki : k ≠ i := fun h ↦ by
          have h1 : (1 : ℕ) = i.1 := congrArg Fin.val h; omega
        have hk0 := hwB k
        rw [← h, polarBilin_permSwapVec (N := 2 * (2 * t + 1) + 1) k i hki] at hk0
        change (if 1 + 1 = i.1 ∨ i.1 + 1 = 1 then (1 : ZMod 2) else 0) =
          if 1 + 1 = 2 * (2 * t + 1) then 1 else 0 at hk0
        rw [ite_eq_left (Or.inr (by omega)), ite_eq_right (by omega)] at hk0
        exact one_ne_zero hk0
      · let k : Fin (2 * (2 * t + 1)) := ⟨i.1 - 1, by omega⟩
        have hki : k ≠ i := fun h ↦ by
          have h1 : i.1 - 1 = i.1 := congrArg Fin.val h; omega
        have hk0 := hwB k
        rw [← h, polarBilin_permSwapVec (N := 2 * (2 * t + 1) + 1) k i hki] at hk0
        change (if (i.1 - 1) + 1 = i.1 ∨ i.1 + 1 = i.1 - 1 then (1 : ZMod 2) else 0) =
          if (i.1 - 1) + 1 = 2 * (2 * t + 1) then 1 else 0 at hk0
        rw [ite_eq_left (Or.inl (by omega)), ite_eq_right (by omega)] at hk0
        exact one_ne_zero hk0
  exact ⟨Fin.snoc (permSwapVec (2 * (2 * t + 1) + 1)) wExtra,
    isOrthChainF2_snoc (isOrthChainF2_permSwapVec (2 * (2 * t + 1) + 1)) hwQ hw_ne hwB⟩

end PaperBasisAndPermutationForms

end Papers.arxiv_2203_10801
