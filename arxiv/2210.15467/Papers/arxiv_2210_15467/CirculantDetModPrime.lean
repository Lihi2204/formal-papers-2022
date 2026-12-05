module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Moshaiov, "An alternative proof for the
   irreducibility of the p-th cyclotomic polynomial", arXiv:2210.15467 (v1),
   https://arxiv.org/abs/2210.15467. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinant of a Prime-Order Circulant Matrix Modulo $p$

This module formalizes the Claim and its proof from Tom Moshaiov's note
*An alternative proof for the irreducibility of the $p$-th cyclotomic polynomial*
(`arXiv:2210.15467v1`), showing that for a prime $p$ and indeterminates $a_0, \dots, a_{p-1}$,
the determinant of the $p \times p$ row-circulant matrix $(a_{j-i})_{i,j \in \mathbb{Z}/p}$
is congruent to $a_0^p + a_1^p + \dots + a_{p-1}^p$ modulo $p$.

## Main declarations

- `Papers.arxiv_2210_15467.circulantShiftPerm`: the cyclic shift operator
  $T.\sigma = (\sigma_{p-1} + 1, \sigma_0 + 1, \dots)$ on `Equiv.Perm (Fin p)`.
- `Papers.arxiv_2210_15467.orderInversions`: the inversion count of a permutation of `Fin n`.
- `Papers.arxiv_2210_15467.circulantTerm`: the monomial $\prod_i X_{\sigma(i) - i}$ attached
  to a permutation $\sigma$ in the determinant expansion.
- `Papers.arxiv_2210_15467.circulant_det_mod_prime_mvPoly`:
  `(p : MvPolynomial (Fin p) ℤ) ∣ (Matrix.rowCirculant MvPolynomial.X).det - ∑ j, X j ^ p`.
- `Papers.arxiv_2210_15467.circulant_det_mod_prime_int`: integer specialization
  `(p : ℤ) ∣ (Matrix.rowCirculant a).det - ∑ j : Fin p, a j ^ p`.
- `Papers.arxiv_2210_15467.circulant_det_charP`: characteristic-`p` specialization
  `(Matrix.rowCirculant a).det = ∑ j : Fin p, a j ^ p`.

## Source correspondence

- `main.tex` (`arXiv:2210.15467v1`):
  - Claim (lines 53–59): `circulant_det_mod_prime_mvPoly`, `circulant_det_mod_prime_zmod`,
    `circulant_det_mod_prime_int`, `circulant_det_charP`, `matrix_circulant_det_mod_prime_int`.
  - Proof of claim (lines 84–96): `circulantShiftPerm`, `circulantShiftPerm_iterate_card`,
    `circulantShiftPerm_eq_self_iff`, `circulantTerm_circulantShiftPerm`,
    `circulantTerm_finCycle`, `sign_finCycle_of_odd`, `sign_circulantShiftPerm`,
    `orderInversions_circulantShiftPerm_of_last`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_15467

open scoped BigOperators

/-! ### Cyclic shift action on permutations and sign invariance -/

/-- The cyclic translation operator `T` acting on `Equiv.Perm (Fin p)` by shifting both row
indices and values by `1` modulo `p`, so that `(T σ) i = σ (i - 1) + 1`. -/
def circulantShiftPerm (p : ℕ) (σ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin p) :=
  finRotate p * σ * (finRotate p)⁻¹

/-- Definitional expansion of `circulantShiftPerm`. -/
theorem circulantShiftPerm_def (p : ℕ) (σ : Equiv.Perm (Fin p)) :
    circulantShiftPerm p σ = finRotate p * σ * (finRotate p)⁻¹ := by
  rfl

@[simp]
theorem circulantShiftPerm_apply {p : ℕ} [NeZero p] (σ : Equiv.Perm (Fin p)) (i : Fin p) :
    circulantShiftPerm p σ i = σ (i - 1) + 1 := by
  rw [circulantShiftPerm_def]
  simp [Equiv.Perm.mul_apply]

/-- Right multiplication by a cyclic shift `finCycle k` commutes with `circulantShiftPerm`. -/
theorem circulantShiftPerm_mul_finCycle {p : ℕ} (σ : Equiv.Perm (Fin p)) (k : Fin p) :
    circulantShiftPerm p (σ * finCycle k) = circulantShiftPerm p σ * finCycle k := by
  have hcomm : finCycle k * (finRotate p)⁻¹ = (finRotate p)⁻¹ * finCycle k := by
    ext i
    have hne : NeZero p := k.neZero
    simp only [Equiv.Perm.mul_apply, finCycle_apply, Equiv.Perm.inv_def, finRotate_symm_apply]
    abel_nf
  calc circulantShiftPerm p (σ * finCycle k)
      = finRotate p * σ * (finCycle k * (finRotate p)⁻¹) := by
        simp [circulantShiftPerm_def, mul_assoc]
    _ = finRotate p * σ * ((finRotate p)⁻¹ * finCycle k) := by rw [hcomm]
    _ = circulantShiftPerm p σ * finCycle k := by
        simp [circulantShiftPerm_def, mul_assoc]

/-- Explicit formula for the `k`-fold iterate of `circulantShiftPerm p` as conjugation by
`(finRotate p) ^ k`. -/
theorem circulantShiftPerm_iterate {p : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin p)) :
    (circulantShiftPerm p)^[k] σ = (finRotate p) ^ k * σ * ((finRotate p) ^ k)⁻¹ := by
  induction k generalizing σ with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [circulantShiftPerm_def, pow_succ', mul_inv_rev]
    simp only [mul_assoc]

private lemma finRotate_pow_self (p : ℕ) : (finRotate p) ^ p = 1 := by
  cases p with
  | zero => simp
  | succ m =>
    ext i
    have hpow : ∀ k : ℕ, ((finRotate (m + 1)) ^ k) i = ((finRotate (m + 1))^[k]) i := by
      intro k
      induction k with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]
    rw [hpow, Equiv.Perm.one_apply]
    have hmod :
        ∀ k : ℕ, ((finRotate (m + 1))^[k]) i = i + ⟨k % (m + 1), Nat.mod_lt _ m.succ_pos⟩ := by
      intro k
      induction k with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', finRotate_apply, ih, add_assoc]
        congr 1
        ext
        simp [Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod]
    rw [hmod (m + 1)]
    have hzero : (⟨(m + 1) % (m + 1), Nat.mod_lt _ m.succ_pos⟩ : Fin (m + 1)) = 0 := by
      ext
      simp [Nat.mod_self]
    rw [hzero, add_zero]

/-- Iterating the cyclic shift `p` times returns every permutation of `Fin p` to itself. -/
theorem circulantShiftPerm_iterate_card {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    (circulantShiftPerm p)^[p] σ = σ := by
  rw [circulantShiftPerm_iterate, finRotate_pow_self]
  simp

private lemma finCycle_eq_finRotate_pow {p : ℕ} (c : Fin p) :
    finCycle c = (finRotate p) ^ c.1 := by
  refine Equiv.Perm.ext fun i ↦ ?_
  have h1 : finCycle c i = (finRotate p)^[c.1] i :=
    congrFun finCycle_eq_finRotate_iterate i
  have h2 : ∀ k : ℕ, (finRotate p)^[k] i = ((finRotate p) ^ k) i := by
    intro k
    induction k with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ih]
  exact h1.trans (h2 c.1)

/-- The fixed points of `circulantShiftPerm p` are precisely the cyclic shifts `finCycle c`. -/
theorem circulantShiftPerm_eq_self_iff {p : ℕ} [NeZero p] (σ : Equiv.Perm (Fin p)) :
    circulantShiftPerm p σ = σ ↔ ∃ c : Fin p, σ = finCycle c := by
  constructor
  · intro hfix
    refine ⟨σ 0, ?_⟩
    ext i
    rw [finCycle_apply]
    have hstep : ∀ k : Fin p, σ (k + 1) = σ k + 1 := by
      intro k
      have hk := congrArg (fun τ : Equiv.Perm (Fin p) ↦ τ (k + 1)) hfix
      simpa [circulantShiftPerm_apply] using hk.symm
    obtain ⟨n, hn⟩ := i
    have hind : ∀ t (ht : t < p), σ ⟨t, ht⟩ = σ 0 + ⟨t, ht⟩ := by
      intro t ht
      induction t with
      | zero => simp
      | succ m ih =>
        have hm : m < p := Nat.lt_of_succ_lt ht
        have hsucc : (⟨m, hm⟩ : Fin p) + 1 = ⟨m + 1, ht⟩ := by
          ext
          simp [Fin.val_add, Nat.mod_eq_of_lt ht]
        rw [← hsucc, hstep ⟨m, hm⟩, ih hm, add_assoc, hsucc]
    rw [hind n hn, add_comm]
  · rintro ⟨c, rfl⟩
    ext i
    simp only [circulantShiftPerm_apply, finCycle_apply]
    abel_nf

/-- Every cyclic shift `finCycle c` is an even permutation when `p` is odd. -/
theorem sign_finCycle_of_odd {p : ℕ} (hp : Odd p) (c : Fin p) :
    Equiv.Perm.sign (finCycle c) = 1 := by
  rw [finCycle_eq_finRotate_pow, map_pow, sign_finRotate]
  have heven : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hp
    refine ⟨k, ?_⟩
    omega
  rw [heven.neg_one_pow, one_pow]

/-- Conjugation by `finRotate p` preserves permutation sign. -/
theorem sign_circulantShiftPerm (p : ℕ) (σ : Equiv.Perm (Fin p)) :
    Equiv.Perm.sign (circulantShiftPerm p σ) = Equiv.Perm.sign σ := by
  rw [circulantShiftPerm_def, map_mul, map_mul, map_inv, mul_assoc,
    mul_comm (Equiv.Perm.sign σ), ← mul_assoc, mul_inv_cancel, one_mul]

/-- The number of order inversions `(i, j)` with `j < i` and `σ i < σ j` of a permutation
`σ : Equiv.Perm (Fin n)`. -/
def orderInversions {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Equiv.Perm.finPairsLT n).filter (fun x ↦ σ x.1 < σ x.2)).card

private lemma signAux_eq_neg_one_pow_inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.signAux σ : ℤ) = (-1 : ℤ) ^ orderInversions σ := by
  unfold Equiv.Perm.signAux orderInversions
  have hprod :
      (∏ x ∈ Equiv.Perm.finPairsLT n, if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1 : ℤˣ) =
        (-1 : ℤˣ) ^ ((Equiv.Perm.finPairsLT n).filter (fun x ↦ σ x.1 < σ x.2)).card := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Equiv.Perm.finPairsLT n)
      (fun x ↦ σ x.1 < σ x.2)]
    have h1 :
        ∏ x ∈ (Equiv.Perm.finPairsLT n).filter (fun x ↦ σ x.1 < σ x.2),
          (if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1) =
        (-1 : ℤˣ) ^ ((Equiv.Perm.finPairsLT n).filter (fun x ↦ σ x.1 < σ x.2)).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hlt : σ x.1 < σ x.2 := (Finset.mem_filter.mp hx).2
      simp [hlt.le]
    have h2 :
        ∏ x ∈ (Equiv.Perm.finPairsLT n).filter (fun x ↦ ¬ σ x.1 < σ x.2),
          (if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1) = 1 := by
      refine Finset.prod_eq_one fun x hx ↦ ?_
      rw [Finset.mem_filter, Equiv.Perm.mem_finPairsLT] at hx
      have hne : σ x.1 ≠ σ x.2 := fun h ↦ hx.1.ne' (σ.injective h)
      have hgt : ¬ σ x.1 ≤ σ x.2 := not_le.mpr (lt_of_le_of_ne (not_lt.mp hx.2) hne.symm)
      simp [hgt]
    rw [h1, h2, mul_one]
  calc (Equiv.Perm.signAux σ : ℤ)
      = ((∏ x ∈ Equiv.Perm.finPairsLT n,
          if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) := rfl
    _ = (((-1 : ℤˣ) ^ ((Equiv.Perm.finPairsLT n).filter (fun x ↦ σ x.1 < σ x.2)).card :
          ℤˣ) : ℤ) := by rw [hprod]
    _ = (-1 : ℤ) ^ ((Equiv.Perm.finPairsLT n).filter (fun x ↦ σ x.1 < σ x.2)).card := by
        simp

private lemma sign_eq_signAux {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, Equiv.Perm.signAux_mul,
      Equiv.Perm.signAux_swap hxy, ih]

/-- The permutation sign equals `(-1) ^ orderInversions σ`. -/
theorem sign_eq_neg_one_pow_inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ orderInversions σ := by
  rw [sign_eq_signAux, signAux_eq_neg_one_pow_inversions]

/-- If `σ` fixes the last element `-1` of `Fin p`, then `circulantShiftPerm p σ` has the exact
same number of order inversions as `σ`, since `σ` places `p - 1` at the end while `T σ` places
`0` at the beginning and shifts the remaining `p - 1` entries uniformly by `+1`. -/
theorem orderInversions_circulantShiftPerm_of_last {p : ℕ} [NeZero p] (σ : Equiv.Perm (Fin p))
    (hlast : σ (-1 : Fin p) = (-1 : Fin p)) :
    orderInversions (circulantShiftPerm p σ) = orderInversions σ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  have hneg1 : (-1 : Fin (m + 1)) = Fin.last m := by
    cases m with
    | zero => exact Fin.ext (by omega)
    | succ k =>
      ext
      simp [Fin.val_neg, Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
  rw [hneg1] at hlast
  have hT0 : circulantShiftPerm (m + 1) σ 0 = 0 := by
    rw [circulantShiftPerm_apply]
    have h0sub1 : (0 : Fin (m + 1)) - 1 = Fin.last m := by
      rw [zero_sub]
      exact hneg1
    rw [h0sub1, hlast, ← hneg1]
    simp
  have hlt_last : ∀ x : Fin (m + 1), x ≠ Fin.last m → σ x < Fin.last m := by
    intro x hx
    exact lt_of_le_of_ne (Fin.le_last _) (fun h ↦ hx (σ.injective (h.trans hlast.symm)))
  have hshift_lt : ∀ x y : Fin (m + 1), x ≠ Fin.last m → y ≠ Fin.last m →
      (σ x + 1 < σ y + 1 ↔ σ x < σ y) := by
    intro x y hx hy
    have hx' : (σ x).1 < m := hlt_last x hx
    have hy' : (σ y).1 < m := hlt_last y hy
    rw [Fin.lt_def, Fin.lt_def, Fin.val_add, Fin.val_add]
    have h1 : (1 : Fin (m + 1)).1 = 1 % (m + 1) := rfl
    rw [h1, Nat.add_mod_mod, Nat.add_mod_mod,
      Nat.mod_eq_of_lt (Nat.succ_lt_succ hx'), Nat.mod_eq_of_lt (Nat.succ_lt_succ hy')]
    exact Nat.add_lt_add_iff_right
  symm
  unfold orderInversions
  let e : (Σ _ : Fin (m + 1), Fin (m + 1)) → (Σ _ : Fin (m + 1), Fin (m + 1)) :=
    fun x ↦ ⟨finRotate (m + 1) x.1, finRotate (m + 1) x.2⟩
  refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Equiv.Perm.mem_finPairsLT] at hab ⊢
    have hb_ne : b ≠ Fin.last m := ne_of_lt (lt_of_lt_of_le hab.1 (Fin.le_last a))
    have ha_ne : a ≠ Fin.last m := by
      intro ha
      subst ha
      have hcontra := hab.2
      rw [hlast] at hcontra
      exact not_lt_of_ge (Fin.le_last (σ b)) hcontra
    have ha1 : (finRotate (m + 1) a).1 = a.1 + 1 := coe_finRotate_of_ne_last ha_ne
    have hb1 : (finRotate (m + 1) b).1 = b.1 + 1 := coe_finRotate_of_ne_last hb_ne
    refine ⟨?_, ?_⟩
    · simp only [e]
      rw [Fin.lt_def, ha1, hb1]
      exact Nat.succ_lt_succ hab.1
    · dsimp [e]
      rw [circulantShiftPerm_apply, circulantShiftPerm_apply, finRotate_apply, finRotate_apply,
        add_sub_cancel_right, add_sub_cancel_right]
      exact (hshift_lt a b ha_ne hb_ne).mpr hab.2
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [e, Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Sigma.ext ((finRotate (m + 1)).injective h.1)
      (heq_of_eq ((finRotate (m + 1)).injective h.2))
  · intro ⟨a', b'⟩ hab'
    simp only [Finset.mem_filter, Equiv.Perm.mem_finPairsLT] at hab'
    have hb'_ne0 : b' ≠ 0 := by
      intro hb0
      subst hb0
      have hcontra := hab'.2
      rw [hT0] at hcontra
      exact not_lt_of_ge (Fin.zero_le _) hcontra
    have ha'_ne0 : a' ≠ 0 := by
      intro ha0
      subst ha0
      exact not_lt_of_ge (Fin.zero_le b') hab'.1
    refine ⟨⟨(finRotate (m + 1)).symm a', (finRotate (m + 1)).symm b'⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Equiv.Perm.mem_finPairsLT]
      have ha_lt : ((finRotate (m + 1)).symm a').1 = a'.1 - 1 :=
        coe_finRotate_symm_of_ne_zero ha'_ne0
      have hb_lt : ((finRotate (m + 1)).symm b').1 = b'.1 - 1 :=
        coe_finRotate_symm_of_ne_zero hb'_ne0
      have ha'_pos : 0 < a'.1 := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr ha'_ne0)
      have hb'_pos : 0 < b'.1 := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hb'_ne0)
      have ha_ne_last : (finRotate (m + 1)).symm a' ≠ Fin.last m := by
        rw [Fin.ne_iff_vne, ha_lt, Fin.val_last]
        omega
      have hb_ne_last : (finRotate (m + 1)).symm b' ≠ Fin.last m := by
        rw [Fin.ne_iff_vne, hb_lt, Fin.val_last]
        omega
      refine ⟨?_, ?_⟩
      · rw [Fin.lt_def, ha_lt, hb_lt]
        have hlt' : b'.1 < a'.1 := hab'.1
        omega
      · have hT := hab'.2
        rw [circulantShiftPerm_apply, circulantShiftPerm_apply] at hT
        have hT' : σ ((finRotate (m + 1)).symm a') + 1 < σ ((finRotate (m + 1)).symm b') + 1 := by
          simpa [finRotate_symm_apply] using hT
        exact (hshift_lt _ _ ha_ne_last hb_ne_last).mp hT'
    · simp [e]

/-! ### Monomial terms and the determinant congruence modulo $p$ -/

/-- The permutation monomial $\prod_{i=0}^{p-1} X_{\sigma(i) - i}$ in the Leibniz expansion of
`(Matrix.rowCirculant MvPolynomial.X).det`. -/
noncomputable def circulantTerm (p : ℕ) (σ : Equiv.Perm (Fin p)) : MvPolynomial (Fin p) ℤ :=
  ∏ i : Fin p, (MvPolynomial.X (σ i - i) : MvPolynomial (Fin p) ℤ)

/-- Definitional expansion of `circulantTerm`. -/
theorem circulantTerm_def (p : ℕ) (σ : Equiv.Perm (Fin p)) :
    circulantTerm p σ = ∏ i : Fin p, (MvPolynomial.X (σ i - i) : MvPolynomial (Fin p) ℤ) := by
  rfl

/-- Applying `circulantShiftPerm p` leaves the determinant monomial invariant. -/
theorem circulantTerm_circulantShiftPerm {p : ℕ} [NeZero p] (σ : Equiv.Perm (Fin p)) :
    circulantTerm p (circulantShiftPerm p σ) = circulantTerm p σ := by
  rw [circulantTerm_def, circulantTerm_def]
  refine Fintype.prod_equiv (Equiv.subRight (1 : Fin p)) _ _ fun i ↦ ?_
  exact congrArg MvPolynomial.X (by rw [circulantShiftPerm_apply, Equiv.subRight_apply]; abel)

/-- Fixed points `finCycle c` contribute `X c ^ p` to the determinant expansion. -/
theorem circulantTerm_finCycle (p : ℕ) (c : Fin p) :
    circulantTerm p (finCycle c) = (MvPolynomial.X c : MvPolynomial (Fin p) ℤ) ^ p := by
  cases p with
  | zero => exact c.elim0
  | succ m =>
    rw [circulantTerm_def]
    have hconst : ∀ i : Fin (m + 1), finCycle c i - i = c := fun i ↦ by
      rw [finCycle_apply]
      exact add_sub_cancel_left i c
    simp_rw [hconst]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma det_rowCirculant_X_eq_sum (p : ℕ) :
    (Matrix.rowCirculant (MvPolynomial.X : Fin p → MvPolynomial (Fin p) ℤ)).det =
      ∑ σ : Equiv.Perm (Fin p),
        (Equiv.Perm.sign σ : MvPolynomial (Fin p) ℤ) * circulantTerm p σ := by
  rw [Matrix.det_rowCirculant, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp [Matrix.circulant_apply, circulantTerm_def, Units.smul_def, zsmul_eq_mul]

private def shiftSetoid (p : ℕ) : Setoid (Equiv.Perm (Fin p)) where
  r σ τ := ∃ k : ℕ, (circulantShiftPerm p)^[k] σ = τ
  iseqv :=
    { refl := fun σ ↦ ⟨0, rfl⟩
      symm := by
        intro σ τ ⟨k, hk⟩
        cases p with
        | zero =>
          exact ⟨0, Subsingleton.elim _ _⟩
        | succ m =>
          let r := k % (m + 1)
          have hiter_mul : ∀ q : ℕ,
              (circulantShiftPerm (m + 1))^[(m + 1) * q + r] σ =
                (circulantShiftPerm (m + 1))^[r] σ := by
            intro q
            induction q with
            | zero => simp
            | succ t ih =>
              have hstep : (m + 1) * (t + 1) + r = ((m + 1) * t + r) + (m + 1) := by ring
              rw [hstep, Function.iterate_add_apply, circulantShiftPerm_iterate_card, ih]
          have hrem : (circulantShiftPerm (m + 1))^[r] σ = τ := by
            have hk_eq : (circulantShiftPerm (m + 1))^[k] σ =
                (circulantShiftPerm (m + 1))^[(m + 1) * (k / (m + 1)) + r] σ :=
              congrArg (fun t ↦ (circulantShiftPerm (m + 1))^[t] σ) (Nat.div_add_mod k (m + 1)).symm
            exact (hiter_mul (k / (m + 1))).symm.trans (hk_eq.symm.trans hk)
          refine ⟨m + 1 - r, ?_⟩
          rw [← hrem, ← Function.iterate_add_apply,
            Nat.sub_add_cancel (Nat.mod_lt k m.succ_pos).le, circulantShiftPerm_iterate_card]
      trans := by
        intro σ τ ρ ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
        exact ⟨k₂ + k₁, by rw [Function.iterate_add_apply, h₁, h₂]⟩ }

private lemma shiftPerm_iterate_injective_of_ne {p : ℕ} (hp : p.Prime) {σ : Equiv.Perm (Fin p)}
    (hnot : circulantShiftPerm p σ ≠ σ) :
    Function.Injective (fun k : Fin p ↦ (circulantShiftPerm p)^[k.1] σ) := by
  intro a b hab
  by_contra hne
  have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
  wlog hlt : a.1 < b.1 generalizing a b with H
  · exact H hab.symm (Ne.symm hne) hlt_or.symm (hlt_or.resolve_left hlt)
  have hdiff_pos : 0 < b.1 - a.1 := Nat.sub_pos_of_lt hlt
  have hdiff_lt : b.1 - a.1 < p := lt_of_le_of_lt (Nat.sub_le _ _) b.2
  have hfix_d : (circulantShiftPerm p)^[b.1 - a.1] σ = σ := by
    have hinv := congrArg ((circulantShiftPerm p)^[p - a.1]) hab
    have h1 : (circulantShiftPerm p)^[p - a.1] ((circulantShiftPerm p)^[a.1] σ) = σ := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel a.2.le,
        circulantShiftPerm_iterate_card]
    have h2 : (circulantShiftPerm p)^[p - a.1] ((circulantShiftPerm p)^[b.1] σ) =
        (circulantShiftPerm p)^[b.1 - a.1] σ := by
      rw [← Function.iterate_add_apply]
      have hadd : p - a.1 + b.1 = (b.1 - a.1) + p := by omega
      rw [hadd, Function.iterate_add_apply, circulantShiftPerm_iterate_card]
    exact h2.symm.trans (hinv.symm.trans h1)
  have : Fact p.Prime := ⟨hp⟩
  have hdz : ((b.1 - a.1 : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    rw [ZMod.natCast_eq_zero_iff] at hz
    exact Nat.not_dvd_of_pos_of_lt hdiff_pos hdiff_lt hz
  let m : ℕ := (((b.1 - a.1 : ℕ) : ZMod p)⁻¹).val
  have hm_mod : (m * (b.1 - a.1)) % p = 1 := by
    have hz : ((m : ℕ) : ZMod p) * ((b.1 - a.1 : ℕ) : ZMod p) = 1 := by
      simp [m, inv_mul_cancel₀ hdz]
    have hcoe : (((m * (b.1 - a.1) : ℕ) : ZMod p)) = ((1 : ℕ) : ZMod p) := by
      simpa [Nat.cast_mul] using hz
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hcoe
    simpa [Nat.mod_eq_of_lt hp.one_lt] using hcoe
  have hiter_mul : ∀ t : ℕ, (circulantShiftPerm p)^[t * (b.1 - a.1)] σ = σ := by
    intro t
    induction t with
    | zero => simp
    | succ s ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hfix_d, ih]
  have h1 : (circulantShiftPerm p)^[1] σ = σ := by
    have hdiv := (Nat.div_add_mod (m * (b.1 - a.1)) p).symm
    rw [hm_mod] at hdiv
    have hmul := hiter_mul m
    rw [hdiv, add_comm, Function.iterate_add_apply] at hmul
    have hdiv_card : ∀ q : ℕ, (circulantShiftPerm p)^[p * q] σ = σ := by
      intro q
      induction q with
      | zero => simp
      | succ s ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, circulantShiftPerm_iterate_card, ih]
    rwa [hdiv_card] at hmul
  exact hnot (by simpa using h1)

private lemma circulant_det_mod_prime_mvPoly_odd {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (p : MvPolynomial (Fin p) ℤ) ∣
      (Matrix.rowCirculant (MvPolynomial.X : Fin p → MvPolynomial (Fin p) ℤ)).det -
        ∑ j : Fin p, (MvPolynomial.X j) ^ p := by
  classical
  have hp_ne : NeZero p := ⟨hp.ne_zero⟩
  rw [det_rowCirculant_X_eq_sum]
  let f : Equiv.Perm (Fin p) → MvPolynomial (Fin p) ℤ :=
    fun σ ↦ (Equiv.Perm.sign σ : MvPolynomial (Fin p) ℤ) * circulantTerm p σ
  have hf_shift : ∀ σ : Equiv.Perm (Fin p), f (circulantShiftPerm p σ) = f σ := by
    intro σ
    simp [f, sign_circulantShiftPerm, circulantTerm_circulantShiftPerm]
  have hf_rel : ∀ {σ τ : Equiv.Perm (Fin p)}, (shiftSetoid p).r σ τ → f σ = f τ := by
    rintro σ τ ⟨k, rfl⟩
    induction k with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', hf_shift, ih]
  let qmk : Equiv.Perm (Fin p) → Quotient (shiftSetoid p) := Quotient.mk (shiftSetoid p)
  have hsplit :
      ∑ σ : Equiv.Perm (Fin p), f σ =
        ∑ q : Quotient (shiftSetoid p),
          ∑ σ ∈ Finset.univ.filter (fun σ ↦ qmk σ = q), f σ :=
    (Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin p))) qmk f).symm
  rw [hsplit]
  let fixedQuot : Fin p → Quotient (shiftSetoid p) := fun c ↦ qmk (finCycle c)
  have hfixed_inj : Function.Injective fixedQuot := by
    intro c₁ c₂ hq
    have hrel : (shiftSetoid p).r (finCycle c₁) (finCycle c₂) := Quotient.exact hq
    obtain ⟨k, hk⟩ := hrel
    have hfix1 : circulantShiftPerm p (finCycle c₁) = finCycle c₁ :=
      (circulantShiftPerm_eq_self_iff _).mpr ⟨c₁, rfl⟩
    have hiter : ∀ t : ℕ, (circulantShiftPerm p)^[t] (finCycle c₁) = finCycle c₁ := by
      intro t
      induction t with
      | zero => rfl
      | succ s ih => rw [Function.iterate_succ_apply', ih, hfix1]
    rw [hiter k] at hk
    have h0 := congrArg (fun τ : Equiv.Perm (Fin p) ↦ τ 0) hk
    simpa [finCycle_apply] using h0
  let fixedSet : Finset (Quotient (shiftSetoid p)) := Finset.univ.image fixedQuot
  rw [← Finset.sum_sdiff (Finset.subset_univ fixedSet)]
  have hfixed_sum :
      ∑ q ∈ fixedSet, ∑ σ ∈ Finset.univ.filter (fun σ ↦ qmk σ = q), f σ =
        ∑ c : Fin p, (MvPolynomial.X c : MvPolynomial (Fin p) ℤ) ^ p := by
    rw [Finset.sum_image (fun c₁ _ c₂ _ h ↦ hfixed_inj h)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hfiber : Finset.univ.filter (fun σ ↦ qmk σ = fixedQuot c) = {finCycle c} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, fixedQuot]
      constructor
      · intro hq
        have hrel : (shiftSetoid p).r (finCycle c) σ := Quotient.exact hq.symm
        obtain ⟨k, hk⟩ := hrel
        have hfix : circulantShiftPerm p (finCycle c) = finCycle c :=
          (circulantShiftPerm_eq_self_iff _).mpr ⟨c, rfl⟩
        have hiter : ∀ t : ℕ, (circulantShiftPerm p)^[t] (finCycle c) = finCycle c := by
          intro t
          induction t with
          | zero => rfl
          | succ s ih => rw [Function.iterate_succ_apply', ih, hfix]
        rw [hiter k] at hk
        exact hk.symm
      · rintro rfl
        rfl
    rw [hfiber, Finset.sum_singleton]
    simp [f, sign_finCycle_of_odd hp_odd c, circulantTerm_finCycle]
  rw [hfixed_sum, add_sub_cancel_right]
  refine Finset.dvd_sum fun q hq ↦ ?_
  obtain ⟨σ₀, rfl⟩ := Quotient.exists_rep q
  have hnot_fix : circulantShiftPerm p σ₀ ≠ σ₀ := by
    intro hfix
    obtain ⟨c, hc⟩ := (circulantShiftPerm_eq_self_iff σ₀).mp hfix
    rw [Finset.mem_sdiff] at hq
    apply hq.2
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, by simp [fixedQuot, hc, qmk]⟩
  have hfiber_card :
      (Finset.univ.filter (fun σ ↦ qmk σ = qmk σ₀)).card = p := by
    have heq_img :
        Finset.univ.filter (fun σ ↦ qmk σ = qmk σ₀) =
          (Finset.univ : Finset (Fin p)).image (fun k ↦ (circulantShiftPerm p)^[k.1] σ₀) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hq_eq
        have hrel : (shiftSetoid p).r σ₀ σ := Quotient.exact hq_eq.symm
        obtain ⟨k, hk⟩ := hrel
        refine ⟨⟨k % p, Nat.mod_lt k hp.pos⟩, ?_⟩
        rw [← hk]
        have hiter_mul : ∀ q : ℕ,
            (circulantShiftPerm p)^[p * q + k % p] σ₀ =
              (circulantShiftPerm p)^[k % p] σ₀ := by
          intro q
          induction q with
          | zero => simp
          | succ t ih =>
            have hstep : p * (t + 1) + k % p = (p * t + k % p) + p := by ring
            rw [hstep, Function.iterate_add_apply, circulantShiftPerm_iterate_card, ih]
        have hk_eq : (circulantShiftPerm p)^[k] σ₀ =
            (circulantShiftPerm p)^[p * (k / p) + k % p] σ₀ :=
          congrArg (fun t ↦ (circulantShiftPerm p)^[t] σ₀) (Nat.div_add_mod k p).symm
        exact (hk_eq.trans (hiter_mul (k / p))).symm
      · rintro ⟨k, rfl⟩
        exact Eq.symm (Quotient.sound ⟨k.1, rfl⟩)
    rw [heq_img,
      Finset.card_image_of_injective _ (shiftPerm_iterate_injective_of_ne hp hnot_fix),
      Finset.card_fin]
  have hfiber_sum :
      ∑ σ ∈ Finset.univ.filter (fun σ ↦ qmk σ = qmk σ₀), f σ =
        (p : MvPolynomial (Fin p) ℤ) * f σ₀ := by
    have hconst :
        ∑ σ ∈ Finset.univ.filter (fun σ ↦ qmk σ = qmk σ₀), f σ =
          ∑ _ ∈ Finset.univ.filter (fun σ ↦ qmk σ = qmk σ₀), f σ₀ := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have hq_eq : qmk σ = qmk σ₀ := (Finset.mem_filter.mp hσ).2
      exact hf_rel (Quotient.exact hq_eq)
    rw [hconst, Finset.sum_const, hfiber_card, nsmul_eq_mul]
  rw [hfiber_sum]
  exact dvd_mul_right _ _

private lemma circulant_det_mod_prime_mvPoly_two :
    ((2 : ℕ) : MvPolynomial (Fin 2) ℤ) ∣
      (Matrix.rowCirculant (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ)).det -
        ∑ j : Fin 2, (MvPolynomial.X j) ^ 2 := by
  have h01 : (0 : Fin 2) - 1 = 1 := by decide
  have h10 : (1 : Fin 2) - 0 = 1 := by decide
  have hdet :
      (Matrix.rowCirculant (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ)).det =
        MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.rowCirculant_apply, sub_self, h01, h10]
    ring
  rw [hdet, Fin.sum_univ_two]
  refine ⟨-(MvPolynomial.X 1 ^ 2), ?_⟩
  norm_num
  ring

/-- **Claim (Moshaiov)**: for any prime `p`, the determinant of the `p × p` row-circulant matrix in
indeterminates `X_0, ..., X_{p-1}` over `ℤ` is congruent modulo `p` to `∑ j, X_j ^ p`. -/
theorem circulant_det_mod_prime_mvPoly {p : ℕ} (hp : p.Prime) :
    (p : MvPolynomial (Fin p) ℤ) ∣
      (Matrix.rowCirculant (MvPolynomial.X : Fin p → MvPolynomial (Fin p) ℤ)).det -
        ∑ j : Fin p, (MvPolynomial.X j) ^ p := by
  obtain rfl | hp_odd := hp.eq_two_or_odd'
  · exact circulant_det_mod_prime_mvPoly_two
  · exact circulant_det_mod_prime_mvPoly_odd hp hp_odd

/-- In `MvPolynomial (Fin p) (ZMod p)`, the determinant of `Matrix.rowCirculant MvPolynomial.X`
equals `∑ j, MvPolynomial.X j ^ p`. -/
theorem circulant_det_mod_prime_zmod {p : ℕ} (hp : p.Prime) :
    (Matrix.rowCirculant (MvPolynomial.X : Fin p → MvPolynomial (Fin p) (ZMod p))).det =
      ∑ j : Fin p, (MvPolynomial.X j) ^ p := by
  obtain ⟨q, hq⟩ := circulant_det_mod_prime_mvPoly hp
  let φ : MvPolynomial (Fin p) ℤ →+* MvPolynomial (Fin p) (ZMod p) :=
    MvPolynomial.map (Int.castRingHom (ZMod p))
  have hmap := congrArg φ hq
  have hzero : φ (p : MvPolynomial (Fin p) ℤ) = 0 := by
    change MvPolynomial.map (Int.castRingHom (ZMod p)) (MvPolynomial.C (p : ℤ)) = 0
    rw [MvPolynomial.map_C]
    simp
  rw [map_sub, map_mul, hzero, zero_mul, sub_eq_zero] at hmap
  have hdet_map :
      φ (Matrix.rowCirculant (MvPolynomial.X : Fin p → MvPolynomial (Fin p) ℤ)).det =
        (Matrix.rowCirculant (MvPolynomial.X : Fin p → MvPolynomial (Fin p) (ZMod p))).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_rowCirculant]
    congr 1
    ext j
    simp [φ]
  have hsum_map :
      φ (∑ j : Fin p, (MvPolynomial.X j : MvPolynomial (Fin p) ℤ) ^ p) =
        ∑ j : Fin p, (MvPolynomial.X j : MvPolynomial (Fin p) (ZMod p)) ^ p := by
    simp [φ]
  rw [hdet_map, hsum_map] at hmap
  exact hmap

/-- Integer specialization of Moshaiov's Claim: for any prime `p` and `a : Fin p → ℤ`,
`p ∣ (Matrix.rowCirculant a).det - ∑ j, a j ^ p`. -/
theorem circulant_det_mod_prime_int {p : ℕ} (hp : p.Prime) (a : Fin p → ℤ) :
    (p : ℤ) ∣ (Matrix.rowCirculant a).det - ∑ j : Fin p, a j ^ p := by
  obtain ⟨q, hq⟩ := circulant_det_mod_prime_mvPoly hp
  refine ⟨MvPolynomial.eval a q, ?_⟩
  have hev := congrArg (MvPolynomial.eval a) hq
  have hdet :
      MvPolynomial.eval a
          (Matrix.rowCirculant (MvPolynomial.X : Fin p → MvPolynomial (Fin p) ℤ)).det =
        (Matrix.rowCirculant a).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_rowCirculant]
    congr 1
    ext j
    simp
  have hsum :
      MvPolynomial.eval a (∑ j : Fin p, (MvPolynomial.X j : MvPolynomial (Fin p) ℤ) ^ p) =
        ∑ j : Fin p, a j ^ p := by
    simp
  have hp_ev : MvPolynomial.eval a (p : MvPolynomial (Fin p) ℤ) = (p : ℤ) := by
    change MvPolynomial.eval a (MvPolynomial.C (p : ℤ)) = (p : ℤ)
    simp
  rw [map_sub, map_mul, hdet, hsum, hp_ev] at hev
  exact hev

/-- Column-circulant integer specialization via `Matrix.det_rowCirculant`. -/
theorem matrix_circulant_det_mod_prime_int {p : ℕ} (hp : p.Prime) (a : Fin p → ℤ) :
    (p : ℤ) ∣ (Matrix.circulant a).det - ∑ j : Fin p, a j ^ p := by
  rw [← Matrix.det_rowCirculant]
  exact circulant_det_mod_prime_int hp a

/-- Over any commutative ring `R` of prime characteristic `p`, the determinant of
`Matrix.rowCirculant a` equals `∑ j, a j ^ p`. -/
theorem circulant_det_charP {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) [CharP R p]
    (a : Fin p → R) :
    (Matrix.rowCirculant a).det = ∑ j : Fin p, a j ^ p := by
  obtain ⟨q, hq⟩ := circulant_det_mod_prime_mvPoly hp
  let ev : MvPolynomial (Fin p) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) a
  have hev := congrArg ev hq
  have hzero : ev (p : MvPolynomial (Fin p) ℤ) = 0 := by
    change MvPolynomial.eval₂Hom (Int.castRingHom R) a (MvPolynomial.C (p : ℤ)) = 0
    simp [CharP.cast_eq_zero]
  have hdet :
      ev (Matrix.rowCirculant (MvPolynomial.X : Fin p → MvPolynomial (Fin p) ℤ)).det =
        (Matrix.rowCirculant a).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_rowCirculant]
    congr 1
    ext j
    simp [ev]
  have hsum :
      ev (∑ j : Fin p, (MvPolynomial.X j : MvPolynomial (Fin p) ℤ) ^ p) =
        ∑ j : Fin p, a j ^ p := by
    simp [ev]
  rw [map_sub, map_mul, hzero, zero_mul, sub_eq_zero, hdet, hsum] at hev
  exact hev

end Papers.arxiv_2210_15467
