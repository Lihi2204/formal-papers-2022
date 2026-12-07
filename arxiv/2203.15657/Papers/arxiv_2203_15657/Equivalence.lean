module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipak K. Bhunia, Cristina
   Fernández-Córdoba, Mercè Villanueva, "Construction and Linearity of Z_pZ_{p^2}-Linear
   Generalized Hadamard Codes", arXiv:2203.15657 (v1), https://arxiv.org/abs/2203.15657.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15657.Construction

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-!
# Permutation Equivalence of $\mathbb{Z}_p\mathbb{Z}_{p^2}$-Linear GH Codes

This module formalizes Section 4 of `arXiv:2203.15657v1`, showing that replacing the standard
starting tuple $(1, 2, \dots, p - 1)$ in $A_p^{1, 1}$ by any valid generator tuple
$a = (a_0, \dots, a_{p - 2}) \in \mathbb{Z}_{p^2}^{p - 1}$ satisfying
$\{p a_0, \dots, p a_{p - 2}\} = p\mathbb{Z}_{p^2} \setminus \{0\}$ yields a
$\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive generalized Hadamard code $\mathcal{H}_{p, a}^{t_1, t_2}$
of type $(\alpha_1, \alpha_2; t_1, t_2)$ whose Gray image $H_{p, a}^{t_1, t_2}$ is
permutation-equivalent to the standard code $H_p^{t_1, t_2}$.

## Main declarations

* `ArePermEquivCodes`, `arePermEquivCodes_def`, `arePermEquivCodes_iff`,
  `ArePermEquivCodes.refl`, `ArePermEquivCodes.symm`, `ArePermEquivCodes.trans`,
  `ArePermEquivCodes.natCard_eq`, `ArePermEquivCodes.hammingMinDist_eq`,
  `ArePermEquivCodes.codeRank_eq`, `ArePermEquivCodes.codeKernelDim_eq`.
* `carletGrayMap_mul_one_add_mul_p`.
* `tuplePerm`, `tuplePerm_spec`, `tupleShift`, `mul_standardGenTuple_eq`.
* `rightColPerm`, `rightColShift`, `genMatrixRightWith_rightColPerm`.
* `ghColPerm`, `mixedGrayMap_rowComboHomWith_comp_ghColPerm`.
* `arePermEquivCodes_ghLinearCodeWith`, `prop_case11`, `theorem_equiv_ghLinearCodeWith`,
  `arePermEquivCodes_ghLinearCodeWith_of_valid`, `IsValidGenTuple.comp_perm`,
  `arePermEquivCodes_ghLinearCodeWith_comp_perm`.

## Source correspondence

* `arXiv:2203.15657v1`:
  * Section 4 (definitions of permutation action and permutation equivalence):
    `ArePermEquivCodes`, `arePermEquivCodes_iff`, `ArePermEquivCodes.refl`,
    `ArePermEquivCodes.symm`, `ArePermEquivCodes.trans`, `ArePermEquivCodes.natCard_eq`,
    `ArePermEquivCodes.hammingMinDist_eq`, `ArePermEquivCodes.codeRank_eq`,
    `ArePermEquivCodes.codeKernelDim_eq`.
  * Section 4 (Proposition 4.1, Eq. (11)): `prop_case11`.
  * Section 4 (Theorem 4.1 on $A_{p, a}^{t_1, t_2}$, Eq. (12)):
    `arePermEquivCodes_ghLinearCodeWith`, `theorem_equiv_ghLinearCodeWith`.
  * Section 4 (Example 4.1 on permuting coordinates of $a$):
    `arePermEquivCodes_ghLinearCodeWith_of_valid`, `IsValidGenTuple.comp_perm`,
    `arePermEquivCodes_ghLinearCodeWith_comp_perm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Function

/-! ### 1. Unrestricted permutation equivalence of codes over $\mathbb{Z}_p$ -/

section PermEquiv

/-- Two unrestricted codes $C_1, C_2 \subseteq \mathbb{Z}_p^n$ are permutation-equivalent if there
exists a coordinate permutation $e \in \mathcal{S}_n$ sending $C_1$ onto $C_2$ via
$c \mapsto c \circ e^{-1}$. -/
def ArePermEquivCodes {p n : ℕ} (C₁ C₂ : Set (Fin n → ZMod p)) : Prop :=
  ∃ e : Equiv.Perm (Fin n), (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) e.symm) '' C₁ = C₂

/-- Definitional expansion of `ArePermEquivCodes`. -/
theorem arePermEquivCodes_def {p n : ℕ} (C₁ C₂ : Set (Fin n → ZMod p)) :
    ArePermEquivCodes C₁ C₂ =
      (∃ e : Equiv.Perm (Fin n),
        (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) e.symm) '' C₁ = C₂) :=
  (rfl)

/-- Coordinate-composition characterization of `ArePermEquivCodes`:
$C_2 = \{c \circ e^{-1} : c \in C_1\}$. -/
theorem arePermEquivCodes_iff {p n : ℕ} (C₁ C₂ : Set (Fin n → ZMod p)) :
    ArePermEquivCodes C₁ C₂ ↔
      ∃ e : Equiv.Perm (Fin n), (· ∘ e.symm) '' C₁ = C₂ :=
  Iff.rfl

/-- Reflexivity of permutation equivalence. -/
theorem ArePermEquivCodes.refl {p n : ℕ} (C : Set (Fin n → ZMod p)) :
    ArePermEquivCodes C C :=
  ⟨Equiv.refl _, by ext x; simp⟩

/-- Symmetry of permutation equivalence. -/
theorem ArePermEquivCodes.symm {p n : ℕ} {C₁ C₂ : Set (Fin n → ZMod p)}
    (h : ArePermEquivCodes C₁ C₂) : ArePermEquivCodes C₂ C₁ := by
  rw [arePermEquivCodes_iff] at h ⊢
  obtain ⟨e, rfl⟩ := h
  refine ⟨e.symm, ?_⟩
  ext x
  simp only [Equiv.symm_symm, Set.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨c, hc, rfl⟩
    convert hc using 1
    ext i
    simp
  · intro hx
    refine ⟨x, hx, ?_⟩
    ext i
    simp

/-- Transitivity of permutation equivalence. -/
theorem ArePermEquivCodes.trans {p n : ℕ} {C₁ C₂ C₃ : Set (Fin n → ZMod p)}
    (h₁₂ : ArePermEquivCodes C₁ C₂) (h₂₃ : ArePermEquivCodes C₂ C₃) :
    ArePermEquivCodes C₁ C₃ := by
  rw [arePermEquivCodes_iff] at h₁₂ h₂₃ ⊢
  obtain ⟨e₁, rfl⟩ := h₁₂
  obtain ⟨e₂, rfl⟩ := h₂₃
  refine ⟨e₁.trans e₂, ?_⟩
  rw [← Set.image_comp]
  congr 1

/-- Permutation-equivalent codes have equal cardinality. -/
theorem ArePermEquivCodes.natCard_eq {p n : ℕ} {C₁ C₂ : Set (Fin n → ZMod p)}
    (h : ArePermEquivCodes C₁ C₂) : Nat.card C₁ = Nat.card C₂ := by
  obtain ⟨e, rfl⟩ := h
  exact (Nat.card_image_of_injective
    (LinearEquiv.injective (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) e.symm)) C₁).symm

/-- Permutation-equivalent codes have equal minimum Hamming distance. -/
theorem ArePermEquivCodes.hammingMinDist_eq {p n : ℕ} {C₁ C₂ : Set (Fin n → ZMod p)}
    (h : ArePermEquivCodes C₁ C₂) :
    Set.hammingMinDist C₁ = Set.hammingMinDist C₂ := by
  rw [arePermEquivCodes_iff] at h
  obtain ⟨e, rfl⟩ := h
  refine (Set.hammingMinDist_image (fun c : Fin n → ZMod p ↦ c ∘ e.symm) ?_).symm
  intro x _ y _ _
  rw [hammingDist, hammingDist, Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp e.symm (fun i : Fin n ↦ if x i ≠ y i then 1 else 0)

/-- Permutation-equivalent codes over $\mathbb{Z}_p$ have equal rank. -/
theorem ArePermEquivCodes.codeRank_eq {p n : ℕ} {C₁ C₂ : Set (Fin n → ZMod p)}
    (h : ArePermEquivCodes C₁ C₂) :
    Coding.codeRank (ZMod p) C₁ = Coding.codeRank (ZMod p) C₂ := by
  obtain ⟨e, rfl⟩ := h
  exact (Coding.codeRank_image_perm e C₁).symm

/-- Permutation-equivalent codes over $\mathbb{Z}_p$ have equal kernel dimension. -/
theorem ArePermEquivCodes.codeKernelDim_eq {p n : ℕ} {C₁ C₂ : Set (Fin n → ZMod p)}
    (h : ArePermEquivCodes C₁ C₂) :
    Coding.codeKernelDim p C₁ = Coding.codeKernelDim p C₂ := by
  obtain ⟨e, rfl⟩ := h
  exact (Coding.codeKernelDim_image_perm e C₁).symm

end PermEquiv

/-! ### 2. Unit scaling and Carlet's Gray map shift identity -/

section UnitScaling

private lemma zmod_sq_mul_p_self (p : ℕ) :
    (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
  have h := ZMod.natCast_self (p ^ 2)
  push_cast at h
  simpa [sq] using h

private lemma natCast_zmod_val_mul_p {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (((k : ZMod p).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) =
      (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
  rw [ZMod.val_natCast]
  conv_rhs => rw [hdiv]
  push_cast
  calc ((k % p : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
      = (0 * (k / p : ℕ) : ZMod (p ^ 2)) + ((k % p : ℕ) : ZMod (p ^ 2)) * p := by ring
    _ = ((p : ZMod (p ^ 2)) * p) * (k / p : ℕ) + ((k % p : ℕ) : ZMod (p ^ 2)) * p := by
        rw [zmod_sq_mul_p_self]
    _ = ((p : ZMod (p ^ 2)) * (k / p : ℕ) + (k % p : ℕ)) * p := by ring

private lemma zmod_val_mul_p_mul_nat {p : ℕ} [Fact p.Prime] (μ : ZMod p) (n : ℕ) :
    (μ.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (n : ZMod (p ^ 2)) =
      (((μ * (n : ZMod p)).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h1 : (μ.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (n : ZMod (p ^ 2)) =
      ((μ.val * n : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by push_cast; ring
  have h2 : (((μ.val * n : ℕ) : ZMod p) : ZMod p) = μ * (n : ZMod p) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h1, ← natCast_zmod_val_mul_p, h2]

/-- Multiplying $u \in \mathbb{Z}_{p^2}$ by the unit $1 + t p$ ($t \in \mathbb{Z}_p$) cyclically
shifts the coordinates of Carlet's $p$-ary Gray image $\phi(u)$ by $t$:
$\phi((1 + t p) u)_j = \phi(u)_{(j + t) \bmod p}$. -/
theorem carletGrayMap_mul_one_add_mul_p {p : ℕ} [Fact p.Prime] (t : ZMod p)
    (u : ZMod (p ^ 2)) (j : Fin p) :
    Coding.carletGrayMap p
        (((1 : ZMod (p ^ 2)) + (t.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * u) j =
      Coding.carletGrayMap p u ⟨(j.val + t.val) % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let u₀ : ℕ := Coding.pAryLow p u
  let u₁ : ℕ := Coding.pAryHigh p u
  have hu : u = (u₀ : ZMod (p ^ 2)) + (u₁ : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
    simpa [u₀, u₁] using (Coding.pAryLow_add_mul_p hp.pos u).symm
  have hprod : ((1 : ZMod (p ^ 2)) + (t.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * u =
      (u₀ : ZMod (p ^ 2)) +
        (((u₁ + t.val * u₀ : ℕ) : ZMod p).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
    rw [natCast_zmod_val_mul_p]
    conv_lhs => rw [hu]
    push_cast
    calc ((1 : ZMod (p ^ 2)) + (t.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
          ((u₀ : ZMod (p ^ 2)) + (u₁ : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))
        = (u₀ : ZMod (p ^ 2)) +
            ((u₁ : ZMod (p ^ 2)) + (t.val : ZMod (p ^ 2)) * (u₀ : ZMod (p ^ 2))) *
              (p : ZMod (p ^ 2)) +
            ((t.val : ZMod (p ^ 2)) * (u₁ : ZMod (p ^ 2))) *
              ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
      _ = (u₀ : ZMod (p ^ 2)) +
            ((u₁ : ZMod (p ^ 2)) + (t.val : ZMod (p ^ 2)) * (u₀ : ZMod (p ^ 2))) *
              (p : ZMod (p ^ 2)) := by
          rw [zmod_sq_mul_p_self, mul_zero, add_zero]
  have hu₀_lt : u₀ < p ^ 2 :=
    (Coding.pAryLow_lt hp.pos u).trans (by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt)
  have hu₀_val : ((u₀ : ZMod (p ^ 2))).val = u₀ := ZMod.val_natCast_of_lt hu₀_lt
  have hlow0 : Coding.pAryLow p (u₀ : ZMod (p ^ 2)) = u₀ := by
    rw [Coding.pAryLow_def, hu₀_val]
    exact Nat.mod_eq_of_lt (Coding.pAryLow_lt hp.pos u)
  have hhigh0 : Coding.pAryHigh p (u₀ : ZMod (p ^ 2)) = 0 := by
    rw [Coding.pAryHigh_def, hu₀_val]
    exact Nat.div_eq_of_lt (Coding.pAryLow_lt hp.pos u)
  rw [hprod, Coding.carletGrayMap_add_nat_mul_p, Coding.carletGrayMap_apply,
    Coding.carletGrayMap_apply, hlow0, hhigh0]
  have hmod : (((j.val + t.val) % p : ℕ) : ZMod p) = (j.val : ZMod p) + (t.val : ZMod p) := by
    rw [ZMod.natCast_mod, Nat.cast_add]
  have hcast : (((u₁ + t.val * u₀ : ℕ) : ZMod p)) =
      (u₁ : ZMod p) + (t.val : ZMod p) * (u₀ : ZMod p) := by
    push_cast; ring
  rw [hmod, hcast]
  dsimp only [u₀, u₁]
  push_cast
  ring

private lemma unitOneAddMulP_mul_neg {p : ℕ} (s : ZMod p) :
    ((1 : ZMod (p ^ 2)) + (s.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
      ((1 : ZMod (p ^ 2)) + ((-s).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have : NeZero p := ⟨hp.ne'⟩
    have hsum : s.val + (-s).val = p * ((s.val + (-s).val) / p) := by
      have h := (Nat.div_add_mod (s.val + (-s).val) p).symm
      rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero, add_zero] at h
      exact h
    have hcast : ((s.val + (-s).val : ℕ) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * (((s.val + (-s).val) / p : ℕ) : ZMod (p ^ 2)) := by
      conv_lhs => rw [hsum]
      push_cast
      rfl
    calc ((1 : ZMod (p ^ 2)) + (s.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
          ((1 : ZMod (p ^ 2)) + ((-s).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))
        = 1 + ((s.val + (-s).val : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) +
            ((s.val : ZMod (p ^ 2)) * ((-s).val : ZMod (p ^ 2))) *
              ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by push_cast; ring
      _ = 1 + ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
            (((s.val + (-s).val) / p : ℕ) : ZMod (p ^ 2)) +
            ((s.val : ZMod (p ^ 2)) * ((-s).val : ZMod (p ^ 2))) *
              ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
          rw [hcast]; ring
      _ = 1 := by simp [zmod_sq_mul_p_self]

private def unitOneAddMulP {p : ℕ} (s : ZMod p) : (ZMod (p ^ 2))ˣ where
  val := (1 : ZMod (p ^ 2)) + (s.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
  inv := (1 : ZMod (p ^ 2)) + ((-s).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
  val_inv := unitOneAddMulP_mul_neg s
  inv_val := by rw [mul_comm]; exact unitOneAddMulP_mul_neg s

private def finZModEquiv (m : ℕ) [NeZero m] : Fin m ≃ ZMod m where
  toFun b := (b.val : ZMod m)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv b := Fin.ext (ZMod.val_natCast_of_lt b.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private def mulUnitFinPerm {p : ℕ} [Fact p.Prime] (s : ZMod p) : Equiv.Perm (Fin (p ^ 2)) :=
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  (finZModEquiv (p ^ 2)).trans
    ((Units.mulLeft (unitOneAddMulP s)).trans (finZModEquiv (p ^ 2)).symm)

private lemma mulUnitFinPerm_val {p : ℕ} [Fact p.Prime] (s : ZMod p) (b : Fin (p ^ 2)) :
    ((mulUnitFinPerm s b).val : ZMod (p ^ 2)) =
      ((1 : ZMod (p ^ 2)) + (s.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        (b.val : ZMod (p ^ 2)) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  simp [mulUnitFinPerm, finZModEquiv, unitOneAddMulP]

private def shiftFinPerm {p : ℕ} [Fact p.Prime] (t : ZMod p) : Equiv.Perm (Fin p) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  (finZModEquiv p).trans ((Equiv.addRight t).trans (finZModEquiv p).symm)

private lemma shiftFinPerm_apply {p : ℕ} [Fact p.Prime] (t : ZMod p) (j : Fin p) :
    shiftFinPerm t j = ⟨(j.val + t.val) % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  apply Fin.ext
  simp [shiftFinPerm, finZModEquiv, ZMod.val_add]

end UnitScaling

/-! ### 3. Generator-tuple alignment and inductive column permutation -/

section TupleAndMatrixAlignment

/-- Bijection $k \mapsto (a_k \bmod p) - 1$ on `Fin (p - 1)` induced by a valid generator tuple. -/
noncomputable def lowDigitEquiv {p : ℕ} [Fact p.Prime] {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) : Equiv.Perm (Fin (p - 1)) :=
  let hp : p.Prime := Fact.out
  let f : Fin (p - 1) → Fin (p - 1) := fun k ↦
    ⟨(a k).val % p - 1, by
      have hlt : (a k).val % p < p := Nat.mod_lt _ hp.pos
      have hnz : (a k).val % p ≠ 0 := ha.not_dvd_entry k
      omega⟩
  have hfinj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have hv : (a k₁).val % p - 1 = (a k₂).val % p - 1 := congrArg Fin.val hk
    have h1 : (a k₁).val % p ≠ 0 := ha.not_dvd_entry k₁
    have h2 : (a k₂).val % p ≠ 0 := ha.not_dvd_entry k₂
    exact ha.inj_low (by dsimp only; omega)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)

/-- Coordinate permutation $\tau \in \mathcal{S}_{p - 1}$ aligning a valid generator tuple $a$
so that $a_{\tau(k)} \equiv k + 1 \pmod{p}$. -/
noncomputable def tuplePerm {p : ℕ} [Fact p.Prime] {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) : Equiv.Perm (Fin (p - 1)) :=
  (lowDigitEquiv ha).symm

/-- Definitional expansion of `tuplePerm`. -/
theorem tuplePerm_def {p : ℕ} [Fact p.Prime] {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) : tuplePerm ha = (lowDigitEquiv ha).symm :=
  (rfl)

/-- Low $p$-ary digit property of `tuplePerm`: `(a (tuplePerm ha k)).val % p = k.val + 1`. -/
theorem tuplePerm_spec {p : ℕ} [Fact p.Prime] {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) (k : Fin (p - 1)) :
    (a (tuplePerm ha k)).val % p = k.val + 1 := by
  have h := congrArg Fin.val ((lowDigitEquiv ha).apply_symm_apply k)
  dsimp only [lowDigitEquiv, Equiv.ofBijective_apply] at h
  have hnz : (a (tuplePerm ha k)).val % p ≠ 0 := ha.not_dvd_entry (tuplePerm ha k)
  change (a (tuplePerm ha k)).val % p - 1 = k.val at h
  omega

/-- Unit-scaling parameter $s_k \in \mathbb{Z}_p$ satisfying
$(1 + s_k p) (k + 1) = a_{\tau(k)}$ in $\mathbb{Z}_{p^2}$. -/
noncomputable def tupleShift {p : ℕ} [Fact p.Prime] {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) (k : Fin (p - 1)) : ZMod p :=
  (Coding.pAryHigh p (a (tuplePerm ha k)) : ZMod p) * ((k.val + 1 : ZMod p)⁻¹)

/-- Definitional expansion of `tupleShift`. -/
theorem tupleShift_def {p : ℕ} [Fact p.Prime] {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) (k : Fin (p - 1)) :
    tupleShift ha k =
      (Coding.pAryHigh p (a (tuplePerm ha k)) : ZMod p) * ((k.val + 1 : ZMod p)⁻¹) :=
  (rfl)

/-- Exact unit scaling relating `standardGenTuple p k` to `a (tuplePerm ha k)` in
$\mathbb{Z}_{p^2}$. -/
theorem mul_standardGenTuple_eq {p : ℕ} [Fact p.Prime] {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) (k : Fin (p - 1)) :
    ((1 : ZMod (p ^ 2)) + ((tupleShift ha k).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        standardGenTuple p k =
      a (tuplePerm ha k) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hlt : k.val + 1 < p := by omega
  have hne0 : ((k.val + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
    omega
  have hcancel : tupleShift ha k * ((k.val + 1 : ℕ) : ZMod p) =
      (Coding.pAryHigh p (a (tuplePerm ha k)) : ZMod p) := by
    rw [tupleShift_def]
    push_cast at hne0 ⊢
    exact inv_mul_cancel_right₀ hne0 _
  have hhigh_lt : Coding.pAryHigh p (a (tuplePerm ha k)) < p :=
    Coding.pAryHigh_lt hp.pos (a (tuplePerm ha k))
  have hterm2 : ((tupleShift ha k).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
      standardGenTuple p k =
      (Coding.pAryHigh p (a (tuplePerm ha k)) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
    rw [standardGenTuple_apply, zmod_val_mul_p_mul_nat, hcancel,
      ZMod.val_natCast_of_lt hhigh_lt]
  have hterm1 : (1 : ZMod (p ^ 2)) * standardGenTuple p k =
      (Coding.pAryLow p (a (tuplePerm ha k)) : ZMod (p ^ 2)) := by
    rw [one_mul, standardGenTuple_apply, Coding.pAryLow_def, tuplePerm_spec ha k]
  rw [add_mul, hterm1, hterm2]
  simpa using Coding.pAryLow_add_mul_p hp.pos (a (tuplePerm ha k))

/-- Stage-1 column shift for `(k + 1, 1)`. -/
noncomputable def stageOneRightColShift {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) :
    ∀ k : ℕ, Fin (alpha2 p (k + 1) 1) → ZMod p
  | 0, c => tupleShift ha (finCongr (alpha2_one_one p) c)
  | k + 1, c =>
    let eStep := (stepOneRightEquiv p (alpha1 p (k + 1) 1) (alpha2 p (k + 1) 1)).trans
      (finCongr (alpha2_succ_left p (k + 1) 1 (Nat.succ_pos k) le_rfl).symm)
    match eStep.symm c with
    | Sum.inl _ => 0
    | Sum.inr (_, c') => stageOneRightColShift ha k c'

/-- Stage-1 column permutation for `(k + 1, 1)`. -/
noncomputable def stageOneRightColPerm {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) :
    ∀ k : ℕ, Equiv.Perm (Fin (alpha2 p (k + 1) 1))
  | 0 =>
    ((finCongr (alpha2_one_one p)).trans (tuplePerm ha)).trans (finCongr (alpha2_one_one p)).symm
  | k + 1 =>
    let permK := stageOneRightColPerm ha k
    let shiftK := stageOneRightColShift ha k
    let eStep := (stepOneRightEquiv p (alpha1 p (k + 1) 1) (alpha2 p (k + 1) 1)).trans
      (finCongr (alpha2_succ_left p (k + 1) 1 (Nat.succ_pos k) le_rfl).symm)
    let eInner : (Fin (p - 1) × Fin (alpha1 p (k + 1) 1)) ⊕
        (Fin (p ^ 2) × Fin (alpha2 p (k + 1) 1)) ≃
        (Fin (p - 1) × Fin (alpha1 p (k + 1) 1)) ⊕
        (Fin (p ^ 2) × Fin (alpha2 p (k + 1) 1)) :=
      { toFun := fun s ↦ match s with
          | Sum.inl bc => Sum.inl bc
          | Sum.inr (b, c) => Sum.inr (mulUnitFinPerm (shiftK c) b, permK c)
        invFun := fun s ↦ match s with
          | Sum.inl bc => Sum.inl bc
          | Sum.inr (b', c') =>
            let c := permK.symm c'
            Sum.inr ((mulUnitFinPerm (shiftK c)).symm b', c)
        left_inv := fun s ↦ by rcases s with bc | ⟨b, c⟩ <;> simp
        right_inv := fun s ↦ by rcases s with bc | ⟨b', c'⟩ <;> simp }
    eStep.symm.trans (eInner.trans eStep)

private lemma stageOneRightColPerm_succ_inl {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (k : ℕ)
    (b : Fin (p - 1)) (c : Fin (alpha1 p (k + 1) 1)) :
    stageOneRightColPerm ha (k + 1)
        (finCongr (alpha2_succ_left p (k + 1) 1 (Nat.succ_pos k) le_rfl).symm
          (stepOneRightEquiv p (alpha1 p (k + 1) 1) (alpha2 p (k + 1) 1) (Sum.inl (b, c)))) =
      finCongr (alpha2_succ_left p (k + 1) 1 (Nat.succ_pos k) le_rfl).symm
        (stepOneRightEquiv p (alpha1 p (k + 1) 1) (alpha2 p (k + 1) 1) (Sum.inl (b, c))) := by
  simp [stageOneRightColPerm]

private lemma stageOneRightColPerm_succ_inr {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (k : ℕ)
    (b : Fin (p ^ 2)) (c : Fin (alpha2 p (k + 1) 1)) :
    stageOneRightColPerm ha (k + 1)
        (finCongr (alpha2_succ_left p (k + 1) 1 (Nat.succ_pos k) le_rfl).symm
          (stepOneRightEquiv p (alpha1 p (k + 1) 1) (alpha2 p (k + 1) 1) (Sum.inr (b, c)))) =
      finCongr (alpha2_succ_left p (k + 1) 1 (Nat.succ_pos k) le_rfl).symm
        (stepOneRightEquiv p (alpha1 p (k + 1) 1) (alpha2 p (k + 1) 1)
          (Sum.inr (mulUnitFinPerm (stageOneRightColShift ha k c) b,
            stageOneRightColPerm ha k c))) := by
  simp [stageOneRightColPerm]

private lemma stageOneRightColShift_succ_inl {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (k : ℕ)
    (b : Fin (p - 1)) (c : Fin (alpha1 p (k + 1) 1)) :
    stageOneRightColShift ha (k + 1)
        (finCongr (alpha2_succ_left p (k + 1) 1 (Nat.succ_pos k) le_rfl).symm
          (stepOneRightEquiv p (alpha1 p (k + 1) 1) (alpha2 p (k + 1) 1) (Sum.inl (b, c)))) =
      0 := by
  simp [stageOneRightColShift]

private lemma stageOneRightColShift_succ_inr {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (k : ℕ)
    (b : Fin (p ^ 2)) (c : Fin (alpha2 p (k + 1) 1)) :
    stageOneRightColShift ha (k + 1)
        (finCongr (alpha2_succ_left p (k + 1) 1 (Nat.succ_pos k) le_rfl).symm
          (stepOneRightEquiv p (alpha1 p (k + 1) 1) (alpha2 p (k + 1) 1) (Sum.inr (b, c)))) =
      stageOneRightColShift ha k c := by
  simp [stageOneRightColShift]

private lemma genMatrixRightWith_stageOne {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (k : ℕ)
    (r : Fin ((k + 1) + 1)) (col : Fin (alpha2 p (k + 1) 1)) :
    genMatrixRightWith p (k + 1) 1 a r (stageOneRightColPerm ha k col) =
      ((1 : ZMod (p ^ 2)) +
          ((stageOneRightColShift ha k col).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        genMatrixRight p (k + 1) 1 r col := by
  induction k with
  | zero =>
    rw [genMatrixRight_def, genMatrixRightWith_one_one, genMatrixRightWith_one_one,
      baseRightMatrix_apply, baseRightMatrix_apply]
    by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte]
      calc (p : ZMod (p ^ 2))
          = (p : ZMod (p ^ 2)) + ((stageOneRightColShift ha 0 col).val : ZMod (p ^ 2)) *
              ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by rw [zmod_sq_mul_p_self]; ring
        _ = ((1 : ZMod (p ^ 2)) +
              ((stageOneRightColShift ha 0 col).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
              (p : ZMod (p ^ 2)) := by ring
    · simp only [hr0, ↓reduceIte, stageOneRightColPerm, stageOneRightColShift, Equiv.trans_apply,
        finCongr_symm_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
      exact (mul_standardGenTuple_eq ha (finCongr (alpha2_one_one p) col)).symm
  | succ k ih =>
    let eStep := (stepOneRightEquiv p (alpha1 p (k + 1) 1) (alpha2 p (k + 1) 1)).trans
      (finCongr (alpha2_succ_left p (k + 1) 1 (Nat.succ_pos k) le_rfl).symm)
    obtain ⟨s, rfl⟩ := eStep.surjective col
    rcases s with ⟨b, c⟩ | ⟨b, c⟩
    · have hcol : eStep (Sum.inl (b, c)) =
          finCongr (alpha2_succ_left p (k + 1) 1 (Nat.succ_pos k) le_rfl).symm
            (stepOneRightEquiv p (alpha1 p (k + 1) 1) (alpha2 p (k + 1) 1) (Sum.inl (b, c))) :=
        rfl
      rw [hcol, stageOneRightColPerm_succ_inl, stageOneRightColShift_succ_inl, ZMod.val_zero,
        Nat.cast_zero, zero_mul, add_zero, one_mul, genMatrixRight_def]
      by_cases hlt : r.val < (k + 1) + 1
      · let r' : Fin ((k + 1) + 1) := ⟨r.val, hlt⟩
        have hr_eq : (⟨r'.val, by omega⟩ : Fin ((k + 1 + 1) + 1)) = r := Fin.ext rfl
        rw [← hr_eq, genMatrixRightWith_stepOne_row_inl (ht₁ := Nat.succ_pos k),
          genMatrixRightWith_stepOne_row_inl (ht₁ := Nat.succ_pos k),
          genMatrixLeftWith_eq_genMatrixLeft, genMatrixLeft_def]
      · have hr_eq : (⟨(k + 1) + 1, by omega⟩ : Fin ((k + 1 + 1) + 1)) = r :=
          Fin.ext (by dsimp only; omega)
        rw [← hr_eq, genMatrixRightWith_stepOne_last_inl (ht₁ := Nat.succ_pos k),
          genMatrixRightWith_stepOne_last_inl (ht₁ := Nat.succ_pos k)]
    · have hcol : eStep (Sum.inr (b, c)) =
          finCongr (alpha2_succ_left p (k + 1) 1 (Nat.succ_pos k) le_rfl).symm
            (stepOneRightEquiv p (alpha1 p (k + 1) 1) (alpha2 p (k + 1) 1) (Sum.inr (b, c))) :=
        rfl
      rw [hcol, stageOneRightColPerm_succ_inr, stageOneRightColShift_succ_inr, genMatrixRight_def]
      by_cases hlt : r.val < (k + 1) + 1
      · let r' : Fin ((k + 1) + 1) := ⟨r.val, hlt⟩
        have hr_eq : (⟨r'.val, by omega⟩ : Fin ((k + 1 + 1) + 1)) = r := Fin.ext rfl
        rw [← hr_eq, genMatrixRightWith_stepOne_row_inr (ht₁ := Nat.succ_pos k),
          genMatrixRightWith_stepOne_row_inr (ht₁ := Nat.succ_pos k), ← genMatrixRight_def]
        exact ih r' c
      · have hr_eq : (⟨(k + 1) + 1, by omega⟩ : Fin ((k + 1 + 1) + 1)) = r :=
          Fin.ext (by dsimp only; omega)
        rw [← hr_eq, genMatrixRightWith_stepOne_last_inr (ht₁ := Nat.succ_pos k),
          genMatrixRightWith_stepOne_last_inr (ht₁ := Nat.succ_pos k), mulUnitFinPerm_val]

/-- Stage-2 column permutation for `(k + 1, l + 1)`. -/
noncomputable def stageTwoRightColPerm {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (k : ℕ) :
    ∀ l : ℕ, Equiv.Perm (Fin (alpha2 p (k + 1) (l + 1)))
  | 0 => stageOneRightColPerm ha k
  | l + 1 =>
    let eStep := (stepTwoRightEquiv p (alpha2 p (k + 1) (l + 1))).trans
      (finCongr (alpha2_succ_right p (k + 1) (l + 1) (Nat.succ_pos k) (Nat.succ_pos l)).symm)
    eStep.symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin p)) (stageTwoRightColPerm ha k l)).trans eStep)

/-- Stage-2 column shift for `(k + 1, l + 1)`. -/
noncomputable def stageTwoRightColShift {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (k : ℕ) :
    ∀ l : ℕ, Fin (alpha2 p (k + 1) (l + 1)) → ZMod p
  | 0, c => stageOneRightColShift ha k c
  | l + 1, c =>
    let eStep := (stepTwoRightEquiv p (alpha2 p (k + 1) (l + 1))).trans
      (finCongr (alpha2_succ_right p (k + 1) (l + 1) (Nat.succ_pos k) (Nat.succ_pos l)).symm)
    stageTwoRightColShift ha k l (eStep.symm c).2

private lemma genMatrixRightWith_stageTwo {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (k l : ℕ)
    (r : Fin ((k + 1) + (l + 1))) (col : Fin (alpha2 p (k + 1) (l + 1))) :
    genMatrixRightWith p (k + 1) (l + 1) a r (stageTwoRightColPerm ha k l col) =
      ((1 : ZMod (p ^ 2)) +
          ((stageTwoRightColShift ha k l col).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        genMatrixRight p (k + 1) (l + 1) r col := by
  induction l with
  | zero => exact genMatrixRightWith_stageOne ha k r col
  | succ l ih =>
    let eStep := (stepTwoRightEquiv p (alpha2 p (k + 1) (l + 1))).trans
      (finCongr (alpha2_succ_right p (k + 1) (l + 1) (Nat.succ_pos k) (Nat.succ_pos l)).symm)
    obtain ⟨⟨b, c⟩, rfl⟩ := eStep.surjective col
    have hperm : stageTwoRightColPerm ha k (l + 1) (eStep (b, c)) =
        finCongr (alpha2_succ_right p (k + 1) (l + 1) (Nat.succ_pos k) (Nat.succ_pos l)).symm
          (stepTwoRightEquiv p (alpha2 p (k + 1) (l + 1))
            (b, stageTwoRightColPerm ha k l c)) := by
      dsimp only [stageTwoRightColPerm, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply]
      rfl
    have hshift : stageTwoRightColShift ha k (l + 1) (eStep (b, c)) =
        stageTwoRightColShift ha k l c := by
      dsimp only [stageTwoRightColShift]
      rw [Equiv.symm_apply_apply]
    have hcol : eStep (b, c) =
        finCongr (alpha2_succ_right p (k + 1) (l + 1) (Nat.succ_pos k) (Nat.succ_pos l)).symm
          (stepTwoRightEquiv p (alpha2 p (k + 1) (l + 1)) (b, c)) := rfl
    rw [hperm, hshift, hcol, genMatrixRight_def]
    by_cases hlt : r.val < (k + 1) + (l + 1)
    · let r' : Fin ((k + 1) + (l + 1)) := ⟨r.val, hlt⟩
      have hr_eq : (⟨r'.val, by omega⟩ : Fin ((k + 1) + (l + 1 + 1))) = r := Fin.ext rfl
      rw [← hr_eq, genMatrixRightWith_stepTwo_row (ht₁ := Nat.succ_pos k) (ht₂ := Nat.succ_pos l),
        genMatrixRightWith_stepTwo_row (ht₁ := Nat.succ_pos k) (ht₂ := Nat.succ_pos l),
        ← genMatrixRight_def]
      exact ih r' c
    · have hr_eq : (⟨(k + 1) + (l + 1), by omega⟩ : Fin ((k + 1) + (l + 1 + 1))) = r :=
        Fin.ext (by dsimp only; omega)
      rw [← hr_eq, genMatrixRightWith_stepTwo_last (ht₁ := Nat.succ_pos k) (ht₂ := Nat.succ_pos l),
        genMatrixRightWith_stepTwo_last (ht₁ := Nat.succ_pos k) (ht₂ := Nat.succ_pos l)]
      calc (p : ZMod (p ^ 2)) * (b.val : ZMod (p ^ 2))
          = (p : ZMod (p ^ 2)) * (b.val : ZMod (p ^ 2)) +
              ((stageTwoRightColShift ha k l c).val : ZMod (p ^ 2)) *
                ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (b.val : ZMod (p ^ 2)) := by
              rw [zmod_sq_mul_p_self]; ring
        _ = ((1 : ZMod (p ^ 2)) +
              ((stageTwoRightColShift ha k l c).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
              ((p : ZMod (p ^ 2)) * (b.val : ZMod (p ^ 2))) := by ring

/-- Inductive column permutation on the right ($\mathbb{Z}_{p^2}$) block aligning
`genMatrixRightWith p t₁ t₂ a` with `genMatrixRight p t₁ t₂` up to column-wise unit scaling. -/
noncomputable def rightColPerm {p : ℕ} [Fact p.Prime] {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Equiv.Perm (Fin (alpha2 p t₁ t₂)) :=
  have h1 : t₁ - 1 + 1 = t₁ := by omega
  have h2 : t₂ - 1 + 1 = t₂ := by omega
  (finCongr (by rw [h1, h2])).trans
    ((stageTwoRightColPerm ha (t₁ - 1) (t₂ - 1)).trans (finCongr (by rw [h1, h2])))

/-- Definitional expansion of `rightColPerm`. -/
theorem rightColPerm_def {p : ℕ} [Fact p.Prime] {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    rightColPerm ha t₁ t₂ ht₁ ht₂ =
      (finCongr (by congr 1 <;> omega :
        alpha2 p t₁ t₂ = alpha2 p (t₁ - 1 + 1) (t₂ - 1 + 1))).trans
        ((stageTwoRightColPerm ha (t₁ - 1) (t₂ - 1)).trans
          (finCongr (by congr 1 <;> omega :
            alpha2 p (t₁ - 1 + 1) (t₂ - 1 + 1) = alpha2 p t₁ t₂))) :=
  (rfl)

/-- Column-wise unit-scaling parameter $s_{\mathrm{col}} \in \mathbb{Z}_p$ accompanying
`rightColPerm`. -/
noncomputable def rightColShift {p : ℕ} [Fact p.Prime] {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (col : Fin (alpha2 p t₁ t₂)) : ZMod p :=
  have h1 : t₁ - 1 + 1 = t₁ := by omega
  have h2 : t₂ - 1 + 1 = t₂ := by omega
  stageTwoRightColShift ha (t₁ - 1) (t₂ - 1) (finCongr (by rw [h1, h2]) col)

/-- Definitional expansion of `rightColShift`. -/
theorem rightColShift_def {p : ℕ} [Fact p.Prime] {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (col : Fin (alpha2 p t₁ t₂)) :
    rightColShift ha t₁ t₂ ht₁ ht₂ col =
      stageTwoRightColShift ha (t₁ - 1) (t₂ - 1)
        (finCongr (by congr 1 <;> omega :
          alpha2 p t₁ t₂ = alpha2 p (t₁ - 1 + 1) (t₂ - 1 + 1)) col) :=
  (rfl)

/-- Row-wise unit-scaling invariant: permuting columns of `genMatrixRightWith p t₁ t₂ a` by
`rightColPerm` multiplies each column `col` on the left by the unit
`1 + (rightColShift ... col).val * p`. -/
theorem genMatrixRightWith_rightColPerm {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (r : Fin (t₁ + t₂)) (col : Fin (alpha2 p t₁ t₂)) :
    genMatrixRightWith p t₁ t₂ a r (rightColPerm ha t₁ t₂ ht₁ ht₂ col) =
      ((1 : ZMod (p ^ 2)) +
          ((rightColShift ha t₁ t₂ ht₁ ht₂ col).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        genMatrixRight p t₁ t₂ r col := by
  obtain ⟨k, rfl⟩ : ∃ k, t₁ = k + 1 := ⟨t₁ - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, t₂ = l + 1 := ⟨t₂ - 1, by omega⟩
  simpa [rightColPerm, rightColShift] using genMatrixRightWith_stageTwo ha k l r col

end TupleAndMatrixAlignment

/-! ### 4. Lifting to `ghLinearCodeWith` and Section 4 equivalence theorems -/

section MainEquivalence

/-- Fibered coordinate permutation on `Fin (alpha2 p t₁ t₂) × Fin p` combining `rightColPerm`
with the cyclic Gray shift induced by `rightColShift`. -/
noncomputable def rightGrayPerm {p : ℕ} [Fact p.Prime] {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Equiv.Perm (Fin (alpha2 p t₁ t₂) × Fin p) where
  toFun cj :=
    (rightColPerm ha t₁ t₂ ht₁ ht₂ cj.1,
      (shiftFinPerm (rightColShift ha t₁ t₂ ht₁ ht₂ cj.1)).symm cj.2)
  invFun cj' :=
    let c := (rightColPerm ha t₁ t₂ ht₁ ht₂).symm cj'.1
    (c, shiftFinPerm (rightColShift ha t₁ t₂ ht₁ ht₂ c) cj'.2)
  left_inv cj := by rcases cj with ⟨c, j⟩; simp
  right_inv cj' := by rcases cj' with ⟨c', j'⟩; simp

/-- Coordinate permutation $\pi \in \mathcal{S}_{\alpha_1 + p\alpha_2}$ aligning the mixed-alphabet
Gray image of `rowComboHomWith t₁ t₂ a` with that of
`rowComboHomWith t₁ t₂ (standardGenTuple p)`. -/
noncomputable def ghColPerm {p : ℕ} [Fact p.Prime] {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Equiv.Perm (Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂)) :=
  (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)).symm.trans
    ((Equiv.sumCongr (Equiv.refl (Fin (alpha1 p t₁ t₂))) (rightGrayPerm ha t₁ t₂ ht₁ ht₂)).trans
      (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)))

/-- Definitional expansion of `ghColPerm`. -/
theorem ghColPerm_def {p : ℕ} [Fact p.Prime] {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    ghColPerm ha t₁ t₂ ht₁ ht₂ =
      (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)).symm.trans
        ((Equiv.sumCongr (Equiv.refl (Fin (alpha1 p t₁ t₂)))
          (rightGrayPerm ha t₁ t₂ ht₁ ht₂)).trans
          (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂))) :=
  (rfl)

/-- Word-level permutation equivariance of `Coding.mixedGrayMap ∘ rowComboHomWith`. -/
theorem mixedGrayMap_rowComboHomWith_comp_ghColPerm {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (cd : (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p)) :
    Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
        (rowComboHomWith t₁ t₂ a ht₁ ht₂ cd) ∘ ghColPerm ha t₁ t₂ ht₁ ht₂ =
      Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
        (rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂ cd) := by
  ext idx
  obtain ⟨x, rfl⟩ := (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)).surjective idx
  rcases x with i | ⟨col, j'⟩
  · have hperm : ghColPerm ha t₁ t₂ ht₁ ht₂
        (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) (Sum.inl i)) =
        Coding.mixedGrayIndexEquiv p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) (Sum.inl i) := by
      dsimp only [ghColPerm, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply]
      rfl
    simp only [Function.comp_apply, hperm, Coding.mixedGrayMap_inl, rowComboHomWith_fst,
      genMatrixLeftWith_eq_genMatrixLeft]
  · let s := rightColShift ha t₁ t₂ ht₁ ht₂ col
    let j := (shiftFinPerm s).symm j'
    have hperm : ghColPerm ha t₁ t₂ ht₁ ht₂
        (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) (Sum.inr (col, j'))) =
        Coding.mixedGrayIndexEquiv p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
          (Sum.inr (rightColPerm ha t₁ t₂ ht₁ ht₂ col, j)) := by
      dsimp only [ghColPerm, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply]
      rfl
    have hsnd : (rowComboHomWith t₁ t₂ a ht₁ ht₂ cd).2 (rightColPerm ha t₁ t₂ ht₁ ht₂ col) =
        ((1 : ZMod (p ^ 2)) + (s.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
          (rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂ cd).2 col := by
      let u := (1 : ZMod (p ^ 2)) + (s.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
      rw [rowComboHomWith_snd, rowComboHomWith_snd, mul_add, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        (Finset.sum_congr rfl fun j₀ _ ↦ ?_)
      · rw [genMatrixRightWith_rightColPerm ha t₁ t₂ ht₁ ht₂, genMatrixRight_def]
        change cd.1 i * (u * _) = u * (cd.1 i * _); ring
      · rw [genMatrixRightWith_rightColPerm ha t₁ t₂ ht₁ ht₂, genMatrixRight_def]
        change ((cd.2 j₀).val : ZMod (p ^ 2)) * (u * _) =
          u * (((cd.2 j₀).val : ZMod (p ^ 2)) * _)
        ring
    have hj_shift : ⟨(j.val + s.val) % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩ = j' := by
      rw [← shiftFinPerm_apply s j]
      exact (shiftFinPerm s).apply_symm_apply j'
    simp only [Function.comp_apply, hperm, Coding.mixedGrayMap_inr, hsnd]
    rw [carletGrayMap_mul_one_add_mul_p s _ j, hj_shift]

/-- Main Theorem (Section 4, `arXiv:2203.15657v1`): for $p$ prime, $t_1, t_2 \ge 1$, and any
valid generator tuple $a$, the $\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear generalized Hadamard code
$H_{p, a}^{t_1, t_2} = \Phi(\mathcal{H}_{p, a}^{t_1, t_2})$ is permutation-equivalent to
$H_p^{t_1, t_2} = \Phi(\mathcal{H}_p^{t_1, t_2})$. -/
theorem arePermEquivCodes_ghLinearCodeWith {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    ArePermEquivCodes (ghLinearCodeWith p t₁ t₂ a) (ghLinearCode p t₁ t₂) := by
  rw [arePermEquivCodes_iff]
  refine ⟨(ghColPerm ha t₁ t₂ ht₁ ht₂).symm, ?_⟩
  ext c
  rw [Set.mem_image, ghLinearCode_def, ghLinearCodeWith_def, ghLinearCodeWith_def]
  simp only [Equiv.symm_symm]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, ← range_rowComboHomWith t₁ t₂ a ht₁ ht₂] at hw
    obtain ⟨cd, rfl⟩ := hw
    refine ⟨rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂ cd, ?_,
      (mixedGrayMap_rowComboHomWith_comp_ghColPerm ha t₁ t₂ ht₁ ht₂ cd).symm⟩
    rw [SetLike.mem_coe, ← range_rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂]
    exact ⟨cd, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, ← range_rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂] at hw
    obtain ⟨cd, rfl⟩ := hw
    refine ⟨Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
        (rowComboHomWith t₁ t₂ a ht₁ ht₂ cd), ?_,
      mixedGrayMap_rowComboHomWith_comp_ghColPerm ha t₁ t₂ ht₁ ht₂ cd⟩
    rw [Set.mem_image]
    refine ⟨rowComboHomWith t₁ t₂ a ht₁ ht₂ cd, ?_, rfl⟩
    rw [SetLike.mem_coe, ← range_rowComboHomWith t₁ t₂ a ht₁ ht₂]
    exact ⟨cd, rfl⟩

/-- Theorem 4.1 (Section 4, `main.tex:513-525`): for $p$ prime, $t_1, t_2 \ge 1$, and any
valid generator tuple $a$, $\mathcal{H}_{p, a}^{t_1, t_2}$ is a
$\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive GH code of type $(\alpha_1, \alpha_2; t_1, t_2)$ whose
Gray image $H_{p, a}^{t_1, t_2}$ is permutation-equivalent to $H_p^{t_1, t_2}$. -/
theorem theorem_equiv_ghLinearCodeWith {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    IsZpZp2AdditiveGHCodeOfType p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) t₁ t₂
        (ghAdditiveCodeWith p t₁ t₂ a) ∧
      ArePermEquivCodes (ghLinearCodeWith p t₁ t₂ a) (ghLinearCode p t₁ t₂) :=
  ⟨isZpZp2AdditiveGHCodeOfType_ghAdditiveCodeWith t₁ t₂ ha ht₁ ht₂,
    arePermEquivCodes_ghLinearCodeWith t₁ t₂ ha ht₁ ht₂⟩

/-- Proposition 4.1 (`main.tex:497-510`): for $p$ prime and any valid generator tuple $a$,
$\mathcal{H}_{p, a}^{1, 1}$ is a $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive GH code of type
$(p, p - 1; 1, 1)$, and $H_{p, a}^{1, 1} = \Phi(\mathcal{H}_{p, a}^{1, 1})$ is
permutation-equivalent to $H_p^{1, 1} = \Phi(\mathcal{H}_p^{1, 1})$. -/
theorem prop_case11 {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) :
    IsZpZp2AdditiveGHCodeOfType p (alpha1 p 1 1) (alpha2 p 1 1) 1 1
        (ghAdditiveCodeWith p 1 1 a) ∧
      ArePermEquivCodes (ghLinearCodeWith p 1 1 a) (ghLinearCode p 1 1) :=
  theorem_equiv_ghLinearCodeWith 1 1 ha le_rfl le_rfl

/-- Any two valid generator tuples $a_1, a_2$ produce permutation-equivalent codes
$H_{p, a_1}^{t_1, t_2}$ and $H_{p, a_2}^{t_1, t_2}$. -/
theorem arePermEquivCodes_ghLinearCodeWith_of_valid {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a₁ a₂ : Fin (p - 1) → ZMod (p ^ 2)} (ha₁ : IsValidGenTuple p a₁)
    (ha₂ : IsValidGenTuple p a₂) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    ArePermEquivCodes (ghLinearCodeWith p t₁ t₂ a₁) (ghLinearCodeWith p t₁ t₂ a₂) :=
  (arePermEquivCodes_ghLinearCodeWith t₁ t₂ ha₁ ht₁ ht₂).trans
    (arePermEquivCodes_ghLinearCodeWith t₁ t₂ ha₂ ht₁ ht₂).symm

/-- Permuting the coordinates of a valid generator tuple preserves validity. -/
theorem IsValidGenTuple.comp_perm {p : ℕ} {a : Fin (p - 1) → ZMod (p ^ 2)}
    (ha : IsValidGenTuple p a) (σ : Equiv.Perm (Fin (p - 1))) :
    IsValidGenTuple p (a ∘ σ) := by
  rw [isValidGenTuple_def] at ha ⊢
  rw [← ha]
  ext z
  simp only [Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨σ k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨σ.symm k, by simpa using hk⟩⟩

/-- Permuting the coordinates of a valid generator tuple $a$ by $\sigma \in \mathcal{S}_{p - 1}$
yields a permutation-equivalent $\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear GH code. -/
theorem arePermEquivCodes_ghLinearCodeWith_comp_perm {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a)
    (σ : Equiv.Perm (Fin (p - 1))) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    ArePermEquivCodes (ghLinearCodeWith p t₁ t₂ (a ∘ σ)) (ghLinearCodeWith p t₁ t₂ a) :=
  arePermEquivCodes_ghLinearCodeWith_of_valid t₁ t₂ (ha.comp_perm σ) ha ht₁ ht₂

end MainEquivalence

end Papers.arxiv_2203_15657
