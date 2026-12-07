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

public import PaperLib.InformationTheory.Coding.GeneralizedHadamard.Kernel
public import Papers.arxiv_2203_15657.GrayMap
public import Papers.arxiv_2203_15657.AdditiveType

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Translation Kernel, Non-Linearity, and Non-Equivalence of $\mathbb{Z}_p\mathbb{Z}_{p^2}$ GH Codes

This module determines the translation kernel $\mathrm{K}(H_p^{t_1, t_2})$ and kernel dimension
$k(H_p^{t_1, t_2}) = t_1 + t_2$ for $p \ge 3$ prime and $t_1, t_2 \ge 1$, proves Theorem 5.1
(`main.tex:546-548`) that $H_p^{t_1, t_2}$ is non-linear for all $t_1, t_2 \ge 1$ and $p \ge 3$
prime, evaluates the concrete non-linear families of lengths $p^5$ and $p^6$ in Section 5, and
establishes pairwise non-equivalence (under coordinate permutations and monomial equivalences) of
same-length codes $H_p^{t_1, t_2}$ in Section 6.

## Main declarations

* `orderPRowComboMap`, `orderPRowComboMap_apply`, `orderPRowComboMap_injective`,
  `range_orderPRowComboMap_le_zmodCodeKernelSubmodule`.
* `distinguishedStepOneColLeft`, `genMatrixRightWith_distinguishedStepOneColLeft`,
  `distinguishedStepOneCol`, `genMatrixRightWith_distinguishedStepOneCol`,
  `genMatrixRight_distinguishedStepOneCol`.
* `mem_codeKernel_ghLinearCode_iff`, `zmodCodeKernelSubmodule_ghLinearCode_eq`,
  `codeKernelDim_ghLinearCode`.
* `not_isLinearCode_ghLinearCode`, `ghLinearCode_len5_nonlinear`, `ghLinearCode_len6_nonlinear`,
  `ghLinearCode_not_monomialEquiv_of_ne`, `ghLinearCode_not_permEquiv_of_ne`.

## Source correspondence

* `arXiv:2203.15657v1`:
  * Section 5 (Theorem 5.1): `orderPRowComboMap`,
    `mem_codeKernel_ghLinearCode_iff`, `zmodCodeKernelSubmodule_ghLinearCode_eq`,
    `codeKernelDim_ghLinearCode`, `not_isLinearCode_ghLinearCode`.
  * Section 5 (examples for $5 = 2t_1 + t_2 - 1$ and $6 = 2t_1 + t_2 - 1$):
    `ghLinearCode_len5_nonlinear`, `ghLinearCode_len6_nonlinear`.
  * Section 6: `ghLinearCode_not_monomialEquiv_of_ne`,
    `ghLinearCode_not_permEquiv_of_ne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Function

/-! ### 1. Subspace of order-$p$ combinations inside the translation kernel -/

section OrderPKernelSubspace

private lemma liftMulP_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (liftMulP p) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let f : ZMod p →+ ZMod (p ^ 2) :=
    { toFun := liftMulP p
      map_zero' := liftMulP_zero p
      map_add' := liftMulP_add }
  change Function.Injective f
  rw [injective_iff_map_eq_zero]
  intro u hu
  change liftMulP p u = 0 at hu
  rw [liftMulP_apply] at hu
  have hlt : p * u.val < p ^ 2 := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_left u.val_lt hp.pos
  have hcast : ((p * u.val : ℕ) : ZMod (p ^ 2)) = 0 := by
    push_cast; exact hu
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero, ← mul_zero p] at hval
  exact ZMod.val_injective p
    ((Nat.eq_of_mul_eq_mul_left hp.pos hval).trans (ZMod.val_zero (n := p)).symm)

private lemma mul_p_pAryCarry_eq_zero_of_mod_eq_zero {p : ℕ} [Fact p.Prime]
    {u v : ZMod (p ^ 2)} (hu : u.val % p = 0) :
    (p : ZMod (p ^ 2)) * Coding.pAryCarry p u v = 0 := by
  have hp : p.Prime := Fact.out
  have hlow0 : Coding.pAryLow p u = 0 := by
    rw [Coding.pAryLow_def]; exact hu
  have hnot : ¬ p ≤ Coding.pAryLow p u + Coding.pAryLow p v := by
    rw [hlow0, zero_add]
    exact not_le.mpr (Coding.pAryLow_lt hp.pos v)
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have h := ZMod.natCast_self (p ^ 2)
    push_cast at h
    simpa [sq] using h
  simp only [Coding.pAryCarry_def, hnot, ↓reduceIte]
  push_cast
  calc (p : ZMod (p ^ 2)) * (0 + (if p ≤ Coding.pAryHigh p u + Coding.pAryHigh p v then
          (1 : ZMod (p ^ 2)) else 0) * (p : ZMod (p ^ 2)))
      = (if p ≤ Coding.pAryHigh p u + Coding.pAryHigh p v then (1 : ZMod (p ^ 2)) else 0) *
          ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
    _ = 0 := by rw [hp2, mul_zero]

private lemma mixedGrayMap_add_of_snd_mod_eq_zero {p α₁ α₂ : ℕ} [Fact p.Prime]
    {w : MixedWord p α₁ α₂} (hw : ∀ k : Fin α₂, (w.2 k).val % p = 0)
    (v : MixedWord p α₁ α₂) :
    Coding.mixedGrayMap p α₁ α₂ (w + v) =
      Coding.mixedGrayMap p α₁ α₂ w + Coding.mixedGrayMap p α₁ α₂ v := by
  rw [mixedGrayMap_add_carry]
  congr 1
  ext k
  · simp
  · simp [mul_p_pAryCarry_eq_zero_of_mod_eq_zero (hw k)]

private lemma sum_exists_mul_p {ι : Type*} {p : ℕ}
    (s : Finset ι) (f : ι → ZMod (p ^ 2))
    (hf : ∀ x ∈ s, ∃ y : ZMod (p ^ 2), f x = (p : ZMod (p ^ 2)) * y) :
    ∃ y : ZMod (p ^ 2), ∑ x ∈ s, f x = (p : ZMod (p ^ 2)) * y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨y₁, hy₁⟩ := hf x (Finset.mem_insert_self x s)
    obtain ⟨y₂, hy₂⟩ := ih fun z hz ↦ hf z (Finset.mem_insert_of_mem hz)
    exact ⟨y₁ + y₂, by rw [Finset.sum_insert hx, hy₁, hy₂, mul_add]⟩

private lemma orderPRowComboWord_snd_mod_eq_zero {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (mud : (Fin t₁ → ZMod p) × (Fin t₂ → ZMod p)) (k : Fin (alpha2 p t₁ t₂)) :
    ((rowComboHomWith t₁ t₂ a ht₁ ht₂
      (fun i ↦ liftMulP p (mud.1 i), mud.2)).2 k).val % p = 0 := by
  rw [← mem_mul_p_iff_mod_eq_zero, rowComboHomWith_snd]
  obtain ⟨y₁, hy₁⟩ := sum_exists_mul_p (Finset.univ : Finset (Fin t₁))
    (fun i ↦ liftMulP p (mud.1 i) * genMatrixRightWith p t₁ t₂ a ⟨i.val + 1, by omega⟩ k)
    fun i _ ↦ ⟨((mud.1 i).val : ZMod (p ^ 2)) *
        genMatrixRightWith p t₁ t₂ a ⟨i.val + 1, by omega⟩ k, by
      rw [liftMulP_apply]; ring⟩
  obtain ⟨y₂, hy₂⟩ := sum_exists_mul_p (Finset.univ : Finset (Fin t₂))
    (fun j ↦ ((mud.2 j).val : ZMod (p ^ 2)) *
      genMatrixRightWith p t₁ t₂ a
        (if j.val = 0 then ⟨0, by omega⟩ else ⟨t₁ + j.val, by omega⟩) k)
    fun j _ ↦ by
      have hr : (if j.val = 0 then (⟨0, by omega⟩ : Fin (t₁ + t₂))
          else ⟨t₁ + j.val, by omega⟩).val = 0 ∨
          t₁ + 1 ≤ (if j.val = 0 then (⟨0, by omega⟩ : Fin (t₁ + t₂))
            else ⟨t₁ + j.val, by omega⟩).val := by
        split_ifs with hj
        · left; rfl
        · right; simp; omega
      obtain ⟨z, hz⟩ := genMatrixRightWith_order_p_row_dvd t₁ t₂ a ht₁ ht₂ _ hr k
      exact ⟨((mud.2 j).val : ZMod (p ^ 2)) * (z.val : ZMod (p ^ 2)), by rw [hz]; ring⟩
  exact ⟨y₁ + y₂, by rw [hy₁, hy₂, mul_add]⟩

private def orderPRowComboHom (p : ℕ) [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    ((Fin t₁ → ZMod p) × (Fin t₂ → ZMod p)) →+
      (Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) → ZMod p) where
  toFun mud :=
    Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
      (rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂
        (fun i ↦ liftMulP p (mud.1 i), mud.2))
  map_zero' := by
    have hpair : ((fun _ : Fin t₁ ↦ liftMulP p 0), (0 : Fin t₂ → ZMod p)) = 0 := by
      ext i <;> simp
    change Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
      (rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂
        (fun _ : Fin t₁ ↦ liftMulP p 0, 0)) = 0
    rw [hpair, map_zero, Coding.mixedGrayMap_zero]
  map_add' mud₁ mud₂ := by
    have hpair :
        ((fun i : Fin t₁ ↦ liftMulP p ((mud₁ + mud₂).1 i)), (mud₁ + mud₂).2) =
          ((fun i : Fin t₁ ↦ liftMulP p (mud₁.1 i)), mud₁.2) +
            ((fun i : Fin t₁ ↦ liftMulP p (mud₂.1 i)), mud₂.2) := by
      ext i
      · simp [liftMulP_add]
      · simp
    rw [hpair, map_add, mixedGrayMap_add_of_snd_mod_eq_zero
      (orderPRowComboWord_snd_mod_eq_zero t₁ t₂ (standardGenTuple p) ht₁ ht₂ mud₁)]

/-- The $\mathbb{Z}_p$-linear map embedding $\mathbb{Z}_p^{t_1} \times \mathbb{Z}_p^{t_2}$ into
$\mathbb{Z}_p^{\alpha_1 + p\alpha_2}$ via Gray images of order-$p$ combinations of rows of
$A_p^{t_1, t_2}$. -/
def orderPRowComboMap (p : ℕ) [Fact p.Prime] (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    ((Fin t₁ → ZMod p) × (Fin t₂ → ZMod p)) →ₗ[ZMod p]
      (Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) → ZMod p) where
  toFun := orderPRowComboHom p t₁ t₂ ht₁ ht₂
  map_add' := (orderPRowComboHom p t₁ t₂ ht₁ ht₂).map_add
  map_smul' r mud := by
    have hp : p.Prime := Fact.out
    have : NeZero p := ⟨hp.ne_zero⟩
    have hr : r = (r.val : ZMod p) := (ZMod.natCast_zmod_val r).symm
    rw [RingHom.id_apply]
    conv_lhs => rw [hr, Nat.cast_smul_eq_nsmul (ZMod p)]
    conv_rhs => rw [hr, Nat.cast_smul_eq_nsmul (ZMod p)]
    exact map_nsmul (orderPRowComboHom p t₁ t₂ ht₁ ht₂) r.val mud

@[simp, grind =]
theorem orderPRowComboMap_apply (p : ℕ) [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (mud : (Fin t₁ → ZMod p) × (Fin t₂ → ZMod p)) :
    orderPRowComboMap p t₁ t₂ ht₁ ht₂ mud =
      Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
        (rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂
          (fun i ↦ liftMulP p (mud.1 i), mud.2)) :=
  (rfl)

/-- `orderPRowComboMap` is injective for every prime `p` and $t_1, t_2 \ge 1$. -/
theorem orderPRowComboMap_injective (p : ℕ) [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Function.Injective (orderPRowComboMap p t₁ t₂ ht₁ ht₂) := by
  intro mud₁ mud₂ h
  simp only [orderPRowComboMap_apply] at h
  have h1 := Coding.mixedGrayMap_injective p _ _ h
  have h2 := rowComboHomWith_injective t₁ t₂ (isValidGenTuple_standardGenTuple p) ht₁ ht₂ h1
  ext i
  · exact liftMulP_injective p (congrFun (congrArg Prod.fst h2) i)
  · exact congrFun (congrArg Prod.snd h2) i

/-- Every image of `orderPRowComboMap` lies in the translation kernel submodule
$\mathrm{K}(H_p^{t_1, t_2})$ for every prime `p` and $t_1, t_2 \ge 1$. -/
theorem range_orderPRowComboMap_le_zmodCodeKernelSubmodule (p : ℕ) [Fact p.Prime]
    (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    LinearMap.range (orderPRowComboMap p t₁ t₂ ht₁ ht₂) ≤
      Coding.zmodCodeKernelSubmodule p (ghLinearCode p t₁ t₂) := by
  rintro _ ⟨mud, rfl⟩
  rw [Coding.mem_zmodCodeKernelSubmodule_iff, Coding.mem_codeKernel_iff_forall]
  have hadd_code : ∀ (mud' : (Fin t₁ → ZMod p) × (Fin t₂ → ZMod p))
      {y : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) → ZMod p},
      y ∈ ghLinearCode p t₁ t₂ →
      orderPRowComboMap p t₁ t₂ ht₁ ht₂ mud' + y ∈ ghLinearCode p t₁ t₂ := by
    intro mud' y hy
    rw [ghLinearCode_def, ghLinearCodeWith_def, ghAdditiveCodeWith_standard] at hy ⊢
    rcases hy with ⟨v, hv, rfl⟩
    rw [orderPRowComboMap_apply, ← mixedGrayMap_add_of_snd_mod_eq_zero
      (orderPRowComboWord_snd_mod_eq_zero t₁ t₂ (standardGenTuple p) ht₁ ht₂ mud')]
    refine ⟨_, (ghAdditiveCode p t₁ t₂).add_mem ?_ hv, rfl⟩
    rw [ghAdditiveCode_def, ← range_rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂]
    exact ⟨_, rfl⟩
  refine ⟨fun y hy ↦ hadd_code mud hy, fun y hy ↦ ?_⟩
  rw [← map_neg (orderPRowComboMap p t₁ t₂ ht₁ ht₂) mud]
  exact hadd_code (-mud) hy

end OrderPKernelSubspace

/-! ### 2. Distinguished stage-1 columns for rows `2, ..., t₁` -/

section DistinguishedStepOneColumns

/-- Distinguished column in `Fin (alpha2 p t₁ 1)` introduced in the `p A₁` block at stage-1
step `i.val → i.val + 1` (for `1 ≤ i.val < t₁`) with multiplier `b.val + 1`. -/
def distinguishedStepOneColLeft (p : ℕ) (hp : 2 ≤ p) :
    ∀ (t₁ : ℕ) (_ht₁ : 1 ≤ t₁) (i : Fin t₁) (_hi : 1 ≤ i.val),
      Fin (p - 1) → Fin (alpha2 p t₁ 1)
  | 0, ht₁, _, _, _ => absurd ht₁ (by omega)
  | 1, _, i, hi, _ => absurd hi (by omega)
  | m + 2, _, i, hi, b =>
    if hlt : i.val < m + 1 then
      finCongr (alpha2_succ_left p (m + 1) 1 (by omega) le_rfl).symm
        (stepOneRightEquiv p (alpha1 p (m + 1) 1) (alpha2 p (m + 1) 1)
          (Sum.inr (⟨0, pow_pos (by omega) 2⟩,
            distinguishedStepOneColLeft p hp (m + 1) (by omega) ⟨i.val, hlt⟩ hi b)))
    else
      finCongr (alpha2_succ_left p (m + 1) 1 (by omega) le_rfl).symm
        (stepOneRightEquiv p (alpha1 p (m + 1) 1) (alpha2 p (m + 1) 1)
          (Sum.inl (b, ⟨0, alpha1_pos p (m + 1) 1 hp⟩)))

/-- Entrywise evaluation of `genMatrixRightWith p t₁ 1 a` along `distinguishedStepOneColLeft`:
`p` in row `0`, `b.val + 1` in row `i.val + 1`, and `0` in all other rows. -/
theorem genMatrixRightWith_distinguishedStepOneColLeft {p : ℕ} [Fact p.Prime] (t₁ : ℕ)
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (i : Fin t₁) (hi : 1 ≤ i.val)
    (r : Fin (t₁ + 1)) (b : Fin (p - 1)) :
    genMatrixRightWith p t₁ 1 a r
        (distinguishedStepOneColLeft p (Fact.out : p.Prime).two_le t₁ ht₁ i hi b) =
      if r.val = 0 then (p : ZMod (p ^ 2))
      else if r.val = i.val + 1 then ((b.val + 1 : ℕ) : ZMod (p ^ 2)) else 0 := by
  have hp : p.Prime := Fact.out
  induction t₁, ht₁ using Nat.le_induction with
  | base => omega
  | succ t₁ ht₁ ih₁ =>
    obtain ⟨m, rfl⟩ : ∃ m, t₁ = m + 1 := ⟨t₁ - 1, by omega⟩
    rw [distinguishedStepOneColLeft]
    by_cases hlt : i.val < m + 1
    · simp only [hlt, ↓reduceDIte]
      rw [genMatrixRightWith_succ_left_one p (m + 1) a ht₁]
      simp only [Matrix.submatrix_apply]
      by_cases hr_lt : r.val < (m + 1) + 1
      · let r' : Fin ((m + 1) + 1) := ⟨r.val, hr_lt⟩
        have hr_eq : finCongr (by omega : (m + 1) + 1 + 1 = ((m + 1) + 1) + 1) r = r'.castSucc :=
          Fin.ext rfl
        rw [hr_eq]
        simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, stepOneRight_castSucc_inr]
        exact ih₁ ⟨i.val, hlt⟩ hi r'
      · have hr_eq : finCongr (by omega : (m + 1) + 1 + 1 = ((m + 1) + 1) + 1) r =
            Fin.last ((m + 1) + 1) := Fin.ext (by simp; omega)
        rw [hr_eq]
        simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, stepOneRight_last_inr]
        have hr0 : r.val ≠ 0 := by omega
        have hri : r.val ≠ i.val + 1 := by omega
        simp only [hr0, hri, ↓reduceIte, Nat.cast_zero]
    · simp only [hlt, ↓reduceDIte]
      rw [genMatrixRightWith_succ_left_one p (m + 1) a ht₁]
      simp only [Matrix.submatrix_apply]
      by_cases hr_lt : r.val < (m + 1) + 1
      · let r' : Fin ((m + 1) + 1) := ⟨r.val, hr_lt⟩
        have hr_eq : finCongr (by omega : (m + 1) + 1 + 1 = ((m + 1) + 1) + 1) r = r'.castSucc :=
          Fin.ext rfl
        rw [hr_eq]
        simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, stepOneRight_castSucc_inl]
        rw [genMatrixLeftWith_col_zero p (m + 1) 1 a hp.two_le ht₁ le_rfl r' _ rfl]
        have hri : r.val ≠ i.val + 1 := by omega
        by_cases hr0 : r.val = 0
        · have hr0' : r'.val = 0 := hr0
          simp only [hr0, hr0', ↓reduceIte, liftMulP_one]
        · have hr0' : r'.val ≠ 0 := hr0
          simp only [hr0, hr0', hri, ↓reduceIte, liftMulP_zero]
      · have hr_eq : finCongr (by omega : (m + 1) + 1 + 1 = ((m + 1) + 1) + 1) r =
            Fin.last ((m + 1) + 1) := Fin.ext (by simp; omega)
        rw [hr_eq]
        simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, stepOneRight_last_inl]
        have hri : r.val = i.val + 1 := by omega
        simp [hri]

/-- Distinguished column in `Fin (alpha2 p t₁ t₂)` propagating `distinguishedStepOneColLeft`
across stage-2 steps (`0`-th copy at each `stepTwoRight`). -/
def distinguishedStepOneCol (p : ℕ) (hp : 3 ≤ p) (t₁ : ℕ) :
    ∀ (t₂ : ℕ) (_ht₁ : 1 ≤ t₁) (_ht₂ : 1 ≤ t₂) (i : Fin t₁) (_hi : 1 ≤ i.val),
      Fin (p - 1) → Fin (alpha2 p t₁ t₂)
  | 0, _, ht₂, _, _, _ => absurd ht₂ (by omega)
  | 1, ht₁, _, i, hi, b => distinguishedStepOneColLeft p (by omega) t₁ ht₁ i hi b
  | n₂ + 2, ht₁, _, i, hi, b =>
    finCongr (alpha2_succ_right p t₁ (n₂ + 1) ht₁ (by omega)).symm
      (stepTwoRightEquiv p (alpha2 p t₁ (n₂ + 1))
        (⟨0, by omega⟩, distinguishedStepOneCol p hp t₁ (n₂ + 1) ht₁ (by omega) i hi b))

/-- Entrywise evaluation of `genMatrixRightWith p t₁ t₂ a` along `distinguishedStepOneCol`:
`p` in row `0`, `b.val + 1` in row `i.val + 1`, and `0` in all other rows. -/
theorem genMatrixRightWith_distinguishedStepOneCol {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (t₁ t₂ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (i : Fin t₁) (hi : 1 ≤ i.val) (r : Fin (t₁ + t₂)) (b : Fin (p - 1)) :
    genMatrixRightWith p t₁ t₂ a r (distinguishedStepOneCol p hp t₁ t₂ ht₁ ht₂ i hi b) =
      if r.val = 0 then (p : ZMod (p ^ 2))
      else if r.val = i.val + 1 then ((b.val + 1 : ℕ) : ZMod (p ^ 2)) else 0 := by
  induction t₂, ht₂ using Nat.le_induction with
  | base =>
    rw [distinguishedStepOneCol]
    exact genMatrixRightWith_distinguishedStepOneColLeft t₁ a ht₁ i hi r b
  | succ t₂ ht₂ ih₂ =>
    obtain ⟨n₂, rfl⟩ : ∃ n₂, t₂ = n₂ + 1 := ⟨t₂ - 1, by omega⟩
    rw [distinguishedStepOneCol, genMatrixRightWith_succ_right p t₁ (n₂ + 1) a ht₁ ht₂]
    simp only [Matrix.submatrix_apply]
    by_cases hr_lt : r.val < t₁ + (n₂ + 1)
    · let r' : Fin (t₁ + (n₂ + 1)) := ⟨r.val, hr_lt⟩
      have hr_eq : finCongr (by omega : t₁ + (n₂ + 1 + 1) = (t₁ + (n₂ + 1)) + 1) r = r'.castSucc :=
        Fin.ext rfl
      rw [hr_eq]
      simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, stepTwoRight_castSucc]
      simpa [r'] using ih₂ r'
    · have hr_eq : finCongr (by omega : t₁ + (n₂ + 1 + 1) = (t₁ + (n₂ + 1)) + 1) r =
          Fin.last (t₁ + (n₂ + 1)) := Fin.ext (by simp; omega)
      rw [hr_eq]
      simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, stepTwoRight_last]
      have hr0 : r.val ≠ 0 := by omega
      have hri : r.val ≠ i.val + 1 := by omega
      simp only [hr0, hri, ↓reduceIte, Nat.cast_zero, mul_zero]

/-- Entrywise evaluation of the standard right generator submatrix `genMatrixRight p t₁ t₂`
along `distinguishedStepOneCol`. -/
theorem genMatrixRight_distinguishedStepOneCol {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (i : Fin t₁) (hi : 1 ≤ i.val) (r : Fin (t₁ + t₂)) (b : Fin (p - 1)) :
    genMatrixRight p t₁ t₂ r (distinguishedStepOneCol p hp t₁ t₂ ht₁ ht₂ i hi b) =
      if r.val = 0 then (p : ZMod (p ^ 2))
      else if r.val = i.val + 1 then ((b.val + 1 : ℕ) : ZMod (p ^ 2)) else 0 := by
  rw [genMatrixRight_def]
  exact genMatrixRightWith_distinguishedStepOneCol hp t₁ t₂ (standardGenTuple p) ht₁ ht₂ i hi r b

end DistinguishedStepOneColumns

/-! ### 3. Exact characterization of the translation kernel and kernel dimension -/

section KernelCharacterization

private lemma neg_carletGrayMap_eq {p : ℕ} [Fact p.Prime] (u : ZMod (p ^ 2)) :
    -Coding.carletGrayMap p u =
      Coding.carletGrayMap p
        (-u + if u.val % p = 0 then 0 else (p : ZMod (p ^ 2))) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hsum_zero : ((u.val + (-u).val : ℕ) : ZMod (p ^ 2)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
  have hdvd : p ∣ Coding.pAryLow p u + Coding.pAryLow p (-u) := by
    have hdvd2 : p ^ 2 ∣ u.val + (-u).val :=
      (ZMod.natCast_eq_zero_iff (u.val + (-u).val) (p ^ 2)).mp hsum_zero
    have hdvd1 : p ∣ u.val + (-u).val :=
      dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hdvd2
    rw [Coding.pAryLow_def, Coding.pAryLow_def]
    exact Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod_mod, Nat.mod_add_mod,
      Nat.dvd_iff_mod_eq_zero.mp hdvd1])
  have hadd := Coding.carletGrayMap_add u (-u)
  rw [add_neg_cancel, Coding.carletGrayMap_zero] at hadd
  by_cases hmod : u.val % p = 0
  · have hneg_mod : (-u).val % p = 0 := by
      rw [Coding.pAryLow_def, Coding.pAryLow_def, hmod, zero_add] at hdvd
      exact Nat.eq_zero_of_dvd_of_lt hdvd (Nat.mod_lt (-u).val hp.pos)
    have hnot : ¬ p ≤ Coding.pAryLow p u + Coding.pAryLow p (-u) := by
      rw [Coding.pAryLow_def, Coding.pAryLow_def, hmod, hneg_mod, add_zero]
      exact not_le.mpr hp.pos
    simp only [hnot, ↓reduceIte, hmod, add_zero] at hadd ⊢
    ext j
    have hj := congrFun hadd j
    simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, add_zero] at hj ⊢
    exact neg_eq_of_add_eq_zero_right hj.symm
  · have hpos : 0 < Coding.pAryLow p u + Coding.pAryLow p (-u) := by
      rw [Coding.pAryLow_def]
      exact Nat.add_pos_left (Nat.pos_of_ne_zero hmod) _
    have hle : p ≤ Coding.pAryLow p u + Coding.pAryLow p (-u) :=
      Nat.le_of_dvd hpos hdvd
    simp only [hle, ↓reduceIte, hmod] at hadd ⊢
    have h1 : -Coding.carletGrayMap p u = Coding.carletGrayMap p (-u) + fun _ ↦ 1 := by
      ext j
      have hj := congrFun hadd j
      simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at hj ⊢
      exact neg_eq_of_add_eq_zero_right (by rw [← add_assoc]; exact hj.symm)
    have hval1 : ((1 : ZMod p).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
      rw [ZMod.val_one p]
      simp
    rw [h1, ← Coding.carletGrayMap_add_mul_p (-u) 1, hval1]

private lemma neg_mixedGrayMap_eq {p α₁ α₂ : ℕ} [Fact p.Prime] (v : MixedWord p α₁ α₂) :
    -Coding.mixedGrayMap p α₁ α₂ v =
      Coding.mixedGrayMap p α₁ α₂
        (-v.1, fun k ↦ -v.2 k + if (v.2 k).val % p = 0 then 0 else (p : ZMod (p ^ 2))) := by
  ext idx
  obtain ⟨x, rfl⟩ := (Coding.mixedGrayIndexEquiv p α₁ α₂).surjective idx
  rcases x with i | ⟨k, j⟩
  · simp
  · simp only [Pi.neg_apply, Coding.mixedGrayMap_inr]
    exact congrFun (neg_carletGrayMap_eq (v.2 k)) j

private lemma not_mod_eq_zero_of_mul_add_mul_p {p : ℕ} [Fact p.Prime]
    {c r : ZMod (p ^ 2)} (hc : c.val % p ≠ 0) {m : ℕ} (hm : Nat.Coprime m p) :
    (c * (m : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * r).val % p ≠ 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have h := ZMod.natCast_self (p ^ 2)
    push_cast at h
    simpa [sq] using h
  have hmul_zero : ∀ u : ZMod (p ^ 2), u.val % p = 0 ↔ (p : ZMod (p ^ 2)) * u = 0 := by
    intro u
    refine ⟨fun hu ↦ ?_, fun hpu ↦ ?_⟩
    · obtain ⟨y, hy⟩ := (mem_mul_p_iff_mod_eq_zero u).mpr hu
      calc (p : ZMod (p ^ 2)) * u
          = ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * y := by rw [hy]; ring
        _ = 0 := by rw [hp2, zero_mul]
    · have hcast : ((p * u.val : ℕ) : ZMod (p ^ 2)) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val]; exact hpu
      have hdvd2 : p ^ 2 ∣ p * u.val := (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mp hcast
      exact Nat.dvd_iff_mod_eq_zero.mp
        ((Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [sq] using hdvd2))
  intro hmod
  have hpu : (p : ZMod (p ^ 2)) * (c * (m : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * r) = 0 :=
    (hmul_zero _).mp hmod
  have hpm : (m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * c) = 0 := by
    calc (m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * c)
        = (p : ZMod (p ^ 2)) * (c * (m : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * r) -
            ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * r := by ring
      _ = 0 := by rw [hpu, hp2, zero_mul, sub_zero]
  have hbez : (m : ZMod (p ^ 2)) * (Nat.gcdA m p : ZMod (p ^ 2)) +
      (p : ZMod (p ^ 2)) * (Nat.gcdB m p : ZMod (p ^ 2)) = 1 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) (Nat.gcd_eq_gcd_ab m p)
    push_cast at hcast
    rw [hm.gcd_eq_one, Nat.cast_one] at hcast
    exact hcast.symm
  have hp_c_zero : (p : ZMod (p ^ 2)) * c = 0 := by
    calc (p : ZMod (p ^ 2)) * c
        = ((m : ZMod (p ^ 2)) * (Nat.gcdA m p : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * (Nat.gcdB m p : ZMod (p ^ 2))) *
              ((p : ZMod (p ^ 2)) * c) := by rw [hbez, one_mul]
      _ = ((m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * c)) * (Nat.gcdA m p : ZMod (p ^ 2)) +
            ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
              ((Nat.gcdB m p : ZMod (p ^ 2)) * c) := by ring
      _ = 0 := by rw [hpm, hp2, zero_mul, zero_mul, add_zero]
  exact hc ((hmul_zero c).mpr hp_c_zero)

private lemma mod_eq_zero_of_distinguished_cols {p t₁ t₂ : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (ht₂ : 1 ≤ t₂)
    (v : MixedWord p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂))
    (c y : Fin t₁ → ZMod (p ^ 2))
    (hzv_snd : ∀ k : Fin (alpha2 p t₁ t₂),
      (if (v.2 k).val % p = 0 then 0 else (p : ZMod (p ^ 2))) =
        ∑ j : Fin t₁, ((p : ZMod (p ^ 2)) * y j) *
          genMatrixRight p t₁ t₂ ⟨j.val + 1, by omega⟩ k)
    (h_tail : ∀ k : Fin (alpha2 p t₁ t₂), ∃ r : ZMod (p ^ 2),
      v.2 k = (∑ j : Fin t₁, c j * genMatrixRight p t₁ t₂ ⟨j.val + 1, by omega⟩ k) +
        (p : ZMod (p ^ 2)) * r)
    (i : Fin t₁) (col : Fin (p - 1) → Fin (alpha2 p t₁ t₂))
    (hcol : ∀ (j : Fin t₁) (b : Fin (p - 1)),
      genMatrixRight p t₁ t₂ ⟨j.val + 1, by omega⟩ (col b) =
        if j = i then ((b.val + 1 : ℕ) : ZMod (p ^ 2)) else 0) :
    (c i).val % p = 0 := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp_prime.ne_zero⟩
  by_contra hci
  have heval : ∀ b : Fin (p - 1),
      ((p : ZMod (p ^ 2)) * y i) * ((b.val + 1 : ℕ) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) := by
    intro b
    obtain ⟨r₀, hr₀⟩ := h_tail (col b)
    have hv_k : v.2 (col b) =
        c i * ((b.val + 1 : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * r₀ := by
      rw [hr₀]
      congr 1
      rw [Finset.sum_eq_single i]
      · rw [hcol]; simp
      · intro j _ hj; rw [hcol, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    have hcop_b : Nat.Coprime (b.val + 1) p := by
      have hb_lt : b.val + 1 < p := by omega
      rw [Nat.coprime_comm]
      exact hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hb_lt)
    have hv_nmod : (v.2 (col b)).val % p ≠ 0 := by
      rw [hv_k]
      exact not_mod_eq_zero_of_mul_add_mul_p hci hcop_b
    have hsum_k := hzv_snd (col b)
    simp only [hv_nmod, ↓reduceIte] at hsum_k
    rw [Finset.sum_eq_single i] at hsum_k
    · rw [hcol] at hsum_k
      simp only [↓reduceIte] at hsum_k
      exact hsum_k.symm
    · intro j _ hj; rw [hcol, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have h0 := heval ⟨0, by omega⟩
  have h1 := heval ⟨1, by omega⟩
  simp only [zero_add, Nat.cast_one, mul_one, Nat.reduceAdd, Nat.cast_ofNat] at h0 h1
  have hp0 : (p : ZMod (p ^ 2)) = 0 := by
    calc (p : ZMod (p ^ 2))
        = (p : ZMod (p ^ 2)) * y i := h0.symm
      _ = (p : ZMod (p ^ 2)) * y i * 2 - (p : ZMod (p ^ 2)) * y i := by ring
      _ = (p : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)) := by rw [h1, h0]
      _ = 0 := sub_self _
  have hlt : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hp_prime.pos hp_prime.one_lt
  have hval := congrArg ZMod.val hp0
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
  exact hp_prime.ne_zero hval

/-- Exact membership characterization of the translation kernel $\mathrm{K}(H_p^{t_1, t_2})$
for $p \ge 3$ prime and $t_1, t_2 \ge 1$: an element belongs to $\mathrm{K}(H_p^{t_1, t_2})$ if
and only if it is the Gray image of a combination of the order-$p$ multiples of the first $t_1$
rows together with the $t_2$ order-$p$ rows of $A_p^{t_1, t_2}$. -/
theorem mem_codeKernel_ghLinearCode_iff (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (x : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) → ZMod p) :
    x ∈ Coding.codeKernel (ghLinearCode p t₁ t₂) ↔
      x ∈ Set.range (orderPRowComboMap p t₁ t₂ ht₁ ht₂) := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp_prime.ne_zero⟩
  refine ⟨fun hx ↦ ?_, fun hx ↦
    Coding.mem_zmodCodeKernelSubmodule_iff.mp
      (range_orderPRowComboMap_le_zmodCodeKernelSubmodule p t₁ t₂ ht₁ ht₂ hx)⟩
  have hx_mem : x ∈ ghLinearCode p t₁ t₂ :=
    Coding.codeKernel_subset_self (zero_mem_ghLinearCode p t₁ t₂) hx
  have hneg_mem : -x ∈ ghLinearCode p t₁ t₂ :=
    Coding.codeKernel_subset_self (zero_mem_ghLinearCode p t₁ t₂) (Coding.neg_mem_codeKernel hx)
  rw [ghLinearCode_def, ghLinearCodeWith_def, ghAdditiveCodeWith_standard] at hx_mem hneg_mem
  rcases hx_mem with ⟨v, hv_code, rfl⟩
  rcases hneg_mem with ⟨z, hz_code, hz_eq⟩
  have hzv_mem : z + v ∈ ghAdditiveCode p t₁ t₂ :=
    (ghAdditiveCode p t₁ t₂).add_mem hz_code hv_code
  rw [ghAdditiveCode_def, ← range_rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂]
    at hv_code hzv_mem
  obtain ⟨⟨c, d⟩, hv_eq⟩ := hv_code
  obtain ⟨⟨c', d'⟩, hcd'⟩ := hzv_mem
  have hz_eq' : Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) z =
      Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
        (-v.1, fun k ↦ -v.2 k + if (v.2 k).val % p = 0 then 0 else (p : ZMod (p ^ 2))) := by
    rw [hz_eq, neg_mixedGrayMap_eq]
  have hz_val := Coding.mixedGrayMap_injective p _ _ hz_eq'
  have hzv_fst : (z + v).1 = 0 := by ext idx; simp [hz_val]
  rw [← hcd'] at hzv_fst
  obtain ⟨hc'_mod, hd'0⟩ :=
    (rowComboHomWith_eq_zero_left_iff t₁ t₂ (standardGenTuple p) ht₁ ht₂ (c', d')).mp hzv_fst
  choose y hy using fun i : Fin t₁ ↦ (mem_mul_p_iff_mod_eq_zero (c' i)).mpr (hc'_mod i)
  have hzv_snd : ∀ k : Fin (alpha2 p t₁ t₂),
      (if (v.2 k).val % p = 0 then 0 else (p : ZMod (p ^ 2))) =
        ∑ i : Fin t₁, ((p : ZMod (p ^ 2)) * y i) *
          genMatrixRight p t₁ t₂ ⟨i.val + 1, by omega⟩ k := by
    intro k
    have hk := congrFun (congrArg Prod.snd hcd') k
    rw [rowComboHomWith_snd, hd'0] at hk
    simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
      add_zero] at hk
    have hk' : (z + v).2 k = if (v.2 k).val % p = 0 then 0 else (p : ZMod (p ^ 2)) := by
      simp [hz_val]
    rw [← hk', ← hk]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hy i, genMatrixRight_def]
  have h_tail : ∀ k : Fin (alpha2 p t₁ t₂), ∃ r : ZMod (p ^ 2),
      v.2 k = (∑ j : Fin t₁, c j * genMatrixRight p t₁ t₂ ⟨j.val + 1, by omega⟩ k) +
        (p : ZMod (p ^ 2)) * r := by
    intro k
    obtain ⟨r, hr⟩ := sum_exists_mul_p (Finset.univ : Finset (Fin t₂))
      (fun j ↦ ((d j).val : ZMod (p ^ 2)) *
        genMatrixRight p t₁ t₂
          (if j.val = 0 then ⟨0, by omega⟩ else ⟨t₁ + j.val, by omega⟩) k)
      fun j _ ↦ by
        have hrow : (if j.val = 0 then (⟨0, by omega⟩ : Fin (t₁ + t₂))
            else ⟨t₁ + j.val, by omega⟩).val = 0 ∨
            t₁ + 1 ≤ (if j.val = 0 then (⟨0, by omega⟩ : Fin (t₁ + t₂))
              else ⟨t₁ + j.val, by omega⟩).val := by
          split_ifs with hj0
          · left; rfl
          · right; simp; omega
        obtain ⟨z₀, hz₀⟩ :=
          genMatrixRightWith_order_p_row_dvd t₁ t₂ (standardGenTuple p) ht₁ ht₂ _ hrow k
        rw [genMatrixRight_def]
        exact ⟨((d j).val : ZMod (p ^ 2)) * (z₀.val : ZMod (p ^ 2)), by rw [hz₀]; ring⟩
    refine ⟨r, ?_⟩
    rw [← hv_eq, rowComboHomWith_snd]
    simp only [← genMatrixRight_def, hr]
  have hc_mod : ∀ i : Fin t₁, (c i).val % p = 0 := by
    intro i
    by_cases hi0 : i.val = 0
    · refine mod_eq_zero_of_distinguished_cols hp ht₂ v c y hzv_snd h_tail i
        (distinguishedRightCol p hp_prime.two_le t₁ t₂ ht₁ ht₂) fun j b ↦ ?_
      rw [genMatrixRight_def, genMatrixRightWith_distinguishedRightCol,
        ite_eq_right_iff.mpr (by simp)]
      by_cases hji : j = i
      · subst hji; simp [hi0, standardGenTuple_apply]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h))]
        exact ite_eq_right_iff.mpr
          (by intro h1; simp only at h1; exfalso; apply hji; apply Fin.ext; omega)
    · refine mod_eq_zero_of_distinguished_cols hp ht₂ v c y hzv_snd h_tail i
        (distinguishedStepOneCol p hp t₁ t₂ ht₁ ht₂ i (by omega)) fun j b ↦ ?_
      rw [genMatrixRight_distinguishedStepOneCol, ite_eq_right_iff.mpr (by simp)]
      by_cases hji : j = i
      · subst hji; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h))]
        exact ite_eq_right_iff.mpr
          (by intro h1; simp only at h1; exfalso; apply hji; apply Fin.ext; omega)
  refine ⟨(fun i ↦ (Coding.pAryHigh p (c i) : ZMod p), d), ?_⟩
  simp only [orderPRowComboMap_apply]
  congr 1
  rw [← hv_eq]
  congr 1
  ext i
  · dsimp only
    have hdecomp := Coding.pAryLow_add_mul_p hp_prime.pos (c i)
    rw [Coding.pAryLow_def, hc_mod i, Nat.cast_zero, zero_add] at hdecomp
    rw [liftMulP_apply, ZMod.val_natCast_of_lt (Coding.pAryHigh_lt hp_prime.pos (c i)), mul_comm]
    exact hdecomp
  · rfl

/-- Exact $\mathbb{Z}_p$-submodule identification of the translation kernel of $H_p^{t_1, t_2}$
for $p \ge 3$ prime and $t_1, t_2 \ge 1$. -/
theorem zmodCodeKernelSubmodule_ghLinearCode_eq (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Coding.zmodCodeKernelSubmodule p (ghLinearCode p t₁ t₂) =
      LinearMap.range (orderPRowComboMap p t₁ t₂ ht₁ ht₂) := by
  ext x
  rw [Coding.mem_zmodCodeKernelSubmodule_iff, mem_codeKernel_ghLinearCode_iff p hp t₁ t₂ ht₁ ht₂]
  rfl

/-- Exact kernel dimension $k(H_p^{t_1, t_2}) = t_1 + t_2$ for $p \ge 3$ prime and
$t_1, t_2 \ge 1$. -/
theorem codeKernelDim_ghLinearCode (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Coding.codeKernelDim p (ghLinearCode p t₁ t₂) = t₁ + t₂ := by
  rw [Coding.codeKernelDim_def, zmodCodeKernelSubmodule_ghLinearCode_eq p hp t₁ t₂ ht₁ ht₂,
    LinearMap.finrank_range_of_inj (orderPRowComboMap_injective p t₁ t₂ ht₁ ht₂),
    Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Fintype.card_fin]

end KernelCharacterization

/-! ### 4. Non-linearity (Theorem 5.1), Section 5 examples, and Section 6 non-equivalence -/

section NonLinearityAndNonEquivalence

/-- Theorem 5.1 (`main.tex:546-548`): for $p \ge 3$ prime and $t_1, t_2 \ge 1$, the
$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear generalized Hadamard code $H_p^{t_1, t_2}$ is non-linear. -/
theorem not_isLinearCode_ghLinearCode (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    ¬ Coding.IsLinearCode (ZMod p) (ghLinearCode p t₁ t₂) := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  intro hlin
  have hker_eq : Coding.codeKernel (ghLinearCode p t₁ t₂) = ghLinearCode p t₁ t₂ :=
    Coding.codeKernel_eq_self_of_isLinearCode hlin
  have hcard_ker : Nat.card (Coding.zmodCodeKernelSubmodule p (ghLinearCode p t₁ t₂)) =
      p ^ (t₁ + t₂) := by
    let b := Module.finBasis (ZMod p) (Coding.zmodCodeKernelSubmodule p (ghLinearCode p t₁ t₂))
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, ← Coding.codeKernelDim_def,
      codeKernelDim_ghLinearCode p hp t₁ t₂ ht₁ ht₂]
  have hcard_code : Nat.card (Coding.zmodCodeKernelSubmodule p (ghLinearCode p t₁ t₂)) =
      p ^ (2 * t₁ + t₂) := by
    have hset : (Coding.zmodCodeKernelSubmodule p (ghLinearCode p t₁ t₂) :
        Set (Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) → ZMod p)) = ghLinearCode p t₁ t₂ := by
      rw [Coding.coe_zmodCodeKernelSubmodule, hker_eq]
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [← SetLike.mem_coe, hset]),
      natCard_ghLinearCode t₁ t₂ ht₁ ht₂]
  have hexp : t₁ + t₂ = 2 * t₁ + t₂ :=
    Nat.pow_right_injective hp_prime.one_lt (hcard_ker.symm.trans hcard_code)
  omega

/-- Section 5 example for length $p^5$ ($5 = 2t_1 + t_2 - 1$, $p \ge 3$ prime): both
$H_p^{1, 4}$ and $H_p^{2, 2}$ have length $p^5$, are non-linear, and have kernel dimensions $5$
and $4$ respectively. -/
theorem ghLinearCode_len5_nonlinear (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    (alpha1 p 1 4 + p * alpha2 p 1 4 = p ^ 5 ∧
        ¬ Coding.IsLinearCode (ZMod p) (ghLinearCode p 1 4) ∧
        Coding.codeKernelDim p (ghLinearCode p 1 4) = 5) ∧
      (alpha1 p 2 2 + p * alpha2 p 2 2 = p ^ 5 ∧
        ¬ Coding.IsLinearCode (ZMod p) (ghLinearCode p 2 2) ∧
        Coding.codeKernelDim p (ghLinearCode p 2 2) = 4) :=
  ⟨⟨by simpa using alpha1_add_p_mul_alpha2 p 1 4 (by omega) (by omega),
      not_isLinearCode_ghLinearCode p hp 1 4 (by omega) (by omega),
      codeKernelDim_ghLinearCode p hp 1 4 (by omega) (by omega)⟩,
    ⟨by simpa using alpha1_add_p_mul_alpha2 p 2 2 (by omega) (by omega),
      not_isLinearCode_ghLinearCode p hp 2 2 (by omega) (by omega),
      codeKernelDim_ghLinearCode p hp 2 2 (by omega) (by omega)⟩⟩

/-- Section 5 example for length $p^6$ ($6 = 2t_1 + t_2 - 1$, $p \ge 3$ prime): all three codes
$H_p^{1, 5}$, $H_p^{2, 3}$, and $H_p^{3, 1}$ have length $p^6$, are non-linear, and have kernel
dimensions $6$, $5$, and $4$ respectively. -/
theorem ghLinearCode_len6_nonlinear (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    (alpha1 p 1 5 + p * alpha2 p 1 5 = p ^ 6 ∧
        ¬ Coding.IsLinearCode (ZMod p) (ghLinearCode p 1 5) ∧
        Coding.codeKernelDim p (ghLinearCode p 1 5) = 6) ∧
      (alpha1 p 2 3 + p * alpha2 p 2 3 = p ^ 6 ∧
        ¬ Coding.IsLinearCode (ZMod p) (ghLinearCode p 2 3) ∧
        Coding.codeKernelDim p (ghLinearCode p 2 3) = 5) ∧
      (alpha1 p 3 1 + p * alpha2 p 3 1 = p ^ 6 ∧
        ¬ Coding.IsLinearCode (ZMod p) (ghLinearCode p 3 1) ∧
        Coding.codeKernelDim p (ghLinearCode p 3 1) = 4) :=
  ⟨⟨by simpa using alpha1_add_p_mul_alpha2 p 1 5 (by omega) (by omega),
      not_isLinearCode_ghLinearCode p hp 1 5 (by omega) (by omega),
      codeKernelDim_ghLinearCode p hp 1 5 (by omega) (by omega)⟩,
    ⟨by simpa using alpha1_add_p_mul_alpha2 p 2 3 (by omega) (by omega),
      not_isLinearCode_ghLinearCode p hp 2 3 (by omega) (by omega),
      codeKernelDim_ghLinearCode p hp 2 3 (by omega) (by omega)⟩,
    ⟨by simpa using alpha1_add_p_mul_alpha2 p 3 1 (by omega) (by omega),
      not_isLinearCode_ghLinearCode p hp 3 1 (by omega) (by omega),
      codeKernelDim_ghLinearCode p hp 3 1 (by omega) (by omega)⟩⟩

/-- Section 6 pairwise monomial non-equivalence: for $p \ge 3$ prime and
$t_1, t_2, t_1', t_2' \ge 1$ with the same length $p^t$ ($2t_1 + t_2 = 2t_1' + t_2'$) and
$(t_1, t_2) \neq (t_1', t_2')$, the codes $H_p^{t_1, t_2}$ and $H_p^{t_1', t_2'}$ have distinct
kernel dimensions $t_1 + t_2 \neq t_1' + t_2'$ and hence are not monomially equivalent. -/
theorem ghLinearCode_not_monomialEquiv_of_ne (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (t₁ t₂ t₁' t₂' : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (ht₁' : 1 ≤ t₁') (ht₂' : 1 ≤ t₂')
    (hlen : 2 * t₁ + t₂ = 2 * t₁' + t₂') (hne : (t₁, t₂) ≠ (t₁', t₂'))
    (u : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) → (ZMod p)ˣ)
    (σ : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) ≃
      Fin (alpha1 p t₁' t₂' + p * alpha2 p t₁' t₂')) :
    TauCeti.monomialEquiv u σ '' ghLinearCode p t₁ t₂ ≠ ghLinearCode p t₁' t₂' := by
  intro heq
  have hdim := congrArg (Coding.codeKernelDim p) heq
  rw [Coding.codeKernelDim_image_monomialEquiv, codeKernelDim_ghLinearCode p hp t₁ t₂ ht₁ ht₂,
    codeKernelDim_ghLinearCode p hp t₁' t₂' ht₁' ht₂'] at hdim
  exact hne (Prod.ext (by omega) (by omega))

/-- Section 6 pairwise permutation non-equivalence: for $p \ge 3$ prime and
$t_1, t_2, t_1', t_2' \ge 1$ with the same length $p^t$ ($2t_1 + t_2 = 2t_1' + t_2'$) and
$(t_1, t_2) \neq (t_1', t_2')$, no coordinate permutation maps $H_p^{t_1, t_2}$ onto
$H_p^{t_1', t_2'}$. -/
theorem ghLinearCode_not_permEquiv_of_ne (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (t₁ t₂ t₁' t₂' : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (ht₁' : 1 ≤ t₁') (ht₂' : 1 ≤ t₂')
    (hlen : 2 * t₁ + t₂ = 2 * t₁' + t₂') (hne : (t₁, t₂) ≠ (t₁', t₂'))
    (σ : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) ≃
      Fin (alpha1 p t₁' t₂' + p * alpha2 p t₁' t₂')) :
    LinearEquiv.funCongrLeft (ZMod p) (ZMod p) σ.symm '' ghLinearCode p t₁ t₂ ≠
      ghLinearCode p t₁' t₂' := by
  intro heq
  have hdim := congrArg (Coding.codeKernelDim p) heq
  rw [Coding.codeKernelDim_image_perm, codeKernelDim_ghLinearCode p hp t₁ t₂ ht₁ ht₂,
    codeKernelDim_ghLinearCode p hp t₁' t₂' ht₁' ht₂'] at hdim
  exact hne (Prod.ext (by omega) (by omega))

end NonLinearityAndNonEquivalence

end Papers.arxiv_2203_15657
