module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "Unique Optima of the Delsarte
   Linear Program", arXiv:2204.06090, https://arxiv.org/abs/2204.06090, DOI:
   https://doi.org/10.1007/s10623-023-01191-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06090.ExtendingAndPuncturing

/-!
# Symmetry-Constrained Delsarte Linear Programs

This module formalizes the equivalence between symmetry-constrained Delsarte linear programs
(`\label{proposition: symmetry implies parity}`) from Section 5 of Rupert Li, *Unique Optima of
the Delsarte Linear Program*, *Des. Codes Cryptogr.* 91 (2023), 2117–2140 (`arXiv:2204.06090`),
together with concrete parity-extension and symmetry non-vacuity benchmarks:

1. **Symmetry-constrained LP predicates and maps**: `IsSymmDecompFeasible` for the `(n, d)`
   Krawtchouk-decomposition LP with `b_j = b_{n - j}`, `IsTruncSymmDecompFeasible` for the
   `(n - 1, d)` Krawtchouk-decomposition LP with truncated symmetry `b_j = b_{n - j}`
   (`1 ≤ j ≤ n - 1`), and the truncation/extension operators `symmTrunc` and `symmExtend`.
2. **LP equivalence and shared optimum**: `isSymmDecompFeasible_symmExtend_iff`,
   `symmTrunc_isTruncSymmDecompFeasible_iff`, and `symmDecomp_optimalValue_eq` showing that for
   `1 ≤ e` and `2 * e ≤ n`, the symmetry-constrained `(n, 2e)` and `(n - 1, 2e - 1)` LPs are
   equivalent and attain `optimalValue n (2 * e) = optimalValue (n - 1) (2 * e - 1)`.
3. **Non-vacuity benchmarks**: `exists_extending_puncturing_benchmarks` on the length-`3` binary
   repetition code `repCode3`.

## Main declarations

- `Papers.«arxiv-2204.06090».IsSymmDecompFeasible`,
  `Papers.«arxiv-2204.06090».isSymmDecompFeasible_def`,
  `Papers.«arxiv-2204.06090».isSymmDecompFeasible_iff`.
- `Papers.«arxiv-2204.06090».IsTruncSymmDecompFeasible`,
  `Papers.«arxiv-2204.06090».isTruncSymmDecompFeasible_def`,
  `Papers.«arxiv-2204.06090».isTruncSymmDecompFeasible_iff`.
- `Papers.«arxiv-2204.06090».symmTrunc`,
  `Papers.«arxiv-2204.06090».symmTrunc_def`,
  `Papers.«arxiv-2204.06090».symmTrunc_apply`.
- `Papers.«arxiv-2204.06090».symmExtend`,
  `Papers.«arxiv-2204.06090».symmExtend_def`,
  `Papers.«arxiv-2204.06090».symmExtend_apply`,
  `Papers.«arxiv-2204.06090».symmExtend_zero`,
  `Papers.«arxiv-2204.06090».symmExtend_last`,
  `Papers.«arxiv-2204.06090».symmExtend_castSucc`,
  `Papers.«arxiv-2204.06090».symmTrunc_symmExtend`,
  `Papers.«arxiv-2204.06090».symmExtend_symmTrunc_of_symm`.
- `Papers.«arxiv-2204.06090».isSymmDecompFeasible_symmExtend_iff`,
  `Papers.«arxiv-2204.06090».symmTrunc_isTruncSymmDecompFeasible_iff`,
  `Papers.«arxiv-2204.06090».symmDecomp_optimalValue_eq`.
- `Papers.«arxiv-2204.06090».exists_extending_puncturing_benchmarks`.

## Source correspondence

Formalizes `\label{proposition: symmetry implies parity}` in Section 5 of Rupert Li, *Unique
Optima of the Delsarte Linear Program*, `arXiv:2204.06090`
(`unique_optimum_LP.tex`, lines 858–905):

- `\label{proposition: symmetry implies parity}`:
  `Papers.«arxiv-2204.06090».IsSymmDecompFeasible`,
  `Papers.«arxiv-2204.06090».IsTruncSymmDecompFeasible`,
  `Papers.«arxiv-2204.06090».symmTrunc`,
  `Papers.«arxiv-2204.06090».symmExtend`,
  `Papers.«arxiv-2204.06090».isSymmDecompFeasible_symmExtend_iff`,
  `Papers.«arxiv-2204.06090».symmTrunc_isTruncSymmDecompFeasible_iff`,
  `Papers.«arxiv-2204.06090».symmDecomp_optimalValue_eq`.
-/

public section

namespace Papers.arxiv_2204_06090

open Finset

/-! ### Equivalence of Symmetry-Constrained Delsarte Linear Programs -/

section SymmetryParityLP

private lemma fin_rev_val {n : ℕ} (j : Fin (n + 1)) : (j.rev : ℕ) = n - (j : ℕ) := by
  rw [Fin.val_rev]; omega

private lemma sum_fin_rev {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), f j.rev = ∑ j : Fin (n + 1), f j :=
  Finset.sum_bij (fun j _ ↦ j.rev) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) (fun j _ ↦ ⟨j.rev, Finset.mem_univ _, Fin.rev_rev j⟩)
    (fun _ _ ↦ rfl)

private lemma sum_symm_mul_krawtchouk_odd_eq_zero {n : ℕ} {b : Fin (n + 1) → ℝ}
    (hsymm : ∀ j : Fin (n + 1), b j = b j.rev) {i : Fin (n + 1)} (hodd : Odd (i : ℕ)) :
    ∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) = 0 := by
  have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hS :
      ∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
        -(∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) := by
    conv_lhs =>
      rw [← sum_fin_rev (fun j ↦ b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
    have hsub := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_sub_left hjn hin)
    push_cast at hsub
    rw [fin_rev_val, hsub, hodd.neg_one_pow, ← hsymm j]; ring
  linarith

/-- Feasibility predicate for the symmetry-constrained `(n, d)` Krawtchouk-decomposition LP:
`IsDecompFeasible n d b` together with `b j = b j.rev` for all `j : Fin (n + 1)`. -/
def IsSymmDecompFeasible (n d : ℕ) (b : Fin (n + 1) → ℝ) : Prop :=
  IsDecompFeasible n d b ∧ ∀ j : Fin (n + 1), b j = b j.rev

/-- Definitional expansion of `IsSymmDecompFeasible`. -/
lemma isSymmDecompFeasible_def (n d : ℕ) (b : Fin (n + 1) → ℝ) :
    IsSymmDecompFeasible n d b =
      (IsDecompFeasible n d b ∧ ∀ j : Fin (n + 1), b j = b j.rev) := by rfl

/-- Characterization of `IsSymmDecompFeasible`. -/
@[grind =]
theorem isSymmDecompFeasible_iff (n d : ℕ) (b : Fin (n + 1) → ℝ) :
    IsSymmDecompFeasible n d b ↔
      IsDecompFeasible n d b ∧ ∀ j : Fin (n + 1), b j = b j.rev := by exact Iff.rfl

/-- Feasibility predicate for the symmetry-constrained `(n - 1, d)` Krawtchouk-decomposition LP
on `b : Fin n → ℝ`: `(n - 1)`-level Krawtchouk decomposition constraints together with truncated
symmetry `b_j = b_{n - j}` for `1 ≤ j ≤ n - 1`. -/
def IsTruncSymmDecompFeasible (n d : ℕ) (b : Fin n → ℝ) : Prop :=
  (∑ j : Fin n, ((n - 1).choose (j : ℕ) : ℝ) * b j = (2 : ℝ) ^ (n - 1)) ∧
    (∀ i : Fin n, 1 ≤ (i : ℕ) →
      0 ≤ ∑ j : Fin n, b j * (TauCeti.krawtchouk 2 (n - 1) (j : ℕ) (i : ℕ) : ℝ)) ∧
    (∀ i : Fin n, 1 ≤ (i : ℕ) → (i : ℕ) < d →
      ∑ j : Fin n, b j * (TauCeti.krawtchouk 2 (n - 1) (j : ℕ) (i : ℕ) : ℝ) = 0) ∧
    (∀ (j : Fin n) (hj1 : 1 ≤ (j : ℕ)), b j = b ⟨n - (j : ℕ), by omega⟩) ∧
    (∀ j : Fin n, 1 ≤ (j : ℕ) → 0 ≤ b j)

/-- Definitional expansion of `IsTruncSymmDecompFeasible`. -/
lemma isTruncSymmDecompFeasible_def (n d : ℕ) (b : Fin n → ℝ) :
    IsTruncSymmDecompFeasible n d b =
      ((∑ j : Fin n, ((n - 1).choose (j : ℕ) : ℝ) * b j = (2 : ℝ) ^ (n - 1)) ∧
        (∀ i : Fin n, 1 ≤ (i : ℕ) →
          0 ≤ ∑ j : Fin n, b j * (TauCeti.krawtchouk 2 (n - 1) (j : ℕ) (i : ℕ) : ℝ)) ∧
        (∀ i : Fin n, 1 ≤ (i : ℕ) → (i : ℕ) < d →
          ∑ j : Fin n, b j * (TauCeti.krawtchouk 2 (n - 1) (j : ℕ) (i : ℕ) : ℝ) = 0) ∧
        (∀ (j : Fin n) (hj1 : 1 ≤ (j : ℕ)), b j = b ⟨n - (j : ℕ), by omega⟩) ∧
        (∀ j : Fin n, 1 ≤ (j : ℕ) → 0 ≤ b j)) := by rfl

/-- Characterization of `IsTruncSymmDecompFeasible`. -/
@[simp, grind =]
theorem isTruncSymmDecompFeasible_iff (n d : ℕ) (b : Fin n → ℝ) :
    IsTruncSymmDecompFeasible n d b ↔
      (∑ j : Fin n, ((n - 1).choose (j : ℕ) : ℝ) * b j = (2 : ℝ) ^ (n - 1)) ∧
        (∀ i : Fin n, 1 ≤ (i : ℕ) →
          0 ≤ ∑ j : Fin n, b j * (TauCeti.krawtchouk 2 (n - 1) (j : ℕ) (i : ℕ) : ℝ)) ∧
        (∀ i : Fin n, 1 ≤ (i : ℕ) → (i : ℕ) < d →
          ∑ j : Fin n, b j * (TauCeti.krawtchouk 2 (n - 1) (j : ℕ) (i : ℕ) : ℝ) = 0) ∧
        (∀ (j : Fin n) (hj1 : 1 ≤ (j : ℕ)), b j = b ⟨n - (j : ℕ), by omega⟩) ∧
        (∀ j : Fin n, 1 ≤ (j : ℕ) → 0 ≤ b j) := by exact Iff.rfl

/-- Truncating `b : Fin (n + 1) → ℝ` to `(b_0, ..., b_{n - 1}) : Fin n → ℝ`. -/
def symmTrunc {n : ℕ} (b : Fin (n + 1) → ℝ) : Fin n → ℝ := fun j ↦ b j.castSucc

/-- Definitional expansion of `symmTrunc`. -/
lemma symmTrunc_def {n : ℕ} (b : Fin (n + 1) → ℝ) :
    symmTrunc b = fun j : Fin n ↦ b j.castSucc := by rfl

/-- Pointwise evaluation of `symmTrunc`. -/
@[simp, grind =]
lemma symmTrunc_apply {n : ℕ} (b : Fin (n + 1) → ℝ) (j : Fin n) :
    symmTrunc b j = b j.castSucc := by rfl

/-- Extending `b : Fin n → ℝ` to `Fin (n + 1) → ℝ` by appending `b_n = b_0` (`0` if `n = 0`). -/
def symmExtend {n : ℕ} (b : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  if hjn : (j : ℕ) < n then b ⟨(j : ℕ), hjn⟩
  else if hn : 0 < n then b ⟨0, hn⟩
  else 0

/-- Definitional expansion of `symmExtend`. -/
lemma symmExtend_def {n : ℕ} (b : Fin n → ℝ) :
    symmExtend b = fun j : Fin (n + 1) ↦
      if hjn : (j : ℕ) < n then b ⟨(j : ℕ), hjn⟩
      else if hn : 0 < n then b ⟨0, hn⟩
      else 0 := by rfl

/-- Pointwise evaluation of `symmExtend`. -/
@[grind =]
lemma symmExtend_apply {n : ℕ} (b : Fin n → ℝ) (j : Fin (n + 1)) :
    symmExtend b j =
      if hjn : (j : ℕ) < n then b ⟨(j : ℕ), hjn⟩
      else if hn : 0 < n then b ⟨0, hn⟩
      else 0 := by rfl

/-- For `1 ≤ n`, `symmExtend b 0 = b ⟨0, hn⟩`. -/
@[simp]
theorem symmExtend_zero {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) :
    symmExtend b 0 = b ⟨0, hn⟩ := by
  rw [symmExtend_apply]; simp [show 0 < n from hn]

/-- For `1 ≤ n`, `symmExtend b (Fin.last n) = b ⟨0, hn⟩`. -/
@[simp]
theorem symmExtend_last {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) :
    symmExtend b (Fin.last n) = b ⟨0, hn⟩ := by
  rw [symmExtend_apply]; simp [show 0 < n from hn]

/-- On proper prefix indices `j.castSucc`, `symmExtend b j.castSucc = b j`. -/
@[simp]
theorem symmExtend_castSucc {n : ℕ} (b : Fin n → ℝ) (j : Fin n) :
    symmExtend b j.castSucc = b j := by
  rw [symmExtend_apply]; simp [j.isLt]

/-- Left-inverse identity: `symmTrunc (symmExtend b) = b`. -/
@[simp]
theorem symmTrunc_symmExtend {n : ℕ} (b : Fin n → ℝ) :
    symmTrunc (symmExtend b) = b := by
  ext j; rw [symmTrunc_apply, symmExtend_castSucc]

/-- Right-inverse identity on symmetric vectors (`1 ≤ n`): `symmExtend (symmTrunc b) = b`. -/
theorem symmExtend_symmTrunc_of_symm {n : ℕ} (hn : 1 ≤ n) {b : Fin (n + 1) → ℝ}
    (hsymm : ∀ j : Fin (n + 1), b j = b j.rev) :
    symmExtend (symmTrunc b) = b := by
  ext j
  refine Fin.lastCases ?_ (fun j' ↦ by simp) j
  rw [symmExtend_last hn, symmTrunc_apply]
  have hrev : (Fin.last n : Fin (n + 1)).rev = (⟨0, hn⟩ : Fin n).castSucc := by
    ext; rw [fin_rev_val]; simp
  rw [hsymm (Fin.last n), hrev]

private lemma zero_le_zero_of_isTruncSymmDecompFeasible {n d : ℕ} (hn : 1 ≤ n) {b : Fin n → ℝ}
    (hb : IsTruncSymmDecompFeasible n d b) : 0 ≤ b ⟨0, hn⟩ := by
  rw [isTruncSymmDecompFeasible_iff] at hb
  rcases hb with ⟨hsum, hnonneg, hvan, -, hb_nn⟩
  let b' : Fin ((n - 1) + 1) → ℝ := fun j ↦ b ⟨(j : ℕ), by omega⟩
  have hbij : ∀ (g : Fin n → ℝ),
      ∑ j : Fin ((n - 1) + 1), g ⟨(j : ℕ), by omega⟩ = ∑ j : Fin n, g j := fun g ↦
    Finset.sum_bij (fun j _ ↦ ⟨(j : ℕ), by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨(j : ℕ), by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  have hb'_feas : IsDecompFeasible (n - 1) d b' := by
    rw [isDecompFeasible_iff]
    refine ⟨?_, fun i hi1 ↦ ?_, fun i hi1 hid ↦ ?_, fun j hj1 ↦ hb_nn ⟨(j : ℕ), by omega⟩ hj1⟩
    · dsimp [b']; rw [hbij (fun j ↦ ((n - 1).choose (j : ℕ) : ℝ) * b j)]; exact hsum
    · dsimp [b']
      rw [hbij (fun j ↦ b j * (TauCeti.krawtchouk 2 (n - 1) (j : ℕ) (i : ℕ) : ℝ))]
      exact hnonneg ⟨(i : ℕ), by omega⟩ hi1
    · dsimp [b']
      rw [hbij (fun j ↦ b j * (TauCeti.krawtchouk 2 (n - 1) (j : ℕ) (i : ℕ) : ℝ))]
      exact hvan ⟨(i : ℕ), by omega⟩ hi1 hid
  have hQ := (isDecompFeasible_iff_isQuasicode b').mp hb'_feas
  have hobj_ge : 1 ≤ primalObj (invKrawtchoukDecomp (n - 1) b') := by
    rw [primalObj_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), hQ.zero_eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hQ.nonneg i)
  have hb0_eq : b ⟨0, hn⟩ = primalObj (invKrawtchoukDecomp (n - 1) b') := by
    rw [← krawtchoukDecomp_zero (n - 1) (invKrawtchoukDecomp (n - 1) b'),
      krawtchoukDecomp_invKrawtchoukDecomp]
    rfl
  linarith

private lemma symmExtend_symm_iff {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) :
    (∀ j : Fin (n + 1), symmExtend b j = symmExtend b j.rev) ↔
      ∀ (j : Fin n) (hj1 : 1 ≤ (j : ℕ)), b j = b ⟨n - (j : ℕ), by omega⟩ := by
  constructor
  · intro hsymm j hj1
    have h := hsymm j.castSucc
    have hj_rev_lt : (j.castSucc.rev : ℕ) < n := by rw [fin_rev_val, Fin.val_castSucc]; omega
    rw [symmExtend_castSucc, symmExtend_apply] at h
    simp only [hj_rev_lt, ↓reduceDIte] at h
    convert h using 2; ext; rw [fin_rev_val, Fin.val_castSucc]
  · intro hsymm j
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj1
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      have hrev_eq : (0 : Fin (n + 1)).rev = Fin.last n := by ext; rw [fin_rev_val]; simp
      rw [hrev_eq, symmExtend_zero hn, symmExtend_last hn]
    · by_cases hjn : (j : ℕ) < n
      · have hj_rev_lt : (j.rev : ℕ) < n := by rw [fin_rev_val]; omega
        rw [symmExtend_apply, symmExtend_apply]
        simp only [hjn, ↓reduceDIte, hj_rev_lt]
        have h := hsymm ⟨(j : ℕ), hjn⟩ hj1
        convert h using 2; ext; rw [fin_rev_val]
      · have hj_eq : j = Fin.last n := Fin.ext (by have := j.isLt; rw [Fin.val_last]; omega)
        subst hj_eq
        have hrev_eq : (Fin.last n : Fin (n + 1)).rev = 0 := by ext; rw [fin_rev_val]; simp
        rw [hrev_eq, symmExtend_last hn, symmExtend_zero hn]

private lemma sum_symmExtend_even_le {n : ℕ} (hn : 1 ≤ n) {b : Fin n → ℝ}
    (hsymm : ∀ j : Fin (n + 1), symmExtend b j = symmExtend b j.rev)
    {i : ℕ} (hi_ev : Even i) (hi_le : i ≤ n - 1) :
    ∑ j : Fin (n + 1), symmExtend b j * (TauCeti.krawtchouk 2 n (j : ℕ) i : ℝ) =
      2 * ∑ j : Fin n, b j * (TauCeti.krawtchouk 2 (n - 1) (j : ℕ) i : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  subst hm; simp only [Nat.add_sub_cancel] at hi_le ⊢
  have hstep (j : Fin ((m + 1) + 1)) :
      (TauCeti.krawtchouk 2 (m + 1) (j : ℕ) i : ℝ) =
        (TauCeti.krawtchouk 2 m (j : ℕ) i : ℝ) +
          if hj1 : 1 ≤ (j : ℕ) then (TauCeti.krawtchouk 2 m ((j : ℕ) - 1) i : ℝ) else 0 := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj1
    · simp [hj0]
    · have hj1' : 1 ≤ (j : ℕ) := hj1
      have hp := congrArg (Int.cast (R := ℝ))
        (Krawtchouk.tauCeti_two_pred_n (n := m + 1) (j := (j : ℕ)) (i := i)
          (Nat.succ_pos m) hj1' hi_le)
      push_cast at hp
      simp only [hj1', ↓reduceDIte]
      exact hp
  have hsplit :
      ∑ j : Fin ((m + 1) + 1), symmExtend b j * (TauCeti.krawtchouk 2 (m + 1) (j : ℕ) i : ℝ) =
        (∑ j : Fin ((m + 1) + 1), symmExtend b j * (TauCeti.krawtchouk 2 m (j : ℕ) i : ℝ)) +
          ∑ j : Fin ((m + 1) + 1), if hj1 : 1 ≤ (j : ℕ) then
            symmExtend b j * (TauCeti.krawtchouk 2 m ((j : ℕ) - 1) i : ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hstep j]; split_ifs <;> ring
  have h1 :
      (∑ j : Fin ((m + 1) + 1), symmExtend b j * (TauCeti.krawtchouk 2 m (j : ℕ) i : ℝ)) =
        ∑ j : Fin (m + 1), b j * (TauCeti.krawtchouk 2 m (j : ℕ) i : ℝ) := by
    rw [Fin.sum_univ_castSucc]
    have hlast :
        symmExtend b (Fin.last (m + 1)) * (TauCeti.krawtchouk 2 m (m + 1) i : ℝ) = 0 := by
      rw [Krawtchouk.tauCeti_two_gt hi_le (Nat.lt_succ_self m), Int.cast_zero, mul_zero]
    simp only [Fin.val_last, Fin.val_castSucc, symmExtend_castSucc] at hlast ⊢
    rw [hlast, add_zero]
  have h2 :
      (∑ j : Fin ((m + 1) + 1), if hj1 : 1 ≤ (j : ℕ) then
          symmExtend b j * (TauCeti.krawtchouk 2 m ((j : ℕ) - 1) i : ℝ) else 0) =
        ∑ j : Fin (m + 1), b j * (TauCeti.krawtchouk 2 m (j : ℕ) i : ℝ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.not_le.mpr zero_lt_one, ↓reduceDIte, zero_add,
      Fin.val_succ, Nat.le_add_left, Nat.add_sub_cancel]
    refine Finset.sum_bij (fun j _ ↦ j.rev) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) (fun j _ ↦ ⟨j.rev, Finset.mem_univ _, Fin.rev_rev j⟩)
      fun j _ ↦ ?_
    have hrev_eq :
        (j.succ : Fin ((m + 1) + 1)) = (j.rev.castSucc : Fin ((m + 1) + 1)).rev := by
      ext; rw [Fin.val_succ, fin_rev_val, Fin.val_castSucc, fin_rev_val]; omega
    rw [hrev_eq, ← hsymm j.rev.castSucc, symmExtend_castSucc]
    have hsub := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_sub_left (n := m)
      (j := (j : ℕ)) (i := i) (Nat.lt_succ_iff.mp j.isLt) hi_le)
    push_cast at hsub; rw [fin_rev_val, hsub, hi_ev.neg_one_pow, one_mul]
  rw [hsplit, h1, h2, two_mul]

private lemma sum_symmExtend_odd_shift {n : ℕ} (hn : 1 ≤ n) {b : Fin n → ℝ}
    (hsymm : ∀ j : Fin (n + 1), symmExtend b j = symmExtend b j.rev)
    {i : Fin n} (hi_odd : Odd (i : ℕ)) :
    2 * ∑ j : Fin n, b j * (TauCeti.krawtchouk 2 (n - 1) (j : ℕ) (i : ℕ) : ℝ) =
      ∑ j : Fin (n + 1), symmExtend b j * (TauCeti.krawtchouk 2 n (j : ℕ) ((i : ℕ) + 1) : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  subst hm; simp only [Nat.add_sub_cancel]
  have him : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
  have hsum2 :
      2 * ∑ j : Fin (m + 1), b j * (TauCeti.krawtchouk 2 m (j : ℕ) (i : ℕ) : ℝ) =
        (∑ j : Fin (m + 1), b j * (TauCeti.krawtchouk 2 (m + 1) (j : ℕ) (i : ℕ) : ℝ)) +
          ∑ j : Fin (m + 1), b j * (TauCeti.krawtchouk 2 (m + 1) (j : ℕ) ((i : ℕ) + 1) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd := congrArg (Int.cast (R := ℝ))
      (Krawtchouk.two_mul_tauCeti_two_eq_add (n := m) (j := (j : ℕ)) him)
    push_cast at hd; rw [mul_left_comm, hd]; ring
  have hfull1 :
      ∑ j : Fin ((m + 1) + 1),
          symmExtend b j * (TauCeti.krawtchouk 2 (m + 1) (j : ℕ) (i : ℕ) : ℝ) =
        (∑ j : Fin (m + 1), b j * (TauCeti.krawtchouk 2 (m + 1) (j : ℕ) (i : ℕ) : ℝ)) +
          symmExtend b (Fin.last (m + 1)) * (TauCeti.krawtchouk 2 (m + 1) (m + 1) (i : ℕ) : ℝ) := by
    rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]
  have hfull2 :
      ∑ j : Fin ((m + 1) + 1),
          symmExtend b j * (TauCeti.krawtchouk 2 (m + 1) (j : ℕ) ((i : ℕ) + 1) : ℝ) =
        (∑ j : Fin (m + 1), b j * (TauCeti.krawtchouk 2 (m + 1) (j : ℕ) ((i : ℕ) + 1) : ℝ)) +
          symmExtend b (Fin.last (m + 1)) *
            (TauCeti.krawtchouk 2 (m + 1) (m + 1) ((i : ℕ) + 1) : ℝ) := by
    rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]
  have htop :
      (TauCeti.krawtchouk 2 (m + 1) (m + 1) (i : ℕ) : ℝ) +
        (TauCeti.krawtchouk 2 (m + 1) (m + 1) ((i : ℕ) + 1) : ℝ) = 0 := by
    rw [Krawtchouk.tauCeti_two_self_top (by omega), Krawtchouk.tauCeti_two_self_top (by omega)]
    push_cast; rw [pow_succ]; ring
  have hlast0 :
      symmExtend b (Fin.last (m + 1)) * (TauCeti.krawtchouk 2 (m + 1) (m + 1) (i : ℕ) : ℝ) +
        symmExtend b (Fin.last (m + 1)) *
          (TauCeti.krawtchouk 2 (m + 1) (m + 1) ((i : ℕ) + 1) : ℝ) = 0 := by
    rw [← mul_add, htop, mul_zero]
  have hodd_van := sum_symm_mul_krawtchouk_odd_eq_zero hsymm (i := i.castSucc) hi_odd
  simp only [Fin.val_castSucc] at hodd_van
  linarith

private lemma sum_choose_eq_krawtchouk_zero_n {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), (n.choose (j : ℕ) : ℝ) * f j =
      ∑ j : Fin (n + 1), f j * (TauCeti.krawtchouk 2 n (j : ℕ) 0 : ℝ) :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [Krawtchouk.tauCeti_two_eval_zero, Int.cast_natCast, mul_comm]

private lemma sum_choose_eq_krawtchouk_zero_m {n : ℕ} (f : Fin n → ℝ) :
    ∑ j : Fin n, ((n - 1).choose (j : ℕ) : ℝ) * f j =
      ∑ j : Fin n, f j * (TauCeti.krawtchouk 2 (n - 1) (j : ℕ) 0 : ℝ) :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [Krawtchouk.tauCeti_two_eval_zero, Int.cast_natCast, mul_comm]

/-- **Equivalence of symmetry-constrained LPs (extension form)**: for `1 ≤ e` and `2 * e ≤ n`,
`symmExtend b` is feasible for the symmetry-constrained `(n, 2e)` Delsarte LP if and only if
`b` is feasible for the symmetry-constrained `(n - 1, 2e - 1)` Delsarte LP. -/
theorem isSymmDecompFeasible_symmExtend_iff {n e : ℕ} (he1 : 1 ≤ e) (h2e : 2 * e ≤ n)
    (b : Fin n → ℝ) :
    IsSymmDecompFeasible n (2 * e) (symmExtend b) ↔
      IsTruncSymmDecompFeasible n (2 * e - 1) b := by
  have hn : 1 ≤ n := by omega
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [isSymmDecompFeasible_iff, isDecompFeasible_iff, isTruncSymmDecompFeasible_iff]
  constructor
  · rintro ⟨⟨hsum, hnonneg, hvan, hb_nn⟩, hsymm⟩
    refine ⟨?_, fun i hi1 ↦ ?_, fun i hi1 hid ↦ ?_,
      (symmExtend_symm_iff hn b).mp hsymm, fun j hj1 ↦ ?_⟩
    · have h0 := sum_symmExtend_even_le hn hsymm (by decide : Even 0) (Nat.zero_le (n - 1))
      rw [sum_choose_eq_krawtchouk_zero_n] at hsum
      rw [sum_choose_eq_krawtchouk_zero_m]; linarith
    · rcases Nat.even_or_odd (i : ℕ) with hev | hodd
      · have h := sum_symmExtend_even_le hn hsymm hev (by have := i.isLt; omega)
        have hpos := hnonneg ⟨(i : ℕ), by omega⟩ hi1; linarith
      · have h := sum_symmExtend_odd_shift hn hsymm hodd
        have hpos := hnonneg ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ (by simp); linarith
    · rcases Nat.even_or_odd (i : ℕ) with hev | hodd
      · have h := sum_symmExtend_even_le hn hsymm hev (by have := i.isLt; omega)
        have hz := hvan ⟨(i : ℕ), by omega⟩ hi1 (by dsimp; omega); linarith
      · have h := sum_symmExtend_odd_shift hn hsymm hodd
        have hz := hvan ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ (by simp) (by dsimp; omega)
        linarith
    · exact by simpa using hb_nn j.castSucc (by simpa using hj1)
  · intro htrunc
    have hb0 : 0 ≤ b ⟨0, hn⟩ := zero_le_zero_of_isTruncSymmDecompFeasible hn htrunc
    rcases htrunc with ⟨hsum, hnonneg, hvan, hsymm_trunc, hb_nn⟩
    have hsymm := (symmExtend_symm_iff hn b).mpr hsymm_trunc
    refine ⟨⟨?_, fun i hi1 ↦ ?_, fun i hi1 hid ↦ ?_, fun j hj1 ↦ ?_⟩, hsymm⟩
    · have h0 := sum_symmExtend_even_le hn hsymm (by decide : Even 0) (Nat.zero_le (n - 1))
      rw [sum_choose_eq_krawtchouk_zero_m] at hsum
      rw [sum_choose_eq_krawtchouk_zero_n]; linarith
    · rcases Nat.even_or_odd (i : ℕ) with hev | hodd
      · have hi2 : 2 ≤ (i : ℕ) := by rcases hev with ⟨k, hk⟩; omega
        let idx : Fin n := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
        have hidx_odd : Odd (idx : ℕ) := by
          rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by dsimp [idx]; omega⟩
        have h := sum_symmExtend_odd_shift hn hsymm hidx_odd
        rw [show (idx : ℕ) + 1 = (i : ℕ) by dsimp [idx]; omega] at h
        have hpos := hnonneg idx (by dsimp [idx]; omega); linarith
      · rw [sum_symm_mul_krawtchouk_odd_eq_zero hsymm hodd]
    · rcases Nat.even_or_odd (i : ℕ) with hev | hodd
      · have hi2 : 2 ≤ (i : ℕ) := by rcases hev with ⟨k, hk⟩; omega
        let idx : Fin n := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
        have hidx_odd : Odd (idx : ℕ) := by
          rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by dsimp [idx]; omega⟩
        have h := sum_symmExtend_odd_shift hn hsymm hidx_odd
        rw [show (idx : ℕ) + 1 = (i : ℕ) by dsimp [idx]; omega] at h
        have hz := hvan idx (by dsimp [idx]; omega) (by dsimp [idx]; omega); linarith
      · exact sum_symm_mul_krawtchouk_odd_eq_zero hsymm hodd
    · by_cases hjn : (j : ℕ) < n
      · rw [symmExtend_apply]; simp only [hjn, ↓reduceDIte]; exact hb_nn ⟨(j : ℕ), hjn⟩ hj1
      · have hj_eq : j = Fin.last n := Fin.ext (by have := j.isLt; rw [Fin.val_last]; omega)
        rw [hj_eq, symmExtend_last hn]; exact hb0

/-- **Equivalence of symmetry-constrained LPs (truncation form)**: for `1 ≤ e`, `2 * e ≤ n`,
and symmetric `b : Fin (n + 1) → ℝ`, `IsSymmDecompFeasible n (2 * e) b` holds if and only if
`IsTruncSymmDecompFeasible n (2 * e - 1) (symmTrunc b)`. -/
theorem symmTrunc_isTruncSymmDecompFeasible_iff {n e : ℕ} (he1 : 1 ≤ e) (h2e : 2 * e ≤ n)
    {b : Fin (n + 1) → ℝ} (hsymm : ∀ j : Fin (n + 1), b j = b j.rev) :
    IsSymmDecompFeasible n (2 * e) b ↔
      IsTruncSymmDecompFeasible n (2 * e - 1) (symmTrunc b) := by
  have hn : 1 ≤ n := by omega
  have hiff := isSymmDecompFeasible_symmExtend_iff he1 h2e (symmTrunc b)
  rwa [symmExtend_symmTrunc_of_symm hn hsymm] at hiff

/-- Both symmetry-constrained Krawtchouk-decomposition linear programs attain the shared optimal
objective value `optimalValue n (2 * e) = optimalValue (n - 1) (2 * e - 1)`. -/
theorem symmDecomp_optimalValue_eq {n e : ℕ} (he1 : 1 ≤ e) (h2e : 2 * e ≤ n) :
    sSup ((fun b : Fin (n + 1) → ℝ ↦ b 0) '' {b | IsSymmDecompFeasible n (2 * e) b}) =
        optimalValue n (2 * e) ∧
      sSup ((fun b : Fin n → ℝ ↦ b ⟨0, by omega⟩) ''
          {b | IsTruncSymmDecompFeasible n (2 * e - 1) b}) =
        optimalValue (n - 1) (2 * e - 1) ∧
      optimalValue n (2 * e) = optimalValue (n - 1) (2 * e - 1) := by
  have hn : 1 ≤ n := by omega
  have hobj_eq :
      ((fun b : Fin (n + 1) → ℝ ↦ b 0) '' {b | IsSymmDecompFeasible n (2 * e) b}) =
        ((fun b : Fin n → ℝ ↦ b ⟨0, hn⟩) ''
          {b | IsTruncSymmDecompFeasible n (2 * e - 1) b}) := by
    ext v
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨symmTrunc b, (symmTrunc_isTruncSymmDecompFeasible_iff he1 h2e hb.2).mp hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨symmExtend b, (isSymmDecompFeasible_symmExtend_iff he1 h2e b).mpr hb,
        symmExtend_zero hn b⟩
  obtain ⟨AE, -, hAE_opt, -, hAE_symm, -, -, -, -⟩ :=
    exists_primalOptimal_parity_implications he1 h2e
  let bE := krawtchoukDecomp n AE
  have hmax :
      IsGreatest ((fun b : Fin (n + 1) → ℝ ↦ b 0) '' {b | IsSymmDecompFeasible n (2 * e) b})
        (optimalValue n (2 * e)) := by
    refine ⟨⟨bE, ⟨(isQuasicode_iff_isDecompFeasible AE).mp hAE_opt.isQuasicode, hAE_symm⟩, ?_⟩,
      ?_⟩
    · change krawtchoukDecomp n AE 0 = optimalValue n (2 * e)
      rw [krawtchoukDecomp_zero, hAE_opt.primalObj_eq_optimalValue]
    · rintro _ ⟨b, hb, rfl⟩
      have hQ := (isDecompFeasible_iff_isQuasicode b).mp hb.1
      have h0 : b 0 = primalObj (invKrawtchoukDecomp n b) := by
        rw [← krawtchoukDecomp_zero n (invKrawtchoukDecomp n b),
          krawtchoukDecomp_invKrawtchoukDecomp]
      change b 0 ≤ optimalValue n (2 * e)
      rw [h0]
      exact hQ.primalObj_le_optimalValue
  have hs1 := hmax.csSup_eq
  have heq_val := optimalValue_even_eq_pred_odd (n := n) he1
  refine ⟨hs1, ?_, heq_val⟩
  rw [← hobj_eq, hs1, heq_val]

end SymmetryParityLP

/-! ### Non-Vacuity Benchmarks on Parity Extension and Symmetry -/

section Benchmarks

/-- Concrete non-vacuity benchmark on `repCode3 ⊆ Fin 3 → ZMod 2`: extending `repCode3` gives a
4-bit even `(4, 4)` binary code of cardinality `2` whose distance distribution equals
`extendQuasicode 3 (codeDistDist repCode3)`, witnesses `optimalValue 4 4 = optimalValue 3 3 = 2`,
and satisfies `IsSymmDecompFeasible 4 4` and `IsTruncSymmDecompFeasible 4 3`. -/
theorem exists_extending_puncturing_benchmarks :
    (extendParityCode repCode3).card = 2 ∧
      codeDistDist (extendParityCode repCode3) = extendQuasicode 3 (codeDistDist repCode3) ∧
      IsQuasicode 4 4 (codeDistDist (extendParityCode repCode3)) ∧
      IsEvenQuasicode (codeDistDist (extendParityCode repCode3)) ∧
      IsSymmDecompFeasible 4 4 (krawtchoukDecomp 4 (codeDistDist (extendParityCode repCode3))) ∧
      IsTruncSymmDecompFeasible 4 3
        (symmTrunc (krawtchoukDecomp 4 (codeDistDist (extendParityCode repCode3)))) ∧
      optimalValue 4 4 = 2 := by
  have hrep := exists_delsarteLP_benchmarks_fin3.1
  have hval44 : optimalValue 4 4 = 2 :=
    (optimalValue_even_eq_pred_odd (n := 4) (e := 2) (by omega)).trans
      exists_delsarteLP_benchmarks_fin3.2.2.2.2.2.2.2
  have hdist :
      codeDistDist (extendParityCode repCode3) = extendQuasicode 3 (codeDistDist repCode3) := by
    ext i
    exact congrFun (codeDistDist_extendParityCode repCode3) i
  have hq44 : IsQuasicode 4 4 (codeDistDist (extendParityCode repCode3)) := by
    rw [hdist]; exact extendQuasicode_isQuasicode hrep
  have hev44 : IsEvenQuasicode (codeDistDist (extendParityCode repCode3)) := by
    rw [hdist]; exact isEvenQuasicode_extendQuasicode hrep.nonneg
  have hsymm44 :
      ∀ j : Fin 5,
        krawtchoukDecomp 4 (codeDistDist (extendParityCode repCode3)) j =
          krawtchoukDecomp 4 (codeDistDist (extendParityCode repCode3)) j.rev :=
    (hq44.isEvenQuasicode_iff_krawtchoukDecomp_symm).mp hev44
  have hfeas44 :
      IsSymmDecompFeasible 4 4 (krawtchoukDecomp 4 (codeDistDist (extendParityCode repCode3))) :=
    ⟨(isQuasicode_iff_isDecompFeasible _).mp hq44, hsymm44⟩
  have htrunc43 :
      IsTruncSymmDecompFeasible 4 3
        (symmTrunc (krawtchoukDecomp 4 (codeDistDist (extendParityCode repCode3)))) :=
    (symmTrunc_isTruncSymmDecompFeasible_iff (n := 4) (e := 2) (by omega) (by omega) hsymm44).mp
      hfeas44
  exact ⟨by rw [card_extendParityCode, repCode3_card],
    hdist, hq44, hev44, hfeas44, htrunc43, hval44⟩

end Benchmarks

end Papers.arxiv_2204_06090
