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

public import Papers.arxiv_2204_06090.UpperHalf

/-!
# Krawtchouk Decomposition of Optimal Quasicodes

This module formalizes Section 4 of Rupert Li, *Unique Optima of the Delsarte Linear Program*,
introducing the Krawtchouk decomposition linear isomorphism `krawtchoukDecomp` /
`invKrawtchoukDecomp`, reformulating the binary Delsarte linear program via `IsDecompFeasible`, and
establishing explicit Krawtchouk decompositions for upper-half, `d = 1`, and `d = 2` optimal
quasicodes.

## Main declarations

- `Papers.«arxiv-2204.06090».krawtchoukDecomp`,
  `Papers.«arxiv-2204.06090».invKrawtchoukDecomp`,
  `Papers.«arxiv-2204.06090».krawtchoukDecompEquiv`,
  `Papers.«arxiv-2204.06090».IsDecompFeasible`,
  `Papers.«arxiv-2204.06090».isDecompFeasible_iff_isQuasicode`,
  `Papers.«arxiv-2204.06090».isQuasicode_iff_isDecompFeasible`:
  Krawtchouk decomposition linear isomorphism and reformulation of the Delsarte LP.
- `Papers.«arxiv-2204.06090».krawtchoukDecomp_upperHalfPrimalOpt`,
  `Papers.«arxiv-2204.06090».krawtchoukDecomp_of_isPrimalOptimal_upperHalf`,
  `Papers.«arxiv-2204.06090».krawtchoukDecomp_dist_one`,
  `Papers.«arxiv-2204.06090».krawtchoukDecomp_dist_two`:
  explicit Krawtchouk decompositions for upper-half, `d = 1`, and `d = 2` optima.

## Source correspondence

Formalizes Section 4 of Rupert Li, *Unique Optima of the Delsarte Linear Program*,
`arXiv:2204.06090` (`unique_optimum_LP.tex`, lines 599–668):

- Section 4 (`krawtchoukDecomp`, `invKrawtchoukDecomp`, `IsDecompFeasible`):
  `Papers.«arxiv-2204.06090».krawtchoukDecomp`,
  `Papers.«arxiv-2204.06090».invKrawtchoukDecomp`,
  `Papers.«arxiv-2204.06090».krawtchoukDecompEquiv`,
  `Papers.«arxiv-2204.06090».IsDecompFeasible`,
  `Papers.«arxiv-2204.06090».isDecompFeasible_iff_isQuasicode`,
  `Papers.«arxiv-2204.06090».isQuasicode_iff_isDecompFeasible`,
  `Papers.«arxiv-2204.06090».krawtchoukDecomp_dist_one`,
  `Papers.«arxiv-2204.06090».krawtchoukDecomp_dist_two`.
- `\label{theorem: upper half Krawtchouk decomposition}`:
  `Papers.«arxiv-2204.06090».krawtchoukDecomp_upperHalfPrimalOpt`,
  `Papers.«arxiv-2204.06090».krawtchoukDecomp_of_isPrimalOptimal_upperHalf`.
-/

public section

namespace Papers.arxiv_2204_06090

open Finset

/-! ### Krawtchouk Decomposition and LP Reformulation -/

section KrawtchoukDecomp

/-- Krawtchouk decomposition `b` of `A : Fin (n + 1) → ℝ`:
`b_j = \binom{n}{j}^{-1} \sum_{i=0}^n A_i K_j(i; n)`. -/
noncomputable def krawtchoukDecomp (n : ℕ) (A : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  (∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) /
    (n.choose (j : ℕ) : ℝ)

/-- Definitional expansion of `krawtchoukDecomp`. -/
lemma krawtchoukDecomp_def (n : ℕ) (A : Fin (n + 1) → ℝ) :
    krawtchoukDecomp n A = fun j : Fin (n + 1) ↦
      (∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) /
        (n.choose (j : ℕ) : ℝ) := by rfl

/-- Pointwise evaluation of `krawtchoukDecomp`. -/
@[simp, grind =]
lemma krawtchoukDecomp_apply (n : ℕ) (A : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    krawtchoukDecomp n A j =
      (∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) /
        (n.choose (j : ℕ) : ℝ) := by rfl

/-- Equivalent reciprocity formula `b_j = \sum_{i=0}^n A_i K_i(j; n) / \binom{n}{i}`. -/
theorem krawtchoukDecomp_eq_sum_div_choose (n : ℕ) (A : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    krawtchoukDecomp n A j =
      ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (i : ℕ) (j : ℕ) : ℝ) /
        (n.choose (i : ℕ) : ℝ) := by
  have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  have hchj : (n.choose (j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne'
  rw [krawtchoukDecomp_apply, div_eq_iff hchj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hchi : (n.choose (i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
  have hrec := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_reciprocity hjn hin)
  push_cast at hrec
  field_simp [hchi]
  linear_combination A i * hrec

/-- Inverse Krawtchouk decomposition recovering `A` from `b`:
`A_i = \binom{n}{i} (\sum_{j=0}^n b_j K_j(i; n)) / 2^n`. -/
noncomputable def invKrawtchoukDecomp (n : ℕ) (b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (n.choose (i : ℕ) : ℝ) *
    (∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) /
    (2 : ℝ) ^ n

/-- Definitional expansion of `invKrawtchoukDecomp`. -/
lemma invKrawtchoukDecomp_def (n : ℕ) (b : Fin (n + 1) → ℝ) :
    invKrawtchoukDecomp n b = fun i : Fin (n + 1) ↦
      (n.choose (i : ℕ) : ℝ) *
        (∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) /
        (2 : ℝ) ^ n := by rfl

/-- Pointwise evaluation of `invKrawtchoukDecomp`. -/
@[simp, grind =]
lemma invKrawtchoukDecomp_apply (n : ℕ) (b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    invKrawtchoukDecomp n b i =
      (n.choose (i : ℕ) : ℝ) *
        (∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) /
        (2 : ℝ) ^ n := by rfl

/-- Left-inverse identity: `invKrawtchoukDecomp n (krawtchoukDecomp n A) = A`. -/
@[simp]
theorem invKrawtchoukDecomp_krawtchoukDecomp (n : ℕ) (A : Fin (n + 1) → ℝ) :
    invKrawtchoukDecomp n (krawtchoukDecomp n A) = A := by
  ext i
  have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  rw [invKrawtchoukDecomp_apply, Finset.mul_sum]
  have hswap :
      ∑ j : Fin (n + 1),
          (n.choose (i : ℕ) : ℝ) * (krawtchoukDecomp n A j *
            (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) =
        ∑ m : Fin (n + 1), A m *
          ∑ j : Fin (n + 1),
            (TauCeti.krawtchouk 2 n (i : ℕ) (j : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 n (j : ℕ) (m : ℕ) : ℝ) := by
    have hinner (j : Fin (n + 1)) :
        (n.choose (i : ℕ) : ℝ) * (krawtchoukDecomp n A j *
            (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) =
          ∑ m : Fin (n + 1), A m *
            ((TauCeti.krawtchouk 2 n (i : ℕ) (j : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 n (j : ℕ) (m : ℕ) : ℝ)) := by
      have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
      have hchj : (n.choose (j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne'
      have hrec := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_reciprocity hjn hin)
      push_cast at hrec
      rw [krawtchoukDecomp_apply, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      calc
        (n.choose (i : ℕ) : ℝ) * (A m * (TauCeti.krawtchouk 2 n (j : ℕ) (m : ℕ) : ℝ) *
            (n.choose (j : ℕ) : ℝ)⁻¹ * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))
          = A m * (((n.choose (i : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) *
              (n.choose (j : ℕ) : ℝ)⁻¹ * (TauCeti.krawtchouk 2 n (j : ℕ) (m : ℕ) : ℝ)) := by ring
        _ = A m * (((n.choose (j : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n (i : ℕ) (j : ℕ) : ℝ)) *
              (n.choose (j : ℕ) : ℝ)⁻¹ * (TauCeti.krawtchouk 2 n (j : ℕ) (m : ℕ) : ℝ)) := by
            rw [hrec]
        _ = A m * ((TauCeti.krawtchouk 2 n (i : ℕ) (j : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 n (j : ℕ) (m : ℕ) : ℝ)) := by
            field_simp [hchj]
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  have hcol (m : Fin (n + 1)) :
      ∑ j : Fin (n + 1),
          (TauCeti.krawtchouk 2 n (i : ℕ) (j : ℕ) : ℝ) *
            (TauCeti.krawtchouk 2 n (j : ℕ) (m : ℕ) : ℝ) =
        if i = m then (2 : ℝ) ^ n else 0 := by
    have hmn : (m : ℕ) ≤ n := Nat.lt_succ_iff.mp m.isLt
    have hid := congrArg (Int.cast (R := ℝ)) (Krawtchouk.sum_tauCeti_two_mul_tauCeti_two hin hmn)
    push_cast at hid
    rw [← Fin.sum_univ_eq_sum_range] at hid
    rw [hid]
    by_cases him : i = m
    · subst him; simp
    · have hne : (i : ℕ) ≠ (m : ℕ) := Fin.val_ne_of_ne him
      simp [him, hne]
  simp only [hcol, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact mul_div_cancel_right₀ (A i) (pow_ne_zero n (by norm_num))

/-- Right-inverse identity: `krawtchoukDecomp n (invKrawtchoukDecomp n b) = b`. -/
@[simp]
theorem krawtchoukDecomp_invKrawtchoukDecomp (n : ℕ) (b : Fin (n + 1) → ℝ) :
    krawtchoukDecomp n (invKrawtchoukDecomp n b) = b := by
  ext j
  have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  have hchj : (n.choose (j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne'
  rw [krawtchoukDecomp_apply]
  have hswap :
      ∑ i : Fin (n + 1), invKrawtchoukDecomp n b i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
        (∑ k : Fin (n + 1), b k *
          ∑ i : Fin (n + 1), (n.choose (i : ℕ) : ℝ) *
            (TauCeti.krawtchouk 2 n (k : ℕ) (i : ℕ) : ℝ) *
            (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) / (2 : ℝ) ^ n := by
    have hinner (i : Fin (n + 1)) :
        invKrawtchoukDecomp n b i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
          (∑ k : Fin (n + 1), b k * ((n.choose (i : ℕ) : ℝ) *
            (TauCeti.krawtchouk 2 n (k : ℕ) (i : ℕ) : ℝ) *
            (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))) / (2 : ℝ) ^ n := by
      rw [invKrawtchoukDecomp_apply, div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, ← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  simp_rw [Krawtchouk.tauCeti_two_orthogonality_fin (R := ℝ) n _ j]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2pow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2pow, hchj]

/-- Linear equivalence given by the Krawtchouk decomposition `A ↦ krawtchoukDecomp n A` with
inverse `invKrawtchoukDecomp n`. -/
noncomputable def krawtchoukDecompEquiv (n : ℕ) :
    (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun := krawtchoukDecomp n
  invFun := invKrawtchoukDecomp n
  left_inv := invKrawtchoukDecomp_krawtchoukDecomp n
  right_inv := krawtchoukDecomp_invKrawtchoukDecomp n
  map_add' A₁ A₂ := by
    ext j
    simp only [krawtchoukDecomp_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]
  map_smul' r A := by
    ext j
    simp only [krawtchoukDecomp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, mul_div_assoc]

/-- The `0`-th entry of the Krawtchouk decomposition equals `primalObj A`. -/
theorem krawtchoukDecomp_zero (n : ℕ) (A : Fin (n + 1) → ℝ) :
    krawtchoukDecomp n A 0 = primalObj A := by
  simp [krawtchoukDecomp_apply, primalObj_def]

/-- Formula for the `0`-th entry of `invKrawtchoukDecomp n b`. -/
theorem invKrawtchoukDecomp_zero (n : ℕ) (b : Fin (n + 1) → ℝ) :
    invKrawtchoukDecomp n b 0 =
      (∑ j : Fin (n + 1), (n.choose (j : ℕ) : ℝ) * b j) / (2 : ℝ) ^ n := by
  rw [invKrawtchoukDecomp_apply]
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Krawtchouk.tauCeti_two_eval_zero, Int.cast_natCast]
  refine congrArg (· / (2 : ℝ) ^ n) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

/-- Weighted sum identity `\sum_{j=0}^n \binom{n}{j} b_j = 2^n A_0` for `b = krawtchoukDecomp n A`.
-/
theorem sum_choose_mul_krawtchoukDecomp (n : ℕ) (A : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), (n.choose (j : ℕ) : ℝ) * krawtchoukDecomp n A j = (2 : ℝ) ^ n * A 0 := by
  have h := invKrawtchoukDecomp_zero n (krawtchoukDecomp n A)
  rw [congrFun (invKrawtchoukDecomp_krawtchoukDecomp n A) 0] at h
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact ((div_eq_iff h2).mp h.symm).trans (mul_comm _ _)

/-- Feasibility predicate for the Krawtchouk-decomposition reformulation of the `(n, d)` Delsarte
linear program: `\sum \binom{n}{j} b_j = 2^n`, `\sum b_j K_j(i; n) ≥ 0` for `1 ≤ i ≤ n`,
`\sum b_j K_j(i; n) = 0` for `1 ≤ i < d`, and `b_j ≥ 0` for `1 ≤ j ≤ n`. -/
def IsDecompFeasible (n d : ℕ) (b : Fin (n + 1) → ℝ) : Prop :=
  (∑ j : Fin (n + 1), (n.choose (j : ℕ) : ℝ) * b j = (2 : ℝ) ^ n) ∧
    (∀ i : Fin (n + 1), 1 ≤ (i : ℕ) →
      0 ≤ ∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) ∧
    (∀ i : Fin (n + 1), 1 ≤ (i : ℕ) → (i : ℕ) < d →
      ∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) = 0) ∧
    (∀ j : Fin (n + 1), 1 ≤ (j : ℕ) → 0 ≤ b j)

/-- Definitional expansion of `IsDecompFeasible`. -/
lemma isDecompFeasible_def (n d : ℕ) (b : Fin (n + 1) → ℝ) :
    IsDecompFeasible n d b =
      ((∑ j : Fin (n + 1), (n.choose (j : ℕ) : ℝ) * b j = (2 : ℝ) ^ n) ∧
        (∀ i : Fin (n + 1), 1 ≤ (i : ℕ) →
          0 ≤ ∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) ∧
        (∀ i : Fin (n + 1), 1 ≤ (i : ℕ) → (i : ℕ) < d →
          ∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) = 0) ∧
        (∀ j : Fin (n + 1), 1 ≤ (j : ℕ) → 0 ≤ b j)) := by rfl

/-- Characterization of `IsDecompFeasible`. -/
@[simp, grind =]
theorem isDecompFeasible_iff (n d : ℕ) (b : Fin (n + 1) → ℝ) :
    IsDecompFeasible n d b ↔
      (∑ j : Fin (n + 1), (n.choose (j : ℕ) : ℝ) * b j = (2 : ℝ) ^ n) ∧
        (∀ i : Fin (n + 1), 1 ≤ (i : ℕ) →
          0 ≤ ∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) ∧
        (∀ i : Fin (n + 1), 1 ≤ (i : ℕ) → (i : ℕ) < d →
          ∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) = 0) ∧
        (∀ j : Fin (n + 1), 1 ≤ (j : ℕ) → 0 ≤ b j) := by rfl

/-- Equivalence between `IsDecompFeasible n d b` and
`IsQuasicode n d (invKrawtchoukDecomp n b)`. -/
theorem isDecompFeasible_iff_isQuasicode {n d : ℕ} (b : Fin (n + 1) → ℝ) :
    IsDecompFeasible n d b ↔ IsQuasicode n d (invKrawtchoukDecomp n b) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [isDecompFeasible_iff, isQuasicode_iff]
  constructor
  · rintro ⟨hsum, hnonneg, hvan, hb_nn⟩
    refine ⟨?_, fun i ↦ ?_, fun i hi1 hid ↦ ?_, fun j hj1 ↦ ?_⟩
    · rw [invKrawtchoukDecomp_zero, hsum, div_self h2pos.ne']
    · by_cases hi0 : (i : ℕ) = 0
      · rw [show i = 0 from Fin.ext hi0, invKrawtchoukDecomp_zero, hsum, div_self h2pos.ne']
        exact zero_le_one
      · rw [invKrawtchoukDecomp_apply]
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hnonneg i (Nat.pos_of_ne_zero hi0)))
          h2pos.le
    · rw [invKrawtchoukDecomp_apply, hvan i hi1 hid, mul_zero, zero_div]
    · have hkd := congrFun (krawtchoukDecomp_invKrawtchoukDecomp n b) j
      rw [krawtchoukDecomp_apply] at hkd
      have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
      have hchpos : (0 : ℝ) < (n.choose (j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn)
      have hmul : 0 ≤ (n.choose (j : ℕ) : ℝ) * b j := mul_nonneg hchpos.le (hb_nn j hj1)
      have hdiv := (div_eq_iff hchpos.ne').mp hkd
      linarith
  · rintro ⟨h0, hnonneg, hvan, hdel⟩
    refine ⟨?_, fun i hi1 ↦ ?_, fun i hi1 hid ↦ ?_, fun j hj1 ↦ ?_⟩
    · have h0' := h0
      rw [invKrawtchoukDecomp_zero] at h0'
      exact ((div_eq_iff h2pos.ne').mp h0').trans (one_mul _)
    · have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
      have hchpos : (0 : ℝ) < (n.choose (i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hin)
      have hi := hnonneg i
      rw [invKrawtchoukDecomp_apply, le_div_iff₀ h2pos, zero_mul] at hi
      exact nonneg_of_mul_nonneg_right hi hchpos
    · have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
      have hch_ne : (n.choose (i : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
      have hi := hvan i hi1 hid
      rw [invKrawtchoukDecomp_apply, div_eq_zero_iff] at hi
      exact (mul_eq_zero.mp (hi.resolve_right h2pos.ne')).resolve_left hch_ne
    · have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
      have hchpos : (0 : ℝ) < (n.choose (j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn)
      have hkd := congrFun (krawtchoukDecomp_invKrawtchoukDecomp n b) j
      rw [krawtchoukDecomp_apply] at hkd
      rw [← hkd]
      exact div_nonneg (hdel j hj1) hchpos.le

/-- Equivalence between `IsQuasicode n d A` and `IsDecompFeasible n d (krawtchoukDecomp n A)`. -/
theorem isQuasicode_iff_isDecompFeasible {n d : ℕ} (A : Fin (n + 1) → ℝ) :
    IsQuasicode n d A ↔ IsDecompFeasible n d (krawtchoukDecomp n A) := by
  have h := isDecompFeasible_iff_isQuasicode (d := d) (krawtchoukDecomp n A)
  rw [invKrawtchoukDecomp_krawtchoukDecomp] at h
  exact h.symm

end KrawtchoukDecomp

/-! ### Explicit Upper-Half Krawtchouk Decomposition -/

section UpperHalfDecomp

private lemma sum_choose_mul_krawtchouk_fin_eq {n m : ℕ} (hmn : m ≤ n) (i : Fin (n + 1)) :
    (∑ j' : Fin (n + 1),
      (n.choose (j' : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n m (j' : ℕ) : ℝ) *
        (TauCeti.krawtchouk 2 n (i : ℕ) (j' : ℕ) : ℝ)) =
      if m = (i : ℕ) then (2 : ℝ) ^ n * (n.choose m : ℝ) else 0 := by
  have ho := Krawtchouk.tauCeti_two_orthogonality_fin (R := ℝ) n ⟨m, Nat.lt_succ_of_le hmn⟩ i
  by_cases hmi : m = (i : ℕ)
  · have hfi : (⟨m, Nat.lt_succ_of_le hmn⟩ : Fin (n + 1)) = i := Fin.ext hmi
    rw [ite_eq_left hfi] at ho
    rw [ite_eq_left hmi]
    exact ho
  · have hfi : (⟨m, Nat.lt_succ_of_le hmn⟩ : Fin (n + 1)) ≠ i := fun hh' ↦
      hmi (congrArg Fin.val hh')
    rw [ite_eq_right hfi] at ho
    rw [ite_eq_right hmi]
    exact ho

/-- Upper-half Krawtchouk decomposition: for `1 ≤ d`, `h : ℕ`, and `k = 2 * ((d + 1) / 2) > h`,
`K_k(1; h + k) < 0` and the unique optimum of `(d + h, d)` has Krawtchouk decomposition
`b_j^* = 1 - K_k(j; h + k) / K_k(1; h + k)`. -/
theorem krawtchoukDecomp_upperHalfPrimalOpt {d h : ℕ} (hd1 : 1 ≤ d)
    (hh : h < 2 * ((d + 1) / 2)) (j : Fin (d + h + 1)) :
    let k := 2 * ((d + 1) / 2)
    (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ) < 0 ∧
      krawtchoukDecomp (d + h) (upperHalfPrimalOpt (d + h) d) j =
        1 - (TauCeti.krawtchouk 2 (h + k) k (j : ℕ) : ℝ) /
          (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ) := by
  intro k
  let n := d + h
  have hk_ge2 : 2 ≤ k := by dsimp [k]; omega
  have hkn : k ≤ h + k := Nat.le_add_left k h
  have hhk_pos : (0 : ℝ) < ((h + k : ℕ) : ℝ) := by positivity
  have heval1 :
      ((h + k : ℕ) : ℝ) * (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ) =
        ((h + k).choose k : ℝ) * (((h + k : ℕ) : ℝ) - 2 * (k : ℝ)) := by
    exact_mod_cast Krawtchouk.tauCeti_two_eval_one (n := h + k) (j := k) hkn
  have hch_pos : (0 : ℝ) < ((h + k).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hdiff_neg : ((h + k : ℕ) : ℝ) - 2 * (k : ℝ) < 0 := by
    have : (h : ℝ) < (k : ℝ) := by exact_mod_cast hh
    rw [Nat.cast_add]
    linarith
  have hk1_neg : (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ) < 0 := by
    nlinarith [mul_neg_of_pos_of_neg hch_pos hdiff_neg]
  refine ⟨hk1_neg, ?_⟩
  let bStar : Fin (n + 1) → ℝ := fun j' ↦
    1 - (TauCeti.krawtchouk 2 (h + k) k (j' : ℕ) : ℝ) /
      (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ)
  suffices hinv : invKrawtchoukDecomp n bStar = upperHalfPrimalOpt n d by
    have hkd := congrFun (congrArg (krawtchoukDecomp n) hinv) j
    rw [krawtchoukDecomp_invKrawtchoukDecomp] at hkd
    exact hkd.symm
  ext i
  have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hsum1 :
      ∑ j' : Fin (n + 1), (1 : ℝ) * (TauCeti.krawtchouk 2 n (j' : ℕ) (i : ℕ) : ℝ) =
        if (i : ℕ) = 0 then (2 : ℝ) ^ n else 0 := by
    have h := congrArg (Int.cast (R := ℝ)) (Krawtchouk.sum_tauCeti_two_col (n := n) hin)
    push_cast at h
    rw [← Fin.sum_univ_eq_sum_range] at h
    simpa only [one_mul] using h
  rw [invKrawtchoukDecomp_apply]
  have hsplit :
      ∑ j' : Fin (n + 1), bStar j' * (TauCeti.krawtchouk 2 n (j' : ℕ) (i : ℕ) : ℝ) =
        (∑ j' : Fin (n + 1), (1 : ℝ) * (TauCeti.krawtchouk 2 n (j' : ℕ) (i : ℕ) : ℝ)) -
          (∑ j' : Fin (n + 1),
            (TauCeti.krawtchouk 2 (h + k) k (j' : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 n (j' : ℕ) (i : ℕ) : ℝ)) /
            (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    dsimp only [bStar]
    ring
  rw [hsplit, hsum1]
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  by_cases hev : Even d
  · have hkd : k = d := by rcases hev with ⟨m, rfl⟩; dsimp [k]; omega
    have hhk_n : h + k = n := by dsimp [n]; omega
    have hdn : d ≤ n := Nat.le_add_right d h
    have hrec_sum :
        (n.choose (i : ℕ) : ℝ) *
          ∑ j' : Fin (n + 1),
            (TauCeti.krawtchouk 2 (h + k) k (j' : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 n (j' : ℕ) (i : ℕ) : ℝ) =
          if d = (i : ℕ) then (2 : ℝ) ^ n * (n.choose d : ℝ) else 0 := by
      have hcongr :
          (n.choose (i : ℕ) : ℝ) *
            ∑ j' : Fin (n + 1),
              (TauCeti.krawtchouk 2 (h + k) k (j' : ℕ) : ℝ) *
                (TauCeti.krawtchouk 2 n (j' : ℕ) (i : ℕ) : ℝ) =
            ∑ j' : Fin (n + 1),
              (n.choose (j' : ℕ) : ℝ) *
                (TauCeti.krawtchouk 2 n d (j' : ℕ) : ℝ) *
                (TauCeti.krawtchouk 2 n (i : ℕ) (j' : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        have hj'n : (j' : ℕ) ≤ n := Nat.lt_succ_iff.mp j'.isLt
        have hrec := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_reciprocity hj'n hin)
        push_cast at hrec
        rw [hhk_n, hkd]
        calc
          (n.choose (i : ℕ) : ℝ) *
              ((TauCeti.krawtchouk 2 n d (j' : ℕ) : ℝ) *
                (TauCeti.krawtchouk 2 n (j' : ℕ) (i : ℕ) : ℝ))
            = (TauCeti.krawtchouk 2 n d (j' : ℕ) : ℝ) *
                ((n.choose (i : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n (j' : ℕ) (i : ℕ) : ℝ)) := by
                ring
          _ = (TauCeti.krawtchouk 2 n d (j' : ℕ) : ℝ) *
                ((n.choose (j' : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n (i : ℕ) (j' : ℕ) : ℝ)) := by
                rw [hrec]
          _ = (n.choose (j' : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n d (j' : ℕ) : ℝ) *
                (TauCeti.krawtchouk 2 n (i : ℕ) (j' : ℕ) : ℝ) := by ring
      rw [hcongr]
      exact sum_choose_mul_krawtchouk_fin_eq hdn i
    have hval_d : -(n.choose d : ℝ) / (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ) =
        (n : ℝ) / (2 * (d : ℝ) - (n : ℝ)) := by
      have h1 : (n : ℝ) * (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ) =
          (n.choose d : ℝ) * ((n : ℝ) - 2 * (d : ℝ)) := by
        have h' := heval1
        have hhkR : ((h + k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hhk_n
        have hkR : (k : ℝ) = (d : ℝ) := by exact_mod_cast hkd
        have hch : (h + k).choose k = n.choose d := by rw [hhk_n, hkd]
        rw [hhkR, hkR, hch] at h'
        exact h'
      have hden : 2 * (d : ℝ) - (n : ℝ) ≠ 0 := by
        have : (n : ℝ) < 2 * (d : ℝ) := by
          have : h < d := by rw [← hkd]; exact hh
          exact_mod_cast (by omega : n < 2 * d)
        linarith
      rw [div_eq_div_iff hk1_neg.ne hden]
      linarith
    rw [upperHalfPrimalOpt_apply]
    by_cases hi0 : (i : ℕ) = 0
    · have hd0 : d ≠ 0 := by omega
      simp only [hi0, Nat.choose_zero_right, Nat.cast_one, one_mul, ↓reduceIte]
      have hsum0 :
          ∑ j' : Fin (n + 1),
            (TauCeti.krawtchouk 2 (h + k) k (j' : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 n (j' : ℕ) 0 : ℝ) = 0 := by
        have hz := hrec_sum
        rw [hi0] at hz
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at hz
        rw [ite_eq_right hd0] at hz
        exact hz
      rw [hsum0, zero_div, sub_zero, div_self h2n]
    · simp only [ite_eq_right hi0, ite_eq_left hev]
      rw [mul_sub, mul_zero, zero_sub, neg_div, ← mul_div_assoc, hrec_sum]
      by_cases hid : (i : ℕ) = d
      · rw [ite_eq_left hid.symm, ite_eq_left hid, div_div,
          mul_comm (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ), ← div_div,
          mul_div_cancel_left₀ _ h2n, ← neg_div, hval_d]
      · rw [ite_eq_right (Ne.symm hid), ite_eq_right hid, zero_div, zero_div, neg_zero]
  · have hdodd : Odd d := Nat.not_even_iff_odd.mp hev
    have hkd : k = d + 1 := by rcases hdodd with ⟨m, rfl⟩; dsimp [k]; omega
    have hhk_n1 : h + k = n + 1 := by dsimp [n]; omega
    have hsum_step :
        (n.choose (i : ℕ) : ℝ) *
          ∑ j' : Fin (n + 1),
            (TauCeti.krawtchouk 2 (h + k) k (j' : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 n (j' : ℕ) (i : ℕ) : ℝ) =
          (if d + 1 = (i : ℕ) then (2 : ℝ) ^ n * (n.choose (d + 1) : ℝ) else 0) +
            (if d = (i : ℕ) then (2 : ℝ) ^ n * (n.choose d : ℝ) else 0) := by
      have hcongr :
          (n.choose (i : ℕ) : ℝ) *
            ∑ j' : Fin (n + 1),
              (TauCeti.krawtchouk 2 (h + k) k (j' : ℕ) : ℝ) *
                (TauCeti.krawtchouk 2 n (j' : ℕ) (i : ℕ) : ℝ) =
            (∑ j' : Fin (n + 1),
              (n.choose (j' : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n (d + 1) (j' : ℕ) : ℝ) *
                (TauCeti.krawtchouk 2 n (i : ℕ) (j' : ℕ) : ℝ)) +
            ∑ j' : Fin (n + 1),
              (n.choose (j' : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n d (j' : ℕ) : ℝ) *
                (TauCeti.krawtchouk 2 n (i : ℕ) (j' : ℕ) : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        have hj'n : (j' : ℕ) ≤ n := Nat.lt_succ_iff.mp j'.isLt
        have hsucc := congrArg (Int.cast (R := ℝ))
          (Krawtchouk.tauCeti_two_succ_n (n := n) (j := d) (i := (j' : ℕ)) hj'n)
        have hrec := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_reciprocity hj'n hin)
        push_cast at hsucc hrec
        rw [hhk_n1, hkd, hsucc]
        calc
          (n.choose (i : ℕ) : ℝ) *
              (((TauCeti.krawtchouk 2 n (d + 1) (j' : ℕ) : ℝ) +
                (TauCeti.krawtchouk 2 n d (j' : ℕ) : ℝ)) *
                (TauCeti.krawtchouk 2 n (j' : ℕ) (i : ℕ) : ℝ))
            = ((TauCeti.krawtchouk 2 n (d + 1) (j' : ℕ) : ℝ) +
                (TauCeti.krawtchouk 2 n d (j' : ℕ) : ℝ)) *
                ((n.choose (i : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n (j' : ℕ) (i : ℕ) : ℝ)) := by
                ring
          _ = ((TauCeti.krawtchouk 2 n (d + 1) (j' : ℕ) : ℝ) +
                (TauCeti.krawtchouk 2 n d (j' : ℕ) : ℝ)) *
                ((n.choose (j' : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n (i : ℕ) (j' : ℕ) : ℝ)) := by
                rw [hrec]
          _ = (n.choose (j' : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n (d + 1) (j' : ℕ) : ℝ) *
                (TauCeti.krawtchouk 2 n (i : ℕ) (j' : ℕ) : ℝ) +
              (n.choose (j' : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n d (j' : ℕ) : ℝ) *
                (TauCeti.krawtchouk 2 n (i : ℕ) (j' : ℕ) : ℝ) := by ring
      rw [hcongr]
      have hdn : d ≤ n := Nat.le_add_right d h
      have hterm2 := sum_choose_mul_krawtchouk_fin_eq hdn i
      have hterm1 :
          (∑ j' : Fin (n + 1),
            (n.choose (j' : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n (d + 1) (j' : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 n (i : ℕ) (j' : ℕ) : ℝ)) =
            if d + 1 = (i : ℕ) then (2 : ℝ) ^ n * (n.choose (d + 1) : ℝ) else 0 := by
        by_cases hd1n : d + 1 ≤ n
        · exact sum_choose_mul_krawtchouk_fin_eq hd1n i
        · have hn_lt : n < d + 1 := by omega
          have hd1i : d + 1 ≠ (i : ℕ) := by omega
          rw [ite_eq_right hd1i]
          refine Finset.sum_eq_zero fun j' _ ↦ ?_
          have hj'n : (j' : ℕ) ≤ n := Nat.lt_succ_iff.mp j'.isLt
          rw [Krawtchouk.tauCeti_two_gt hj'n hn_lt]
          simp
      rw [hterm1, hterm2]
    have hev1' :
        ((n : ℝ) + 1) * (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ) =
          ((n + 1).choose (d + 1) : ℝ) * (-(2 * (d : ℝ) - (n : ℝ) + 1)) := by
      have h1 := heval1
      have hhkR : ((h + k : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hhk_n1
      have hkR : (k : ℝ) = (d : ℝ) + 1 := by exact_mod_cast hkd
      have hch : (h + k).choose k = (n + 1).choose (d + 1) := by rw [hhk_n1, hkd]
      rw [hhkR, hkR, hch] at h1
      linarith
    have hch_pas : ((n + 1).choose (d + 1) : ℝ) = (n.choose d : ℝ) + (n.choose (d + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ n d
    have hch_rel1 : ((d : ℝ) + 1) * ((n + 1).choose (d + 1) : ℝ) =
        ((n : ℝ) + 1) * (n.choose d : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq n d)
      push_cast at h
      linarith
    have hch_rel2 : ((n : ℝ) - (d : ℝ)) * ((n + 1).choose (d + 1) : ℝ) =
        ((n : ℝ) + 1) * (n.choose (d + 1) : ℝ) := by
      linear_combination hch_pas * ((n : ℝ) + 1) - hch_rel1
    have hden : 2 * (d : ℝ) - (n : ℝ) + 1 ≠ 0 := by
      have : h < d + 1 := by rw [← hkd]; exact hh
      have : n ≤ 2 * d := by dsimp [n]; omega
      have hR : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast this
      linarith
    have hval_d : -(n.choose d : ℝ) / (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ) =
        ((d : ℝ) + 1) / (2 * (d : ℝ) - (n : ℝ) + 1) := by
      rw [div_eq_div_iff hk1_neg.ne hden]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      apply mul_left_cancel₀ hn1
      calc
        ((n : ℝ) + 1) * (-(n.choose d : ℝ) * (2 * (d : ℝ) - (n : ℝ) + 1))
          = -(((n : ℝ) + 1) * (n.choose d : ℝ)) * (2 * (d : ℝ) - (n : ℝ) + 1) := by ring
        _ = -(((d : ℝ) + 1) * ((n + 1).choose (d + 1) : ℝ)) * (2 * (d : ℝ) - (n : ℝ) + 1) := by
              rw [← hch_rel1]
        _ = ((d : ℝ) + 1) * (((n + 1).choose (d + 1) : ℝ) * (-(2 * (d : ℝ) - (n : ℝ) + 1))) := by
              ring
        _ = ((d : ℝ) + 1) * (((n : ℝ) + 1) * (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ)) := by
              rw [← hev1']
        _ = ((n : ℝ) + 1) * (((d : ℝ) + 1) * (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ)) := by ring
    have hval_d1 : -(n.choose (d + 1) : ℝ) / (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ) =
        ((n : ℝ) - (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ) + 1) := by
      rw [div_eq_div_iff hk1_neg.ne hden]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      apply mul_left_cancel₀ hn1
      calc
        ((n : ℝ) + 1) * (-(n.choose (d + 1) : ℝ) * (2 * (d : ℝ) - (n : ℝ) + 1))
          = -(((n : ℝ) + 1) * (n.choose (d + 1) : ℝ)) * (2 * (d : ℝ) - (n : ℝ) + 1) := by ring
        _ = -(((n : ℝ) - (d : ℝ)) * ((n + 1).choose (d + 1) : ℝ)) *
              (2 * (d : ℝ) - (n : ℝ) + 1) := by
              rw [← hch_rel2]
        _ = ((n : ℝ) - (d : ℝ)) *
              (((n + 1).choose (d + 1) : ℝ) * (-(2 * (d : ℝ) - (n : ℝ) + 1))) := by
              ring
        _ = ((n : ℝ) - (d : ℝ)) * (((n : ℝ) + 1) * (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ)) := by
              rw [← hev1']
        _ = ((n : ℝ) + 1) * (((n : ℝ) - (d : ℝ)) * (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ)) := by
              ring
    rw [upperHalfPrimalOpt_apply]
    by_cases hi0 : (i : ℕ) = 0
    · have hd0 : d ≠ 0 := by omega
      have hd10 : d + 1 ≠ 0 := by omega
      simp only [hi0, Nat.choose_zero_right, Nat.cast_one, one_mul, ↓reduceIte]
      have hsum0 :
          ∑ j' : Fin (n + 1),
            (TauCeti.krawtchouk 2 (h + k) k (j' : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 n (j' : ℕ) 0 : ℝ) = 0 := by
        have hz := hsum_step
        rw [hi0] at hz
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at hz
        rw [ite_eq_right hd10, ite_eq_right hd0, add_zero] at hz
        exact hz
      rw [hsum0, zero_div, sub_zero, div_self h2n]
    · simp only [ite_eq_right hi0, ite_eq_right hev]
      rw [mul_sub, mul_zero, zero_sub, neg_div, ← mul_div_assoc, hsum_step]
      by_cases hid : (i : ℕ) = d
      · have hd1i : d + 1 ≠ (i : ℕ) := by omega
        rw [ite_eq_right hd1i, ite_eq_left hid.symm, zero_add, ite_eq_left hid, div_div,
          mul_comm (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ), ← div_div,
          mul_div_cancel_left₀ _ h2n, ← neg_div, hval_d]
      · by_cases hid1 : (i : ℕ) = d + 1
        · have hdi : d ≠ (i : ℕ) := by omega
          rw [ite_eq_left hid1.symm, ite_eq_right hdi, add_zero, ite_eq_right hid,
            ite_eq_left hid1, div_div, mul_comm (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ),
            ← div_div, mul_div_cancel_left₀ _ h2n, ← neg_div, hval_d1]
        · rw [ite_eq_right (Ne.symm hid1), ite_eq_right (Ne.symm hid), add_zero, ite_eq_right hid,
            ite_eq_right hid1, zero_div, zero_div, neg_zero]

/-- Upper-half Krawtchouk decomposition for any primal optimal quasicode `A` of `(d + h, d)`. -/
theorem krawtchoukDecomp_of_isPrimalOptimal_upperHalf {d h : ℕ} (hd1 : 1 ≤ d)
    (hh : h < 2 * ((d + 1) / 2)) {A : Fin (d + h + 1) → ℝ} (hA : IsPrimalOptimal (d + h) d A)
    (j : Fin (d + h + 1)) :
    let k := 2 * ((d + 1) / 2)
    krawtchoukDecomp (d + h) A j =
      1 - (TauCeti.krawtchouk 2 (h + k) k (j : ℕ) : ℝ) /
        (TauCeti.krawtchouk 2 (h + k) k 1 : ℝ) := by
  have huniq := (unique_optimum_upper_half hd1 (Nat.le_add_right d h) (by omega)).2.2.1 A hA
  rw [huniq]
  exact (krawtchoukDecomp_upperHalfPrimalOpt hd1 hh j).2

/-- Krawtchouk decomposition of the `d = 1` optimum `A_i^* = \binom{n}{i}` is
`(2 ^ n, 0, ..., 0)`. -/
theorem krawtchoukDecomp_dist_one (n : ℕ) (j : Fin (n + 1)) :
    krawtchoukDecomp n (fun i : Fin (n + 1) ↦ (n.choose (i : ℕ) : ℝ)) j =
      if (j : ℕ) = 0 then (2 : ℝ) ^ n else 0 := by
  rw [krawtchoukDecomp_apply]
  have ho := Krawtchouk.tauCeti_two_orthogonality_fin (R := ℝ) n 0 j
  simp only [Fin.val_zero, Krawtchouk.tauCeti_two_zero, Int.cast_one, mul_one] at ho
  rw [ho]
  by_cases hj0 : (j : ℕ) = 0
  · have hf : (0 : Fin (n + 1)) = j := Fin.ext hj0.symm
    rw [ite_eq_left hf, ite_eq_left hj0, hj0, Nat.choose_zero_right, Nat.cast_one, mul_one,
      div_one]
  · have hf : (0 : Fin (n + 1)) ≠ j := fun h ↦ hj0 (congrArg Fin.val h.symm)
    rw [ite_eq_right hf, ite_eq_right hj0, zero_div]

/-- Krawtchouk decomposition of the `d = 2` optimum (`1 ≤ n`) is `(2 ^ (n - 1), 0, ..., 0,
2 ^ (n - 1))`. -/
theorem krawtchoukDecomp_dist_two {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    krawtchoukDecomp n
        (fun i : Fin (n + 1) ↦ if Even (i : ℕ) then (n.choose (i : ℕ) : ℝ) else 0) j =
      if (j : ℕ) = 0 ∨ (j : ℕ) = n then (2 : ℝ) ^ (n - 1) else 0 := by
  have havg :
      ∀ i : Fin (n + 1),
        (if Even (i : ℕ) then (n.choose (i : ℕ) : ℝ) else 0) =
          (n.choose (i : ℕ) : ℝ) *
            ((TauCeti.krawtchouk 2 n 0 (i : ℕ) : ℝ) +
              (TauCeti.krawtchouk 2 n n (i : ℕ) : ℝ)) / 2 := by
    intro i
    have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    rw [Krawtchouk.tauCeti_two_zero, Krawtchouk.tauCeti_two_self_top hin]
    push_cast
    rcases Nat.even_or_odd (i : ℕ) with hev | hodd
    · rw [hev.neg_one_pow, ite_eq_left hev]; ring
    · have hnev : ¬ Even (i : ℕ) := Nat.not_even_iff_odd.mpr hodd
      rw [hodd.neg_one_pow, ite_eq_right hnev]; ring
  rw [krawtchoukDecomp_apply]
  have hnum :
      ∑ i : Fin (n + 1),
          (if Even (i : ℕ) then (n.choose (i : ℕ) : ℝ) else 0) *
            (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
        ((∑ i : Fin (n + 1), (n.choose (i : ℕ) : ℝ) *
            (TauCeti.krawtchouk 2 n 0 (i : ℕ) : ℝ) *
            (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) +
          ∑ i : Fin (n + 1), (n.choose (i : ℕ) : ℝ) *
            (TauCeti.krawtchouk 2 n n (i : ℕ) : ℝ) *
            (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [havg i]
    ring
  have ho0 := Krawtchouk.tauCeti_two_orthogonality_fin (R := ℝ) n 0 j
  have hon := Krawtchouk.tauCeti_two_orthogonality_fin (R := ℝ) n ⟨n, Nat.lt_succ_self n⟩ j
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.choose_self,
    Nat.cast_one, mul_one] at ho0 hon
  rw [hnum, ho0, hon]
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  by_cases hj0 : (j : ℕ) = 0
  · have h0j : (0 : Fin (n + 1)) = j := Fin.ext hj0.symm
    have hnj : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := fun h ↦ by
      have := congrArg Fin.val h
      dsimp at this
      omega
    rw [ite_eq_left h0j, ite_eq_right hnj, ite_eq_left (Or.inl hj0), add_zero, h2pow, hj0,
      Nat.choose_zero_right, Nat.cast_one]
    ring
  · by_cases hjn' : (j : ℕ) = n
    · have h0j : (0 : Fin (n + 1)) ≠ j := fun h ↦ hj0 (congrArg Fin.val h.symm)
      have hnj : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j := Fin.ext hjn'.symm
      rw [ite_eq_right h0j, ite_eq_left hnj, ite_eq_left (Or.inr hjn'), zero_add, h2pow, hjn',
        Nat.choose_self, Nat.cast_one]
      ring
    · have h0j : (0 : Fin (n + 1)) ≠ j := fun h ↦ hj0 (congrArg Fin.val h.symm)
      have hnj : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := fun h ↦
        hjn' (congrArg Fin.val h.symm)
      rw [ite_eq_right h0j, ite_eq_right hnj, ite_eq_right (not_or.mpr ⟨hj0, hjn'⟩), add_zero,
        zero_div, zero_div]

end UpperHalfDecomp

end Papers.arxiv_2204_06090
