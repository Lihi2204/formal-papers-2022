/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alrabiah, Eshan Chattopadhyay, Jesse
   Goodman, Xin Li, and João Ribeiro, "Low-Degree Polynomials Extract From Local Sources",
   lipics-icalp-2022-10, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.10. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2022_10.LowWeightCW
public import Papers.lipics_icalp_2022_10.LowerBoundArith
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy Lower Bounds via Local Cohen-Tal (Theorem 3, Theorem 1.2)

Formalizes the entropy lower bound of Section 5:
* Discrete multivariate derivatives `shiftMvPoly`, `diffMvPoly`, `iterDiff`, their degree-drop
  properties, and a Möbius-inversion constantness criterion on linear extensions over `𝔽₂`.
* ZMod-2 pivot-coordinate extraction for linearly independent `BitString n` bases.
* `theorem_3_main`: the local Cohen-Tal theorem (any degree-`≤ r` polynomial with `1 ≤ d`, `2 ≤ r`,
  `r ≤ c log n`, `d ≤ 2 ^ √(log n)` is constant on a `d`-local affine subspace of dimension
  `k ≥ C r (d n log n)^(1/r)`), plus `theorem_3_counterexample_r_eq_one` for `r = 1`.
* `theorem_1_2_repaired` and `theorem_1_2_counterexample_r_eq_one`: the corresponding lower bound
  for `d`-local sources.
-/

public section

namespace Papers.lipics_icalp_2022_10

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Cslib.AffineDisperser.Li
open Finset Module MvPolynomial

/-! ### Discrete Derivatives and Möbius Constantness over `ZMod 2` -/

private lemma eval_bind₁' {m n : ℕ} (v : Fin m → ZMod 2)
    (f : Fin n → MvPolynomial (Fin m) (ZMod 2)) (p : MvPolynomial (Fin n) (ZMod 2)) :
    MvPolynomial.eval v (p.bind₁ f) = MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, MvPolynomial.bind₁_X_right, hp]

private lemma bind₁_eq_sum' {m n : ℕ} (f : Fin n → MvPolynomial (Fin m) (ZMod 2))
    (p : MvPolynomial (Fin n) (ZMod 2)) :
    p.bind₁ f = ∑ d ∈ p.support, C (p.coeff d) * ∏ i ∈ d.support, f i ^ d i := by
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, monomial_eq, map_mul, MvPolynomial.bind₁_C_right, map_finsuppProd,
    map_pow, MvPolynomial.bind₁_X_right]
  rfl

private lemma bitVal_sum' {α : Type*} (s : Finset α) (f : α → Bool) :
    bitVal (ZMod 2) (∑ i ∈ s, f i) = ∑ i ∈ s, bitVal (ZMod 2) (f i) := by
  simp only [← bitEquiv_symm_apply, map_sum]

private noncomputable def shiftMvPoly {n : ℕ} (v : BitString n)
    (p : MvPolynomial (Fin n) (ZMod 2)) : MvPolynomial (Fin n) (ZMod 2) :=
  p.bind₁ fun i => X i + C (bitVal (ZMod 2) (v i))

private lemma evalZMod_shiftMvPoly {n : ℕ} (v : BitString n) (p : MvPolynomial (Fin n) (ZMod 2))
    (x : BitString n) :
    evalZMod (shiftMvPoly v p) x = evalZMod p (x + v) := by
  simp only [shiftMvPoly, evalZMod_eq_eval, eval_bind₁']
  refine congrArg (fun fn => MvPolynomial.eval fn p) (funext fun i => ?_)
  simp only [Pi.add_apply, map_add, eval_X, eval_C]
  cases x i <;> cases v i <;> decide

private lemma shiftMvPoly_zero {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) :
    shiftMvPoly (0 : BitString n) p = p := by
  simp only [shiftMvPoly]
  have hf : (fun i : Fin n => X i + C (bitVal (ZMod 2) ((0 : BitString n) i))) = X := by
    funext i; simp [bitVal]
  rw [hf]
  exact congrArg (· p) MvPolynomial.bind₁_X_left

private lemma shiftMvPoly_add {n : ℕ} (u v : BitString n)
    (p : MvPolynomial (Fin n) (ZMod 2)) :
    shiftMvPoly u (shiftMvPoly v p) = shiftMvPoly (u + v) p := by
  simp only [shiftMvPoly]
  rw [MvPolynomial.bind₁_bind₁]
  refine congrArg (fun fn => p.bind₁ fn) (funext fun i => ?_)
  simp only [map_add, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_C_right,
    Pi.add_apply, add_assoc]
  congr 1
  rw [← map_add]
  congr 1
  cases u i <;> cases v i <;> decide

private noncomputable def diffMvPoly {n : ℕ} (v : BitString n)
    (p : MvPolynomial (Fin n) (ZMod 2)) : MvPolynomial (Fin n) (ZMod 2) :=
  shiftMvPoly v p - p

private lemma zmod2_add_self {n : ℕ} (a : MvPolynomial (Fin n) (ZMod 2)) : a + a = 0 := by
  have h2 : (2 : MvPolynomial (Fin n) (ZMod 2)) = C (2 : ZMod 2) := by
    rw [show (2 : MvPolynomial (Fin n) (ZMod 2)) = 1 + 1 from one_add_one_eq_two.symm,
      show (2 : ZMod 2) = 1 + 1 from rfl, map_add, map_one]
  rw [← two_mul, h2, show (2 : ZMod 2) = 0 from rfl, map_zero, zero_mul]

private lemma zmod2_sub_eq_add {n : ℕ} (a b : MvPolynomial (Fin n) (ZMod 2)) :
    a - b = a + b := by
  rw [sub_eq_add_neg]
  congr 1
  rw [neg_eq_iff_add_eq_zero]
  exact zmod2_add_self b

private lemma totalDegree_linear_subst_le {m n : ℕ} (f : Fin n → MvPolynomial (Fin m) (ZMod 2))
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial (Fin n) (ZMod 2)) :
    (p.bind₁ f).totalDegree ≤ p.totalDegree := by
  rw [bind₁_eq_sum']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  have hd_le := MvPolynomial.le_totalDegree hd
  calc
    ∑ i ∈ d.support, ((f i) ^ d i).totalDegree
      ≤ ∑ i ∈ d.support, d i * (f i).totalDegree :=
        Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ d.support, d i * 1 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hf i)
    _ = d.sum (fun _ k => k) := by simp [Finsupp.sum]
    _ ≤ p.totalDegree := hd_le

private lemma totalDegree_shiftMvPoly_le {n : ℕ} (v : BitString n)
    (p : MvPolynomial (Fin n) (ZMod 2)) :
    (shiftMvPoly v p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_linear_subst_le _ (fun i => ?_) p
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (MvPolynomial.totalDegree_X _).le (by simp))

private lemma totalDegree_pow_add_C_sub_le {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2))
    (hp : p.totalDegree ≤ 1) (c : ZMod 2) (k : ℕ) :
    ((p + C c) ^ k - p ^ k).totalDegree ≤ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      simp only [zero_add, pow_one, add_sub_cancel_left, Nat.sub_self, MvPolynomial.totalDegree_C,
        le_refl]
    | succ k =>
      have hid : (p + C c) ^ (k + 1 + 1) - p ^ (k + 1 + 1) =
          ((p + C c) ^ (k + 1) - p ^ (k + 1)) * p + (p + C c) ^ (k + 1) * C c := by ring
      rw [hid]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := ih
        have h2 : p.totalDegree ≤ 1 := hp
        omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : ((p + C c) ^ (k + 1)).totalDegree ≤ k + 1 := by
          refine (MvPolynomial.totalDegree_pow _ _).trans ?_
          have hpc : (p + C c).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_add _ _).trans (max_le hp (by simp))
          exact (Nat.mul_le_mul_left _ hpc).trans_eq (mul_one _)
        simp only [MvPolynomial.totalDegree_C, add_zero]
        omega

private lemma totalDegree_bind₁_shift_diff_le {m n : ℕ}
    (A : Fin n → MvPolynomial (Fin m) (ZMod 2)) (hA : ∀ i, (A i).totalDegree ≤ 1)
    (b₀ b₁ : Fin n → ZMod 2) (p : MvPolynomial (Fin n) (ZMod 2)) :
    (p.bind₁ (fun i => A i + C (b₁ i)) - p.bind₁ (fun i => A i + C (b₀ i))).totalDegree ≤
      p.totalDegree - 1 ∧
      (p.totalDegree = 0 →
        p.bind₁ (fun i => A i + C (b₁ i)) - p.bind₁ (fun i => A i + C (b₀ i)) = 0) := by
  let φ₁ : Fin n → MvPolynomial (Fin m) (ZMod 2) := fun i => A i + C (b₁ i)
  let φ₀ : Fin n → MvPolynomial (Fin m) (ZMod 2) := fun i => A i + C (b₀ i)
  have hφ_deg : ∀ (b : Fin n → ZMod 2) (d : Fin n →₀ ℕ),
      (∏ i ∈ d.support, (A i + C (b i)) ^ d i).totalDegree ≤ d.sum (fun _ k => k) := by
    intro b d
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have h1 : ∑ i ∈ d.support, ((A i + C (b i)) ^ d i).totalDegree ≤
        ∑ i ∈ d.support, d i * (A i + C (b i)).totalDegree :=
      Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow (A i + C (b i)) (d i)
    have h2 : ∑ i ∈ d.support, d i * (A i + C (b i)).totalDegree ≤
        ∑ i ∈ d.support, d i * 1 :=
      Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul_left _ ((MvPolynomial.totalDegree_add _ _).trans
          (max_le (hA i) ((MvPolynomial.totalDegree_C _).le.trans (Nat.zero_le 1))))
    exact (h1.trans h2).trans_eq (by simp [Finsupp.sum])
  have hmono : ∀ d : Fin n →₀ ℕ,
      (∏ i ∈ d.support, φ₁ i ^ d i - ∏ i ∈ d.support, φ₀ i ^ d i).totalDegree ≤
        d.sum (fun _ k => k) - 1 ∧
        (d = 0 → ∏ i ∈ d.support, φ₁ i ^ d i - ∏ i ∈ d.support, φ₀ i ^ d i = 0) := by
    intro d
    induction d using Finsupp.induction with
    | zero => simp
    | @single_add i a d' hi ha ih =>
      have hi' : i ∉ d'.support := hi
      have hsup : (Finsupp.single i a + d').support = insert i d'.support := by
        rw [Finsupp.support_single_add hi' ha, Finset.cons_eq_insert]
      have hprod (b : Fin n → ZMod 2) :
          ∏ j ∈ (Finsupp.single i a + d').support, (A j + C (b j)) ^ (Finsupp.single i a + d') j =
            (A i + C (b i)) ^ a * ∏ j ∈ d'.support, (A j + C (b j)) ^ d' j := by
        rw [hsup, Finset.prod_insert hi']
        have hi0 : d' i = 0 := Finsupp.notMem_support_iff.mp hi'
        rw [Finsupp.add_apply, Finsupp.single_eq_same, hi0, add_zero]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := fun h => hi' (h ▸ hj)
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, zero_add]
      have hsplit :
          (A i + C (b₁ i)) ^ a * (∏ j ∈ d'.support, φ₁ j ^ d' j) -
            (A i + C (b₀ i)) ^ a * (∏ j ∈ d'.support, φ₀ j ^ d' j) =
          (((A i + C (b₁ i)) ^ a - A i ^ a) - ((A i + C (b₀ i)) ^ a - A i ^ a)) *
              (∏ j ∈ d'.support, φ₁ j ^ d' j) +
            (A i + C (b₀ i)) ^ a *
              (∏ j ∈ d'.support, φ₁ j ^ d' j - ∏ j ∈ d'.support, φ₀ j ^ d' j) := by
        ring
      have hsum_d : (Finsupp.single i a + d').sum (fun _ k => k) = a + d'.sum (fun _ k => k) := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      rw [hprod b₁, hprod b₀, hsplit, hsum_d]
      refine ⟨?_, ?_⟩
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h1 : (((A i + C (b₁ i)) ^ a - A i ^ a) -
              ((A i + C (b₀ i)) ^ a - A i ^ a)).totalDegree ≤ a - 1 :=
            (MvPolynomial.totalDegree_sub _ _).trans
              (max_le (totalDegree_pow_add_C_sub_le _ (hA i) _ _)
                (totalDegree_pow_add_C_sub_le _ (hA i) _ _))
          have h2 : (∏ j ∈ d'.support, φ₁ j ^ d' j).totalDegree ≤ d'.sum (fun _ k => k) :=
            hφ_deg b₁ d'
          omega
        · by_cases hd'0 : d' = 0
          · rw [ih.2 hd'0, mul_zero, MvPolynomial.totalDegree_zero]; omega
          · have hd'_pos : 1 ≤ d'.sum (fun _ k => k) := by
              obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hd'0
              have hj1 : 1 ≤ d' j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
              exact hj1.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have h1 : ((A i + C (b₀ i)) ^ a).totalDegree ≤ a := by
              refine (MvPolynomial.totalDegree_pow _ _).trans ?_
              have hle1 : (A i + C (b₀ i)).totalDegree ≤ 1 :=
                (MvPolynomial.totalDegree_add _ _).trans
                  (max_le (hA i) ((MvPolynomial.totalDegree_C _).le.trans (Nat.zero_le 1)))
              exact (Nat.mul_le_mul_left _ hle1).trans_eq (mul_one _)
            have h2 := ih.1
            omega
      · intro h0
        exfalso
        have := congrArg (fun f : Fin n →₀ ℕ => f i) h0
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.notMem_support_iff.mp hi', add_zero, Finsupp.zero_apply] at this
        exact ha this
  have hrew : p.bind₁ φ₁ - p.bind₁ φ₀ =
      ∑ d ∈ p.support,
        C (p.coeff d) * (∏ i ∈ d.support, φ₁ i ^ d i - ∏ i ∈ d.support, φ₀ i ^ d i) := by
    simp only [bind₁_eq_sum', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_sub]
  rw [hrew]
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    have h1 := (hmono d).1
    have hd_le := MvPolynomial.le_totalDegree hd
    omega
  · intro hp0
    refine Finset.sum_eq_zero fun d hd => ?_
    have hd_le : d.sum (fun _ k => k) ≤ 0 := (MvPolynomial.le_totalDegree hd).trans hp0.le
    have hd0 : d = 0 := by
      ext i
      by_contra hi
      have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hi
      have hpos : 1 ≤ d.sum (fun _ k => k) :=
        (Nat.one_le_iff_ne_zero.mpr hi).trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
      omega
    rw [(hmono d).2 hd0, mul_zero]

private lemma totalDegree_diffMvPoly_le {n : ℕ} (v : BitString n)
    (p : MvPolynomial (Fin n) (ZMod 2)) :
    (diffMvPoly v p).totalDegree ≤ p.totalDegree - 1 ∧
      (p.totalDegree = 0 → diffMvPoly v p = 0) := by
  have hz : (fun i : Fin n => (X i : MvPolynomial (Fin n) (ZMod 2)) + C 0) = X := by
    funext i; simp
  have h : diffMvPoly v p =
      p.bind₁ (fun i => X i + C (bitVal (ZMod 2) (v i))) - p.bind₁ (fun i => X i + C 0) := by
    simp only [diffMvPoly, shiftMvPoly]
    rw [hz, congrArg (· p) MvPolynomial.bind₁_X_left]
    rfl
  rw [h]
  exact totalDegree_bind₁_shift_diff_le X (fun i => (MvPolynomial.totalDegree_X i).le) _ _ p

private noncomputable def iterDiff {m n : ℕ} (v : Fin m → BitString n) (S : Finset (Fin m))
    (p : MvPolynomial (Fin n) (ZMod 2)) : MvPolynomial (Fin n) (ZMod 2) :=
  ∑ U ∈ S.powerset, shiftMvPoly (∑ j ∈ U, v j) p

private lemma iterDiff_empty {m n : ℕ} (v : Fin m → BitString n)
    (p : MvPolynomial (Fin n) (ZMod 2)) :
    iterDiff v ∅ p = p := by
  simp [iterDiff, shiftMvPoly_zero]

private lemma iterDiff_insert {m n : ℕ} (v : Fin m → BitString n)
    {j : Fin m} {S : Finset (Fin m)} (hj : j ∉ S)
    (p : MvPolynomial (Fin n) (ZMod 2)) :
    iterDiff v (insert j S) p = diffMvPoly (v j) (iterDiff v S p) := by
  rw [diffMvPoly, zmod2_sub_eq_add, iterDiff, Finset.powerset_insert]
  rw [Finset.sum_union]
  · rw [Finset.sum_image]
    · have hrhs : shiftMvPoly (v j) (iterDiff v S p) =
          ∑ U ∈ S.powerset, shiftMvPoly (v j + ∑ k ∈ U, v k) p := by
        dsimp only [iterDiff, shiftMvPoly]
        rw [map_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        exact shiftMvPoly_add (v j) (∑ k ∈ U, v k) p
      rw [hrhs, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun U hU => ?_
      have hjU : j ∉ U := fun h => hj (Finset.mem_powerset.mp hU h)
      rw [Finset.sum_insert hjU]
    · intro U₁ hU₁ U₂ hU₂ heq
      have h1 : j ∉ U₁ := fun h => hj (Finset.mem_powerset.mp hU₁ h)
      have h2 : j ∉ U₂ := fun h => hj (Finset.mem_powerset.mp hU₂ h)
      have := congrArg (fun s => Finset.erase s j) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro U hU1 hU2
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU2
    exact hj (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self j V))

private lemma totalDegree_iterDiff_le {m n : ℕ} (v : Fin m → BitString n)
    (S : Finset (Fin m)) (p : MvPolynomial (Fin n) (ZMod 2)) :
    (iterDiff v S p).totalDegree ≤ p.totalDegree - #S ∧
      (p.totalDegree < #S → iterDiff v S p = 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [iterDiff_empty]
  | @insert j S hj ih =>
    rw [iterDiff_insert v hj, Finset.card_insert_of_notMem hj]
    have hd := totalDegree_diffMvPoly_le (v j) (iterDiff v S p)
    refine ⟨?_, ?_⟩
    · have h1 := hd.1
      have h2 := ih.1
      omega
    · intro hlt
      by_cases hS : p.totalDegree < #S
      · rw [ih.2 hS, diffMvPoly, shiftMvPoly, map_zero, sub_zero]
      · have heq : p.totalDegree = #S := by omega
        have hdeg0 : (iterDiff v S p).totalDegree = 0 := by have := ih.1; omega
        exact hd.2 hdeg0

private lemma evalZMod_iterDiff {m n : ℕ} (v : Fin m → BitString n)
    (S : Finset (Fin m)) (p : MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) :
    evalZMod (iterDiff v S p) x = ∑ U ∈ S.powerset, evalZMod p (x + ∑ j ∈ U, v j) := by
  simp only [iterDiff, evalZMod_eq_eval, map_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  exact evalZMod_shiftMvPoly (∑ j ∈ U, v j) p x

private noncomputable def linBind {m n : ℕ} (v : Fin m → BitString n) (x₀ : BitString n)
    (f : MvPolynomial (Fin n) (ZMod 2)) : MvPolynomial (Fin m) (ZMod 2) :=
  f.bind₁ fun i => (∑ j : Fin m, if v j i then X j else 0) + C (bitVal (ZMod 2) (x₀ i))

private lemma evalZMod_linBind {m n : ℕ} (v : Fin m → BitString n) (x₀ : BitString n)
    (f : MvPolynomial (Fin n) (ZMod 2)) (y : BitString m) :
    evalZMod (linBind v x₀ f) y = evalZMod f (x₀ + ∑ j : Fin m, if y j then v j else 0) := by
  have hbit_add (a b : Bool) : bitVal (ZMod 2) (a + b) = bitVal (ZMod 2) a + bitVal (ZMod 2) b := by
    cases a <;> cases b <;> decide
  simp only [linBind, evalZMod_eq_eval, eval_bind₁']
  refine congrArg (fun fn => MvPolynomial.eval fn f) (funext fun i => ?_)
  simp only [map_add, map_sum, eval_C]
  have hsum : (∑ j : Fin m, eval (fun k => bitVal (ZMod 2) (y k))
      (if v j i then X j else (0 : MvPolynomial (Fin m) (ZMod 2)))) =
      bitVal (ZMod 2) ((∑ j : Fin m, if y j then v j else 0) i) := by
    rw [Finset.sum_apply, bitVal_sum']
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hy : y j <;> cases hv : v j i <;> simp [bitVal, hy, hv]
  rw [hsum, add_comm, Pi.add_apply, hbit_add]

private def stdBasisBit (m : ℕ) (j : Fin m) : BitString m := fun k => decide (k = j)

private def indBit {m : ℕ} (U : Finset (Fin m)) : BitString m := fun k => decide (k ∈ U)

private lemma sum_stdBasisBit {m : ℕ} (U : Finset (Fin m)) :
    ∑ j ∈ U, stdBasisBit m j = indBit U := by
  funext k
  rw [Finset.sum_apply]
  have hterm (j : Fin m) : stdBasisBit m j k = if j = k then true else false := by
    simp [stdBasisBit, eq_comm]
  simp_rw [hterm]
  by_cases hk : k ∈ U
  · have hlhs : ∑ j ∈ U, (if j = k then (true : Bool) else false) =
        (if k = k then true else false) +
          ∑ j ∈ U.erase k, (if j = k then true else false) :=
      (Finset.add_sum_erase U (fun j => if j = k then (true : Bool) else false) hk).symm
    have h0 : ∑ j ∈ U.erase k, (if j = k then (true : Bool) else false) = false := by
      change ∑ j ∈ U.erase k, (if j = k then (true : Bool) else 0) = (0 : Bool)
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1]
    have hif : (if k = k then (true : Bool) else false) = true := by simp
    rw [hlhs, h0, hif, Bool.add_eq_xor]
    simp [indBit, hk]
  · have h0 : ∑ j ∈ U, (if j = k then (true : Bool) else false) = false := by
      change ∑ j ∈ U, (if j = k then (true : Bool) else 0) = (0 : Bool)
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ k := fun h => hk (h ▸ hj)
      simp [hne]
    rw [h0]
    simp [indBit, hk]

private lemma linBind_sub_eval_zero_of_iterDiff {m n : ℕ} (v : Fin m → BitString n)
    (x₀ z : BitString n) (f : MvPolynomial (Fin n) (ZMod 2))
    (hdiff : ∀ T : Finset (Fin m), #T ≤ f.totalDegree - 1 →
      evalZMod (iterDiff v T f) (x₀ + z) = evalZMod (iterDiff v T f) x₀) :
    ∀ u : BitString m,
      evalZMod f (x₀ + z + ∑ j : Fin m, if u j then v j else 0) =
        evalZMod f (x₀ + ∑ j : Fin m, if u j then v j else 0) := by
  let Q : MvPolynomial (Fin m) (ZMod 2) := linBind v (x₀ + z) f - linBind v x₀ f
  have hA_deg : ∀ i : Fin n,
      (∑ j : Fin m,
        if v j i then (X j : MvPolynomial (Fin m) (ZMod 2)) else 0).totalDegree ≤ 1 := by
    intro i
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    split_ifs with hv
    · exact (MvPolynomial.totalDegree_X j).le
    · simp
  have hQ_deg : Q.totalDegree ≤ f.totalDegree - 1 :=
    (totalDegree_bind₁_shift_diff_le _ hA_deg _ _ f).1
  have hQ_zero_ind : ∀ k : ℕ, ∀ T : Finset (Fin m), #T = k → evalZMod Q (indBit T) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro T hsz
      have hind_sum : ∀ V : Finset (Fin m),
          (∑ j : Fin m, if indBit V j then v j else 0) = ∑ j ∈ V, v j := by
        intro V
        change (∑ j : Fin m, if decide (j ∈ V) = true then v j else 0) = ∑ j ∈ V, v j
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp) fun _ _ => rfl
      have hsum_all : ∑ U ∈ T.powerset, evalZMod Q (indBit U) = 0 := by
        by_cases hT : #T ≤ f.totalDegree - 1
        · have heq_terms : ∀ U ∈ T.powerset, evalZMod Q (indBit U) =
              evalZMod f (x₀ + z + ∑ j ∈ U, v j) - evalZMod f (x₀ + ∑ j ∈ U, v j) := by
            intro U _
            change evalZMod (linBind v (x₀ + z) f - linBind v x₀ f) (indBit U) = _
            have hsub : evalZMod (linBind v (x₀ + z) f - linBind v x₀ f) (indBit U) =
                evalZMod (linBind v (x₀ + z) f) (indBit U) -
                evalZMod (linBind v x₀ f) (indBit U) := by
              simp only [evalZMod_sub]
            rw [hsub, evalZMod_linBind, evalZMod_linBind, hind_sum U]
          rw [Finset.sum_congr rfl heq_terms, Finset.sum_sub_distrib]
          have heq1 := evalZMod_iterDiff v T f (x₀ + z)
          have heq2 := evalZMod_iterDiff v T f x₀
          rw [← heq1, ← heq2, hdiff T hT, sub_self]
        · have hgt : Q.totalDegree < #T := by omega
          have hid : iterDiff (stdBasisBit m) T Q = 0 :=
            (totalDegree_iterDiff_le (stdBasisBit m) T Q).2 hgt
          have hev := congrArg (fun q => evalZMod q (0 : BitString m)) hid
          rw [evalZMod_iterDiff, evalZMod_zero] at hev
          rw [← hev]
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [zero_add, sum_stdBasisBit]
      have hT_mem : T ∈ T.powerset := Finset.mem_powerset.mpr Subset.rfl
      rw [← Finset.add_sum_erase T.powerset _ hT_mem] at hsum_all
      have hrest : ∑ U ∈ T.powerset.erase T, evalZMod Q (indBit U) = 0 := by
        refine Finset.sum_eq_zero fun U hU => ?_
        obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hU
        have hsub' : U ⊆ T := Finset.mem_powerset.mp hsub
        have hssub : U ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hsub', hne⟩
        have hlt : #U < k := hsz ▸ Finset.card_lt_card hssub
        exact ih (#U) hlt U rfl
      simpa [hrest] using hsum_all
  intro u
  let T : Finset (Fin m) := Finset.univ.filter fun j => u j = true
  have hu_eq : u = indBit T := by
    funext j
    simp [indBit, T]
  have hQ0 := hQ_zero_ind (#T) T rfl
  rw [← hu_eq] at hQ0
  simp only [Q, evalZMod_sub] at hQ0
  change evalZMod (linBind v (x₀ + z) f) u - evalZMod (linBind v x₀ f) u = 0 at hQ0
  rw [evalZMod_linBind, evalZMod_linBind, sub_eq_zero] at hQ0
  exact hQ0

/-! ### `ZMod 2` Pivot Selection for `LinearIndependent Bool` Bases -/

private lemma exists_pivot_finset {m n : ℕ} {v : Fin m → BitString n}
    (hli : LinearIndependent Bool v) :
    ∃ S_piv : Finset (Fin n), #S_piv = m ∧
      ∀ z : BitString n, z ≠ 0 → (∀ i ∈ S_piv, z i = false) →
        LinearIndependent Bool (Fin.snoc v z) := by
  classical
  have hbit_mul (a b : Bool) : bitVal (ZMod 2) (a * b) = bitVal (ZMod 2) a * bitVal (ZMod 2) b := by
    cases a <;> cases b <;> decide
  by_cases hn0 : n = 0
  · subst hn0
    have hm0 : m = 0 := by
      by_contra hmp
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hmp
      let f0 : Fin m → Bool := fun _ => true
      have hsum0 : ∑ j : Fin m, f0 j • v j = 0 := by
        funext i; exact Fin.elim0 i
      have := Fintype.linearIndependent_iff.mp hli f0 hsum0 ⟨0, hm_pos⟩
      simp [f0] at this
    subst hm0
    exact ⟨∅, rfl, fun z hz _ => False.elim (hz (funext fun i => Fin.elim0 i))⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let col : Fin n → (Fin m → ZMod 2) := fun i j => bitVal (ZMod 2) (v j i)
  let Vcol : Submodule (ZMod 2) (Fin m → ZMod 2) := Submodule.span (ZMod 2) (Set.range col)
  have horth : orthogonal Vcol = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [mem_orthogonal] at hw
    have hcomb : ∑ j : Fin m, (bitEquiv (w j)) • v j = 0 := by
      funext i
      have hdot : w ⬝ᵥ col i = 0 := by
        rw [dotProduct_comm]
        exact hw (col i) (Submodule.subset_span ⟨i, rfl⟩)
      apply bitEquiv.symm.injective
      rw [Pi.zero_apply, map_zero, Finset.sum_apply, bitEquiv_symm_apply, bitVal_sum']
      refine (Finset.sum_congr rfl fun j _ => ?_).trans hdot
      simp only [col, Pi.smul_apply, smul_eq_mul, hbit_mul]
      rw [← bitEquiv_symm_apply, bitEquiv.symm_apply_apply]
    have hlin := Fintype.linearIndependent_iff.mp hli (fun j => bitEquiv (w j)) hcomb
    funext j
    exact bitEquiv.injective ((hlin j).trans (map_zero bitEquiv).symm)
  have hdim_sum := finrank_orthogonal_add_finrank Vcol
  rw [horth, finrank_bot, zero_add, Fintype.card_fin] at hdim_sum
  have hVtop : Vcol = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (hdim_sum.trans ?_)
    rw [Module.finrank_pi_fintype, finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent (ZMod 2) (Set.range col)
  have hsp_t : Submodule.span (ZMod 2) t = ⊤ := ht_span.trans hVtop
  have hcard_t : Nat.card t = m := by
    have hdim_t := linearIndependent_iff_card_eq_finrank_span.mp ht_li
    have hrange : Set.range (Subtype.val : t → Fin m → ZMod 2) = t := Subtype.range_coe
    rw [Set.finrank, hrange, hsp_t, finrank_top, Module.finrank_pi_fintype, finrank_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hdim_t
    simpa [Nat.card_eq_fintype_card] using hdim_t
  let tfin : Finset (Fin m → ZMod 2) := (Set.toFinite t).toFinset
  have htfin_coe : (tfin : Set (Fin m → ZMod 2)) = t := Set.Finite.coe_toFinset _
  have htfin_card : tfin.card = m := by
    simpa [tfin, Nat.card_eq_fintype_card, Fintype.card_coe] using hcard_t
  have hchoose : ∀ u : Fin m → ZMod 2, ∃ i : Fin n, u ∈ t → col i = u := by
    intro u
    by_cases hu : u ∈ t
    · obtain ⟨i, hi⟩ := ht_sub hu
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0, hn_pos⟩, fun h => False.elim (hu h)⟩
  choose pre hpre using hchoose
  let S_piv : Finset (Fin n) := tfin.image pre
  have hS_piv_card : S_piv.card = m := by
    rw [Finset.card_image_of_injOn]
    · exact htfin_card
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := hpre u₁ ((Set.Finite.mem_toFinset _).mp hu₁)
      have h2 := hpre u₂ ((Set.Finite.mem_toFinset _).mp hu₂)
      rw [← h1, ← h2, heq]
  have hS_piv_span : Submodule.span (ZMod 2) (col '' (S_piv : Set (Fin n))) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hsp_t, Submodule.span_le]
    intro u hu
    exact Submodule.subset_span
      ⟨pre u, Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hu), hpre u hu⟩
  refine ⟨S_piv, hS_piv_card, fun z hz_ne hz_van => ?_⟩
  have hz_not_mem : z ∉ Submodule.span Bool (Set.range v) := by
    intro hz_mem
    rw [Submodule.mem_span_range_iff_exists_fun] at hz_mem
    obtain ⟨c, hc⟩ := hz_mem
    let cZ : Fin m → ZMod 2 := fun j => bitVal (ZMod 2) (c j)
    have hcZ_orth : ∀ u ∈ Submodule.span (ZMod 2) (col '' (S_piv : Set (Fin n))),
        u ⬝ᵥ cZ = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        have hzi := congrFun hc i
        rw [Finset.sum_apply, hz_van i hi] at hzi
        have hzi_val := congrArg (bitVal (ZMod 2)) hzi.symm
        rw [bitVal_sum'] at hzi_val
        have hsum_eq : (∑ x : Fin m, bitVal (ZMod 2) ((c x • v x) i)) = col i ⬝ᵥ cZ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          change bitVal (ZMod 2) (c x * v x i) = bitVal (ZMod 2) (v x i) * bitVal (ZMod 2) (c x)
          rw [hbit_mul, mul_comm]
        rw [hsum_eq] at hzi_val
        simpa [bitVal] using hzi_val.symm
      | zero => simp
      | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
      | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
    have hcZ0 : cZ = 0 := by
      funext j
      have he := hcZ_orth (Pi.single j 1) (hS_piv_span ▸ Submodule.mem_top)
      simpa using he
    have hc0 : c = 0 := by
      funext j
      have hj := congrFun hcZ0 j
      cases hcj : c j
      · rfl
      · simp [cZ, bitVal, hcj] at hj
    apply hz_ne
    rw [← hc]
    simp [hc0]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcz : ∑ j : Fin m, c j.castSucc • v j + c (Fin.last m) • z = 0 := by
    simpa [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hc
  have hlast : c (Fin.last m) = false := by
    by_contra htrue
    have hct : c (Fin.last m) = true := Bool.eq_true_of_not_eq_false htrue
    rw [hct, show (true : Bool) • z = z from one_smul Bool z] at hcz
    have hz_eq : z = ∑ j : Fin m, c j.castSucc • v j := by
      let s := ∑ j : Fin m, c j.castSucc • v j
      have hss : s + s = 0 := funext fun i => by
        cases h : s i <;> simp [Pi.add_apply, h, Bool.add_eq_xor] <;> rfl
      calc
        z = 0 + z := (zero_add z).symm
        _ = (s + s) + z := by rw [hss]
        _ = s + (s + z) := add_assoc s s z
        _ = s + 0 := by rw [hcz]
        _ = s := add_zero s
    exact hz_not_mem (hz_eq ▸ Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  rw [hlast, show (false : Bool) • z = 0 from zero_smul Bool z, add_zero] at hcz
  have hlin := Fintype.linearIndependent_iff.mp hli (fun j => c j.castSucc) hcz
  exact Fin.lastCases hlast hlin

/-! ### Step-by-Step Low-Weight Chevalley-Warning Construction (Theorem 3) -/

private lemma bind_restrict_totalDegree_le {n n' : ℕ} {S : Finset (Fin n)}
    (e : Fin n' ≃ {i : Fin n // i ∈ S}) (p : MvPolynomial (Fin n) (ZMod 2)) (c : ZMod 2) :
    (p.bind₁ (fun i => if h : i ∈ S then X (e.symm ⟨i, h⟩) else 0) - C c).totalDegree ≤
      p.totalDegree := by
  have h1 := totalDegree_linear_subst_le
    (fun i => if h : i ∈ S then (X (e.symm ⟨i, h⟩) : MvPolynomial (Fin n') (ZMod 2)) else 0)
    (fun i => by
      split_ifs with h
      · exact (MvPolynomial.totalDegree_X _).le
      · simp)
    p
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le h1 (by simp))

private lemma two_mul_ratio_mono {D D' N N' : ℝ} (hD0 : 0 < D) (hDD' : D ≤ D')
    (hN : N ≤ N') (hNpos : 1 < N / D') :
    2 * D / Real.logb 2 (N' / D) ≤ 2 * D' / Real.logb 2 (N / D') := by
  have hD'pos : 0 < D' := hD0.trans_le hDD'
  have hND' : D' < N := (one_lt_div hD'pos).mp hNpos
  have hN'D : N / D' ≤ N' / D := by
    calc
      N / D' ≤ N / D := div_le_div_of_nonneg_left (by linarith) hD0 hDD'
      _ ≤ N' / D := div_le_div_of_nonneg_right hN hD0.le
  have hlog1 : 0 < Real.logb 2 (N / D') := Real.logb_pos (by norm_num) hNpos
  have hlog2 : Real.logb 2 (N / D') ≤ Real.logb 2 (N' / D) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hN'D
  calc
    2 * D / Real.logb 2 (N' / D)
      ≤ 2 * D' / Real.logb 2 (N' / D) :=
        div_le_div_of_nonneg_right (by linarith) (hlog1.le.trans hlog2)
    _ ≤ 2 * D' / Real.logb 2 (N / D') :=
        div_le_div_of_nonneg_left (by positivity) hlog1 hlog2

private theorem theorem_3_core {n r d : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hr_ub : (r : ℝ) ≤ lbc * Real.logb 2 n)
    (hd_ub : (d : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n))
    (f : MvPolynomial (Fin n) (ZMod 2)) (hf : f.totalDegree ≤ r) :
    ∃ A : AffineSubspace Bool (BitString n),
      IsLocalSubspace d (lbDim n r d) A ∧
      ∃ c : Bool, ∀ x ∈ A, polyEval f x = c := by
  classical
  let L := Real.logb 2 n
  let K := lbDim n r d
  obtain ⟨h2_400, h2r_le_K, hK_le_n32, _hdegSum_ub, hdeg_lt_half, hlog_lb, hsum_ub⟩ :=
    lowerBound_step_bounds hd hr hr_ub hd_ub
  have hLpos : 0 < L := by
    have : lbc = 1 / 200 := rfl
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    rw [this] at hr_ub
    linarith
  have hn_ge_128 : 128 ≤ n := by
    have h4K : 4 ≤ K := by omega
    have h32K : K * 32 ≤ n := (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mp hK_le_n32
    exact le_trans (by omega : 128 ≤ K * 32) h32K
  clear h2_400
  let wStep (s : ℕ) : ℝ :=
    24 * (lbNonlinDegSum s r : ℝ) + 2 * (lbDegSum s r : ℝ) / ((r : ℝ) + L / (2 * r)) + 2
  have hwStep_nonneg (s : ℕ) : 0 ≤ wStep s := by
    dsimp only [wStep]
    have : 0 ≤ L := hLpos.le
    positivity
  have hbuild : ∀ m : ℕ, m ≤ K →
      ∃ v : Fin m → BitString n,
        LinearIndependent Bool v ∧
        (∀ i : Fin n, #{j : Fin m | v j i = true} ≤ d) ∧
        ((∑ j : Fin m, (hammingWeight (v j) : ℝ)) ≤ ∑ s ∈ Finset.range m, wStep s) ∧
        (∀ y : BitString m,
          evalZMod f (∑ j : Fin m, if y j then v j else 0) = evalZMod f 0) := by
    intro m hmK
    induction m with
    | zero =>
      refine ⟨Fin.elim0, linearIndependent_empty_type, fun i => by simp, by simp, fun y => by simp⟩
    | @succ m ih =>
      obtain ⟨v, hv_li, hv_loc, hv_wt, hv_const⟩ := ih (by omega)
      have hm_lt : m < K := by omega
      obtain ⟨S_piv, hS_piv_card, hS_piv_spec⟩ := exists_pivot_finset hv_li
      let Bad : Finset (Fin n) := Finset.univ.filter fun i => d ≤ #{j : Fin m | v j i = true}
      have hBad_card : #Bad ≤ n / 4 := by
        have hsum_ui : ∑ i ∈ Bad, d ≤ ∑ i : Fin n, #{j : Fin m | v j i = true} := by
          refine (Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => Nat.zero_le _
        have hswap :
            ∑ i : Fin n, #{j : Fin m | v j i = true} = ∑ j : Fin m, hammingWeight (v j) := by
          simp only [hammingWeight_eq_card, Finset.card_filter]
          exact Finset.sum_comm
        have hwt_real : ∑ j : Fin m, (hammingWeight (v j) : ℝ) ≤
            ∑ s ∈ Finset.range K, wStep s :=
          hv_wt.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_lt.le)
            fun s _ _ => hwStep_nonneg s)
        have hdn4 : (d : ℝ) * (#Bad : ℝ) ≤ (d : ℝ) * n / 4 := by
          have h1 : (d : ℝ) * (#Bad : ℝ) ≤ ∑ j : Fin m, (hammingWeight (v j) : ℝ) := by
            have hnat : #Bad * d ≤ ∑ j : Fin m, hammingWeight (v j) := by
              simpa [Finset.sum_const, smul_eq_mul, hswap] using hsum_ui
            have hR : (#Bad : ℝ) * d ≤ ((∑ j : Fin m, hammingWeight (v j) : ℕ) : ℝ) := by
              exact_mod_cast hnat
            rw [Nat.cast_sum] at hR
            linarith
          exact h1.trans (hwt_real.trans hsum_ub)
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
        have hBadR : (#Bad : ℝ) ≤ (n : ℝ) / 4 := by nlinarith
        have hBad4 : 4 * #Bad ≤ n := by exact_mod_cast (by linarith : 4 * (#Bad : ℝ) ≤ n)
        omega
      let Good : Finset (Fin n) := Finset.univ \ (Bad ∪ S_piv)
      have hGood_ge : n / 2 ≤ #Good := by
        have hcard_un : #(Bad ∪ S_piv) ≤ #Bad + #S_piv := Finset.card_union_le Bad S_piv
        have hcard_Good : n - #(Bad ∪ S_piv) ≤ #Good := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hm_n32 : m ≤ n / 32 := hm_lt.le.trans hK_le_n32
        omega
      have hGood_pos : 1 ≤ #Good := by omega
      let eG : Fin #Good ≃ Good := (Finset.equivFin Good).symm
      let ι := {T : Finset (Fin m) // #T ≤ r - 1}
      let F : ι → MvPolynomial (Fin #Good) (ZMod 2) := fun T =>
        (iterDiff v T.1 f).bind₁ (fun i => if h : i ∈ Good then X (eG.symm ⟨i, h⟩) else 0) -
          C (evalZMod (iterDiff v T.1 f) 0)
      have hF_0 : IsCommonSolution F 0 := by
        intro T
        dsimp only [F]
        rw [evalZMod_sub, evalZMod_C, evalZMod_eq_eval, eval_bind₁', evalZMod_eq_eval]
        have h0_eq : (fun i : Fin n => eval (fun _ : Fin #Good => bitVal (ZMod 2) false)
            (if h : i ∈ Good then X (eG.symm ⟨i, h⟩) else 0)) =
            (fun i : Fin n => bitVal (ZMod 2) ((0 : BitString n) i)) := by
          funext i
          split_ifs <;> simp [bitVal]
        have h0' : (fun x : Fin #Good => bitVal (ZMod 2) ((0 : BitString #Good) x)) =
            fun _ => bitVal (ZMod 2) false := rfl
        rw [h0', h0_eq, sub_self]
      have hF_degT : ∀ T : ι, (F T).totalDegree ≤ r - #T.1 := by
        intro T
        have h1 : (F T).totalDegree ≤ (iterDiff v T.1 f).totalDegree :=
          bind_restrict_totalDegree_le eG _ _
        have h2 : (iterDiff v T.1 f).totalDegree ≤ f.totalDegree - #T.1 :=
          (totalDegree_iterDiff_le v T.1 f).1
        omega
      have hcard_sub (t : ℕ) :
          #{T : Finset (Fin m) | #T = t} = Nat.choose m t := by
        have h : (Finset.univ.filter fun T : Finset (Fin m) => #T = t) =
            Finset.powersetCard t Finset.univ := by
          ext T
          simp [Finset.mem_powersetCard]
        rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hsum_deg_le : cumulativeDegree F ≤ lbDegSum m r := by
        rw [cumulativeDegree_eq_sum]
        have h1 : ∑ T : ι, (F T).totalDegree ≤ ∑ T : ι, (r - #T.1) :=
          Finset.sum_le_sum fun T _ => hF_degT T
        have hfib : ∑ T : ι, (r - #T.1) =
            ∑ t ∈ Finset.range r, ∑ T : Finset (Fin m) with #T = t, (r - #T) := by
          calc
            ∑ T : ι, (r - #T.1) = ∑ T : Finset (Fin m) with #T ≤ r - 1, (r - #T) := by
              refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
              · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro T hT; exact ⟨⟨T, (Finset.mem_filter.mp hT).2⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            _ = ∑ t ∈ Finset.range r, ∑ T : Finset (Fin m) with #T = t, (r - #T) := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range r)]
              · refine Finset.sum_congr rfl fun t ht => ?_
                rw [Finset.filter_filter]
                congr 1; ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have htr : t < r := Finset.mem_range.mp ht
                exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
              · intro T hT
                have := (Finset.mem_filter.mp hT).2
                exact Finset.mem_range.mpr (by omega)
        refine h1.trans (hfib.trans_le ?_)
        rw [lbDegSum_eq]
        refine Finset.sum_le_sum fun t _ => ?_
        have hconst : ∑ T : Finset (Fin m) with #T = t, (r - #T) =
            ∑ _ ∈ (Finset.univ.filter fun T : Finset (Fin m) => #T = t), (r - t) :=
          Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
        rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, hcard_sub t]
      have hsum_nonlin_le : nonlinearDegree F ≤ lbNonlinDegSum m r := by
        rw [nonlinearDegree_eq_sum]
        have hlt_sub : (Finset.univ.filter fun T : ι => 1 < (F T).totalDegree) ⊆
            Finset.univ.filter fun T : ι => #T.1 < r - 1 := by
          intro T hT
          have h1 := (Finset.mem_filter.mp hT).2
          have h2 := hF_degT T
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have h1' :
            ∑ T ∈ Finset.univ.filter (fun T : ι => 1 < (F T).totalDegree), (F T).totalDegree ≤
              ∑ T ∈ Finset.univ.filter (fun T : ι => #T.1 < r - 1), (r - #T.1) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hlt_sub fun _ _ _ => Nat.zero_le _).trans ?_
          exact Finset.sum_le_sum fun T _ => hF_degT T
        have hfib : ∑ T ∈ Finset.univ.filter (fun T : ι => #T.1 < r - 1), (r - #T.1) =
            ∑ t ∈ Finset.range (r - 1), ∑ T : Finset (Fin m) with #T = t, (r - #T) := by
          calc
            ∑ T ∈ Finset.univ.filter (fun T : ι => #T.1 < r - 1), (r - #T.1) =
                ∑ T : Finset (Fin m) with #T < r - 1, (r - #T) := by
              refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
              · intro T hT
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro T hT
                have hlt := (Finset.mem_filter.mp hT).2
                exact ⟨⟨T, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
              · intro _ _; rfl
            _ = ∑ t ∈ Finset.range (r - 1), ∑ T : Finset (Fin m) with #T = t, (r - #T) := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (r - 1))]
              · refine Finset.sum_congr rfl fun t ht => ?_
                rw [Finset.filter_filter]
                congr 1; ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have htr : t < r - 1 := Finset.mem_range.mp ht
                exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
              · intro T hT; exact Finset.mem_range.mpr (Finset.mem_filter.mp hT).2
        refine h1'.trans (hfib.trans_le ?_)
        rw [lbNonlinDegSum_eq]
        refine Finset.sum_le_sum fun t _ => ?_
        have hconst : ∑ T : Finset (Fin m) with #T = t, (r - #T) =
            ∑ _ ∈ (Finset.univ.filter fun T : Finset (Fin m) => #T = t), (r - t) :=
          Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
        rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, hcard_sub t]
      have hdeg_lt_Good : cumulativeDegree F < #Good :=
        hsum_deg_le.trans_lt ((hdeg_lt_half m hm_lt).trans_le hGood_ge)
      obtain ⟨z_sub, hz_sub_ne, hz_sub_sol, hz_sub_wt_step⟩ :
          ∃ z_sub : BitString #Good, z_sub ≠ 0 ∧ IsCommonSolution F z_sub ∧
            (hammingWeight z_sub : ℝ) ≤ wStep m := by
        by_cases hD0 : cumulativeDegree F = 0
        · refine ⟨fun j => j == ⟨0, hGood_pos⟩, ?_, fun T => ?_, ?_⟩
          · intro hz0
            have := congrFun hz0 ⟨0, hGood_pos⟩
            simp at this
          · have hFT0 : (F T).totalDegree = 0 := by
              have hle := Finset.single_le_sum (f := fun U => (F U).totalDegree)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ T)
              rw [cumulativeDegree_eq_sum] at hD0
              omega
            have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hFT0
            have hc0 : (F T).coeff 0 = 0 := by
              have := hF_0 T
              rwa [evalZMod_eq_eval, hc, MvPolynomial.eval_C] at this
            rw [evalZMod_eq_eval, hc, MvPolynomial.eval_C, hc0]
          · have hfilt :
                (Finset.univ.filter fun j : Fin #Good =>
                  (j == ⟨0, hGood_pos⟩) = true) = {⟨0, hGood_pos⟩} := by
              ext j
              rw [Finset.mem_filter, Finset.mem_singleton, and_iff_right (Finset.mem_univ _),
                beq_iff_eq]
            have hw1 : hammingWeight (fun j : Fin #Good => j == ⟨0, hGood_pos⟩) = 1 := by
              rw [hammingWeight_eq_card, hfilt, Finset.card_singleton]
            rw [hw1, Nat.cast_one]
            dsimp only [wStep]
            have hL0 : 0 ≤ L := hLpos.le
            have hden_pos : 0 < (r : ℝ) + L / (2 * r) := by positivity
            have hterm2_nn : 0 ≤ 2 * (lbDegSum m r : ℝ) / ((r : ℝ) + L / (2 * r)) := by
              positivity
            linarith [show (0 : ℝ) ≤ 24 * (lbNonlinDegSum m r : ℝ) by positivity]
        · have hD1 : 1 ≤ cumulativeDegree F := Nat.one_le_iff_ne_zero.mpr hD0
          obtain ⟨z_sub, hz_sub_ne, hz_sub_sol, hz_sub_wt⟩ :=
            theorem_4_repaired hGood_pos F hF_0 hdeg_lt_Good hD1
          refine ⟨z_sub, hz_sub_ne, hz_sub_sol, hz_sub_wt.trans ?_⟩
          dsimp only [wStep]
          have hnonlinR : (nonlinearDegree F : ℝ) ≤ lbNonlinDegSum m r := by
            exact_mod_cast hsum_nonlin_le
          have hdegR : (cumulativeDegree F : ℝ) ≤ lbDegSum m r := by exact_mod_cast hsum_deg_le
          have hterm2 : 2 * (cumulativeDegree F : ℝ) /
              Real.logb 2 ((#Good : ℝ) / cumulativeDegree F) ≤
              2 * (lbDegSum m r : ℝ) / ((r : ℝ) + L / (2 * r)) := by
            have hlog_pos_ref : 0 < (r : ℝ) + L / (2 * r) := by positivity
            have hD_pos : (0 : ℝ) < cumulativeDegree F := by exact_mod_cast hD1
            have hD'_pos : (0 : ℝ) < lbDegSum m r := by
              have : 0 < lbDegSum m r := Nat.pos_of_ne_zero fun h =>
                hD0 (Nat.eq_zero_of_le_zero (h ▸ hsum_deg_le))
              exact_mod_cast this
            have hn2_le_G : ((n / 2 : ℕ) : ℝ) ≤ #Good := by exact_mod_cast hGood_ge
            have hNpos : 1 < ((n / 2 : ℕ) : ℝ) / lbDegSum m r :=
              (one_lt_div hD'_pos).mpr (by exact_mod_cast hdeg_lt_half m hm_lt)
            have hratio_mono := two_mul_ratio_mono hD_pos hdegR hn2_le_G hNpos
            refine hratio_mono.trans ?_
            have hlog_step := hlog_lb m hm_lt
            exact div_le_div_of_nonneg_left (by positivity) hlog_pos_ref hlog_step
          linarith
      let z : BitString n := fun i => if h : i ∈ Good then z_sub (eG.symm ⟨i, h⟩) else false
      have hz_ne : z ≠ 0 := by
        intro hz0
        apply hz_sub_ne
        funext a
        have := congrFun hz0 (eG a).1
        simp only [z, (eG a).2, ↓reduceDIte, Equiv.symm_apply_apply, Subtype.coe_eta,
          Pi.zero_apply] at this
        exact this
      have hz_piv : ∀ i ∈ S_piv, z i = false := by
        intro i hi
        have hni : i ∉ Good := by
          intro hg
          exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_union_right _ hi)
        simp [z, hni]
      have hz_bad : ∀ i ∈ Bad, z i = false := by
        intro i hi
        have hni : i ∉ Good := by
          intro hg
          exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_union_left _ hi)
        simp [z, hni]
      have hz_wt_eq : hammingWeight z = hammingWeight z_sub := by
        simp only [hammingWeight_eq_card]
        refine Finset.card_bij (fun i hi => eG.symm ⟨i, by
          by_contra hni
          have hzt := (Finset.mem_filter.mp hi).2
          simp [z, hni] at hzt⟩) ?_ ?_ ?_
        · intro i hi
          have hzt := (Finset.mem_filter.mp hi).2
          have hiG : i ∈ Good := by by_contra hni; simp [z, hni] at hzt
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa [z, hiG] using hzt
        · intro i₁ hi₁ i₂ hi₂ heq
          exact congrArg Subtype.val (eG.symm.injective heq)
        · intro a ha
          have ha_t := (Finset.mem_filter.mp ha).2
          refine ⟨(eG a).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simpa [z, (eG a).2] using ha_t
          · simp
      have hz_wt_ub : (hammingWeight z : ℝ) ≤ wStep m := by
        rw [hz_wt_eq]
        exact hz_sub_wt_step
      have hz_diff : ∀ T : Finset (Fin m), #T ≤ f.totalDegree - 1 →
          evalZMod (iterDiff v T f) (0 + z) = evalZMod (iterDiff v T f) 0 := by
        intro T hT
        have hT' : #T ≤ r - 1 := hT.trans (Nat.sub_le_sub_right hf 1)
        have hsol := hz_sub_sol ⟨T, hT'⟩
        rw [zero_add]
        have heq_sub : evalZMod (F ⟨T, hT'⟩) z_sub =
            evalZMod (iterDiff v T f) z - evalZMod (iterDiff v T f) 0 := by
          dsimp only [F]
          rw [evalZMod_sub, evalZMod_C]
          refine congrArg (· - evalZMod (iterDiff v T f) 0) ?_
          rw [evalZMod_eq_eval, eval_bind₁', evalZMod_eq_eval]
          refine congrArg (fun fn => MvPolynomial.eval fn (iterDiff v T f)) ?_
          funext i
          by_cases hi : i ∈ Good
          · simp [z, hi]
          · simp [z, hi, bitVal]
        rw [heq_sub, sub_eq_zero] at hsol
        exact hsol
      have hv_snoc_const := linBind_sub_eval_zero_of_iterDiff v 0 z f hz_diff
      refine ⟨(Fin.snoc v z : Fin (m + 1) → BitString n), hS_piv_spec z hz_ne hz_piv, ?_, ?_, ?_⟩
      · intro i
        have hsplit : #{j : Fin (m + 1) | (Fin.snoc v z : Fin (m + 1) → BitString n) j i = true} =
            #{j : Fin m | v j i = true} + (if z i = true then 1 else 0) := by
          have heq_filter :
              (Finset.univ.filter fun j : Fin (m + 1) =>
                (Fin.snoc v z : Fin (m + 1) → BitString n) j i = true).card =
              ((Finset.univ.filter fun j : Fin m => v j i = true).image Fin.castSucc ∪
                (if z i = true then {Fin.last m} else ∅)).card := by
            congr 1
            ext j
            refine Fin.lastCases ?_ ?_ j
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last,
                Finset.mem_union, Finset.mem_image, Fin.castSucc_ne_last, and_false, exists_false,
                false_or]
              split_ifs with hzi
              · simp [hzi]
              · simp [hzi]
            · intro k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc,
                Finset.mem_union, Finset.mem_image, Fin.castSucc_inj, exists_eq_right]
              split_ifs with hzi
              · simp [Fin.castSucc_ne_last k]
              · simp
          rw [heq_filter, Finset.card_union_of_disjoint,
            Finset.card_image_of_injective _ (Fin.castSucc_injective m)]
          · split_ifs <;> simp
          · rw [Finset.disjoint_left]
            intro a ha1 ha2
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha1
            split_ifs at ha2 with hzi
            · exact Fin.castSucc_ne_last k (Finset.mem_singleton.mp ha2)
            · simp at ha2
        rw [hsplit]
        by_cases hzi : z i = true
        · have hnot_bad : i ∉ Bad := fun hbad => by
            have := hz_bad i hbad
            rw [hzi] at this
            cases this
          have hlt_d : #{j : Fin m | v j i = true} < d := by
            by_contra hge
            exact hnot_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩)
          simp only [hzi, ↓reduceIte]
          omega
        · simp only [hzi]
          exact hv_loc i
      · have hsum_snoc : ∑ j : Fin (m + 1),
            (hammingWeight ((Fin.snoc v z : Fin (m + 1) → BitString n) j) : ℝ) =
            (∑ j : Fin m, (hammingWeight (v j) : ℝ)) + hammingWeight z := by
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hsum_snoc, Finset.sum_range_succ]
        exact add_le_add hv_wt hz_wt_ub
      · intro y
        let y' : BitString m := fun j => y j.castSucc
        have hsum_y : ∑ j : Fin (m + 1),
            (if y j then (Fin.snoc v z : Fin (m + 1) → BitString n) j else 0) =
            (∑ j : Fin m, if y' j then v j else 0) + if y (Fin.last m) then z else 0 := by
          rw [Fin.sum_univ_castSucc]
          simp [y', Fin.snoc_castSucc, Fin.snoc_last]
        rw [hsum_y]
        cases hyl : y (Fin.last m)
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          exact hv_const y'
        · simp only [↓reduceIte]
          rw [add_comm _ z, ← zero_add z]
          exact (hv_snoc_const y').trans (by simpa only [zero_add] using hv_const y')
  obtain ⟨v, hv_li, hv_loc, _, hv_const⟩ := hbuild K le_rfl
  let A : AffineSubspace Bool (BitString n) :=
    AffineSubspace.mk' 0 (Submodule.span Bool (Set.range v))
  have hA_ne : (A : Set (BitString n)).Nonempty := ⟨0, AffineSubspace.self_mem_mk' 0 _⟩
  refine ⟨A, ⟨hA_ne, v, hv_li, ?_, hv_loc⟩, polyEval f 0, fun x hx => ?_⟩
  · simp [A]
  · have hxdir : x ∈ Submodule.span Bool (Set.range v) := by
      simpa [A, AffineSubspace.mem_mk', vsub_eq_sub] using hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hxdir
    obtain ⟨c, rfl⟩ := hxdir
    have heq : (∑ j : Fin K, c j • v j) = ∑ j : Fin K, if c j then v j else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      cases c j
      · funext i; rfl
      · funext i; rfl
    rw [heq]
    have hev := hv_const c
    simp only [polyEval_eq_decide, hev]

/-- **Theorem 3 (Main, Repaired for `1 ≤ d`, `2 ≤ r`)**: Any polynomial
`f : MvPolynomial (Fin n) (ZMod 2)` of degree `≤ r` with `1 ≤ d`, `2 ≤ r`, `r ≤ lbc * log₂ n`,
and `d ≤ 2 ^ √(log₂ n)` is constant on a `d`-local affine subspace `A` of dimension
`k ≥ lbC * r * (d * n * log₂ n)^(1/r)`. See `theorem_3_counterexample_r_eq_one` for the `r = 1`
impossibility witness. -/
theorem theorem_3_main {n r d : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hr_ub : (r : ℝ) ≤ lbc * Real.logb 2 n)
    (hd_ub : (d : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n))
    (f : MvPolynomial (Fin n) (ZMod 2)) (hf : f.totalDegree ≤ r) :
    ∃ (k : ℕ) (A : AffineSubspace Bool (BitString n)),
      IsLocalSubspace d k A ∧
      (lbC * (r : ℝ) * ((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ k) ∧
      ∃ c : Bool, ∀ x ∈ A, polyEval f x = c := by
  obtain ⟨A, hA_loc, c, hc⟩ := theorem_3_core hd hr hr_ub hd_ub f hf
  exact ⟨lbDim n r d, A, hA_loc, Nat.le_ceil _, c, hc⟩

/-- **Theorem 1.2 (Repaired for `1 ≤ d`, `2 ≤ r`)**: Every polynomial of degree `≤ r`
(`1 ≤ d`, `2 ≤ r`, `r ≤ lbc * log₂ n`, `d ≤ 2 ^ √(log₂ n)`) is constant on the support of a
`d`-local source `X` with min-entropy `k ≥ lbC * r * (d * n * log₂ n)^(1/r)`. -/
theorem theorem_1_2_repaired {n r d : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hr_ub : (r : ℝ) ≤ lbc * Real.logb 2 n)
    (hd_ub : (d : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n))
    (f : MvPolynomial (Fin n) (ZMod 2)) (hf : f.totalDegree ≤ r) :
    ∃ (X : PMF (BitString n)),
      IsLocalSource d X ∧
      lbC * (r : ℝ) * ((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ minEntropy X ∧
      ∃ c : Bool, ∀ x ∈ X.support, polyEval f x = c := by
  obtain ⟨k, A, hA_loc, hk_lb, c, hc⟩ := theorem_3_main hd hr hr_ub hd_ub f hf
  have hAne := hA_loc.1
  let X := uniformAffine A hAne
  have hX_locAff : IsLocalAffineSource d k X := ⟨A, hAne, hA_loc, rfl⟩
  have hX_loc : IsLocalSource d X := isLocalSource_of_isLocalAffineSource hX_locAff
  have hX_ent : minEntropy X = k := by
    rw [minEntropy_uniformAffine, hA_loc.finrank_eq]
  refine ⟨X, hX_loc, hX_ent ▸ hk_lb, c, fun x hx => ?_⟩
  rw [mem_support_uniformAffine_iff] at hx
  exact hc x hx

/-! ### Counterexamples for `r = 1` in Theorem 3 and Theorem 1.2 -/

/-- **Counterexample for `r = 1` in Theorem 3 and Theorem 1.2**: For any constants `C, c > 0`,
there exist `n, r = 1, d = 2` satisfying `r ≤ c log₂ n` and `d ≤ 2 ^ √(log₂ n)` such that NO
source on `BitString n` can even have min-entropy (or subspace dimension)
`≥ C * r * (d * n * log₂ n)^(1/r) = 2 * C * n * log₂ n > n`. -/
theorem theorem_3_counterexample_r_eq_one (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ n r d : ℕ, r = 1 ∧ (r : ℝ) ≤ c * Real.logb 2 n ∧
      (d : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) ∧
      ∀ (k : ℕ) (A : AffineSubspace Bool (BitString n)),
        IsLocalSubspace d k A →
        ¬(C * (r : ℝ) * ((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ k) := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (1 / c) (max 1 (1 / (2 * C))))
  let M : ℕ := M₀ + 1
  have hM_ge1 : 1 ≤ M := by omega
  have hM₀_le : (M₀ : ℝ) ≤ M := by exact_mod_cast (by omega : M₀ ≤ M)
  have hM_gt_c : 1 < c * (M : ℝ) := by
    have h1 : 1 / c < (M : ℝ) := (le_max_left _ _).trans_lt (hM₀.trans_le hM₀_le)
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp h1
  have hM_gt_C : 1 < 2 * C * (M : ℝ) := by
    have h2 : 1 / (2 * C) < (M : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hM₀.trans_le hM₀_le)
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < 2 * C)).mp h2
  let n : ℕ := 2 ^ M
  have hlog : Real.logb 2 n = M := by
    rw [show (n : ℝ) = (2 : ℝ) ^ M by norm_cast, Real.logb_pow]
    simp [Real.logb_self_eq_one]
  refine ⟨n, 1, 2, rfl, ?_, ?_, fun k A hA hle => ?_⟩
  · rw [Nat.cast_one, hlog]
    exact hM_gt_c.le
  · rw [Nat.cast_ofNat, hlog]
    have hsqrt : (1 : ℝ) ≤ Real.sqrt M := by
      rw [show (1 : ℝ) = Real.sqrt (1 : ℝ) by norm_num]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hM_ge1)
    conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt
  · rw [Nat.cast_one, div_one, Real.rpow_one, Nat.cast_ofNat, hlog] at hle
    have hk_le_n : k ≤ n := by
      have h1 : finrank Bool A.direction ≤ finrank Bool (BitString n) := Submodule.finrank_le _
      rw [hA.finrank_eq, Module.finrank_pi_fintype, finrank_self, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
      exact h1
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk_le_n
    have hn_pos : (0 : ℝ) < n := by positivity
    have h1 : (n : ℝ) < 2 * C * (n : ℝ) * (M : ℝ) := by nlinarith
    linarith

/-- **Counterexample for `r = 1` in Theorem 1.2**: No distribution on `BitString n` has
min-entropy `≥ C * 1 * (2 * n * log₂ n)^1` once `2 * C * log₂ n > 1`. -/
theorem theorem_1_2_counterexample_r_eq_one (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ n r d : ℕ, r = 1 ∧ (r : ℝ) ≤ c * Real.logb 2 n ∧
      (d : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) ∧
      ∀ X : PMF (BitString n),
        ¬(C * (r : ℝ) * ((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / r) ≤ minEntropy X) := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (1 / c) (max 1 (1 / (2 * C))))
  let M : ℕ := M₀ + 1
  have hM_ge1 : 1 ≤ M := by omega
  have hM₀_le : (M₀ : ℝ) ≤ M := by exact_mod_cast (by omega : M₀ ≤ M)
  have hM_gt_c : 1 < c * (M : ℝ) := by
    have h1 : 1 / c < (M : ℝ) := (le_max_left _ _).trans_lt (hM₀.trans_le hM₀_le)
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp h1
  have hM_gt_C : 1 < 2 * C * (M : ℝ) := by
    have h2 : 1 / (2 * C) < (M : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hM₀.trans_le hM₀_le)
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < 2 * C)).mp h2
  let n : ℕ := 2 ^ M
  have hlog : Real.logb 2 n = M := by
    rw [show (n : ℝ) = (2 : ℝ) ^ M by norm_cast, Real.logb_pow]
    simp [Real.logb_self_eq_one]
  refine ⟨n, 1, 2, rfl, ?_, ?_, fun X hle => ?_⟩
  · rw [Nat.cast_one, hlog]
    exact hM_gt_c.le
  · rw [Nat.cast_ofNat, hlog]
    have hsqrt : (1 : ℝ) ≤ Real.sqrt M := by
      rw [show (1 : ℝ) = Real.sqrt (1 : ℝ) by norm_num]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hM_ge1)
    conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt
  · rw [Nat.cast_one, div_one, Real.rpow_one, Nat.cast_ofNat, hlog] at hle
    have hX_le : minEntropy X ≤ n := by
      have hcard := minEntropy_le_logb_card (p := X)
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        Real.logb_pow, Real.logb_self_eq_one] using hcard
    have hn_pos : (0 : ℝ) < n := by positivity
    have h1 : (n : ℝ) < 2 * C * (n : ℝ) * (M : ℝ) := by nlinarith
    linarith

end Papers.lipics_icalp_2022_10
