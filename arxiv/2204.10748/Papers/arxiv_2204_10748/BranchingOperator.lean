/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2204_10748.Defs

import Mathlib.Algebra.Polynomial.Roots

/-!
# Limiting Branching Operator $\mathcal{M}_0$, Orthogonal Polynomials, and Eigenvectors

This module formalizes the operator construction and eigenvector analysis for the limiting
branching operator $\mathcal{M}_0$ from Section 3.1 (`\label{le-M0}`) and Section 6
(`\label{q}`, `\label{fatigue}`, and the recursive eigenvector construction in `\label{specdeux}`)
of Chazottes–Collet–Méléard (arXiv:2204.10748).

## Main declarations

* `Papers.«arxiv-2204.10748».BirthDeathRates.formalM0`, `opM0Core`, `opM0`: formal difference
  operator, $c_{00}$ symmetric core, and closure.
* `Papers.«arxiv-2204.10748».BirthDeathRates.weightQ`, `orthoPolyM0`: weight $q$ and monic
  orthogonal polynomials $P_m$.
* `Papers.«arxiv-2204.10748».BirthDeathRates.eigenvectorM0`, `normEigenvectorM0`,
  `exists_norm_normEigenvectorM0_le`, `opM0_eigenvectorM0`, `opM0_normEigenvectorM0`:
  exponentially decaying eigenvectors of `opM0`.

## Source correspondence

* `\label{le-M0}`: `BirthDeathRates.formalM0`, `BirthDeathRates.opM0Core`, `BirthDeathRates.opM0`.
* `\label{q}`: `BirthDeathRates.weightQ`.
* `\label{fatigue}`: `BirthDeathRates.orthoPolyM0`, `BirthDeathRates.eigenvectorM0`,
  `BirthDeathRates.normEigenvectorM0`.
* `\label{specdeux}` (symmetry, semiboundedness, closability, and eigenvector recursion):
  `BirthDeathRates.opM0Core_isFormalAdjoint`, `BirthDeathRates.neg_opM0Core_hasLowerBound`,
  `BirthDeathRates.opM0Core_isClosable`, `BirthDeathRates.opM0_eigenvectorM0`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2204_10748

/-! ### Private `ℕ+`, decay, and sequence helpers -/

section Helpers

private lemma pnat_one_lt_add_one (k : ℕ+) : (1 : ℕ+) < k + 1 := Nat.lt_add_of_pos_left k.pos

private lemma pnat_sub_one_val {n : ℕ+} (hn : (1 : ℕ+) < n) :
    ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by rw [PNat.sub_coe]; simp [hn]

private lemma pnat_add_one_sub_one (k : ℕ+) : k + 1 - 1 = k :=
  PNat.eq (by rw [pnat_sub_one_val (pnat_one_lt_add_one k)]; change (k : ℕ) + 1 - 1 = _; omega)

private lemma pnat_sub_one_add_one {n : ℕ+} (hn : (1 : ℕ+) < n) : n - 1 + 1 = n :=
  PNat.eq (by
    change ((n - 1 : ℕ+) : ℕ) + 1 = (n : ℕ)
    rw [pnat_sub_one_val hn]; have : 1 < (n : ℕ) := hn; omega)

private lemma pnat_add_one_coe_real (n : ℕ+) : (((n + 1 : ℕ+) : ℕ) : ℝ) = (n : ℝ) + 1 := by
  push_cast; rfl

private lemma pnat_sub_one_coe_real {n : ℕ+} (hn : (1 : ℕ+) < n) :
    (((n - 1 : ℕ+) : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [pnat_sub_one_val hn, Nat.cast_sub n.pos, Nat.cast_one]

private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun n := (n : ℕ) - 1
  left_inv k := by simp
  right_inv n := PNat.eq (by change (n : ℕ) - 1 + 1 = (n : ℕ); have := n.pos; omega)

private lemma summable_pnat_iff {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {f : ℕ+ → E} :
    Summable f ↔ Summable (fun k : ℕ ↦ f (natEquivPNat k)) :=
  (natEquivPNat.summable_iff (f := f)).symm

private lemma summable_of_finite_support {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ+ → E} (hf : (Function.support f).Finite) : Summable f :=
  summable_of_ne_finset_zero (s := hf.toFinset) fun _ hn ↦ by
    by_contra hne; exact hn (hf.mem_toFinset.mpr hne)

private lemma tsum_pnat_shift_eq {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [T2Space E]
    (f g : ℕ+ → E) (hg : Summable g) (h : ∀ n : ℕ+, (1 : ℕ+) < n → f n = g (n - 1)) :
    (∑' n : ℕ+, if (1 : ℕ+) < n then f n else 0) = ∑' k : ℕ+, g k := by
  have hinj : Function.Injective (fun k : ℕ+ ↦ k + 1) := fun a b hab ↦
    PNat.eq (by have h' : (a : ℕ) + 1 = (b : ℕ) + 1 := congrArg PNat.val hab; omega)
  have hcomp : ((fun n : ℕ+ ↦ if (1 : ℕ+) < n then g (n - 1) else 0) ∘ (· + 1)) = g :=
    funext fun k ↦ by simp [pnat_one_lt_add_one k, pnat_add_one_sub_one k]
  have hzero : ∀ n ∉ Set.range (fun k : ℕ+ ↦ k + 1),
      (if (1 : ℕ+) < n then g (n - 1) else 0) = 0 := fun n hn ↦ by
    simp [show ¬ (1 : ℕ+) < n from fun hlt ↦ hn ⟨n - 1, pnat_sub_one_add_one hlt⟩]
  have hts : (∑' n : ℕ+, if (1 : ℕ+) < n then g (n - 1) else 0) = ∑' k : ℕ+, g k :=
    ((hinj.hasSum_iff hzero).mp (hcomp.symm ▸ hg.hasSum)).tsum_eq
  exact (tsum_congr fun n ↦ by by_cases hn : (1 : ℕ+) < n <;> simp [hn, h]).trans hts

private lemma exists_pow_mul_pow_le {s ρ : ℝ} (hs : 0 < s) (hsρ : s < ρ) :
    ∀ k : ℕ, ∃ C > 0, ∀ n : ℕ, (n : ℝ) ^ k * s ^ n ≤ C * ρ ^ n
  | 0 => ⟨1, one_pos, fun n ↦ by simpa using pow_le_pow_left₀ hs.le hsρ.le n⟩
  | k + 1 => by
      let m : ℝ := (s + ρ) / 2
      have hsm : s < m := by dsimp [m]; linarith
      have hmρ : m < ρ := by dsimp [m]; linarith
      have hm0 : 0 < m := hs.trans hsm
      obtain ⟨C₁, hC₁, h1⟩ := exists_pow_mul_pow_le hs hsm k
      let ε : ℝ := ρ / m - 1
      have hε : 0 < ε := sub_pos.mpr ((one_lt_div hm0).mpr hmρ)
      refine ⟨C₁ * ε⁻¹, mul_pos hC₁ (inv_pos.mpr hε), fun n ↦ ?_⟩
      have hbern : (n : ℝ) * m ^ n ≤ ε⁻¹ * ρ ^ n := by
        have hpow : 1 + (n : ℝ) * ε ≤ (ρ / m) ^ n := by
          simpa only [show 1 + ε = ρ / m by dsimp [ε]; ring] using
            one_add_mul_le_pow (by linarith : -2 ≤ ε) n
        rw [div_pow] at hpow
        have hmul : (n : ℝ) * ε * m ^ n ≤ ρ ^ n := (le_div_iff₀ (pow_pos hm0 n)).mp (by linarith)
        calc (n : ℝ) * m ^ n = ε⁻¹ * ((n : ℝ) * ε * m ^ n) := by field_simp [hε.ne']
          _ ≤ ε⁻¹ * ρ ^ n := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hε.le)
      have hstep := mul_le_mul_of_nonneg_left (h1 n) (Nat.cast_nonneg n)
      have hstep2 := mul_le_mul_of_nonneg_left hbern hC₁.le
      rw [pow_succ']; linarith

private lemma exists_abs_eval_mul_pow_le (P : ℝ[X]) {s ρ : ℝ} (hs : 0 < s) (hsρ : s < ρ) :
    ∃ C > 0, ∀ n : ℕ+, |P.eval (n : ℝ)| * s ^ (n : ℕ) ≤ C * ρ ^ (n : ℕ) := by
  let M : ℝ := (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
  obtain ⟨C₀, hC₀, hpow⟩ := exists_pow_mul_pow_le hs hsρ P.natDegree
  refine ⟨M * C₀, mul_pos hM hC₀, fun n ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have heval : |P.eval (n : ℝ)| ≤ M * (n : ℝ) ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun j ↦
        |P.coeff j| * (n : ℝ) ^ P.natDegree) fun j hj ↦ ?_).trans ?_
    · rw [abs_mul, abs_of_nonneg (a := (n : ℝ) ^ j) (pow_nonneg (Nat.cast_nonneg _) j)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hn1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (abs_nonneg _)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (pow_nonneg (Nat.cast_nonneg _) _)
  have h1 := mul_le_mul_of_nonneg_right heval (pow_nonneg hs.le (n : ℕ))
  have h2 := mul_le_mul_of_nonneg_left (hpow n) hM.le
  linarith

private lemma rpow_div_two_eq_sqrt_pow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    r ^ ((n : ℝ) / 2) = Real.sqrt r ^ n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]; ring_nf

private lemma rpow_div_four_eq_pow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    r ^ ((n : ℝ) / 4) = (r ^ (1 / 4 : ℝ)) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]; ring_nf

private lemma memℓp_of_finite_support {f : ℕ+ → ℂ} (hf : (Function.support f).Finite) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  exact summable_of_finite_support (hf.subset fun _ hn h0 ↦ hn (by simp [h0]))

private def finSuppSubmodule : Submodule ℂ l2Seq where
  carrier := {u : l2Seq | (Function.support (u : ℕ+ → ℂ)).Finite}
  zero_mem' := Set.finite_empty.subset fun _ h ↦ h (by simp)
  add_mem' {u v} hu hv := (hu.union hv).subset fun n hn ↦ by
    simp only [Function.mem_support, lp.coeFn_add, Pi.add_apply, Set.mem_union] at hn ⊢
    by_contra! h; exact hn (by rw [h.1, h.2, add_zero])
  smul_mem' c {u} hu := hu.subset fun n hn ↦ by
    simp only [Function.mem_support, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hn ⊢
    exact right_ne_zero_of_mul hn

private lemma single_mem_finSupp (n : ℕ+) (a : ℂ) :
    lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n a ∈ finSuppSubmodule :=
  (Set.finite_singleton n).subset fun _ hm ↦ by
    simp only [Function.mem_support, lp.single_apply, Set.mem_singleton_iff] at hm ⊢
    by_contra hne; exact hm (by simp [hne])

private lemma dense_finSuppSubmodule : Dense (finSuppSubmodule : Set l2Seq) := fun u ↦
  mem_closure_of_tendsto (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) u)
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun n _ ↦ single_mem_finSupp n (u n))

private def truncSeq (N : ℕ) (u : l2Seq) : l2Seq :=
  ∑ k ∈ Finset.range N, lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 (natEquivPNat k) (u (natEquivPNat k))

private lemma truncSeq_apply (N : ℕ) (u : l2Seq) (n : ℕ+) :
    truncSeq N u n = if (n : ℕ) ≤ N then u n else 0 := by
  classical
  have hsum : ∀ (s : Finset ℕ), (∑ k ∈ s,
      lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 (natEquivPNat k) (u (natEquivPNat k))) n =
      ∑ k ∈ s, (lp.single (E := fun _ : ℕ+ ↦ ℂ) 2
        (natEquivPNat k) (u (natEquivPNat k)) : ℕ+ → ℂ) n :=
    fun s ↦ Finset.induction_on s (by simp) fun a s ha ih ↦ by
      rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]
  have hne : ∀ k : ℕ, (n : ℕ) ≠ k + 1 → n ≠ natEquivPNat k := fun _ hk h ↦ hk (congrArg PNat.val h)
  rw [truncSeq, hsum]
  by_cases hn : (n : ℕ) ≤ N
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single ((n : ℕ) - 1)]
    · have hinv : natEquivPNat ((n : ℕ) - 1) = n := natEquivPNat.right_inv n
      rw [hinv, lp.single_apply_self]
    · intro k _ hk; rw [lp.single_apply, Pi.single_eq_of_ne (hne k (by have := n.pos; omega))]
    · intro habs; exact absurd (Finset.mem_range.mpr (by have := n.pos; omega)) habs
  · simp only [hn, ↓reduceIte]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hlt := Finset.mem_range.mp hk
      rw [lp.single_apply, Pi.single_eq_of_ne (hne k (by omega))]

private lemma truncSeq_mem_finSupp (N : ℕ) (u : l2Seq) : truncSeq N u ∈ finSuppSubmodule :=
  Submodule.sum_mem _ fun _ _ ↦ single_mem_finSupp _ _

private lemma tendsto_truncSeq (u : l2Seq) : Tendsto (fun N : ℕ ↦ truncSeq N u) atTop (𝓝 u) :=
  ((natEquivPNat.hasSum_iff).mpr (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) u)).tendsto_sum_nat

private lemma lp_norm_sq_eq_tsum (u : l2Seq) : ‖u‖ ^ 2 = ∑' n : ℕ+, ‖u n‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u

private lemma lp_inner_eq_tsum_star (u v : l2Seq) :
    ⟪u, v⟫_ℂ = ∑' n : ℕ+, star (u n) * v n := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun _ ↦ by rw [RCLike.inner_apply, starRingEnd_apply]; ring

end Helpers

namespace BirthDeathRates

variable (R : BirthDeathRates)

/-! ### 1. Formal Limiting Branching Operator $\mathcal{M}_0$ (`\label{le-M0}`) -/

section FormalM0

/-- Formal action of the limiting branching operator $\mathcal{M}_0$ from Section 3.1
(`\label{le-M0}`) on a complex sequence indexed by $\mathbb{Z}_{>0}$. -/
def formalM0 (v : ℕ+ → ℂ) (n : ℕ+) : ℂ :=
  (Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
      (n : ℝ) * ((n : ℝ) + 1)) : ℂ) * v (n + 1) +
    (if 1 < n then
      (Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
        (n : ℝ) * ((n : ℝ) - 1)) : ℂ) * v (n - 1)
    else 0) -
    (((n : ℝ) * (derivWithin R.b (Set.Ici 0) 0 + derivWithin R.d (Set.Ici 0) 0) : ℝ) : ℂ) * v n

lemma formalM0_def (v : ℕ+ → ℂ) (n : ℕ+) :
    R.formalM0 v n =
      (Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
          (n : ℝ) * ((n : ℝ) + 1)) : ℂ) * v (n + 1) +
        (if 1 < n then
          (Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
            (n : ℝ) * ((n : ℝ) - 1)) : ℂ) * v (n - 1)
        else 0) -
        (((n : ℝ) * (derivWithin R.b (Set.Ici 0) 0 + derivWithin R.d (Set.Ici 0) 0) : ℝ) : ℂ) *
          v n := by
  rfl

lemma formalM0_one (v : ℕ+ → ℂ) :
    R.formalM0 v 1 =
      (Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 * 2) : ℂ) * v 2 -
        ((derivWithin R.b (Set.Ici 0) 0 + derivWithin R.d (Set.Ici 0) 0 : ℝ) : ℂ) * v 1 := by
  have h12 : (1 + 1 : ℕ+) = 2 := rfl
  simp only [formalM0, lt_self_iff_false, ↓reduceIte, add_zero, h12, PNat.val_ofNat, Nat.cast_one,
    mul_one, one_mul]; norm_num

lemma formalM0_of_one_lt (v : ℕ+ → ℂ) {n : ℕ+} (hn : 1 < n) :
    R.formalM0 v n =
      (Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
          (n : ℝ) * ((n : ℝ) + 1)) : ℂ) * v (n + 1) +
        (Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
          (n : ℝ) * ((n : ℝ) - 1)) : ℂ) * v (n - 1) -
        (((n : ℝ) * (derivWithin R.b (Set.Ici 0) 0 + derivWithin R.d (Set.Ici 0) 0) : ℝ) : ℂ) *
          v n := by simp [formalM0, hn]

@[simp, grind =]
lemma formalM0_zero (n : ℕ+) : R.formalM0 0 n = 0 := by simp [formalM0]

lemma formalM0_add (v w : ℕ+ → ℂ) (n : ℕ+) :
    R.formalM0 (v + w) n = R.formalM0 v n + R.formalM0 w n := by
  simp only [formalM0, Pi.add_apply]; split_ifs <;> ring

lemma formalM0_smul (c : ℂ) (v : ℕ+ → ℂ) (n : ℕ+) :
    R.formalM0 (c • v) n = c * R.formalM0 v n := by
  simp only [formalM0, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private def m0OffDiag (n : ℕ+) : ℝ :=
  Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
    (n : ℝ) * ((n : ℝ) + 1))

private def m0Diag (n : ℕ+) : ℝ :=
  (n : ℝ) * (derivWithin R.b (Set.Ici 0) 0 + derivWithin R.d (Set.Ici 0) 0)

private lemma m0OffDiag_sub_one {n : ℕ+} (hn : (1 : ℕ+) < n) :
    R.m0OffDiag (n - 1) =
      Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
        (n : ℝ) * ((n : ℝ) - 1)) := by
  dsimp only [m0OffDiag]; rw [pnat_sub_one_coe_real hn]; congr 1; ring

private lemma formalM0_eq_offDiag (v : ℕ+ → ℂ) (n : ℕ+) :
    R.formalM0 v n =
      (R.m0OffDiag n : ℂ) * v (n + 1) +
        (if 1 < n then (R.m0OffDiag (n - 1) : ℂ) * v (n - 1) else 0) -
        (R.m0Diag n : ℂ) * v n := by
  by_cases hn : (1 : ℕ+) < n <;> simp only [formalM0, hn, ↓reduceIte, R.m0OffDiag_sub_one] <;> rfl

private lemma support_formalM0_finite {v : ℕ+ → ℂ} (hv : (Function.support v).Finite) :
    (Function.support (R.formalM0 v)).Finite := by
  refine ((hv.union (hv.image (· + 1))).union (hv.image (· - 1))).subset fun n hn ↦ ?_
  rw [Function.mem_support] at hn; by_contra hnot
  have h1 : v n = 0 := by by_contra hne; exact hnot (Or.inl (Or.inl hne))
  have h2 : v (n + 1) = 0 := by
    by_contra hne; exact hnot (Or.inr ⟨n + 1, hne, pnat_add_one_sub_one n⟩)
  have h3 : (1 : ℕ+) < n → v (n - 1) = 0 := fun hlt ↦ by
    by_contra hne; exact hnot (Or.inl (Or.inr ⟨n - 1, hne, pnat_sub_one_add_one hlt⟩))
  apply hn; rw [R.formalM0_eq_offDiag, h1, h2]
  by_cases hlt : (1 : ℕ+) < n <;> simp [hlt, h3]

end FormalM0

/-! ### 2. Symmetric Core Operator `opM0Core` and Its Closure `opM0` -/

section CoreAndClosure

/-- The core symmetric realization of $\mathcal{M}_0$ on finitely supported sequences
$c_{00} \subset \ell^2(\mathbb{Z}_{>0}; \mathbb{C})$. -/
def opM0Core : l2Seq →ₗ.[ℂ] l2Seq where
  domain := finSuppSubmodule
  toFun :=
    { toFun := fun u ↦
        ⟨R.formalM0 (fun n ↦ (u : l2Seq) n),
          memℓp_of_finite_support (R.support_formalM0_finite u.2)⟩
      map_add' := fun u v ↦ by
        ext n; exact R.formalM0_add (fun m ↦ (u : l2Seq) m) (fun m ↦ (v : l2Seq) m) n
      map_smul' := fun c u ↦ by
        ext n; exact R.formalM0_smul c (fun m ↦ (u : l2Seq) m) n }

lemma mem_opM0Core_domain_iff (u : l2Seq) :
    u ∈ R.opM0Core.domain ↔ (Function.support (u : ℕ+ → ℂ)).Finite := Iff.rfl

@[simp, grind =]
lemma opM0Core_apply (u : R.opM0Core.domain) (n : ℕ+) :
    (R.opM0Core u : l2Seq) n = R.formalM0 (fun m ↦ (u : l2Seq) m) n := by rfl

lemma single_mem_opM0Core_domain (n : ℕ+) (a : ℂ) :
    lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n a ∈ R.opM0Core.domain := single_mem_finSupp n a

/-- The core domain $c_{00}$ of `opM0Core` is dense in $\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$. -/
theorem opM0Core_denseDomain : Dense (R.opM0Core.domain : Set l2Seq) := dense_finSuppSubmodule

/-- `opM0Core` is symmetric (formally self-adjoint) on $c_{00}$. -/
theorem opM0Core_isFormalAdjoint : R.opM0Core.IsFormalAdjoint R.opM0Core := by
  intro u v; rw [lp_inner_eq_tsum_star, lp_inner_eq_tsum_star]
  have hv_s : ∀ f : ℕ+ → ℂ, (∀ n, (v : l2Seq) n = 0 → f n = 0) → Summable f := fun _ hf ↦
    summable_of_finite_support (v.2.subset fun n hn h0 ↦ hn (hf n h0))
  have hu_s : ∀ f : ℕ+ → ℂ, (∀ n, (u : l2Seq) n = 0 → f n = 0) → Summable f := fun _ hf ↦
    summable_of_finite_support (u.2.subset fun n hn h0 ↦ hn (hf n h0))
  have hs1 := hv_s (fun n ↦ (R.m0OffDiag n : ℂ) * star ((u : l2Seq) (n + 1)) * (v : l2Seq) n)
    fun _ h ↦ by simp [h]
  have hs2 := hv_s (fun n ↦ if 1 < n then
    (R.m0OffDiag (n - 1) : ℂ) * star ((u : l2Seq) (n - 1)) * (v : l2Seq) n else 0)
    fun _ h ↦ by simp [h]
  have hs3 := hv_s (fun n ↦ (R.m0Diag n : ℂ) * star ((u : l2Seq) n) * (v : l2Seq) n)
    fun _ h ↦ by simp [h]
  have ht1 := hu_s (fun n ↦ star ((u : l2Seq) n) * ((R.m0OffDiag n : ℂ) * (v : l2Seq) (n + 1)))
    fun _ h ↦ by simp [h]
  have ht2 := hu_s (fun n ↦ if 1 < n then
    star ((u : l2Seq) n) * ((R.m0OffDiag (n - 1) : ℂ) * (v : l2Seq) (n - 1)) else 0)
    fun _ h ↦ by simp [h]
  have ht3 := hu_s (fun n ↦ star ((u : l2Seq) n) * ((R.m0Diag n : ℂ) * (v : l2Seq) n))
    fun _ h ↦ by simp [h]
  have hlhs := ((tsum_congr fun n ↦ by
      rw [opM0Core_apply, R.formalM0_eq_offDiag]
      split_ifs <;> simp only [map_sub, map_add, map_mul, map_zero,
        Complex.star_def, Complex.conj_ofReal] <;> ring :
      (∑' n : ℕ+, star ((R.opM0Core u : l2Seq) n) * (v : l2Seq) n) = _).trans
      ((hs1.add hs2).tsum_sub hs3)).trans (congrArg (· - _) (hs1.tsum_add hs2))
  have hrhs := ((tsum_congr fun n ↦ by
      rw [opM0Core_apply, R.formalM0_eq_offDiag]; split_ifs <;> ring :
      (∑' n : ℕ+, star ((u : l2Seq) n) * (R.opM0Core v : l2Seq) n) = _).trans
      ((ht1.add ht2).tsum_sub ht3)).trans (congrArg (· - _) (ht1.tsum_add ht2))
  rw [hlhs, hrhs,
    tsum_pnat_shift_eq _ _ ht1 fun n hn ↦ by rw [pnat_sub_one_add_one hn]; ring,
    tsum_pnat_shift_eq _ _ hs1 fun n hn ↦ by rw [pnat_sub_one_add_one hn]; ring,
    tsum_congr (f := fun n ↦ (R.m0Diag n : ℂ) * star ((u : l2Seq) n) * (v : l2Seq) n)
      (g := fun n ↦ star ((u : l2Seq) n) * ((R.m0Diag n : ℂ) * (v : l2Seq) n)) fun _ ↦ by ring]
  ring

private lemma m0_potential_lower_bound (n : ℕ+) :
    (Real.sqrt (derivWithin R.b (Set.Ici 0) 0) - Real.sqrt (derivWithin R.d (Set.Ici 0) 0)) ^ 2 ≤
      R.m0Diag n - R.m0OffDiag n - (if 1 < n then R.m0OffDiag (n - 1) else 0) := by
  set α := derivWithin R.b (Set.Ici 0) 0; set β := derivWithin R.d (Set.Ici 0) 0
  have hα := R.derivWithin_b_zero_pos; have hβ := R.derivWithin_d_zero_pos
  have hgap : (Real.sqrt α - Real.sqrt β) ^ 2 = α + β - 2 * Real.sqrt (α * β) := by
    rw [sub_sq, Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le, Real.sqrt_mul hα.le]; ring
  have hgap0 : 0 ≤ α + β - 2 * Real.sqrt (α * β) := hgap ▸ sq_nonneg _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hoff_sum : R.m0OffDiag n + (if 1 < n then R.m0OffDiag (n - 1) else 0) ≤
      2 * (n : ℝ) * Real.sqrt (α * β) := by
    by_cases hlt : (1 : ℕ+) < n
    · simp only [hlt, ↓reduceIte, R.m0OffDiag_sub_one hlt]; dsimp only [m0OffDiag]
      rw [mul_assoc (α * β), Real.sqrt_mul (mul_pos hα hβ).le,
        mul_assoc (α * β), Real.sqrt_mul (mul_pos hα hβ).le, ← mul_add]
      have ha : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) := by positivity
      have hb : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
      have hsq : (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) +
          Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc 2, ← Real.sqrt_mul ha]
        have : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) * ((n : ℝ) - 1))) ≤ (n : ℝ) ^ 2 :=
          Real.sqrt_le_iff.mpr ⟨sq_nonneg _, by nlinarith⟩
        nlinarith
      have hroot : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) + Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) ≤
          2 * (n : ℝ) := by
        nlinarith [Real.sqrt_nonneg ((n : ℝ) * ((n : ℝ) + 1)),
          Real.sqrt_nonneg ((n : ℝ) * ((n : ℝ) - 1))]
      nlinarith [Real.sqrt_nonneg (α * β)]
    · simp only [hlt, ↓reduceIte, add_zero]; dsimp only [m0OffDiag]
      have hn_eq : (n : ℝ) = 1 := by exact_mod_cast le_antisymm (not_lt.mp hlt) n.pos
      rw [hn_eq, show α * β * 1 * (1 + 1) = (α * β) * 2 by ring, Real.sqrt_mul (mul_pos hα hβ).le]
      have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith [Real.sqrt_nonneg (α * β)]
  rw [hgap]; dsimp only [m0Diag]; nlinarith

/-- `-opM0Core` is bounded below by $(\sqrt{b'(0)} - \sqrt{d'(0)})^2 > 0$ (hence nonnegative). -/
theorem neg_opM0Core_hasLowerBound :
    (-R.opM0Core).HasLowerBound
      ((Real.sqrt (derivWithin R.b (Set.Ici 0) 0) -
        Real.sqrt (derivWithin R.d (Set.Ici 0) 0)) ^ 2) := by
  intro u
  set γ := (Real.sqrt (derivWithin R.b (Set.Ici 0) 0) -
    Real.sqrt (derivWithin R.d (Set.Ici 0) 0)) ^ 2
  have hu_s : ∀ f : ℕ+ → ℝ, (∀ n, (u : l2Seq) n = 0 → f n = 0) → Summable f := fun _ hf ↦
    summable_of_finite_support (u.2.subset fun n hn h0 ↦ hn (hf n h0))
  have hdiag := hu_s (fun n ↦ R.m0Diag n * ‖(u : l2Seq) n‖ ^ 2) fun _ h ↦ by simp [h]
  have hcross1 := hu_s (fun n ↦ R.m0OffDiag n * (star ((u : l2Seq) n) * (u : l2Seq) (n + 1)).re)
    fun _ h ↦ by simp [h]
  have hcross2 := hu_s (fun n ↦ if 1 < n then
    R.m0OffDiag (n - 1) * (star ((u : l2Seq) n) * (u : l2Seq) (n - 1)).re else 0)
    fun _ h ↦ by simp [h]
  have hre_inner : RCLike.re ⟪(u : l2Seq), (-R.opM0Core) u⟫_ℂ =
      (∑' n : ℕ+, R.m0Diag n * ‖(u : l2Seq) n‖ ^ 2) -
      (∑' n : ℕ+, R.m0OffDiag n * (star ((u : l2Seq) n) * (u : l2Seq) (n + 1)).re) -
      (∑' n : ℕ+, if 1 < n then
        R.m0OffDiag (n - 1) * (star ((u : l2Seq) n) * (u : l2Seq) (n - 1)).re else 0) := by
    rw [LinearPMap.neg_apply, inner_neg_right, map_neg, lp_inner_eq_tsum_star]
    change -((∑' n : ℕ+, star ((u : l2Seq) n) * (R.opM0Core u : l2Seq) n).re) = _
    rw [Complex.re_tsum (summable_of_finite_support (u.2.subset fun _ hn h0 ↦ hn (by simp [h0]))),
      ← tsum_neg, ← hdiag.tsum_sub hcross1, ← (hdiag.sub hcross1).tsum_sub hcross2]
    refine tsum_congr fun n ↦ ?_
    rw [opM0Core_apply, R.formalM0_eq_offDiag]
    have hself : (star ((u : l2Seq) n) * (u : l2Seq) n).re = ‖(u : l2Seq) n‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hoff : ∀ (c : ℝ) (z : ℂ), (star ((u : l2Seq) n) * ((c : ℂ) * z)).re =
        c * (star ((u : l2Seq) n) * z).re := fun c z ↦ by
      rw [show star ((u : l2Seq) n) * ((c : ℂ) * z) = (c : ℂ) * (star ((u : l2Seq) n) * z) by ring,
        Complex.re_ofReal_mul]
    by_cases h1n : (1 : ℕ+) < n <;>
      simp only [h1n, ↓reduceIte, add_zero, mul_sub, mul_add, Complex.sub_re, Complex.add_re,
        hoff, hself] <;> ring
  have hshift_cross := tsum_pnat_shift_eq
    (fun n ↦ R.m0OffDiag (n - 1) * (star ((u : l2Seq) n) * (u : l2Seq) (n - 1)).re) _ hcross1
    fun n hn ↦ by
      rw [pnat_sub_one_add_one hn]; congr 1
      rw [show star ((u : l2Seq) n) * (u : l2Seq) (n - 1) =
        star (star ((u : l2Seq) (n - 1)) * (u : l2Seq) n) by simp [mul_comm],
        Complex.star_def, Complex.conj_re]
  have hnorm_sum := hu_s (fun n ↦ R.m0OffDiag n * ‖(u : l2Seq) n‖ ^ 2) fun _ h ↦ by simp [h]
  have hnorm_shift : Summable fun n : ℕ+ ↦ R.m0OffDiag n * ‖(u : l2Seq) (n + 1)‖ ^ 2 :=
    summable_of_finite_support ((u.2.image (· - 1)).subset fun n hn ↦
      ⟨n + 1, fun h0 ↦ hn (by simp [h0]), pnat_add_one_sub_one n⟩)
  have hnorm_shift_eq := (tsum_pnat_shift_eq (fun n ↦ R.m0OffDiag (n - 1) * ‖(u : l2Seq) n‖ ^ 2)
    _ hnorm_shift fun n hn ↦ by rw [pnat_sub_one_add_one hn]).symm
  have h2cross :
      2 * (∑' n : ℕ+, R.m0OffDiag n * (star ((u : l2Seq) n) * (u : l2Seq) (n + 1)).re) ≤
      (∑' n : ℕ+, R.m0OffDiag n * ‖(u : l2Seq) n‖ ^ 2) +
      (∑' n : ℕ+, R.m0OffDiag n * ‖(u : l2Seq) (n + 1)‖ ^ 2) := by
    rw [← tsum_mul_left, ← hnorm_sum.tsum_add hnorm_shift]
    refine (hcross1.mul_left 2).tsum_le_tsum (fun n ↦ ?_) (hnorm_sum.add hnorm_shift)
    have hre_le : (star ((u : l2Seq) n) * (u : l2Seq) (n + 1)).re ≤
        ‖(u : l2Seq) n‖ * ‖(u : l2Seq) (n + 1)‖ :=
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    have h0 : 0 ≤ R.m0OffDiag n := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (‖(u : l2Seq) n‖ - ‖(u : l2Seq) (n + 1)‖)]
  have hlow_sum := hu_s (fun n ↦ γ * ‖(u : l2Seq) n‖ ^ 2) fun _ h ↦ by simp [h]
  have hshift_ite := hu_s (fun n ↦ if 1 < n then R.m0OffDiag (n - 1) * ‖(u : l2Seq) n‖ ^ 2 else 0)
    fun _ h ↦ by simp [h]
  have hpot : γ * ‖(u : l2Seq)‖ ^ 2 ≤
      (∑' n : ℕ+, R.m0Diag n * ‖(u : l2Seq) n‖ ^ 2) -
      (∑' n : ℕ+, R.m0OffDiag n * ‖(u : l2Seq) n‖ ^ 2) -
      (∑' n : ℕ+, if 1 < n then R.m0OffDiag (n - 1) * ‖(u : l2Seq) n‖ ^ 2 else 0) := by
    rw [lp_norm_sq_eq_tsum, ← tsum_mul_left, ← hdiag.tsum_sub hnorm_sum,
      ← (hdiag.sub hnorm_sum).tsum_sub hshift_ite]
    refine hlow_sum.tsum_le_tsum (fun n ↦ ?_) ((hdiag.sub hnorm_sum).sub hshift_ite)
    have hlb := R.m0_potential_lower_bound n; have hsq : 0 ≤ ‖(u : l2Seq) n‖ ^ 2 := sq_nonneg _
    split_ifs at hlb ⊢ <;> nlinarith
  rw [hre_inner, hshift_cross]; linarith [h2cross, hnorm_shift_eq, hpot]

/-- `-opM0Core` is nonnegative on $c_{00}$. -/
theorem neg_opM0Core_isNonnegative : (-R.opM0Core).IsNonnegative :=
  R.neg_opM0Core_hasLowerBound.isNonnegative (sq_nonneg _)

/-- `opM0Core` is closable on $\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$. -/
theorem opM0Core_isClosable : R.opM0Core.IsClosable :=
  R.opM0Core_isFormalAdjoint.isClosable R.opM0Core_denseDomain

/-- The closed limiting branching operator $\mathcal{M}_0$ on $\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$,
defined as the closure of `opM0Core`. -/
def opM0 : l2Seq →ₗ.[ℂ] l2Seq := R.opM0Core.closure

lemma opM0_def : R.opM0 = R.opM0Core.closure := by rfl

/-- `opM0` is symmetric (formally self-adjoint). -/
theorem opM0_isFormalAdjoint : R.opM0.IsFormalAdjoint R.opM0 :=
  R.opM0Core_isFormalAdjoint.closure

private lemma tendsto_m0OffDiag_single {v : l2Seq} {C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hdecay : ∀ n : ℕ+, ‖v n‖ ≤ C * ρ ^ (n : ℕ)) (shiftIdx valIdx : ℕ → ℕ+)
    (hval : ∀ N : ℕ, N + 1 ≤ (valIdx N : ℕ)) :
    Tendsto (fun N : ℕ ↦ ((R.m0OffDiag (natEquivPNat N) : ℂ) * v (valIdx N)) •
        lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 (shiftIdx N) (1 : ℂ)) atTop (𝓝 0) := by
  let ρ' : ℝ := (ρ + 1) / 2
  have hρρ' : ρ < ρ' := by dsimp [ρ']; linarith
  have hρ'1 : ρ' < 1 := by dsimp [ρ']; linarith
  obtain ⟨K₀, hK₀, hpow⟩ := exists_pow_mul_pow_le hρ0 hρρ' 1
  set M := Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm (a := fun N : ℕ ↦ 2 * M * (|C| * K₀) * ρ' ^ (N + 1)) (fun N ↦ ?_) ?_
  · have h0 : 0 ≤ R.m0OffDiag (natEquivPNat N) := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, lp.norm_single (by norm_num),
      norm_one, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    have hoff : R.m0OffDiag (natEquivPNat N) ≤ 2 * M * ((N + 1 : ℕ) : ℝ) := by
      dsimp only [m0OffDiag, M]
      rw [mul_assoc (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0),
        Real.sqrt_mul (mul_pos R.derivWithin_b_zero_pos R.derivWithin_d_zero_pos).le]
      have hroot : Real.sqrt (((natEquivPNat N : ℕ) : ℝ) * (((natEquivPNat N : ℕ) : ℝ) + 1)) ≤
          2 * ((N + 1 : ℕ) : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by
        change ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1) ≤ (2 * ((N + 1 : ℕ) : ℝ)) ^ 2
        have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
        nlinarith⟩
      nlinarith [Real.sqrt_nonneg (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0)]
    have hv_le : ‖v (valIdx N)‖ ≤ |C| * ρ ^ (N + 1) :=
      (hdecay (valIdx N)).trans <| (mul_le_mul_of_nonneg_right (le_abs_self C)
        (pow_nonneg hρ0.le _)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hρ0.le hρ1.le (hval N)) (abs_nonneg C))
    have hp : ((N + 1 : ℕ) : ℝ) * ρ ^ (N + 1) ≤ K₀ * ρ' ^ (N + 1) := by
      simpa only [pow_one] using hpow (N + 1)
    have hmul := mul_le_mul hoff hv_le (norm_nonneg _) (by positivity)
    have : 0 ≤ 2 * M * |C| := by positivity
    nlinarith
  · simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (hρ0.trans hρρ').le hρ'1).comp
        (tendsto_add_atTop_nat 1)).const_mul (2 * M * (|C| * K₀))

private lemma mem_opM0_domain_of_decay {v w : l2Seq}
    (hw : ∀ n : ℕ+, w n = R.formalM0 (fun m ↦ v m) n) {C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hdecay : ∀ n : ℕ+, ‖v n‖ ≤ C * ρ ^ (n : ℕ)) :
    ∃ hv : v ∈ R.opM0.domain, R.opM0 ⟨v, hv⟩ = w := by
  have hstep : ∀ N : ℕ,
      R.opM0Core ⟨truncSeq (N + 1) v, truncSeq_mem_finSupp (N + 1) v⟩ =
        truncSeq (N + 1) w -
          ((R.m0OffDiag (natEquivPNat N) : ℂ) * v (natEquivPNat (N + 1))) •
            lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 (natEquivPNat N) (1 : ℂ) +
          ((R.m0OffDiag (natEquivPNat N) : ℂ) * v (natEquivPNat N)) •
            lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 (natEquivPNat (N + 1)) (1 : ℂ) := by
    intro N; ext n
    simp only [opM0Core_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_sub, Pi.sub_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, R.formalM0_eq_offDiag, truncSeq_apply]
    have hne : ∀ k : ℕ, (n : ℕ) ≠ k + 1 → n ≠ natEquivPNat k := fun _ hk h ↦
      hk (congrArg PNat.val h)
    have hsucc : natEquivPNat N + 1 = natEquivPNat (N + 1) := PNat.eq rfl
    have hN_ne : natEquivPNat N ≠ natEquivPNat (N + 1) := fun h ↦ by
      have h' : N + 1 = N + 2 := congrArg PNat.val h; omega
    have hnot_N1 : ¬ (natEquivPNat (N + 1) : ℕ) ≤ N + 1 := by change ¬ (N + 2 ≤ N + 1); omega
    by_cases hlt : (n : ℕ) < N + 1
    · simp only [hlt.le, show ((n + 1 : ℕ+) : ℕ) ≤ N + 1 by change (n : ℕ) + 1 ≤ _; omega,
        ↓reduceIte, hw n, R.formalM0_eq_offDiag, lp.single_apply,
        Pi.single_eq_of_ne (hne N (by omega)), Pi.single_eq_of_ne (hne (N + 1) (by omega)),
        mul_zero, sub_zero, add_zero]
      by_cases h1n : (1 : ℕ+) < n
      · simp [h1n, show ((n - 1 : ℕ+) : ℕ) ≤ N + 1 by rw [pnat_sub_one_val h1n]; omega]
      · simp [h1n]
    · by_cases heq : (n : ℕ) = N + 1
      · have hn_eq : n = natEquivPNat N := PNat.eq heq; subst hn_eq
        simp only [hsucc, hnot_N1, show (natEquivPNat N : ℕ) ≤ N + 1 from le_rfl, ↓reduceIte,
          hw (natEquivPNat N), R.formalM0_eq_offDiag, lp.single_apply,
          Pi.single_eq_same, Pi.single_eq_of_ne hN_ne]
        by_cases h1n : (1 : ℕ+) < natEquivPNat N
        · simp only [h1n, ↓reduceIte, show ((natEquivPNat N - 1 : ℕ+) : ℕ) ≤ N + 1 by
            rw [pnat_sub_one_val h1n]; change N + 1 - 1 ≤ _; omega]; ring
        · simp only [h1n, ↓reduceIte]; ring
      · by_cases heq1 : (n : ℕ) = N + 2
        · have hn_eq : n = natEquivPNat (N + 1) := PNat.eq heq1; subst hn_eq
          simp only [show ¬ ((natEquivPNat (N + 1) + 1 : ℕ+) : ℕ) ≤ N + 1 by
              change ¬ (N + 2 + 1 ≤ _); omega,
            hnot_N1, ↓reduceIte, show (1 : ℕ+) < natEquivPNat (N + 1) by change 1 < N + 2; omega,
            show natEquivPNat (N + 1) - 1 = natEquivPNat N by rw [← hsucc, pnat_add_one_sub_one],
            show (natEquivPNat N : ℕ) ≤ N + 1 from le_rfl, lp.single_apply,
            Pi.single_eq_of_ne hN_ne.symm, Pi.single_eq_same]; ring
        · simp only [show ¬ ((n + 1 : ℕ+) : ℕ) ≤ N + 1 by change ¬ ((n : ℕ) + 1 ≤ _); omega,
            show ¬ (n : ℕ) ≤ N + 1 by omega, ↓reduceIte, lp.single_apply,
            Pi.single_eq_of_ne (hne N (by omega)), Pi.single_eq_of_ne (hne (N + 1) (by omega))]
          by_cases h1n : (1 : ℕ+) < n
          · simp [h1n, show ¬ ((n - 1 : ℕ+) : ℕ) ≤ N + 1 by rw [pnat_sub_one_val h1n]; omega]
          · simp [h1n]
  have hw_lim : Tendsto (fun N : ℕ ↦ R.opM0Core ⟨truncSeq (N + 1) v,
      truncSeq_mem_finSupp (N + 1) v⟩) atTop (𝓝 w) := by
    have ht1 := R.tendsto_m0OffDiag_single hρ0 hρ1 hdecay natEquivPNat
      (fun N ↦ natEquivPNat (N + 1)) (fun N ↦ by change N + 1 ≤ N + 2; omega)
    have ht2 := R.tendsto_m0OffDiag_single hρ0 hρ1 hdecay (fun N ↦ natEquivPNat (N + 1))
      natEquivPNat (fun _ ↦ le_rfl)
    simpa only [sub_zero, add_zero] using
      ((((tendsto_truncSeq w).comp (tendsto_add_atTop_nat 1)).sub ht1).add ht2).congr fun N ↦
        (hstep N).symm
  obtain ⟨x, hx1, hx2⟩ := R.opM0.mem_graph_iff.mp <| by
    rw [opM0_def, ← R.opM0Core_isClosable.graph_closure_eq_closure_graph,
      ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact mem_closure_of_tendsto
      (((tendsto_truncSeq v).comp (tendsto_add_atTop_nat 1)).prodMk_nhds hw_lim)
      (Eventually.of_forall fun N ↦ R.opM0Core.mem_graph ⟨truncSeq (N + 1) v,
        truncSeq_mem_finSupp (N + 1) v⟩)
  have hx1' : (x : l2Seq) = v := hx1
  exact ⟨hx1' ▸ x.2, by rw [show (⟨v, hx1' ▸ x.2⟩ : R.opM0.domain) = x from Subtype.ext hx1'.symm,
    hx2]⟩

end CoreAndClosure

/-! ### 3. Orthogonal Polynomials and Eigenvectors (`\label{q}`, `\label{fatigue}`) -/

section OrthoPolyAndEigenvectors

/-- Geometric weight $q(n) = n (d'(0) / b'(0))^n$ on $\mathbb{Z}_{>0}$ (`\label{q}`). -/
def weightQ (n : ℕ+) : ℝ :=
  (n : ℝ) * (derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0) ^ (n : ℕ)

lemma weightQ_def (n : ℕ+) :
    R.weightQ n =
      (n : ℝ) * (derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0) ^ (n : ℕ) := by
  rfl

private lemma ratio_pos : 0 < derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0 :=
  div_pos R.derivWithin_d_zero_pos R.derivWithin_b_zero_pos

private lemma ratio_lt_one : derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0 < 1 :=
  (div_lt_one R.derivWithin_b_zero_pos).mpr R.d_deriv0_lt_b_deriv0

lemma weightQ_pos (n : ℕ+) : 0 < R.weightQ n :=
  mul_pos (Nat.cast_pos.mpr n.pos) (pow_pos R.ratio_pos (n : ℕ))

private lemma summable_weightQ_mul_eval (P Q : ℝ[X]) :
    Summable fun n : ℕ+ ↦ R.weightQ n * P.eval (n : ℝ) * Q.eval (n : ℝ) := by
  let r := derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0
  let ρ := (r + 1) / 2
  have hrρ : r < ρ := by dsimp [ρ]; linarith [R.ratio_lt_one]
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith [R.ratio_lt_one]
  obtain ⟨C, _, hbd⟩ := exists_abs_eval_mul_pow_le (Polynomial.X * P * Q) R.ratio_pos hrρ
  refine Summable.of_norm_bounded (g := fun n : ℕ+ ↦ C * ρ ^ (n : ℕ)) ?_ fun n ↦ ?_
  · rw [summable_pnat_iff]
    exact ((summable_geometric_of_lt_one (R.ratio_pos.trans hrρ).le hρ1).mul_left (C * ρ)).congr
      fun k ↦ by change C * ρ * ρ ^ k = C * ρ ^ (k + 1); rw [pow_succ']; ring
  · rw [Real.norm_eq_abs, show R.weightQ n * P.eval (n : ℝ) * Q.eval (n : ℝ) =
      (Polynomial.X * P * Q).eval (n : ℝ) * r ^ (n : ℕ) by
        simp only [weightQ, eval_mul, eval_X, r]; ring,
      abs_mul, abs_of_nonneg (pow_nonneg R.ratio_pos.le _)]
    exact hbd n

private def qInner (P Q : ℝ[X]) : ℝ :=
  ∑' n : ℕ+, R.weightQ n * P.eval (n : ℝ) * Q.eval (n : ℝ)

private lemma qInner_symm (P Q : ℝ[X]) : R.qInner P Q = R.qInner Q P := tsum_congr fun _ ↦ by ring

private lemma qInner_add_right (P Q₁ Q₂ : ℝ[X]) :
    R.qInner P (Q₁ + Q₂) = R.qInner P Q₁ + R.qInner P Q₂ := by
  rw [qInner, qInner, qInner,
    ← (R.summable_weightQ_mul_eval P Q₁).tsum_add (R.summable_weightQ_mul_eval P Q₂)]
  exact tsum_congr fun _ ↦ by simp only [eval_add]; ring

private lemma qInner_sub_right (P Q₁ Q₂ : ℝ[X]) :
    R.qInner P (Q₁ - Q₂) = R.qInner P Q₁ - R.qInner P Q₂ := by
  rw [qInner, qInner, qInner,
    ← (R.summable_weightQ_mul_eval P Q₁).tsum_sub (R.summable_weightQ_mul_eval P Q₂)]
  exact tsum_congr fun _ ↦ by simp only [eval_sub]; ring

private lemma qInner_C_mul_right (P Q : ℝ[X]) (c : ℝ) :
    R.qInner P (Polynomial.C c * Q) = c * R.qInner P Q := by
  rw [qInner, qInner, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by simp only [eval_mul, eval_C]; ring

private lemma qInner_sum_right {ι : Type*} (s : Finset ι) (P : ℝ[X]) (f : ι → ℝ[X]) :
    R.qInner P (∑ i ∈ s, f i) = ∑ i ∈ s, R.qInner P (f i) := by
  classical
  exact Finset.induction_on s (by simp [qInner]) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, R.qInner_add_right, ih, Finset.sum_insert ha]

private lemma qInner_self_pos {P : ℝ[X]} (hP : P ≠ 0) : 0 < R.qInner P P := by
  have hinf : Set.Infinite (Set.range fun n : ℕ+ ↦ (n : ℝ)) :=
    Set.infinite_range_of_injective fun a b (h : (a : ℝ) = (b : ℝ)) ↦
      PNat.coe_injective (Nat.cast_injective h)
  obtain ⟨_, ⟨n₀, rfl⟩, hn₀⟩ := hinf.exists_notMem_finset P.roots.toFinset
  have hne : P.eval (n₀ : ℝ) ≠ 0 := fun hev ↦
    hn₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hev))
  have hterm : 0 < R.weightQ n₀ * P.eval (n₀ : ℝ) * P.eval (n₀ : ℝ) := by
    rw [mul_assoc, ← sq]; exact mul_pos (R.weightQ_pos n₀) (sq_pos_of_ne_zero hne)
  exact hterm.trans_le ((R.summable_weightQ_mul_eval P P).le_tsum n₀ fun n _ ↦ by
    rw [mul_assoc, ← sq]; exact mul_nonneg (R.weightQ_pos n).le (sq_nonneg _))

private def orthoPolyNat (R : BirthDeathRates) : ℕ → ℝ[X]
  | k =>
      Polynomial.X ^ k -
        ∑ j : Fin k,
          Polynomial.C (R.qInner (orthoPolyNat R j.1) (Polynomial.X ^ k) /
            R.qInner (orthoPolyNat R j.1) (orthoPolyNat R j.1)) * orthoPolyNat R j.1

private lemma orthoPolyNat_zero : orthoPolyNat R 0 = 1 := by rw [orthoPolyNat]; simp

private lemma orthoPolyNat_monic_and_natDegree (k : ℕ) :
    (orthoPolyNat R k).Monic ∧ (orthoPolyNat R k).natDegree = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [R.orthoPolyNat_zero]; exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    | succ k =>
      set S : ℝ[X] := ∑ j : Fin (k + 1),
        Polynomial.C (R.qInner (orthoPolyNat R j.1) (Polynomial.X ^ (k + 1)) /
          R.qInner (orthoPolyNat R j.1) (orthoPolyNat R j.1)) * orthoPolyNat R j.1
      have hX_deg : (Polynomial.X ^ (k + 1) : ℝ[X]).degree = ((k + 1 : ℕ) : WithBot ℕ) :=
        Polynomial.degree_X_pow (k + 1)
      have hlt : S.degree < (Polynomial.X ^ (k + 1) : ℝ[X]).degree := by
        rw [hX_deg]
        refine (Polynomial.degree_sum_le _ _).trans_lt
          ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j _ ↦ ?_)
        have hj := Polynomial.degree_le_natDegree.trans_eq (congrArg _ (ih j.1 j.2).2)
        exact ((Polynomial.degree_mul_le _ _).trans (add_le_add Polynomial.degree_C_le hj)).trans_lt
          (by rw [zero_add]; exact WithBot.coe_lt_coe.mpr j.2)
      rw [show orthoPolyNat R (k + 1) = Polynomial.X ^ (k + 1) - S by rw [orthoPolyNat]]
      exact ⟨(Polynomial.monic_X_pow (k + 1)).sub_of_left hlt,
        Polynomial.natDegree_eq_of_degree_eq_some
          ((Polynomial.degree_sub_eq_left_of_degree_lt hlt).trans hX_deg)⟩

private lemma orthoPolyNat_orthogonal {i k : ℕ} (hne : i ≠ k) :
    R.qInner (orthoPolyNat R i) (orthoPolyNat R k) = 0 := by
  suffices hlt : ∀ k i : ℕ, i < k → R.qInner (orthoPolyNat R i) (orthoPolyNat R k) = 0 by
    rcases hne.lt_or_gt with h | h
    · exact hlt k i h
    · rw [R.qInner_symm]; exact hlt i k h
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hik
    have hdef : orthoPolyNat R k = Polynomial.X ^ k - ∑ j : Fin k,
        Polynomial.C (R.qInner (orthoPolyNat R j.1) (Polynomial.X ^ k) /
          R.qInner (orthoPolyNat R j.1) (orthoPolyNat R j.1)) * orthoPolyNat R j.1 := by
      rw [orthoPolyNat]
    rw [hdef, R.qInner_sub_right, R.qInner_sum_right, Finset.sum_eq_single (⟨i, hik⟩ : Fin k)]
    · rw [R.qInner_C_mul_right, div_mul_cancel₀ _
        (R.qInner_self_pos (R.orthoPolyNat_monic_and_natDegree i).1.ne_zero).ne', sub_self]
    · intro j _ hji
      rw [R.qInner_C_mul_right]
      rcases lt_or_gt_of_ne (fun h : i = j.1 ↦ hji (Fin.ext h.symm)) with h | h
      · rw [ih j.1 j.2 i h, mul_zero]
      · rw [R.qInner_symm (orthoPolyNat R i) (orthoPolyNat R j.1), ih i hik j.1 h, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs

/-- The $m$-th monic orthogonal polynomial $P_m$ of degree $m - 1$ for the weight $q$
(`\label{fatigue}`, `\label{q}`). -/
def orthoPolyM0 (m : ℕ+) : ℝ[X] := orthoPolyNat R ((m : ℕ) - 1)

lemma orthoPolyM0_def (m : ℕ+) :
    R.orthoPolyM0 m =
      Polynomial.X ^ ((m : ℕ) - 1) -
        ∑ j : Fin ((m : ℕ) - 1),
          Polynomial.C
            ((∑' n : ℕ+, R.weightQ n *
                (R.orthoPolyM0 ⟨j.1 + 1, Nat.succ_pos _⟩).eval (n : ℝ) *
                (Polynomial.X ^ ((m : ℕ) - 1) : ℝ[X]).eval (n : ℝ)) /
              (∑' n : ℕ+, R.weightQ n *
                (R.orthoPolyM0 ⟨j.1 + 1, Nat.succ_pos _⟩).eval (n : ℝ) *
                (R.orthoPolyM0 ⟨j.1 + 1, Nat.succ_pos _⟩).eval (n : ℝ))) *
            R.orthoPolyM0 ⟨j.1 + 1, Nat.succ_pos _⟩ := by
  dsimp only [orthoPolyM0]; rw [orthoPolyNat]; rfl

@[simp, grind =]
lemma orthoPolyM0_one : R.orthoPolyM0 1 = 1 := R.orthoPolyNat_zero

theorem orthoPolyM0_monic (m : ℕ+) : (R.orthoPolyM0 m).Monic :=
  (R.orthoPolyNat_monic_and_natDegree ((m : ℕ) - 1)).1

theorem orthoPolyM0_natDegree (m : ℕ+) : (R.orthoPolyM0 m).natDegree = (m : ℕ) - 1 :=
  (R.orthoPolyNat_monic_and_natDegree ((m : ℕ) - 1)).2

theorem orthoPolyM0_orthogonal {m m' : ℕ+} (h : m ≠ m') :
    ∑' n : ℕ+, R.weightQ n * (R.orthoPolyM0 m).eval (n : ℝ) * (R.orthoPolyM0 m').eval (n : ℝ) =
      0 :=
  R.orthoPolyNat_orthogonal fun heq ↦ h <| PNat.eq (by
    have hm : 0 < (m : ℕ) := m.pos; have hm' : 0 < (m' : ℕ) := m'.pos; omega)

/-- Every real polynomial of degree at most `k` is a linear combination of
`R.orthoPolyM0 1, ..., R.orthoPolyM0 (k + 1)`. -/
theorem exists_poly_eq_sum_orthoPolyM0 :
    ∀ (k : ℕ) (P : ℝ[X]), P.natDegree ≤ k →
      ∃ c : Fin (k + 1) → ℝ,
        P = ∑ j : Fin (k + 1), Polynomial.C (c j) * R.orthoPolyM0 ⟨j.1 + 1, Nat.succ_pos j.1⟩
  | 0, P, hdeg => ⟨fun _ ↦ P.coeff 0, by
      rw [Fin.sum_univ_one, Fin.val_zero]
      change P = Polynomial.C (P.coeff 0) * R.orthoPolyM0 1
      rw [R.orthoPolyM0_one, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)⟩
  | k + 1, P, hdeg => by
      let m₁ : ℕ+ := ⟨k + 2, Nat.succ_pos (k + 1)⟩
      let Q := P - Polynomial.C (P.coeff (k + 1)) * R.orthoPolyM0 m₁
      have hQ_deg : Q.natDegree ≤ k := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
        · have hd : (R.orthoPolyM0 m₁).natDegree = k + 1 := R.orthoPolyM0_natDegree m₁
          have hlead : (R.orthoPolyM0 m₁).coeff (k + 1) = 1 :=
            hd ▸ (R.orthoPolyM0_monic m₁).leadingCoeff
          rw [hlead, mul_one, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt
              ((R.orthoPolyM0_natDegree m₁).le.trans_lt hgt), mul_zero, sub_zero]
      obtain ⟨c, hc⟩ := exists_poly_eq_sum_orthoPolyM0 k Q hQ_deg
      refine ⟨Fin.snoc c (P.coeff (k + 1)), ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, ← hc]
      dsimp [Q, m₁]; ring

private def polySeq (P : ℝ[X]) : l2Seq :=
  ⟨fun n : ℕ+ ↦
    ((Real.sqrt (n : ℝ) *
      (derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0) ^ ((n : ℝ) / 2) *
      P.eval (n : ℝ) : ℝ) : ℂ), by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine (R.summable_weightQ_mul_eval P P).congr fun n ↦ ?_
    have hr := R.ratio_pos.le
    rw [rpow_div_two_eq_sqrt_pow hr, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      ← pow_mul, mul_comm (n : ℕ) 2, pow_mul, Real.sq_sqrt hr, weightQ_def]; ring⟩

private lemma polySeq_apply (P : ℝ[X]) (n : ℕ+) :
    R.polySeq P n =
      ((Real.sqrt (n : ℝ) *
        (derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0) ^ ((n : ℝ) / 2) *
        P.eval (n : ℝ) : ℝ) : ℂ) := rfl

private lemma polySeq_sub (P Q : ℝ[X]) : R.polySeq (P - Q) = R.polySeq P - R.polySeq Q := by
  ext n; simp only [polySeq_apply, lp.coeFn_sub, Pi.sub_apply, eval_sub]; push_cast; ring

private lemma polySeq_C_mul (c : ℝ) (P : ℝ[X]) :
    R.polySeq (Polynomial.C c * P) = (c : ℂ) • R.polySeq P := by
  ext n; simp only [polySeq_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, eval_mul, eval_C]
  push_cast; ring

private lemma polySeq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    R.polySeq (∑ i ∈ s, f i) = ∑ i ∈ s, R.polySeq (f i) := by
  classical
  exact Finset.induction_on s (by ext n; simp [polySeq_apply]) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext n; simp only [polySeq_apply, lp.coeFn_add, Pi.add_apply, eval_add]; push_cast; ring

private lemma inner_polySeq (P Q : ℝ[X]) : ⟪R.polySeq P, R.polySeq Q⟫_ℂ = (R.qInner P Q : ℂ) := by
  rw [lp_inner_eq_tsum_star, qInner, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [polySeq_apply, polySeq_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1; have hr := R.ratio_pos.le; rw [rpow_div_two_eq_sqrt_pow hr, weightQ_def]
  have hsq : Real.sqrt (derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0) ^ (n : ℕ) *
      Real.sqrt (derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0) ^ (n : ℕ) =
      (derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0) ^ (n : ℕ) := by
    rw [← mul_pow, Real.mul_self_sqrt hr]
  linear_combination
    (P.eval (n : ℝ) * Q.eval (n : ℝ) * (derivWithin R.d (Set.Ici 0) 0 /
      derivWithin R.b (Set.Ici 0) 0) ^ (n : ℕ)) * Real.mul_self_sqrt (Nat.cast_nonneg (n : ℕ)) +
    (Real.sqrt (n : ℝ) ^ 2 * P.eval (n : ℝ) * Q.eval (n : ℝ)) * hsq

private lemma exists_norm_polySeq_le (P : ℝ[X]) :
    ∃ C > 0, ∀ n : ℕ+,
      ‖R.polySeq P n‖ ≤
        C * (derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0) ^ ((n : ℝ) / 4) := by
  set r := derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0
  have hr0 := R.ratio_pos; have hs0 := Real.sqrt_pos.mpr hr0
  have hρ : Real.sqrt r < r ^ (1 / 4 : ℝ) :=
    Real.sqrt_eq_rpow r ▸ Real.rpow_lt_rpow_of_exponent_gt hr0 R.ratio_lt_one (by norm_num)
  obtain ⟨C, hC, hbd⟩ := exists_abs_eval_mul_pow_le (Polynomial.X * P) hs0 hρ
  refine ⟨C, hC, fun n ↦ ?_⟩
  rw [polySeq_apply, Complex.norm_real, Real.norm_eq_abs, rpow_div_two_eq_sqrt_pow hr0.le,
    rpow_div_four_eq_pow hr0.le, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (pow_nonneg hs0.le _)]
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    nlinarith⟩
  refine le_trans ?_ (hbd n)
  rw [eval_mul, eval_X, abs_mul, abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg _)]
  have : 0 ≤ Real.sqrt r ^ (n : ℕ) * |P.eval (n : ℝ)| := by positivity
  nlinarith

/-- Unnormalized eigenvector $v_m \in \ell^2(\mathbb{Z}_{>0}; \mathbb{C})$ of $\mathcal{M}_0$
corresponding to $-m (b'(0) - d'(0))$ (`\label{fatigue}`). -/
def eigenvectorM0 (m : ℕ+) : l2Seq := R.polySeq (R.orthoPolyM0 m)

lemma eigenvectorM0_apply (m n : ℕ+) :
    R.eigenvectorM0 m n =
      ((Real.sqrt (n : ℝ) *
        (derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0) ^ ((n : ℝ) / 2) *
        (R.orthoPolyM0 m).eval (n : ℝ) : ℝ) : ℂ) := by rfl

lemma eigenvectorM0_ne_zero (m : ℕ+) : R.eigenvectorM0 m ≠ 0 := fun h ↦ by
  have h0 : ⟪R.eigenvectorM0 m, R.eigenvectorM0 m⟫_ℂ = 0 := by rw [h, inner_zero_left]
  rw [eigenvectorM0, R.inner_polySeq, Complex.ofReal_eq_zero] at h0
  exact (R.qInner_self_pos (R.orthoPolyM0_monic m).ne_zero).ne' h0

lemma inner_eigenvectorM0_eq_zero {m m' : ℕ+} (h : m ≠ m') :
    ⟪R.eigenvectorM0 m, R.eigenvectorM0 m'⟫_ℂ = 0 := by
  rw [eigenvectorM0, eigenvectorM0, R.inner_polySeq, Complex.ofReal_eq_zero]
  exact R.orthoPolyM0_orthogonal h

/-- Normalized unit eigenvector $\hat{v}_m = v_m / \|v_m\|$ of $\mathcal{M}_0$. -/
def normEigenvectorM0 (m : ℕ+) : l2Seq := (‖R.eigenvectorM0 m‖ : ℂ)⁻¹ • R.eigenvectorM0 m

lemma normEigenvectorM0_def (m : ℕ+) :
    R.normEigenvectorM0 m = (‖R.eigenvectorM0 m‖ : ℂ)⁻¹ • R.eigenvectorM0 m := by rfl

@[simp, grind =]
lemma norm_normEigenvectorM0 (m : ℕ+) : ‖R.normEigenvectorM0 m‖ = 1 := by
  rw [normEigenvectorM0_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (R.eigenvectorM0_ne_zero m))]

theorem orthonormal_normEigenvectorM0 : Orthonormal ℂ R.normEigenvectorM0 := by
  refine orthonormal_iff_ite.mpr fun m m' ↦ ?_
  by_cases h : m = m'
  · subst h; simp [inner_self_eq_norm_sq_to_K, R.norm_normEigenvectorM0]
  · simp [h, normEigenvectorM0_def, inner_smul_left, inner_smul_right,
      R.inner_eigenvectorM0_eq_zero h]

/-- Exponential decay estimate for the normalized eigenvectors of $\mathcal{M}_0$. -/
theorem exists_norm_normEigenvectorM0_le (m : ℕ+) :
    ∃ C > 0, ∀ n : ℕ+,
      ‖R.normEigenvectorM0 m n‖ ≤
        C * (derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0) ^ ((n : ℝ) / 4) := by
  obtain ⟨C, hC, hbd⟩ := R.exists_norm_polySeq_le (R.orthoPolyM0 m)
  have hnorm_pos : 0 < ‖R.eigenvectorM0 m‖ := norm_pos_iff.mpr (R.eigenvectorM0_ne_zero m)
  refine ⟨‖R.eigenvectorM0 m‖⁻¹ * C, mul_pos (inv_pos.mpr hnorm_pos) hC, fun n ↦ ?_⟩
  rw [normEigenvectorM0_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnorm_pos.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd n) (inv_nonneg.mpr hnorm_pos.le)

/-- Polynomial difference operator conjugated from `formalM0` by $\sqrt{n} (d'(0)/b'(0))^{n/2}$. -/
private def diffOp (P : ℝ[X]) : ℝ[X] :=
  Polynomial.C (derivWithin R.d (Set.Ici 0) 0) * (Polynomial.X + 1) * P.comp (Polynomial.X + 1) +
    Polynomial.C (derivWithin R.b (Set.Ici 0) 0) * (Polynomial.X - 1) * P.comp (Polynomial.X - 1) -
    Polynomial.C (derivWithin R.b (Set.Ici 0) 0 + derivWithin R.d (Set.Ici 0) 0) *
      Polynomial.X * P

private lemma diffOp_C_mul (c : ℝ) (P : ℝ[X]) :
    R.diffOp (Polynomial.C c * P) = Polynomial.C c * R.diffOp P := by
  simp only [diffOp, Polynomial.mul_comp, Polynomial.C_comp]; ring

private lemma diffOp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    R.diffOp (∑ i ∈ s, f i) = ∑ i ∈ s, R.diffOp (f i) := by
  classical
  exact Finset.induction_on s (by simp [diffOp]) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp only [diffOp, Polynomial.add_comp]
    ring

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (i : ℕ) :
    (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i :=
  map_sum (Polynomial.lcoeff ℝ i) f s

private lemma diffOp_X_pow_coeff (k j : ℕ) :
    (R.diffOp (Polynomial.X ^ k)).coeff j =
      if j = k then -((k + 1 : ℝ) * R.rate2)
      else if k < j then 0
      else (R.diffOp (Polynomial.X ^ k)).coeff j := by
  have hrew : R.diffOp (Polynomial.X ^ k) =
      Polynomial.C (derivWithin R.d (Set.Ici 0) 0) * (Polynomial.X + Polynomial.C 1) ^ (k + 1) +
      Polynomial.C (derivWithin R.b (Set.Ici 0) 0) * (Polynomial.X + Polynomial.C (-1)) ^ (k + 1) -
      Polynomial.C (derivWithin R.b (Set.Ici 0) 0 + derivWithin R.d (Set.Ici 0) 0) *
        Polynomial.X ^ (k + 1) := by
    simp only [diffOp, Polynomial.pow_comp, Polynomial.X_comp, map_one, map_neg]; ring
  have hcoeff_addC : ∀ (a : ℝ) (n i : ℕ),
      ((Polynomial.X + Polynomial.C a : ℝ[X]) ^ n).coeff i =
        a ^ (n - i) * ((n.choose i : ℕ) : ℝ) := fun a n i ↦ by
    rw [add_pow, coeff_finset_sum]
    have hterm : ∀ b : ℕ, (Polynomial.X ^ b * Polynomial.C a ^ (n - b) *
        (n.choose b : ℝ[X])).coeff i =
        if b = i then a ^ (n - b) * ((n.choose b : ℕ) : ℝ) else 0 := fun b ↦ by
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul,
        mul_comm (Polynomial.X ^ b), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : b = i
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) i]
    by_cases hi : i ≤ n
    · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hi)]
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hi), Nat.cast_zero, mul_zero]
      simp [show ¬ i < n + 1 by omega]
  split_ifs with hjk hkj
  · subst hjk
    rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hcoeff_addC, hcoeff_addC,
      Polynomial.coeff_X_pow, one_pow, one_mul, Nat.add_sub_cancel_left, pow_one,
      Nat.choose_succ_self_right, R.rate2_def]
    simp only [show ¬ j = j + 1 by omega, ↓reduceIte, mul_zero, sub_zero]; push_cast; ring
  · rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hcoeff_addC, hcoeff_addC,
      Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkj) with rfl | hgt
    · simp only [↓reduceIte, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]; ring
    · simp [show ¬ j = k + 1 by omega, Nat.choose_eq_zero_of_lt hgt]
  · rfl

private lemma diffOp_monic_sub_coeff_eq_zero {P : ℝ[X]} (hP : P.Monic) (j : ℕ)
    (hj : P.natDegree ≤ j) :
    (R.diffOp P - Polynomial.C (-(((P.natDegree + 1 : ℕ) : ℝ) * R.rate2)) * P).coeff j = 0 := by
  have hD : (R.diffOp P).coeff j =
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (R.diffOp (Polynomial.X ^ i)).coeff j := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [R.diffOp_sum, coeff_finset_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [R.diffOp_C_mul, Polynomial.coeff_C_mul]
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hD]
  rcases eq_or_lt_of_le hj with rfl | hgt
  · rw [Finset.sum_eq_single P.natDegree]
    · rw [hP.coeff_natDegree, one_mul, mul_one, R.diffOp_X_pow_coeff]
      simp only [↓reduceIte]; push_cast; ring
    · intro i hi hne
      have hilt : i < P.natDegree :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      rw [R.diffOp_X_pow_coeff]; simp [hilt.ne', hilt]
    · intro habs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) habs
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, sub_zero]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hilt : i < j := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt hgt
      rw [R.diffOp_X_pow_coeff]; simp [hilt.ne', hilt]

private lemma formalM0_polySeq (P : ℝ[X]) (n : ℕ+) :
    R.formalM0 (fun m ↦ R.polySeq P m) n = R.polySeq (R.diffOp P) n := by
  set α := derivWithin R.b (Set.Ici 0) 0; set β := derivWithin R.d (Set.Ici 0) 0; set r := β / α
  have hα : 0 < α := R.derivWithin_b_zero_pos
  have hβ : 0 < β := R.derivWithin_d_zero_pos
  have hr : 0 < r := R.ratio_pos
  have hterm_up :
      R.m0OffDiag n * (Real.sqrt (((n + 1 : ℕ+) : ℕ) : ℝ) * r ^ ((((n + 1 : ℕ+) : ℕ) : ℝ) / 2) *
        P.eval (((n + 1 : ℕ+) : ℕ) : ℝ)) =
      Real.sqrt (n : ℝ) * r ^ ((n : ℝ) / 2) * (β * ((n : ℝ) + 1) * P.eval ((n : ℝ) + 1)) := by
    rw [pnat_add_one_coe_real, rpow_div_two_eq_sqrt_pow hr.le,
      show (((n : ℝ) + 1) / 2) = (((n + 1 : ℕ) : ℝ) / 2) by push_cast; rfl,
      rpow_div_two_eq_sqrt_pow hr.le, pow_succ]; dsimp only [m0OffDiag]
    rw [Real.sqrt_mul (by positivity : 0 ≤ α * β * (n : ℝ)),
      Real.sqrt_mul (by positivity : 0 ≤ α * β)]
    have h2 : Real.sqrt (α * β) * Real.sqrt r = β := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ α * β),
        show α * β * r = β ^ 2 by dsimp [r]; field_simp [hα.ne'], Real.sqrt_sq hβ.le]
    linear_combination
      (Real.sqrt (n : ℝ) * Real.sqrt r ^ (n : ℕ) * Real.sqrt ((n : ℝ) + 1) ^ 2 *
        P.eval ((n : ℝ) + 1)) * h2 +
      (Real.sqrt (n : ℝ) * Real.sqrt r ^ (n : ℕ) * β * P.eval ((n : ℝ) + 1)) *
        Real.mul_self_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)
  have hterm_dn :
      (if (1 : ℕ+) < n then R.m0OffDiag (n - 1) * (Real.sqrt (((n - 1 : ℕ+) : ℕ) : ℝ) *
        r ^ ((((n - 1 : ℕ+) : ℕ) : ℝ) / 2) * P.eval (((n - 1 : ℕ+) : ℕ) : ℝ)) else 0) =
      Real.sqrt (n : ℝ) * r ^ ((n : ℝ) / 2) * (α * ((n : ℝ) - 1) * P.eval ((n : ℝ) - 1)) := by
    by_cases h1n : (1 : ℕ+) < n
    · simp only [h1n, ↓reduceIte, R.m0OffDiag_sub_one h1n, pnat_sub_one_coe_real h1n]
      have hn1_pos : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast h1n
        linarith
      have hpow_eq : Real.sqrt r ^ (n : ℕ) = Real.sqrt r ^ ((n : ℕ) - 1) * Real.sqrt r := by
        conv_lhs => rw [← Nat.sub_add_cancel n.pos, pow_succ]
      rw [rpow_div_two_eq_sqrt_pow hr.le, show ((n : ℝ) - 1) / 2 = (((n : ℕ) - 1 : ℕ) : ℝ) / 2 by
          rw [Nat.cast_sub n.pos, Nat.cast_one],
        rpow_div_two_eq_sqrt_pow hr.le, hpow_eq,
        Real.sqrt_mul (by positivity : 0 ≤ α * β * (n : ℝ)),
        Real.sqrt_mul (by positivity : 0 ≤ α * β)]
      have h2 : Real.sqrt (α * β) = α * Real.sqrt r := by
        rw [show α * β = α ^ 2 * r by dsimp [r]; field_simp [hα.ne'],
          Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
      linear_combination
        (Real.sqrt (n : ℝ) * Real.sqrt r ^ ((n : ℕ) - 1) * Real.sqrt ((n : ℝ) - 1) ^ 2 *
          P.eval ((n : ℝ) - 1)) * h2 +
        (Real.sqrt (n : ℝ) * Real.sqrt r ^ ((n : ℕ) - 1) * α * Real.sqrt r *
          P.eval ((n : ℝ) - 1)) * Real.mul_self_sqrt hn1_pos
    · simp only [h1n, ↓reduceIte]
      have hn_eq : (n : ℝ) = 1 := by exact_mod_cast le_antisymm (not_lt.mp h1n) n.pos
      simp [hn_eq]
  have hreal :
      R.m0OffDiag n * (Real.sqrt (((n + 1 : ℕ+) : ℕ) : ℝ) * r ^ ((((n + 1 : ℕ+) : ℕ) : ℝ) / 2) *
          P.eval (((n + 1 : ℕ+) : ℕ) : ℝ)) +
        (if (1 : ℕ+) < n then R.m0OffDiag (n - 1) * (Real.sqrt (((n - 1 : ℕ+) : ℕ) : ℝ) *
          r ^ ((((n - 1 : ℕ+) : ℕ) : ℝ) / 2) * P.eval (((n - 1 : ℕ+) : ℕ) : ℝ)) else 0) -
        R.m0Diag n * (Real.sqrt (n : ℝ) * r ^ ((n : ℝ) / 2) * P.eval (n : ℝ)) =
      Real.sqrt (n : ℝ) * r ^ ((n : ℝ) / 2) * (R.diffOp P).eval (n : ℝ) := by
    rw [hterm_up, hterm_dn]; dsimp only [diffOp, m0Diag]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_comp]; ring
  simp only [R.formalM0_eq_offDiag, polySeq_apply]
  have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
  by_cases h1n : (1 : ℕ+) < n <;> simp only [h1n, ↓reduceIte] at hC ⊢ <;>
    simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero]
      using hC

private lemma polySeq_mem_opM0_domain_and_apply (P : ℝ[X]) :
    ∃ hP : R.polySeq P ∈ R.opM0.domain, R.opM0 ⟨R.polySeq P, hP⟩ = R.polySeq (R.diffOp P) := by
  obtain ⟨C, _, hbd⟩ := R.exists_norm_polySeq_le P
  have hr := R.ratio_pos
  exact R.mem_opM0_domain_of_decay (C := C) (fun n ↦ (R.formalM0_polySeq P n).symm)
    (Real.rpow_pos_of_pos hr (1 / 4 : ℝ)) (Real.rpow_lt_one hr.le R.ratio_lt_one (by norm_num))
    fun n ↦ by simpa only [rpow_div_four_eq_pow hr.le] using hbd n

/-- Every `eigenvectorM0 m` lies in the domain of `opM0`. -/
theorem eigenvectorM0_mem_opM0_domain (m : ℕ+) : R.eigenvectorM0 m ∈ R.opM0.domain :=
  (R.polySeq_mem_opM0_domain_and_apply (R.orthoPolyM0 m)).1

/-- Recursive degree-reduction proof (`\label{specdeux}`): each `eigenvectorM0 m` is an
eigenvector of `opM0` with eigenvalue $-m (b'(0) - d'(0))$. -/
theorem opM0_eigenvectorM0 (m : ℕ+) :
    R.opM0 ⟨R.eigenvectorM0 m, R.eigenvectorM0_mem_opM0_domain m⟩ =
      (-((m : ℝ) * R.rate2) : ℂ) • R.eigenvectorM0 m := by
  suffices h : ∀ k : ℕ,
      R.opM0 ⟨R.eigenvectorM0 (natEquivPNat k), R.eigenvectorM0_mem_opM0_domain _⟩ =
        (-(((natEquivPNat k : ℕ) : ℝ) * R.rate2) : ℂ) • R.eigenvectorM0 (natEquivPNat k) by
    rw [← natEquivPNat.right_inv m]; exact h ((m : ℕ) - 1)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let m : ℕ+ := natEquivPNat k
    have hdeg : (R.orthoPolyM0 m).natDegree = k := by
      rw [R.orthoPolyM0_natDegree]; exact Nat.add_sub_cancel k 1
    let Rm : ℝ[X] :=
      R.diffOp (R.orthoPolyM0 m) - Polynomial.C (-((m : ℝ) * R.rate2)) * R.orthoPolyM0 m
    have hRm_coeff : ∀ j : ℕ, k ≤ j → Rm.coeff j = 0 := fun j hj ↦ by
      have hc := R.diffOp_monic_sub_coeff_eq_zero (R.orthoPolyM0_monic m) j (hdeg.symm ▸ hj)
      rw [hdeg] at hc; simpa only [Rm, show ((k + 1 : ℕ) : ℝ) = (m : ℝ) from rfl] using hc
    have hact : R.opM0 ⟨R.eigenvectorM0 m, R.eigenvectorM0_mem_opM0_domain m⟩ -
        (-((m : ℝ) * R.rate2) : ℂ) • R.eigenvectorM0 m = R.polySeq Rm := by
      have h1 : R.opM0 ⟨R.eigenvectorM0 m, R.eigenvectorM0_mem_opM0_domain m⟩ =
          R.polySeq (R.diffOp (R.orthoPolyM0 m)) :=
        (R.polySeq_mem_opM0_domain_and_apply (R.orthoPolyM0 m)).2
      rw [h1, show (-((m : ℝ) * R.rate2) : ℂ) = (((-((m : ℝ) * R.rate2) : ℝ) : ℂ)) by
          push_cast; ring,
        show R.eigenvectorM0 m = R.polySeq (R.orthoPolyM0 m) from rfl,
        ← R.polySeq_C_mul, ← R.polySeq_sub]
    cases k with
    | zero =>
      have hRm0 : Rm = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ by
        simpa [Polynomial.coeff_zero] using hRm_coeff j (Nat.zero_le j))
      exact sub_eq_zero.mp (by rw [hact, hRm0]; ext n; simp [polySeq_apply])
    | succ k' =>
      obtain ⟨c, hc⟩ := R.exists_poly_eq_sum_orthoPolyM0 k' Rm <|
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦
          hRm_coeff j (Nat.succ_le_of_lt hj)
      have hspan : R.polySeq Rm =
          ∑ j : Fin (k' + 1), (c j : ℂ) • R.eigenvectorM0 (natEquivPNat j.1) := by
        rw [hc, R.polySeq_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [R.polySeq_C_mul]; rfl
      have hself : ⟪R.polySeq Rm, R.polySeq Rm⟫_ℂ = 0 := by
        nth_rw 1 [hspan]; rw [sum_inner]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : natEquivPNat j.1 ≠ m := fun h ↦ by
          have : j.1 + 1 = k' + 1 + 1 := congrArg PNat.val h; omega
        rw [inner_smul_left, ← hact, inner_sub_right, inner_smul_right,
          R.inner_eigenvectorM0_eq_zero hne, mul_zero, sub_zero, ← R.opM0_isFormalAdjoint
            ⟨R.eigenvectorM0 (natEquivPNat j.1), R.eigenvectorM0_mem_opM0_domain _⟩
            ⟨R.eigenvectorM0 m, R.eigenvectorM0_mem_opM0_domain m⟩,
          ih j.1 j.2, inner_smul_left, R.inner_eigenvectorM0_eq_zero hne, mul_zero, mul_zero]
      exact sub_eq_zero.mp (hact.trans (inner_self_eq_zero.mp hself))

theorem normEigenvectorM0_mem_opM0_domain (m : ℕ+) : R.normEigenvectorM0 m ∈ R.opM0.domain :=
  R.opM0.domain.smul_mem _ (R.eigenvectorM0_mem_opM0_domain m)

theorem opM0_normEigenvectorM0 (m : ℕ+) :
    R.opM0 ⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_opM0_domain m⟩ =
      (-((m : ℝ) * R.rate2) : ℂ) • R.normEigenvectorM0 m := by
  have hsub : (⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_opM0_domain m⟩ : R.opM0.domain) =
      (‖R.eigenvectorM0 m‖ : ℂ)⁻¹ • ⟨R.eigenvectorM0 m, R.eigenvectorM0_mem_opM0_domain m⟩ :=
    Subtype.ext rfl
  rw [hsub, LinearPMap.map_smul, R.opM0_eigenvectorM0 m, smul_comm, normEigenvectorM0_def]

end OrthoPolyAndEigenvectors

end BirthDeathRates

end Papers.arxiv_2204_10748

end
