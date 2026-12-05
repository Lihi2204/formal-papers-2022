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

public import «Papers».arxiv_2204_10748.Defs
public import PaperLib.Analysis.UnboundedOperator.Friedrichs
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Discrete Jacobi Operator, Core Symmetry, and Essential Self-Adjointness

This module formalizes Section 3.1 (lines 518–541) of Chazottes–Collet–Méléard
(arXiv:2204.10748):

* Finitely supported sequences `c00Submodule` as a dense core in `l2Seq`;
* Formal difference operators `BirthDeathRates.formalLK` ($\mathcal{L}_K$) and
  `BirthDeathRates.formalLKB` ($L_K$) together with the conjugation identity
  $\mathcal{L}_K \circ (\Pi^{(K)})^{1/2} = (\Pi^{(K)})^{1/2} \circ L_K$;
* The symmetric core operator `BirthDeathRates.calLKCore`, its weighted Dirichlet identity and
  nonnegativity of $-\mathcal{L}_K$, essential self-adjointness on `c00Submodule`, the
  self-adjoint closure `BirthDeathRates.calLK`, and its explicit maximal domain characterization
  including membership of all exponentially decaying sequences.

The potential lower bounds, repaired discrete Dirichlet form, and modified Sobolev bound are
proved in `Papers.«arxiv-2204.10748».DiscreteDirichlet`.

## Main declarations

* `Papers.«arxiv-2204.10748».c00Submodule`, `Papers.«arxiv-2204.10748».dense_c00Submodule`:
  finitely supported sequences in `l2Seq` and their density.
* `Papers.«arxiv-2204.10748».BirthDeathRates.formalLK`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.formalLKB`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.formalLK_sqrt_piWeight_mul`: formal Jacobi and
  birth-and-death difference operators and conjugation identity.
* `Papers.«arxiv-2204.10748».BirthDeathRates.calLKCore`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.calLKCore_isFormalAdjoint`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.neg_inner_calLKCore_eq_weighted_dirichlet`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.neg_calLKCore_isNonnegative`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.calLKCore_isEssentiallySelfAdjoint`: core symmetric
  operator, weighted Dirichlet form, nonnegativity, and essential self-adjointness.
* `Papers.«arxiv-2204.10748».BirthDeathRates.calLK`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.isSelfAdjoint_calLK`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.calLK_eq_adjoint_calLKCore`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.neg_calLK_isNonnegative`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.mem_calLK_domain_iff`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.calLK_apply`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.mem_calLK_domain_of_exp_decay`: self-adjoint closure,
  maximal domain characterization, and exponential-decay inclusion.

## Source correspondence

* `\label{pre-LK}`, Section 3.1 (lines 518–541): `c00Submodule`, `BirthDeathRates.formalLK`,
  `BirthDeathRates.formalLKB`, `BirthDeathRates.formalLK_sqrt_piWeight_mul`,
  `BirthDeathRates.calLKCore`, `BirthDeathRates.calLK`, `BirthDeathRates.isSelfAdjoint_calLK`,
  `BirthDeathRates.mem_calLK_domain_iff`, `BirthDeathRates.calLK_apply`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2204_10748

section IndexingHelpers

private def pnatOfNat (k : ℕ) : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩

private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun := pnatOfNat
  invFun n := (n : ℕ) - 1
  left_inv k := by simp [pnatOfNat]
  right_inv n := PNat.eq (by
    change ((n : ℕ) - 1) + 1 = (n : ℕ)
    exact Nat.sub_add_cancel n.pos)

private lemma pnatOfNat_zero : pnatOfNat 0 = 1 := rfl

private lemma pnatOfNat_succ (k : ℕ) : pnatOfNat (k + 1) = pnatOfNat k + 1 :=
  PNat.eq rfl

private lemma one_lt_pnatOfNat_succ (k : ℕ) : (1 : ℕ+) < pnatOfNat (k + 1) := by
  change 1 < k + 2
  omega

private lemma pnat_sub_one_val {n : ℕ+} (hn : 1 < n) : ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by
  simp [PNat.sub_coe, hn]

private lemma pnatOfNat_succ_sub_one (k : ℕ) : pnatOfNat (k + 1) - 1 = pnatOfNat k := by
  apply PNat.eq
  rw [pnat_sub_one_val (one_lt_pnatOfNat_succ k)]
  change (k + 2) - 1 = k + 1
  omega

private lemma pnat_sub_one_add_one {n : ℕ+} (hn : 1 < n) : (n - 1) + 1 = n := by
  apply PNat.eq
  rw [PNat.add_coe, pnat_sub_one_val hn]
  have h1 : 1 < (n : ℕ) := hn
  change ((n : ℕ) - 1) + 1 = (n : ℕ)
  omega

private lemma pnat_add_one_sub_one (n : ℕ+) : (n + 1) - 1 = n := by
  apply PNat.eq
  have h1 : (1 : ℕ+) < n + 1 := by
    change 1 < (n : ℕ) + 1
    exact Nat.lt_succ_of_le n.pos
  rw [pnat_sub_one_val h1]
  change ((n : ℕ) + 1) - 1 = (n : ℕ)
  omega

private lemma tsum_pnat_eq_tsum_nat {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : ℕ+ → E) : ∑' n : ℕ+, f n = ∑' k : ℕ, f (pnatOfNat k) :=
  (natEquivPNat.tsum_eq f).symm

private lemma summable_pnat_iff_nat {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ+ → E} : Summable f ↔ Summable (fun k : ℕ ↦ f (pnatOfNat k)) :=
  (natEquivPNat.summable_iff (f := f)).symm

private lemma tsum_pnat_eq_sum_range {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ+ → E} {N : ℕ} (hN : ∀ n : ℕ+, N < (n : ℕ) → f n = 0) :
    ∑' n : ℕ+, f n = ∑ k ∈ Finset.range N, f (pnatOfNat k) := by
  rw [tsum_pnat_eq_tsum_nat, tsum_eq_sum (s := Finset.range N)]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  exact hN (pnatOfNat k) (by change N < k + 1; omega)

private lemma memℓp_two_iff_summable_norm_sq {f : ℕ+ → ℂ} :
    Memℓp f 2 ↔ Summable (fun n : ℕ+ ↦ ‖f n‖ ^ 2) := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma memℓp_two_of_finite_support {f : ℕ+ → ℂ} (hf : Set.Finite {n : ℕ+ | f n ≠ 0}) :
    Memℓp f 2 := by
  rw [memℓp_two_iff_summable_norm_sq]
  refine summable_of_ne_finset_zero (s := hf.toFinset) fun n hn ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hn
  simp [hn]

private lemma complex_inner_eq (z w : ℂ) : ⟪z, w⟫_ℂ = starRingEnd ℂ z * w := by
  rw [RCLike.inner_apply, mul_comm]

private lemma pmap_congr_fun {T S : l2Seq →ₗ.[ℂ] l2Seq} (h : T = S) {x : l2Seq}
    (hxT : x ∈ T.domain) (hxS : x ∈ S.domain) : T ⟨x, hxT⟩ = S ⟨x, hxS⟩ :=
  (LinearPMap.ext_iff.mp h).2 (x := x) (hf := hxT) (hg := hxS)

end IndexingHelpers

section C00Submodule

/-- The subspace $c_{00} \subset \ell^2(\mathbb{Z}_{>0}; \mathbb{C})$ of finitely supported
complex sequences. -/
def c00Submodule : Submodule ℂ l2Seq where
  carrier := {v : l2Seq | Set.Finite {n : ℕ+ | v n ≠ 0}}
  zero_mem' := by
    change Set.Finite {n : ℕ+ | (0 : l2Seq) n ≠ 0}
    simp
  add_mem' {u v} hu hv := by
    change Set.Finite {n : ℕ+ | (u + v) n ≠ 0}
    refine (hu.union hv).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, lp.coeFn_add, Pi.add_apply] at hn
    by_contra h
    rw [Set.mem_union, not_or] at h
    simp only [Set.mem_ofPred_eq, not_not] at h
    exact hn (by rw [h.1, h.2, add_zero])
  smul_mem' c {v} hv := by
    change Set.Finite {n : ℕ+ | (c • v) n ≠ 0}
    refine hv.subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hn
    exact right_ne_zero_of_mul hn

@[simp, grind =]
lemma mem_c00Submodule_iff (v : l2Seq) :
    v ∈ c00Submodule ↔ Set.Finite {n : ℕ+ | v n ≠ 0} := by rfl

/-- Standard basis vector `lp.single 2 n c` belongs to `c00Submodule`. -/
lemma lp_single_mem_c00Submodule (n : ℕ+) (c : ℂ) :
    lp.single 2 n c ∈ c00Submodule := by
  rw [mem_c00Submodule_iff]
  refine (Set.finite_singleton n).subset fun m hm ↦ ?_
  rw [Set.mem_ofPred_eq] at hm
  by_contra hne
  exact hm (lp.single_apply_ne (E := fun _ : ℕ+ ↦ ℂ) 2 n c hne)

/-- The finitely supported sequences `c00Submodule` are dense in `l2Seq`. -/
theorem dense_c00Submodule : Dense (c00Submodule : Set l2Seq) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  ext n
  have h0 : ⟪lp.single 2 n (1 : ℂ), y⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal c00Submodule y).mp hy _ (lp_single_mem_c00Submodule n 1)
  rw [lp.inner_single_left] at h0
  simpa using h0

/-- Every sequence in `c00Submodule` vanishes strictly beyond a finite threshold. -/
theorem exists_eq_zero_of_gt_of_mem_c00Submodule {v : l2Seq} (hv : v ∈ c00Submodule) :
    ∃ N : ℕ, ∀ n : ℕ+, N < (n : ℕ) → v n = 0 := by
  rw [mem_c00Submodule_iff] at hv
  refine ⟨hv.toFinset.sup (fun n : ℕ+ ↦ (n : ℕ)), fun n hn ↦ ?_⟩
  by_contra hne
  have hmem : n ∈ hv.toFinset := hv.mem_toFinset.mpr hne
  exact (Finset.le_sup (f := fun m : ℕ+ ↦ (m : ℕ)) hmem).not_gt hn

end C00Submodule

namespace BirthDeathRates

variable (R : BirthDeathRates)

section FormalOperators

/-- Formal symmetric Jacobi difference operator $\mathcal{L}_K$ (Section 3.1, lines 531–534):
$(\mathcal{L}_K v)(n) = \sqrt{\lambda_n^{(K)} \mu_{n+1}^{(K)}} v(n+1) +
\sqrt{\lambda_{n-1}^{(K)} \mu_n^{(K)}} v(n-1) \mathbf{1}_{\{n > 1\}} -
(\lambda_n^{(K)} + \mu_n^{(K)}) v(n)$. -/
def formalLK (K : ℕ+) (v : ℕ+ → ℂ) (n : ℕ+) : ℂ :=
  (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) * v (n + 1) +
    (if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) * v (n - 1) else 0) -
    ((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * v n

lemma formalLK_def (K : ℕ+) (v : ℕ+ → ℂ) (n : ℕ+) :
    R.formalLK K v n =
      (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) * v (n + 1) +
        (if 1 < n then
          (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) * v (n - 1)
        else 0) -
        ((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * v n := by rfl

@[simp, grind =]
lemma formalLK_one (K : ℕ+) (v : ℕ+ → ℂ) :
    R.formalLK K v 1 =
      (Real.sqrt (R.lambdaRate K 1 * R.muRate K 2) : ℂ) * v 2 -
        ((R.lambdaRate K 1 + R.muRate K 1 : ℝ) : ℂ) * v 1 := by
  have h12 : (1 + 1 : ℕ+) = 2 := rfl
  simp [formalLK, h12]

lemma formalLK_of_one_lt (K : ℕ+) (v : ℕ+ → ℂ) {n : ℕ+} (hn : 1 < n) :
    R.formalLK K v n =
      (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) * v (n + 1) +
        (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) * v (n - 1) -
        ((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * v n := by
  simp [formalLK, hn]

lemma formalLK_add (K : ℕ+) (v w : ℕ+ → ℂ) (n : ℕ+) :
    R.formalLK K (v + w) n = R.formalLK K v n + R.formalLK K w n := by
  simp only [formalLK, Pi.add_apply]
  split_ifs <;> ring

lemma formalLK_smul (K : ℕ+) (c : ℂ) (v : ℕ+ → ℂ) (n : ℕ+) :
    R.formalLK K (c • v) n = c * R.formalLK K v n := by
  simp only [formalLK, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma formalLK_conj (K : ℕ+) (v : ℕ+ → ℂ) (n : ℕ+) :
    R.formalLK K (fun m ↦ starRingEnd ℂ (v m)) n = starRingEnd ℂ (R.formalLK K v n) := by
  simp only [formalLK]
  split_ifs <;> simp [map_sub, map_add, map_mul, Complex.conj_ofReal]

/-- Formal birth-and-death generator $L_K$ killed at $0$ (Section 1.2):
$(L_K w)(n) = \lambda_n^{(K)} (w(n+1) - w(n)) +
\mu_n^{(K)} (w(n-1) \mathbf{1}_{\{n > 1\}} - w(n))$. -/
def formalLKB (K : ℕ+) (w : ℕ+ → ℂ) (n : ℕ+) : ℂ :=
  (R.lambdaRate K n : ℂ) * (w (n + 1) - w n) +
    (R.muRate K n : ℂ) * ((if 1 < n then w (n - 1) else 0) - w n)

lemma formalLKB_def (K : ℕ+) (w : ℕ+ → ℂ) (n : ℕ+) :
    R.formalLKB K w n =
      (R.lambdaRate K n : ℂ) * (w (n + 1) - w n) +
        (R.muRate K n : ℂ) * ((if 1 < n then w (n - 1) else 0) - w n) := by rfl

@[simp, grind =]
lemma formalLKB_one (K : ℕ+) (w : ℕ+ → ℂ) :
    R.formalLKB K w 1 =
      (R.lambdaRate K 1 : ℂ) * (w 2 - w 1) - (R.muRate K 1 : ℂ) * w 1 := by
  have h12 : (1 + 1 : ℕ+) = 2 := rfl
  simp [formalLKB, h12]
  ring

lemma formalLKB_of_one_lt (K : ℕ+) (w : ℕ+ → ℂ) {n : ℕ+} (hn : 1 < n) :
    R.formalLKB K w n =
      (R.lambdaRate K n : ℂ) * (w (n + 1) - w n) +
        (R.muRate K n : ℂ) * (w (n - 1) - w n) := by
  simp [formalLKB, hn]

private lemma sqrt_lambda_mu_mul_sqrt_pi_succ (K n : ℕ+) :
    Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * Real.sqrt (R.piWeight K (n + 1)) =
      R.lambdaRate K n * Real.sqrt (R.piWeight K n) := by
  rw [← Real.sqrt_mul (mul_pos (R.lambdaRate_pos K n) (R.muRate_pos K (n + 1))).le, mul_assoc,
    ← R.lambdaRate_mul_piWeight K n, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (R.lambdaRate_pos K n).le]

private lemma sqrt_lambda_pred_mu_mul_sqrt_pi_pred (K : ℕ+) {n : ℕ+} (hn : 1 < n) :
    Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) * Real.sqrt (R.piWeight K (n - 1)) =
      R.muRate K n * Real.sqrt (R.piWeight K n) := by
  have hstep : R.lambdaRate K (n - 1) * R.piWeight K (n - 1) = R.muRate K n * R.piWeight K n := by
    simpa only [pnat_sub_one_add_one hn] using R.lambdaRate_mul_piWeight K (n - 1)
  rw [← Real.sqrt_mul (mul_pos (R.lambdaRate_pos K (n - 1)) (R.muRate_pos K n)).le,
    mul_right_comm, hstep, mul_right_comm, ← sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (R.muRate_pos K n).le]

/-- Conjugation identity $\mathcal{L}_K \circ (\Pi^{(K)})^{1/2} = (\Pi^{(K)})^{1/2} \circ L_K$
(Section 3.1, line 522). -/
theorem formalLK_sqrt_piWeight_mul (K : ℕ+) (w : ℕ+ → ℂ) (n : ℕ+) :
    R.formalLK K (fun m ↦ (Real.sqrt (R.piWeight K m) : ℂ) * w m) n =
      (Real.sqrt (R.piWeight K n) : ℂ) * R.formalLKB K w n := by
  have h1 : (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) *
      ((Real.sqrt (R.piWeight K (n + 1)) : ℂ) * w (n + 1)) =
      (Real.sqrt (R.piWeight K n) : ℂ) * ((R.lambdaRate K n : ℂ) * w (n + 1)) := by
    rw [← mul_assoc, ← Complex.ofReal_mul, R.sqrt_lambda_mu_mul_sqrt_pi_succ K n,
      Complex.ofReal_mul]
    ring
  by_cases hn : 1 < n
  · rw [R.formalLK_of_one_lt K _ hn, R.formalLKB_of_one_lt K _ hn, h1]
    have h2 : (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) *
        ((Real.sqrt (R.piWeight K (n - 1)) : ℂ) * w (n - 1)) =
        (Real.sqrt (R.piWeight K n) : ℂ) * ((R.muRate K n : ℂ) * w (n - 1)) := by
      rw [← mul_assoc, ← Complex.ofReal_mul, R.sqrt_lambda_pred_mu_mul_sqrt_pi_pred K hn,
        Complex.ofReal_mul]
      ring
    rw [h2, Complex.ofReal_add]
    ring
  · have hn1 : n = 1 := le_antisymm (not_lt.mp hn) n.pos
    subst hn1
    have h12 : (1 + 1 : ℕ+) = 2 := rfl
    rw [R.formalLK_one, R.formalLKB_one]
    rw [h12] at h1
    rw [h1, Complex.ofReal_add]
    ring

end FormalOperators

section CoreAndSelfAdjoint

private lemma formalLK_eq_zero_of_gt (K : ℕ+) {v : ℕ+ → ℂ} {N : ℕ}
    (hN : ∀ n : ℕ+, N < (n : ℕ) → v n = 0) {n : ℕ+} (hn : N + 1 < (n : ℕ)) :
    R.formalLK K v n = 0 := by
  have h1lt : 1 < n := by change 1 < (n : ℕ); omega
  simp [R.formalLK_of_one_lt K _ h1lt, hN n (by omega),
    hN (n + 1) (by change N < (n : ℕ) + 1; omega),
    hN (n - 1) (by rw [pnat_sub_one_val h1lt]; omega)]

private lemma formalLK_finite_support_of_mem_c00 (K : ℕ+) {v : l2Seq} (hv : v ∈ c00Submodule) :
    Set.Finite {n : ℕ+ | R.formalLK K (fun m ↦ v m) n ≠ 0} := by
  obtain ⟨N, hN⟩ := exists_eq_zero_of_gt_of_mem_c00Submodule hv
  refine ((Finset.range (N + 1)).image pnatOfNat).finite_toSet.subset fun n hn ↦ ?_
  change R.formalLK K (fun m ↦ v m) n ≠ 0 at hn
  rw [Finset.mem_coe, Finset.mem_image]
  by_contra hnot
  have hgt : N + 1 < (n : ℕ) := by
    by_contra hle
    refine hnot ⟨(n : ℕ) - 1, Finset.mem_range.mpr (by have := n.pos; omega),
      PNat.eq (by change ((n : ℕ) - 1) + 1 = (n : ℕ); exact Nat.sub_add_cancel n.pos)⟩
  exact hn (R.formalLK_eq_zero_of_gt K hN hgt)

/-- The core symmetric operator $\mathcal{L}_K$ defined on the dense subspace `c00Submodule`
of finitely supported sequences. -/
def calLKCore (K : ℕ+) : l2Seq →ₗ.[ℂ] l2Seq where
  domain := c00Submodule
  toFun :=
    { toFun := fun v ↦
        ⟨R.formalLK K (fun n ↦ (v : l2Seq) n),
          memℓp_two_of_finite_support (R.formalLK_finite_support_of_mem_c00 K v.2)⟩
      map_add' := fun u v ↦ by
        ext n
        exact R.formalLK_add K (fun m ↦ (u : l2Seq) m) (fun m ↦ (v : l2Seq) m) n
      map_smul' := fun c v ↦ by
        ext n
        exact R.formalLK_smul K c (fun m ↦ (v : l2Seq) m) n }

@[simp, grind =]
lemma calLKCore_domain (K : ℕ+) : (R.calLKCore K).domain = c00Submodule := by rfl

@[simp, grind =]
lemma calLKCore_apply (K : ℕ+) (v : (R.calLKCore K).domain) (n : ℕ+) :
    (R.calLKCore K v : l2Seq) n = R.formalLK K (fun m ↦ (v : l2Seq) m) n := by rfl

lemma dense_calLKCore_domain (K : ℕ+) : Dense ((R.calLKCore K).domain : Set l2Seq) :=
  dense_c00Submodule

private lemma green_identity_range (K : ℕ+) (u v : ℕ+ → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        (starRingEnd ℂ (u (pnatOfNat k)) * R.formalLK K v (pnatOfNat k) -
          starRingEnd ℂ (R.formalLK K u (pnatOfNat k)) * v (pnatOfNat k)) =
      (Real.sqrt (R.lambdaRate K (pnatOfNat m) * R.muRate K (pnatOfNat m + 1)) : ℂ) *
        (starRingEnd ℂ (u (pnatOfNat m)) * v (pnatOfNat m + 1) -
          starRingEnd ℂ (u (pnatOfNat m + 1)) * v (pnatOfNat m)) := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pnatOfNat_zero]
    have h12 : (1 + 1 : ℕ+) = 2 := rfl
    rw [h12, R.formalLK_one, R.formalLK_one]
    simp only [map_sub, map_mul, Complex.conj_ofReal]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hlt : 1 < pnatOfNat (m + 1) := one_lt_pnatOfNat_succ m
    rw [R.formalLK_of_one_lt K _ hlt, R.formalLK_of_one_lt K _ hlt,
      pnatOfNat_succ_sub_one, pnatOfNat_succ]
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal]
    ring

/-- The core operator `R.calLKCore K` is symmetric on `c00Submodule`. -/
theorem calLKCore_isFormalAdjoint (K : ℕ+) :
    (R.calLKCore K).IsFormalAdjoint (R.calLKCore K) := by
  intro u v
  obtain ⟨Nu, hNu⟩ := exists_eq_zero_of_gt_of_mem_c00Submodule u.2
  obtain ⟨Nv, hNv⟩ := exists_eq_zero_of_gt_of_mem_c00Submodule v.2
  let M : ℕ := max Nu Nv + 1
  have hu0 : ∀ n : ℕ+, M < (n : ℕ) → (u : l2Seq) n = 0 := fun n hn ↦ hNu n (by omega)
  have hv0 : ∀ n : ℕ+, M < (n : ℕ) → (v : l2Seq) n = 0 := fun n hn ↦ hNv n (by omega)
  have hLHS : ⟪R.calLKCore K u, (v : l2Seq)⟫_ℂ =
      ∑ k ∈ Finset.range (M + 1),
        starRingEnd ℂ (R.formalLK K (fun m ↦ (u : l2Seq) m) (pnatOfNat k)) *
          (v : l2Seq) (pnatOfNat k) := by
    rw [lp.inner_eq_tsum, tsum_pnat_eq_sum_range (N := M + 1)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [R.calLKCore_apply, complex_inner_eq]
    · intro n hn
      rw [hv0 n (by omega), inner_zero_right]
  have hRHS : ⟪(u : l2Seq), R.calLKCore K v⟫_ℂ =
      ∑ k ∈ Finset.range (M + 1),
        starRingEnd ℂ ((u : l2Seq) (pnatOfNat k)) *
          R.formalLK K (fun m ↦ (v : l2Seq) m) (pnatOfNat k) := by
    rw [lp.inner_eq_tsum, tsum_pnat_eq_sum_range (N := M + 1)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [R.calLKCore_apply, complex_inner_eq]
    · intro n hn
      rw [hu0 n (by omega), inner_zero_left]
  have hgreen := R.green_identity_range K (fun m ↦ (u : l2Seq) m) (fun m ↦ (v : l2Seq) m) M
  have huM : (u : l2Seq) (pnatOfNat M + 1) = 0 := hu0 _ (by change M < (M + 1) + 1; omega)
  have hvM : (v : l2Seq) (pnatOfNat M + 1) = 0 := hv0 _ (by change M < (M + 1) + 1; omega)
  rw [Finset.sum_sub_distrib, ← hRHS, ← hLHS, huM, hvM] at hgreen
  simp only [map_zero, mul_zero, zero_mul, sub_self] at hgreen
  exact (sub_eq_zero.mp hgreen).symm

private lemma weighted_dirichlet_range (K : ℕ+) (v : ℕ+ → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        -(starRingEnd ℂ (v (pnatOfNat k)) * R.formalLK K v (pnatOfNat k)) =
      ((‖v 1 / (Real.sqrt (R.piWeight K 1) : ℂ)‖ ^ 2 +
        ∑ k ∈ Finset.range m,
          R.lambdaRate K (pnatOfNat k) * R.piWeight K (pnatOfNat k) *
            ‖v (pnatOfNat k + 1) / (Real.sqrt (R.piWeight K (pnatOfNat k + 1)) : ℂ) -
              v (pnatOfNat k) / (Real.sqrt (R.piWeight K (pnatOfNat k)) : ℂ)‖ ^ 2 : ℝ) : ℂ) -
        ((R.lambdaRate K (pnatOfNat m) * R.piWeight K (pnatOfNat m) : ℝ) : ℂ) *
          starRingEnd ℂ (v (pnatOfNat m) / (Real.sqrt (R.piWeight K (pnatOfNat m)) : ℂ)) *
          (v (pnatOfNat m + 1) / (Real.sqrt (R.piWeight K (pnatOfNat m + 1)) : ℂ) -
            v (pnatOfNat m) / (Real.sqrt (R.piWeight K (pnatOfNat m)) : ℂ)) := by
  let w : ℕ+ → ℂ := fun n ↦ v n / (Real.sqrt (R.piWeight K n) : ℂ)
  have hv_eq : v = fun n ↦ (Real.sqrt (R.piWeight K n) : ℂ) * w n := by
    funext n
    have hne : (Real.sqrt (R.piWeight K n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (R.piWeight_pos K n)).ne'
    exact (mul_div_cancel₀ (v n) hne).symm
  have hterm : ∀ n : ℕ+,
      -(starRingEnd ℂ (v n) * R.formalLK K v n) =
        -((R.piWeight K n : ℝ) : ℂ) * (starRingEnd ℂ (w n) * R.formalLKB K w n) := fun n ↦ by
    conv_lhs => rw [hv_eq]
    rw [R.formalLK_sqrt_piWeight_mul]
    simp only [map_mul, Complex.conj_ofReal]
    have hsq : (Real.sqrt (R.piWeight K n) : ℂ) * (Real.sqrt (R.piWeight K n) : ℂ) =
        ((R.piWeight K n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (R.piWeight_pos K n).le]
    calc -(↑(Real.sqrt (R.piWeight K n)) * (starRingEnd ℂ) (w n) *
          (↑(Real.sqrt (R.piWeight K n)) * R.formalLKB K w n))
        = -((↑(Real.sqrt (R.piWeight K n)) * ↑(Real.sqrt (R.piWeight K n))) *
            ((starRingEnd ℂ) (w n) * R.formalLKB K w n)) := by ring
      _ = -((R.piWeight K n : ℝ) : ℂ) * ((starRingEnd ℂ) (w n) * R.formalLKB K w n) := by
          rw [hsq]; ring
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = starRingEnd ℂ z * z := fun z ↦ by
    rw [← Complex.ofReal_pow, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  induction m with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, add_zero,
      pnatOfNat_zero]
    rw [hterm 1, R.formalLKB_one]
    have h12 : (1 + 1 : ℕ+) = 2 := rfl
    rw [h12]
    change -((R.piWeight K 1 : ℝ) : ℂ) *
        (starRingEnd ℂ (w 1) * ((R.lambdaRate K 1 : ℂ) * (w 2 - w 1) -
          (R.muRate K 1 : ℂ) * w 1)) =
      ((‖w 1‖ ^ 2 : ℝ) : ℂ) -
        ((R.lambdaRate K 1 * R.piWeight K 1 : ℝ) : ℂ) * starRingEnd ℂ (w 1) * (w 2 - w 1)
    push_cast
    rw [hnorm_sq (w 1)]
    have h1 : ((R.muRate K 1 : ℝ) : ℂ) * ((R.piWeight K 1 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, R.muRate_one_mul_piWeight_one K, Complex.ofReal_one]
    linear_combination (starRingEnd ℂ (w 1) * w 1) * h1
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hterm (pnatOfNat (m + 1))]
    have hlt : 1 < pnatOfNat (m + 1) := one_lt_pnatOfNat_succ m
    rw [R.formalLKB_of_one_lt K _ hlt, pnatOfNat_succ_sub_one, pnatOfNat_succ]
    change _ + -((R.piWeight K (pnatOfNat m + 1) : ℝ) : ℂ) *
        (starRingEnd ℂ (w (pnatOfNat m + 1)) *
          ((R.lambdaRate K (pnatOfNat m + 1) : ℂ) *
            (w (pnatOfNat m + 1 + 1) - w (pnatOfNat m + 1)) +
          (R.muRate K (pnatOfNat m + 1) : ℂ) *
            (w (pnatOfNat m) - w (pnatOfNat m + 1)))) = _
    have hbal : ((R.muRate K (pnatOfNat m + 1) : ℝ) : ℂ) *
        ((R.piWeight K (pnatOfNat m + 1) : ℝ) : ℂ) =
        ((R.lambdaRate K (pnatOfNat m) : ℝ) : ℂ) *
        ((R.piWeight K (pnatOfNat m) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, R.lambdaRate_mul_piWeight K (pnatOfNat m)]
    push_cast
    change _ = _ + (_ + _ * _ * (‖w (pnatOfNat m + 1) - w (pnatOfNat m)‖ : ℂ) ^ 2) - _
    rw [hnorm_sq (w (pnatOfNat m + 1) - w (pnatOfNat m)), map_sub]
    linear_combination
      -(starRingEnd ℂ (w (pnatOfNat m + 1)) * (w (pnatOfNat m) - w (pnatOfNat m + 1))) * hbal

/-- Exact weighted Dirichlet form identity for `R.calLKCore K` on `c00Submodule`. -/
theorem neg_inner_calLKCore_eq_weighted_dirichlet (K : ℕ+) (v : (R.calLKCore K).domain) :
    -⟪(v : l2Seq), R.calLKCore K v⟫_ℂ =
      ((‖(v : l2Seq) 1 / (Real.sqrt (R.piWeight K 1) : ℂ)‖ ^ 2 +
        ∑' n : ℕ+, R.lambdaRate K n * R.piWeight K n *
          ‖(v : l2Seq) (n + 1) / (Real.sqrt (R.piWeight K (n + 1)) : ℂ) -
            (v : l2Seq) n / (Real.sqrt (R.piWeight K n) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨N, hN⟩ := exists_eq_zero_of_gt_of_mem_c00Submodule v.2
  have hLHS : -⟪(v : l2Seq), R.calLKCore K v⟫_ℂ =
      ∑ k ∈ Finset.range (N + 1),
        -(starRingEnd ℂ ((v : l2Seq) (pnatOfNat k)) *
          R.formalLK K (fun m ↦ (v : l2Seq) m) (pnatOfNat k)) := by
    rw [lp.inner_eq_tsum, tsum_pnat_eq_sum_range (N := N + 1), ← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [R.calLKCore_apply, complex_inner_eq]
    · intro n hn
      rw [hN n (by omega), inner_zero_left]
  have hRHS : ∑' n : ℕ+, R.lambdaRate K n * R.piWeight K n *
        ‖(v : l2Seq) (n + 1) / (Real.sqrt (R.piWeight K (n + 1)) : ℂ) -
          (v : l2Seq) n / (Real.sqrt (R.piWeight K n) : ℂ)‖ ^ 2 =
      ∑ k ∈ Finset.range N, R.lambdaRate K (pnatOfNat k) * R.piWeight K (pnatOfNat k) *
        ‖(v : l2Seq) (pnatOfNat k + 1) / (Real.sqrt (R.piWeight K (pnatOfNat k + 1)) : ℂ) -
          (v : l2Seq) (pnatOfNat k) / (Real.sqrt (R.piWeight K (pnatOfNat k)) : ℂ)‖ ^ 2 := by
    refine tsum_pnat_eq_sum_range (N := N) fun n hn ↦ ?_
    rw [hN n hn, hN (n + 1) (by change N < (n : ℕ) + 1; omega)]
    simp
  have hwid := R.weighted_dirichlet_range K (fun m ↦ (v : l2Seq) m) N
  have hvN : (v : l2Seq) (pnatOfNat N) = 0 := hN (pnatOfNat N) (by change N < N + 1; omega)
  rw [hvN] at hwid
  simp only [zero_div, map_zero, mul_zero, zero_mul, sub_zero] at hwid
  rw [hLHS, hwid, hRHS]

/-- The negated core operator `-R.calLKCore K` is nonnegative. -/
theorem neg_calLKCore_isNonnegative (K : ℕ+) : (-R.calLKCore K).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]
  intro v
  rw [LinearPMap.neg_apply, inner_neg_right]
  change 0 ≤ (-⟪(v : l2Seq), R.calLKCore K v⟫_ℂ).re
  rw [R.neg_inner_calLKCore_eq_weighted_dirichlet K v, Complex.ofReal_re]
  refine add_nonneg (sq_nonneg _) (tsum_nonneg fun n ↦ ?_)
  exact mul_nonneg (mul_pos (R.lambdaRate_pos K n) (R.piWeight_pos K n)).le (sq_nonneg _)

private lemma adjoint_calLKCore_apply_eq (K : ℕ+) (y : (R.calLKCore K)†.domain) (n : ℕ+) :
    ((R.calLKCore K)† y : l2Seq) n = R.formalLK K (fun m ↦ (y : l2Seq) m) n := by
  let e : (R.calLKCore K).domain := ⟨lp.single 2 n (1 : ℂ), lp_single_mem_c00Submodule n 1⟩
  have hadj := LinearPMap.adjoint_isFormalAdjoint (R.dense_calLKCore_domain K) y e
  have hL : ⟪(R.calLKCore K)† y, (e : l2Seq)⟫_ℂ =
      starRingEnd ℂ (((R.calLKCore K)† y : l2Seq) n) := by
    rw [lp.inner_single_right, complex_inner_eq, mul_one]
  have he_ne : ∀ m : ℕ+, m ≠ n → (e : l2Seq) m = 0 := fun m hm ↦
    lp.single_apply_ne (E := fun _ : ℕ+ ↦ ℂ) 2 n (1 : ℂ) hm
  have hTe_zero : ∀ m : ℕ+, (n : ℕ) + 1 < (m : ℕ) → (R.calLKCore K e : l2Seq) m = 0 := by
    intro m hm
    rw [R.calLKCore_apply]
    have hgt : 1 < m := by change 1 < (m : ℕ); omega
    have hne0 : m ≠ n := fun h ↦ by subst h; omega
    have hne1 : m + 1 ≠ n := fun h ↦ by
      have := congrArg PNat.val h; change (m : ℕ) + 1 = (n : ℕ) at this; omega
    have hne2 : m - 1 ≠ n := fun h ↦ by
      have := congrArg PNat.val h; rw [pnat_sub_one_val hgt] at this; omega
    simp [R.formalLK_of_one_lt K _ hgt, he_ne _ hne0, he_ne _ hne1, he_ne _ hne2]
  have hR_sum : ⟪(y : l2Seq), R.calLKCore K e⟫_ℂ =
      ∑ k ∈ Finset.range ((n : ℕ) + 2),
        starRingEnd ℂ ((y : l2Seq) (pnatOfNat k)) *
          R.formalLK K (fun j ↦ (e : l2Seq) j) (pnatOfNat k) := by
    rw [lp.inner_eq_tsum, tsum_pnat_eq_sum_range (N := (n : ℕ) + 2)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [R.calLKCore_apply, complex_inner_eq]
    · intro m hm
      rw [hTe_zero m (by omega), inner_zero_right]
  have hF_sum : ∑ k ∈ Finset.range ((n : ℕ) + 2),
        starRingEnd ℂ (R.formalLK K (fun j ↦ (y : l2Seq) j) (pnatOfNat k)) *
          (e : l2Seq) (pnatOfNat k) =
      starRingEnd ℂ (R.formalLK K (fun j ↦ (y : l2Seq) j) n) := by
    rw [Finset.sum_eq_single ((n : ℕ) - 1)]
    · have hpn : pnatOfNat ((n : ℕ) - 1) = n :=
        PNat.eq (by change ((n : ℕ) - 1) + 1 = (n : ℕ); exact Nat.sub_add_cancel n.pos)
      rw [hpn]
      have h1 : (e : l2Seq) n = 1 := lp.single_apply_self (E := fun _ : ℕ+ ↦ ℂ) 2 n (1 : ℂ)
      rw [h1, mul_one]
    · intro k _ hk
      have hne : pnatOfNat k ≠ n := fun h ↦ hk (by
        have h' := congrArg PNat.val h; change k + 1 = (n : ℕ) at h'; omega)
      rw [he_ne _ hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by have := n.pos; omega)) h
  have hgreen := R.green_identity_range K (fun j ↦ (y : l2Seq) j)
    (fun j ↦ (e : l2Seq) j) ((n : ℕ) + 1)
  have he1 : (e : l2Seq) (pnatOfNat ((n : ℕ) + 1)) = 0 :=
    he_ne _ (fun h ↦ by have h' := congrArg PNat.val h; change (n : ℕ) + 2 = (n : ℕ) at h'; omega)
  have he2 : (e : l2Seq) (pnatOfNat ((n : ℕ) + 1) + 1) = 0 :=
    he_ne _ (fun h ↦ by
      have h' := congrArg PNat.val h; change ((n : ℕ) + 2) + 1 = (n : ℕ) at h'; omega)
  rw [Finset.sum_sub_distrib, ← hR_sum, hF_sum, he1, he2] at hgreen
  simp only [mul_zero, sub_self] at hgreen
  have heq : starRingEnd ℂ (((R.calLKCore K)† y : l2Seq) n) =
      starRingEnd ℂ (R.formalLK K (fun j ↦ (y : l2Seq) j) n) := by
    rw [← hL, hadj, sub_eq_zero.mp hgreen]
  exact (starRingEnd ℂ).injective heq

private lemma mem_adjoint_calLKCore_domain_iff (K : ℕ+) (y : l2Seq) :
    y ∈ (R.calLKCore K)†.domain ↔ Memℓp (R.formalLK K (fun m ↦ y m)) 2 := by
  constructor
  · intro hy
    have hmem : Memℓp (fun n : ℕ+ ↦ ((R.calLKCore K)† ⟨y, hy⟩ : l2Seq) n) 2 := lp.memℓp _
    have hfun : (fun n : ℕ+ ↦ ((R.calLKCore K)† ⟨y, hy⟩ : l2Seq) n) =
        R.formalLK K (fun m ↦ y m) :=
      funext fun n ↦ R.adjoint_calLKCore_apply_eq K ⟨y, hy⟩ n
    rwa [← hfun]
  · intro hy
    let w : l2Seq := ⟨R.formalLK K (fun m ↦ y m), hy⟩
    refine LinearPMap.mem_adjoint_domain_of_exists y ⟨w, fun x ↦ ?_⟩
    obtain ⟨Nx, hNx⟩ := exists_eq_zero_of_gt_of_mem_c00Submodule x.2
    let M : ℕ := Nx + 1
    have hx0 : ∀ n : ℕ+, M < (n : ℕ) → (x : l2Seq) n = 0 := fun n hn ↦ hNx n (by omega)
    have hTx0 : ∀ n : ℕ+, M + 1 < (n : ℕ) → (R.calLKCore K x : l2Seq) n = 0 := fun n hn ↦ by
      rw [R.calLKCore_apply]; exact R.formalLK_eq_zero_of_gt K hNx (by omega)
    have hL : ⟪w, (x : l2Seq)⟫_ℂ =
        ∑ k ∈ Finset.range (M + 2),
          starRingEnd ℂ (R.formalLK K (fun m ↦ y m) (pnatOfNat k)) * (x : l2Seq) (pnatOfNat k) := by
      rw [lp.inner_eq_tsum, tsum_pnat_eq_sum_range (N := M + 2)]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [complex_inner_eq]
      · intro n hn
        rw [hx0 n (by omega), inner_zero_right]
    have hR : ⟪y, R.calLKCore K x⟫_ℂ =
        ∑ k ∈ Finset.range (M + 2),
          starRingEnd ℂ (y (pnatOfNat k)) *
            R.formalLK K (fun m ↦ (x : l2Seq) m) (pnatOfNat k) := by
      rw [lp.inner_eq_tsum, tsum_pnat_eq_sum_range (N := M + 2)]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [R.calLKCore_apply, complex_inner_eq]
      · intro n hn
        rw [hTx0 n (by omega), inner_zero_right]
    have hgreen := R.green_identity_range K (fun m ↦ y m) (fun m ↦ (x : l2Seq) m) (M + 1)
    have hx1 : (x : l2Seq) (pnatOfNat (M + 1)) = 0 := hx0 _ (by change M < M + 2; omega)
    have hx2 : (x : l2Seq) (pnatOfNat (M + 1) + 1) = 0 := hx0 _ (by change M < (M + 2) + 1; omega)
    rw [Finset.sum_sub_distrib, ← hR, ← hL, hx1, hx2] at hgreen
    simp only [mul_zero, sub_self] at hgreen
    exact (sub_eq_zero.mp hgreen).symm

private lemma neg_eq_neg_one_smul (T : l2Seq →ₗ.[ℂ] l2Seq) : -T = (-1 : ℂ) • T := by
  refine LinearPMap.ext rfl fun x hx hx' ↦ ?_
  simp [LinearPMap.neg_apply, LinearPMap.smul_apply]

private lemma adjoint_neg_eq (T : l2Seq →ₗ.[ℂ] l2Seq) : (-T)† = -(T†) := by
  rw [neg_eq_neg_one_smul, LinearPMap.adjoint_smul T (by norm_num : (-1 : ℂ) ≠ 0),
    map_neg, map_one, ← neg_eq_neg_one_smul]

private lemma exists_piWeight_tail_geometric (K : ℕ+) :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      R.piWeight K (pnatOfNat (k + N₀)) ≤ R.piWeight K (pnatOfNat N₀) * (1 / 2 : ℝ) ^ k := by
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp R.tendsto_b_div_d) (1 / 2) (by norm_num)
  let M' : ℝ := max M 0
  let N₀ : ℕ := Nat.ceil (M' * K) + 1
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hrat : ∀ n : ℕ+, N₀ ≤ (n : ℕ) → R.lambdaRate K n / R.muRate K (n + 1) ≤ 1 / 2 := by
    intro n hn
    have hn_real : M' ≤ (n : ℝ) / K := (le_div_iff₀ hKpos).mpr <|
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_trans (Nat.le_add_right _ 1) hn)
    have hn1_le : (n : ℝ) ≤ ((n + 1 : ℕ+) : ℝ) := by
      simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]; linarith
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ+) : ℝ) / K :=
      div_pos (Nat.cast_pos.mpr (n + 1).pos) hKpos
    have hm := hM (((n + 1 : ℕ+) : ℝ) / K)
      (le_trans (le_max_left M 0) (hn_real.trans (div_le_div_of_nonneg_right hn1_le hKpos.le)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_pos (R.b_pos hn1_pos) (R.d_pos hn1_pos)).le]
      at hm
    rw [R.lambdaRate_def, R.muRate_def, mul_div_mul_left _ _ hKpos.ne']
    have hble := R.b_mono (div_nonneg (Nat.cast_nonneg _) hKpos.le) hn1_pos.le
      (div_le_div_of_nonneg_right hn1_le hKpos.le)
    exact (div_le_div_of_nonneg_right hble (R.d_pos hn1_pos).le).trans hm.le
  refine ⟨N₀, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc : pnatOfNat (k + 1 + N₀) = pnatOfNat (k + N₀) + 1 :=
      PNat.eq (by change (k + 1 + N₀) + 1 = (k + N₀ + 1) + 1; omega)
    rw [hsucc, R.piWeight_succ, mul_div_assoc]
    have hle := hrat (pnatOfNat (k + N₀)) (by change N₀ ≤ k + N₀ + 1; omega)
    calc R.piWeight K (pnatOfNat (k + N₀)) *
          (R.lambdaRate K (pnatOfNat (k + N₀)) / R.muRate K (pnatOfNat (k + N₀) + 1))
        ≤ (R.piWeight K (pnatOfNat N₀) * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) :=
          mul_le_mul ih hle (div_nonneg (R.lambdaRate_pos _ _).le (R.muRate_pos _ _).le)
            (mul_nonneg (R.piWeight_pos _ _).le (by positivity))
      _ = R.piWeight K (pnatOfNat N₀) * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

private lemma real_kernel_eq_zero_of_pos (K : ℕ+) (r : ℕ+ → ℝ)
    (heq : ∀ n : ℕ+, R.formalLK K (fun m ↦ (r m : ℂ)) n = (r n : ℂ))
    (hsum : Summable (fun n : ℕ+ ↦ r n ^ 2)) (hpos : 0 < r 1) : False := by
  let u : ℕ+ → ℝ := fun n ↦ r n / Real.sqrt (R.piWeight K n)
  let Δ : ℕ+ → ℝ := fun n ↦ R.lambdaRate K n * R.piWeight K n * (u (n + 1) - u n)
  have hu1_pos : 0 < u 1 := div_pos hpos (Real.sqrt_pos.mpr (R.piWeight_pos K 1))
  have hLKB : ∀ n : ℕ+,
      R.lambdaRate K n * (u (n + 1) - u n) +
        R.muRate K n * ((if 1 < n then u (n - 1) else 0) - u n) = u n := fun n ↦ by
    have hr : (fun m ↦ (r m : ℂ)) = fun m ↦ (Real.sqrt (R.piWeight K m) : ℂ) * (u m : ℂ) := by
      funext m
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (R.piWeight_pos K m)).ne']
    have h1 := heq n
    rw [hr, R.formalLK_sqrt_piWeight_mul] at h1
    have h2 : (Real.sqrt (R.piWeight K n) : ℂ) * R.formalLKB K (fun m ↦ (u m : ℂ)) n =
        (Real.sqrt (R.piWeight K n) : ℂ) * (u n : ℂ) :=
      h1.trans (congrFun hr n)
    have h3 := mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (R.piWeight_pos K n)).ne') h2
    have hre := congrArg Complex.re h3
    simp only [formalLKB, Complex.ofReal_re] at hre
    split_ifs at hre ⊢ <;>
      simpa only [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        ← Complex.ofReal_zero, Complex.ofReal_re] using hre
  have hΔ1 : Δ 1 = (1 + R.piWeight K 1) * u 1 := by
    have h := congrArg (fun x ↦ R.piWeight K 1 * x) (hLKB 1)
    simp only [lt_irrefl, ↓reduceIte, zero_sub, mul_neg] at h
    have hmp := R.muRate_one_mul_piWeight_one K
    dsimp only [Δ]
    linear_combination h + u 1 * hmp
  have hΔsucc : ∀ n : ℕ+, Δ (n + 1) = Δ n + R.piWeight K (n + 1) * u (n + 1) := fun n ↦ by
    have h1lt : 1 < n + 1 := by change 1 < (n : ℕ) + 1; exact Nat.lt_succ_of_le n.pos
    have h := congrArg (fun x ↦ R.piWeight K (n + 1) * x) (hLKB (n + 1))
    simp only [h1lt, ↓reduceIte, pnat_add_one_sub_one] at h
    have hbal := R.lambdaRate_mul_piWeight K n
    dsimp only [Δ]
    linear_combination h + (u n - u (n + 1)) * hbal
  have hind : ∀ k : ℕ, u 1 ≤ u (pnatOfNat k) ∧ u 1 ≤ Δ (pnatOfNat k) := by
    intro k
    induction k with
    | zero =>
      rw [pnatOfNat_zero, hΔ1]
      exact ⟨le_rfl, by nlinarith [R.piWeight_pos K 1]⟩
    | succ k ih =>
      rw [pnatOfNat_succ, hΔsucc]
      have hc : 0 < R.lambdaRate K (pnatOfNat k) * R.piWeight K (pnatOfNat k) :=
        mul_pos (R.lambdaRate_pos K _) (R.piWeight_pos K _)
      have hdiff : 0 < u (pnatOfNat k + 1) - u (pnatOfNat k) := by
        have hposΔ : 0 < Δ (pnatOfNat k) := hu1_pos.trans_le ih.2
        have : Δ (pnatOfNat k) =
            R.lambdaRate K (pnatOfNat k) * R.piWeight K (pnatOfNat k) *
              (u (pnatOfNat k + 1) - u (pnatOfNat k)) := rfl
        nlinarith
      exact ⟨by linarith [ih.1],
        by nlinarith [ih.2, R.piWeight_pos K (pnatOfNat k + 1), hu1_pos]⟩
  have hlower : ∀ n : ℕ+,
      u 1 ^ 2 / (R.lambdaRate K n * R.muRate K (n + 1) * R.piWeight K n) ≤ r (n + 1) ^ 2 := by
    intro n
    have hk := hind ((n : ℕ) - 1)
    have hpn : pnatOfNat ((n : ℕ) - 1) = n :=
      PNat.eq (by change ((n : ℕ) - 1) + 1 = (n : ℕ); exact Nat.sub_add_cancel n.pos)
    rw [hpn] at hk
    have hlp : 0 < R.lambdaRate K n * R.piWeight K n :=
      mul_pos (R.lambdaRate_pos K n) (R.piWeight_pos K n)
    have hu_ge : u 1 / (R.lambdaRate K n * R.piWeight K n) ≤ u (n + 1) := by
      rw [div_le_iff₀ hlp]
      have : u (n + 1) * (R.lambdaRate K n * R.piWeight K n) =
          u n * (R.lambdaRate K n * R.piWeight K n) + Δ n := by dsimp only [Δ]; ring
      nlinarith [hk.1, hk.2]
    have hsq : (u 1 / (R.lambdaRate K n * R.piWeight K n)) ^ 2 ≤ u (n + 1) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hu1_pos.le hlp.le) hu_ge 2
    have hr_sq : r (n + 1) ^ 2 = R.piWeight K (n + 1) * u (n + 1) ^ 2 := by
      dsimp only [u]
      rw [div_pow, Real.sq_sqrt (R.piWeight_pos K (n + 1)).le,
        mul_div_cancel₀ _ (R.piWeight_pos K (n + 1)).ne']
    rw [hr_sq]
    have hmul := mul_le_mul_of_nonneg_left hsq (R.piWeight_pos K (n + 1)).le
    have hident : R.piWeight K (n + 1) * (u 1 / (R.lambdaRate K n * R.piWeight K n)) ^ 2 =
        u 1 ^ 2 / (R.lambdaRate K n * R.muRate K (n + 1) * R.piWeight K n) := by
      rw [R.piWeight_succ K n]
      have hlam : R.lambdaRate K n ≠ 0 := (R.lambdaRate_pos K n).ne'
      have hmu : R.muRate K (n + 1) ≠ 0 := (R.muRate_pos K (n + 1)).ne'
      have hpi : R.piWeight K n ≠ 0 := (R.piWeight_pos K n).ne'
      field_simp [hlam, hmu, hpi]
    exact hident ▸ hmul
  obtain ⟨N₀, hpi_geom⟩ := R.exists_piWeight_tail_geometric K
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  let ε : ℝ := (K : ℝ) * Real.log 2 / 4
  have hε : 0 < ε := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  obtain ⟨C, hC, hbd⟩ := R.exists_add_le_mul_exp hε
  let M : ℝ := (K : ℝ) ^ 2 * C ^ 2 * Real.exp (Real.log 2 / 4) *
    (2 : ℝ) ^ (N₀ + 1) * R.piWeight K (pnatOfNat N₀)
  have hM_pos : 0 < M := by
    have hpi0 := R.piWeight_pos K (pnatOfNat N₀)
    positivity
  have hprod_le : ∀ k : ℕ,
      R.lambdaRate K (pnatOfNat (k + N₀)) * R.muRate K (pnatOfNat (k + N₀) + 1) *
        R.piWeight K (pnatOfNat (k + N₀)) ≤ M := by
    intro k
    let n : ℕ+ := pnatOfNat (k + N₀)
    have hx1 : 0 ≤ (n : ℝ) / K := div_nonneg (Nat.cast_nonneg _) hKpos.le
    have hx2 : 0 ≤ ((n + 1 : ℕ+) : ℝ) / K := div_nonneg (Nat.cast_nonneg _) hKpos.le
    have hlam_le : R.lambdaRate K n ≤ (K : ℝ) * C * Real.exp (ε * ((n : ℝ) / K)) := by
      rw [R.lambdaRate_def, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [hbd ((n : ℝ) / K) hx1, R.d_nonneg hx1]) hKpos.le
    have hmu_le : R.muRate K (n + 1) ≤ (K : ℝ) * C * Real.exp (ε * (((n + 1 : ℕ+) : ℝ) / K)) := by
      rw [R.muRate_def, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by linarith [hbd (((n + 1 : ℕ+) : ℝ) / K) hx2, R.b_nonneg hx2]) hKpos.le
    have hexp_eq : Real.exp (ε * ((n : ℝ) / K)) * Real.exp (ε * (((n + 1 : ℕ+) : ℝ) / K)) =
        Real.exp (Real.log 2 / 4) * (Real.exp (Real.log 2 / 2)) ^ (n : ℕ) := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hn1 : ((n + 1 : ℕ+) : ℝ) = (n : ℝ) + 1 := by simp [PNat.add_coe, Nat.cast_add]
      rw [hn1]
      dsimp only [ε]
      field_simp [hKpos.ne']
      ring
    have hexp_le : (Real.exp (Real.log 2 / 2)) ^ (n : ℕ) ≤ (2 : ℝ) ^ (n : ℕ) := by
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ (n : ℕ)
      calc Real.exp (Real.log 2 / 2) ≤ Real.exp (Real.log 2) :=
            Real.exp_le_exp.mpr (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
        _ = 2 := Real.exp_log (by norm_num)
    have hlm_le : R.lambdaRate K n * R.muRate K (n + 1) ≤
        (K : ℝ) ^ 2 * C ^ 2 * Real.exp (Real.log 2 / 4) * (2 : ℝ) ^ (n : ℕ) := by
      calc R.lambdaRate K n * R.muRate K (n + 1)
          ≤ ((K : ℝ) * C * Real.exp (ε * ((n : ℝ) / K))) *
              ((K : ℝ) * C * Real.exp (ε * (((n + 1 : ℕ+) : ℝ) / K))) :=
            mul_le_mul hlam_le hmu_le (R.muRate_pos _ _).le (by positivity)
        _ = (K : ℝ) ^ 2 * C ^ 2 *
              (Real.exp (ε * ((n : ℝ) / K)) * Real.exp (ε * (((n + 1 : ℕ+) : ℝ) / K))) := by ring
        _ = (K : ℝ) ^ 2 * C ^ 2 * Real.exp (Real.log 2 / 4) *
              (Real.exp (Real.log 2 / 2)) ^ (n : ℕ) := by rw [hexp_eq]; ring
        _ ≤ (K : ℝ) ^ 2 * C ^ 2 * Real.exp (Real.log 2 / 4) * (2 : ℝ) ^ (n : ℕ) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hpow_cancel : (2 : ℝ) ^ (n : ℕ) * (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (N₀ + 1) := by
      have hn_val : (n : ℕ) = k + (N₀ + 1) := by change k + N₀ + 1 = k + (N₀ + 1); omega
      rw [hn_val, pow_add, mul_right_comm, ← mul_pow]
      norm_num
    calc R.lambdaRate K n * R.muRate K (n + 1) * R.piWeight K n
        ≤ ((K : ℝ) ^ 2 * C ^ 2 * Real.exp (Real.log 2 / 4) * (2 : ℝ) ^ (n : ℕ)) *
            (R.piWeight K (pnatOfNat N₀) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul hlm_le (hpi_geom k) (R.piWeight_pos _ _).le (by positivity)
      _ = (K : ℝ) ^ 2 * C ^ 2 * Real.exp (Real.log 2 / 4) *
            ((2 : ℝ) ^ (n : ℕ) * (1 / 2 : ℝ) ^ k) * R.piWeight K (pnatOfNat N₀) := by ring
      _ = M := by rw [hpow_cancel]
  have hge : ∀ k : ℕ, u 1 ^ 2 / M ≤ r (pnatOfNat (k + N₀ + 1)) ^ 2 := fun k ↦ by
    have hsucc : pnatOfNat (k + N₀ + 1) = pnatOfNat (k + N₀) + 1 := PNat.eq rfl
    rw [hsucc]
    have hden_pos : 0 < R.lambdaRate K (pnatOfNat (k + N₀)) *
        R.muRate K (pnatOfNat (k + N₀) + 1) * R.piWeight K (pnatOfNat (k + N₀)) :=
      mul_pos (mul_pos (R.lambdaRate_pos _ _) (R.muRate_pos _ _)) (R.piWeight_pos _ _)
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (hprod_le k)).trans (hlower _)
  have htend : Tendsto (fun k : ℕ ↦ r (pnatOfNat (k + N₀ + 1)) ^ 2) atTop (𝓝 0) := by
    have hnat := (summable_pnat_iff_nat.mp hsum).tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at hnat
    refine (hnat.comp (tendsto_add_atTop_nat (N₀ + 1))).congr fun k ↦ ?_
    have hidx : pnatOfNat (k + (N₀ + 1)) = pnatOfNat (k + N₀ + 1) :=
      PNat.eq (by change (k + (N₀ + 1)) + 1 = (k + N₀ + 1) + 1; omega)
    simp only [Function.comp_apply, hidx]
  have hle0 : u 1 ^ 2 / M ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hge)
  exact (div_pos (sq_pos_of_pos hu1_pos) hM_pos).not_ge hle0

private lemma real_kernel_eq_zero (K : ℕ+) (r : ℕ+ → ℝ)
    (heq : ∀ n : ℕ+, R.formalLK K (fun m ↦ (r m : ℂ)) n = (r n : ℂ))
    (hsum : Summable (fun n : ℕ+ ↦ r n ^ 2)) : ∀ n : ℕ+, r n = 0 := by
  rcases lt_trichotomy (r 1) 0 with hlt | hzero | hgt
  · exfalso
    refine R.real_kernel_eq_zero_of_pos K (fun n ↦ -r n) (fun n ↦ ?_) ?_ (neg_pos.mpr hlt)
    · have h1 := R.formalLK_smul K (-1 : ℂ) (fun m ↦ (r m : ℂ)) n
      have hneg : ((-1 : ℂ) • fun m ↦ (r m : ℂ)) = fun m ↦ ((-r m : ℝ) : ℂ) := by
        funext m; simp
      rw [← hneg, h1, heq n]
      simp
    · simpa only [neg_sq] using hsum
  · have hind : ∀ k : ℕ, r (pnatOfNat k) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        cases k with
        | zero => simpa only [pnatOfNat_zero] using hzero
        | succ m =>
          have hstep := congrArg Complex.re (heq (pnatOfNat m))
          cases m with
          | zero =>
            simp only [pnatOfNat_zero, R.formalLK_one, hzero, Complex.ofReal_zero, mul_zero,
              sub_zero, Complex.zero_re] at hstep
            have h2 : pnatOfNat 1 = 2 := rfl
            rw [h2]
            rw [← Complex.ofReal_mul, Complex.ofReal_re] at hstep
            exact (mul_eq_zero.mp hstep).resolve_left
              (Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos K 1) (R.muRate_pos K 2))).ne'
          | succ j =>
            have hlt : 1 < pnatOfNat (j + 1) := one_lt_pnatOfNat_succ j
            rw [R.formalLK_of_one_lt K _ hlt, pnatOfNat_succ_sub_one, ← pnatOfNat_succ] at hstep
            have hj0 : r (pnatOfNat j) = 0 := ih j (by omega)
            have hj1 : r (pnatOfNat (j + 1)) = 0 := ih (j + 1) (by omega)
            rw [hj0, hj1] at hstep
            simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero, Complex.zero_re] at hstep
            rw [← Complex.ofReal_mul, Complex.ofReal_re] at hstep
            exact (mul_eq_zero.mp hstep).resolve_left
              (Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos K _) (R.muRate_pos K _))).ne'
    intro n
    have hpn : pnatOfNat ((n : ℕ) - 1) = n :=
      PNat.eq (by change ((n : ℕ) - 1) + 1 = (n : ℕ); exact Nat.sub_add_cancel n.pos)
    exact hpn ▸ hind ((n : ℕ) - 1)
  · exact absurd (R.real_kernel_eq_zero_of_pos K r heq hsum hgt) id

private lemma neg_calLKCore_isEssentiallySelfAdjoint (K : ℕ+) :
    (-R.calLKCore K).IsEssentiallySelfAdjoint := by
  have hd : Dense ((-R.calLKCore K).domain : Set l2Seq) := R.dense_calLKCore_domain K
  have hsym : (-R.calLKCore K).IsFormalAdjoint (-R.calLKCore K) := fun x y ↦ by
    rw [LinearPMap.neg_apply, LinearPMap.neg_apply, inner_neg_left, inner_neg_right,
      R.calLKCore_isFormalAdjoint K x y]
  rw [LinearPMap.isEssentiallySelfAdjoint_iff_forall_adjoint_add_self_eq_zero_of_isNonnegative
    hd hsym (R.neg_calLKCore_isNonnegative K)]
  intro y hy
  have hdom : (-R.calLKCore K)†.domain = (R.calLKCore K)†.domain := by
    rw [adjoint_neg_eq, LinearPMap.neg_domain]
  have hy_mem : (y : l2Seq) ∈ (R.calLKCore K)†.domain := hdom ▸ y.2
  have heig : (R.calLKCore K)† ⟨(y : l2Seq), hy_mem⟩ = (y : l2Seq) := by
    have hval : (-R.calLKCore K)† y = -((R.calLKCore K)† ⟨(y : l2Seq), hy_mem⟩) := by
      have h1 := pmap_congr_fun (adjoint_neg_eq (R.calLKCore K)) y.2 hy_mem
      simpa only [LinearPMap.neg_apply] using h1
    rw [hval, neg_add_eq_zero] at hy
    exact hy
  have hpt : ∀ n : ℕ+, R.formalLK K (fun m ↦ (y : l2Seq) m) n = (y : l2Seq) n := fun n ↦ by
    rw [← R.adjoint_calLKCore_apply_eq K ⟨(y : l2Seq), hy_mem⟩ n, heig]
  have hsum_y : Summable (fun n : ℕ+ ↦ ‖(y : l2Seq) n‖ ^ 2) :=
    memℓp_two_iff_summable_norm_sq.mp (lp.memℓp (y : l2Seq))
  have hre_eq : ∀ n : ℕ+,
      R.formalLK K (fun m ↦ (((y : l2Seq) m).re : ℂ)) n = (((y : l2Seq) n).re : ℂ) := fun n ↦ by
    have hre := congrArg Complex.re (hpt n)
    apply Complex.ext
    · simp only [formalLK] at hre ⊢
      split_ifs at hre ⊢ <;>
        simpa only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re,
          Complex.ofReal_re] using hre
    · simp only [formalLK]
      split_ifs <;> simp [Complex.sub_im, Complex.add_im]
  have him_eq : ∀ n : ℕ+,
      R.formalLK K (fun m ↦ (((y : l2Seq) m).im : ℂ)) n = (((y : l2Seq) n).im : ℂ) := fun n ↦ by
    have him := congrArg Complex.im (hpt n)
    apply Complex.ext
    · simp only [formalLK] at him ⊢
      split_ifs at him ⊢ <;>
        simpa only [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.zero_im,
          Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re,
          Complex.ofReal_re] using him
    · simp only [formalLK]
      split_ifs <;> simp [Complex.sub_im, Complex.add_im]
  have hsum_re : Summable (fun n : ℕ+ ↦ ((y : l2Seq) n).re ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
      hsum_y
  have hsum_im : Summable (fun n : ℕ+ ↦ ((y : l2Seq) n).im ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2)
      hsum_y
  ext n
  exact Complex.ext (R.real_kernel_eq_zero K _ hre_eq hsum_re n)
    (R.real_kernel_eq_zero K _ him_eq hsum_im n)

/-- **Essential self-adjointness of $\mathcal{L}_K$ on $c_{00}$.** -/
theorem calLKCore_isEssentiallySelfAdjoint (K : ℕ+) :
    (R.calLKCore K).IsEssentiallySelfAdjoint := by
  have hneg := R.neg_calLKCore_isEssentiallySelfAdjoint K
  have hsym : (R.calLKCore K).IsFormalAdjoint (R.calLKCore K) := R.calLKCore_isFormalAdjoint K
  rw [LinearPMap.isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint
    (R.dense_calLKCore_domain K) hsym]
  have hsa_neg : IsSelfAdjoint ((-R.calLKCore K)†) := hneg.isSelfAdjoint_adjoint
  rw [LinearPMap.isSelfAdjoint_def, adjoint_neg_eq, adjoint_neg_eq] at hsa_neg
  rw [LinearPMap.isSelfAdjoint_def]
  exact neg_inj.mp hsa_neg

/-- The self-adjoint closure $\mathcal{L}_K$ in $\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$
(Section 3.1, line 536). -/
def calLK (K : ℕ+) : l2Seq →ₗ.[ℂ] l2Seq := (R.calLKCore K).closure

lemma calLK_def (K : ℕ+) : R.calLK K = (R.calLKCore K).closure := by rfl

/-- The closure `R.calLK K` is self-adjoint on `l2Seq`. -/
theorem isSelfAdjoint_calLK (K : ℕ+) : IsSelfAdjoint (R.calLK K) :=
  (R.calLKCore_isEssentiallySelfAdjoint K).isSelfAdjoint_closure

/-- By essential self-adjointness, `R.calLK K` coincides with the adjoint `(R.calLKCore K)†`. -/
theorem calLK_eq_adjoint_calLKCore (K : ℕ+) : R.calLK K = (R.calLKCore K)† :=
  (R.calLKCore_isEssentiallySelfAdjoint K).closure_eq_adjoint

/-- The core operator `R.calLKCore K` is a restriction of its self-adjoint closure `R.calLK K`. -/
theorem calLKCore_le_calLK (K : ℕ+) : R.calLKCore K ≤ R.calLK K :=
  (R.calLKCore K).le_closure

/-- The negated self-adjoint closure `-R.calLK K` is nonnegative. -/
theorem neg_calLK_isNonnegative (K : ℕ+) : (-R.calLK K).IsNonnegative := by
  have heq : -R.calLK K = (-R.calLKCore K).closure := by
    rw [R.calLK_eq_adjoint_calLKCore K, ← adjoint_neg_eq,
      (R.neg_calLKCore_isEssentiallySelfAdjoint K).closure_eq_adjoint]
  rw [heq]
  exact (R.neg_calLKCore_isNonnegative K).closure

/-- Explicit maximal domain characterization: $v \in \mathrm{Dom}(\mathcal{L}_K)$ iff the
formal difference sequence $\mathcal{L}_K v$ belongs to $\ell^2$. -/
theorem mem_calLK_domain_iff (K : ℕ+) (v : l2Seq) :
    v ∈ (R.calLK K).domain ↔ Memℓp (R.formalLK K (fun n ↦ v n)) 2 := by
  rw [R.calLK_eq_adjoint_calLKCore K]
  exact R.mem_adjoint_calLKCore_domain_iff K v

/-- Explicit pointwise action of `R.calLK K` on its domain. -/
theorem calLK_apply (K : ℕ+) (v : (R.calLK K).domain) (n : ℕ+) :
    (R.calLK K v : l2Seq) n = R.formalLK K (fun m ↦ (v : l2Seq) m) n := by
  have hdom : (R.calLK K).domain = (R.calLKCore K)†.domain :=
    congrArg LinearPMap.domain (R.calLK_eq_adjoint_calLKCore K)
  have hmem : (v : l2Seq) ∈ (R.calLKCore K)†.domain := hdom ▸ v.2
  have hval := pmap_congr_fun (R.calLK_eq_adjoint_calLKCore K) v.2 hmem
  rw [hval]
  exact R.adjoint_calLKCore_apply_eq K ⟨(v : l2Seq), hmem⟩ n

/-- Sub-exponential rate growth against any exponential decay factor $r \in (0, 1)$: there exist
$M > 0$ and $q \in (0, 1)$ such that both $(\lambda_n^{(K)} + \mu_n^{(K)}) r^n$ and
$\sqrt{\lambda_n^{(K)} \mu_{n+1}^{(K)}} r^n$ are bounded by $M q^n$. -/
theorem exists_rate_mul_pow_le_of_lt_one (K : ℕ+) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ M > 0, ∃ q ∈ Set.Ioo (0 : ℝ) 1,
      (∀ n : ℕ+, (R.lambdaRate K n + R.muRate K n) * r ^ (n : ℕ) ≤ M * q ^ (n : ℕ)) ∧
      (∀ n : ℕ+, Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * r ^ (n : ℕ) ≤
        M * q ^ (n : ℕ)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  let ε : ℝ := (K : ℝ) * (-Real.log r) / 2
  have hε : 0 < ε := by have := neg_pos.mpr (Real.log_neg hr.1 hr.2); positivity
  obtain ⟨C, hC, hbd⟩ := R.exists_add_le_mul_exp hε
  let q : ℝ := Real.exp (Real.log r / 2)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith [Real.log_neg hr.1 hr.2])
  have heq_step : Real.exp (ε / K) * r = q := by
    conv_lhs => rw [← Real.exp_log hr.1]
    rw [← Real.exp_add]; dsimp only [ε, q]; congr 1; field_simp [hKpos.ne']; ring
  let M : ℝ := (K : ℝ) * C * Real.exp (ε / K)
  have hM_pos : 0 < M := by positivity
  have hexp_ge1 : 1 ≤ Real.exp (ε / K) := Real.one_le_exp (div_nonneg hε.le hKpos.le)
  have hsum_le : ∀ n : ℕ+,
      R.lambdaRate K n + R.muRate K n ≤ (K : ℝ) * C * (Real.exp (ε / K)) ^ (n : ℕ) := fun n ↦ by
    rw [R.lambdaRate_def, R.muRate_def, ← mul_add]
    calc (K : ℝ) * (R.b ((n : ℝ) / K) + R.d ((n : ℝ) / K))
        ≤ (K : ℝ) * (C * Real.exp (ε * ((n : ℝ) / K))) :=
          mul_le_mul_of_nonneg_left (hbd _ (div_nonneg (Nat.cast_nonneg _) hKpos.le)) hKpos.le
      _ = (K : ℝ) * C * Real.exp ((n : ℕ) * (ε / K)) := by rw [← mul_assoc]; congr 2; ring
      _ = (K : ℝ) * C * (Real.exp (ε / K)) ^ (n : ℕ) := by rw [Real.exp_nat_mul]
  refine ⟨M, hM_pos, q, ⟨hq_pos, hq_lt⟩, fun n ↦ ?_, fun n ↦ ?_⟩
  · calc (R.lambdaRate K n + R.muRate K n) * r ^ (n : ℕ)
        ≤ ((K : ℝ) * C * (Real.exp (ε / K)) ^ (n : ℕ)) * r ^ (n : ℕ) :=
          mul_le_mul_of_nonneg_right (hsum_le n) (pow_nonneg hr.1.le _)
      _ = (K : ℝ) * C * 1 * q ^ (n : ℕ) := by rw [mul_assoc, ← mul_pow, heq_step]; ring
      _ ≤ (K : ℝ) * C * Real.exp (ε / K) * q ^ (n : ℕ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)) (pow_nonneg hq_pos.le _)
  · have hlam : R.lambdaRate K n ≤ (K : ℝ) * C * (Real.exp (ε / K)) ^ (n : ℕ) := by
      linarith [hsum_le n, R.muRate_pos K n]
    have hmu : R.muRate K (n + 1) ≤ (K : ℝ) * C * (Real.exp (ε / K)) ^ ((n + 1 : ℕ+) : ℕ) := by
      linarith [hsum_le (n + 1), R.lambdaRate_pos K (n + 1)]
    have hsqrt : Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) ≤
        M * (Real.exp (ε / K)) ^ (n : ℕ) := by
      have hsq : R.lambdaRate K n * R.muRate K (n + 1) ≤
          (M * (Real.exp (ε / K)) ^ (n : ℕ)) ^ 2 := by
        have hstep : (Real.exp (ε / K)) ^ ((n + 1 : ℕ+) : ℕ) =
            Real.exp (ε / K) * (Real.exp (ε / K)) ^ (n : ℕ) := pow_succ' _ _
        calc R.lambdaRate K n * R.muRate K (n + 1)
            ≤ ((K : ℝ) * C * (Real.exp (ε / K)) ^ (n : ℕ)) *
                ((K : ℝ) * C * (Real.exp (ε / K)) ^ ((n + 1 : ℕ+) : ℕ)) :=
              mul_le_mul hlam hmu (R.muRate_pos _ _).le (by positivity)
          _ = ((K : ℝ) * C * (Real.exp (ε / K)) ^ (n : ℕ)) ^ 2 * Real.exp (ε / K) := by
              rw [hstep]; ring
          _ ≤ ((K : ℝ) * C * (Real.exp (ε / K)) ^ (n : ℕ)) ^ 2 * (Real.exp (ε / K)) ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith [hexp_ge1]) (sq_nonneg _)
          _ = (M * (Real.exp (ε / K)) ^ (n : ℕ)) ^ 2 := by dsimp only [M]; ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    calc Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * r ^ (n : ℕ)
        ≤ (M * (Real.exp (ε / K)) ^ (n : ℕ)) * r ^ (n : ℕ) :=
          mul_le_mul_of_nonneg_right hsqrt (pow_nonneg hr.1.le _)
      _ = M * q ^ (n : ℕ) := by rw [mul_assoc, ← mul_pow, heq_step]

/-- Any sequence in `l2Seq` decaying exponentially fast belongs to `(R.calLK K).domain`. -/
theorem mem_calLK_domain_of_exp_decay (K : ℕ+) {v : l2Seq}
    (hv : ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ+, ‖v n‖ ≤ C * r ^ (n : ℕ)) :
    v ∈ (R.calLK K).domain := by
  obtain ⟨C, hC, r, hr, hv_bd⟩ := hv
  have hr0 : 0 < r := hr.1
  obtain ⟨M, hM, q, hq, hbd_diag, hbd_off⟩ := R.exists_rate_mul_pow_le_of_lt_one K hr
  rw [R.mem_calLK_domain_iff, memℓp_two_iff_summable_norm_sq, summable_pnat_iff_nat]
  let B : ℝ := M * C * (2 + r⁻¹)
  have hbound : ∀ n : ℕ+, ‖R.formalLK K (fun m ↦ v m) n‖ ≤ B * q ^ (n : ℕ) := fun n ↦ by
    have hvn1 : ‖v (n + 1)‖ ≤ C * r ^ (n : ℕ) := (hv_bd (n + 1)).trans <| by
      change C * r ^ ((n : ℕ) + 1) ≤ C * r ^ (n : ℕ)
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (pow_nonneg hr0.le _) hr.2.le) hC.le
    have h1 : ‖(Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) * v (n + 1)‖ ≤
        M * C * q ^ (n : ℕ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * ‖v (n + 1)‖
          ≤ C * (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * r ^ (n : ℕ)) := by
            nlinarith [Real.sqrt_nonneg (R.lambdaRate K n * R.muRate K (n + 1)), hvn1]
        _ ≤ C * (M * q ^ (n : ℕ)) := mul_le_mul_of_nonneg_left (hbd_off n) hC.le
        _ = M * C * q ^ (n : ℕ) := by ring
    have h2 : ‖if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) * v (n - 1)
        else 0‖ ≤ M * C * r⁻¹ * q ^ (n : ℕ) := by
      split_ifs with h1n
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hstep : Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) ≤
            Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) :=
          Real.sqrt_le_sqrt (mul_le_mul
            (R.lambdaRate_mono K (by rw [← PNat.coe_le_coe, pnat_sub_one_val h1n]; omega))
            (R.muRate_mono K (by change (n : ℕ) ≤ (n : ℕ) + 1; omega))
            (R.muRate_pos _ _).le (R.lambdaRate_pos _ _).le)
        have hvp : r ^ ((n - 1 : ℕ+) : ℕ) = r⁻¹ * r ^ (n : ℕ) := by
          rw [pnat_sub_one_val h1n]
          have h1 : 1 < (n : ℕ) := h1n
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ (n : ℕ)), pow_succ']
          field_simp [hr0.ne']
        calc Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) * ‖v (n - 1)‖
            ≤ Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) *
                (C * r ^ ((n - 1 : ℕ+) : ℕ)) :=
              mul_le_mul hstep (hv_bd (n - 1)) (norm_nonneg _) (Real.sqrt_nonneg _)
          _ = C * r⁻¹ * (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * r ^ (n : ℕ)) := by
              rw [hvp]; ring
          _ ≤ C * r⁻¹ * (M * q ^ (n : ℕ)) :=
              mul_le_mul_of_nonneg_left (hbd_off n) (by positivity)
          _ = M * C * r⁻¹ * q ^ (n : ℕ) := by ring
      · rw [norm_zero]; have hq0 : 0 < q := hq.1; positivity
    have h3 : ‖((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * v n‖ ≤ M * C * q ^ (n : ℕ) := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (add_pos (R.lambdaRate_pos K n) (R.muRate_pos K n)).le]
      calc (R.lambdaRate K n + R.muRate K n) * ‖v n‖
          ≤ C * ((R.lambdaRate K n + R.muRate K n) * r ^ (n : ℕ)) := by
            nlinarith [R.lambdaRate_pos K n, R.muRate_pos K n, hv_bd n]
        _ ≤ C * (M * q ^ (n : ℕ)) := mul_le_mul_of_nonneg_left (hbd_diag n) hC.le
        _ = M * C * q ^ (n : ℕ) := by ring
    rw [R.formalLK_def]
    calc ‖_‖ ≤ ‖(Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) * v (n + 1) +
            (if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) * v (n - 1)
              else 0)‖ + ‖((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * v n‖ := norm_sub_le _ _
      _ ≤ ‖(Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) * v (n + 1)‖ +
            ‖if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) * v (n - 1)
              else 0‖ + ‖((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * v n‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ M * C * q ^ (n : ℕ) + M * C * r⁻¹ * q ^ (n : ℕ) + M * C * q ^ (n : ℕ) :=
          add_le_add (add_le_add h1 h2) h3
      _ = B * q ^ (n : ℕ) := by dsimp only [B]; ring
  have hgeom : Summable (fun k : ℕ ↦ (B * q) ^ 2 * (q ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg q) (by nlinarith [hq.1, hq.2])).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hgeom
  calc ‖R.formalLK K (fun m ↦ v m) (pnatOfNat k)‖ ^ 2
      ≤ (B * q ^ (pnatOfNat k : ℕ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hbound (pnatOfNat k)) 2
    _ = (B * q) ^ 2 * (q ^ 2) ^ k := by
        change (B * q ^ (k + 1)) ^ 2 = _
        have hq1 : (q ^ (k + 1)) ^ 2 = q ^ 2 * (q ^ 2) ^ k := by
          rw [pow_succ' q k, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        rw [mul_pow B, hq1]; ring

end CoreAndSelfAdjoint

end BirthDeathRates

end Papers.arxiv_2204_10748

end
