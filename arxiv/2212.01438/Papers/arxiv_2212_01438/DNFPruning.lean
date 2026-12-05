/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Matvey Smirnov, Nikolai
   Zamarashkin, "On the optimal rank-1 approximation of matrices in the Chebyshev norm",
   arXiv:2212.01438, https://arxiv.org/abs/2212.01438, DOI:
   https://doi.org/10.1016/j.laa.2023.09.007. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01438.Convergence

/-!
# Loop Ancestors, DNF Pruning, and Intended-Domain Benchmarks

This module formalizes the unique loop ancestor $L_A(j)$ in the sign dependency graph $G_A^{sd}$,
boolean sign-restriction sets $P(B)$, the disjunctive-normal-form (DNF) pruning update and global
rank-1 Chebyshev approximation algorithm, and intended-domain non-vacuity benchmarks on nonsingular
$3 \times 3$ matrices in $\mathrm{PC}_{3,3}$ (`numres.tex`,
lines 1–30).

## Main declarations

* `Matrix.loopAncestor`, `Matrix.reflTransGen_loopAncestor`, `Matrix.loopAncestor_mem_loopCols`,
  `Matrix.eq_loopAncestor_iff`, `Matrix.loopAncestor_of_mem_loopCols`:
  unique loop ancestor $L_A(j) \in F$ reaching column $j$ in $G_A^{sd}$.
* `Matrix.signRestrictionSet`, `Matrix.coe_mem_signRestrictionSet_iff`,
  `Matrix.alternanceConj`, `Matrix.mem_signRestrictionSet_alternanceConj_iff`,
  `Matrix.dnfDisj`, `Matrix.mem_signRestrictionSet_dnfDisj_iff`:
  boolean sign-restriction sets $P(B) \subseteq \prod_{j \in F} \{-1, 1\}$, elementary DNF
  conjunctions from two-dimensional alternance columns, and disjunctions across runs.
* `Matrix.mem_signRestrictionSet_and_altMinEnergy_le_of_alternanceConj`,
  `Matrix.nonempty_of_dnf_antipodal_cover`,
  `Matrix.sInf_norm_sub_vecMulVec_eq_inf'_of_dnf_antipodal_cover`,
  `Matrix.exists_dnf_runs_achieving_sInf`:
  DNF pruning lower bound $E(A, v_0) \le E(A, v)$ on covered sign vectors, correctness of the
  DNF-pruned global rank-1 Chebyshev algorithm, and existence of a pruned cover of size at most
  $2^{|F| - 1}$.
* `Matrix.benchmarkMatrix3_global_min_and_attainment`, `Matrix.rankOneCompBenchmark3`,
  `Matrix.rankOneCompBenchmark3_preservesChebyshev`, `Matrix.rankOneCompBenchmark3_det`,
  `Matrix.rankOneCompBenchmark3_det_ne_zero`, `Matrix.rankOneCompBenchmark3_joint_nonvacuity`:
  intended-domain non-vacuity witnesses on nonsingular $3 \times 3$ matrices in $\mathrm{PC}_{3,3}$.

## Source correspondence

* Loop ancestor $L_A(j)$, , and DNF pruning (`numres.tex:1–30`):
  `Matrix.loopAncestor`, `Matrix.eq_loopAncestor_iff`, `Matrix.signRestrictionSet`,
  `Matrix.alternanceConj`, `Matrix.dnfDisj`,
  `Matrix.mem_signRestrictionSet_and_altMinEnergy_le_of_alternanceConj`,
  `Matrix.sInf_norm_sub_vecMulVec_eq_inf'_of_dnf_antipodal_cover`,
  `Matrix.exists_dnf_runs_achieving_sInf`.
* Intended-domain non-vacuity benchmarks (`Convergence.tex:165–197`):
  `Matrix.benchmarkMatrix3_global_min_and_attainment`, `Matrix.rankOneCompBenchmark3`,
  `Matrix.rankOneCompBenchmark3_joint_nonvacuity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01438

open _root_.Matrix _root_.Digraph
open scoped _root_.Matrix _root_.Matrix.Norms.Elementwise

namespace Matrix

open _root_.Papers.arxiv_2212_01438.Digraph

/-! ### Part 1: Loop ancestors, DNF pruning, and optimal rank-1 approximation algorithm -/

section DNFPruning

variable {m n : ℕ}

/-- The loop ancestor $L_A(j)$ of column `j : Fin n`, obtained by iterating
`l ↦ rowDomIdx A (colDomIdx A l)` `n - 1` times starting from `j`. -/
noncomputable def loopAncestor [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    Fin n := (fun l ↦ rowDomIdx A (colDomIdx A l))^[n - 1] j

theorem loopAncestor_def [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    loopAncestor A j = (fun l ↦ rowDomIdx A (colDomIdx A l))^[n - 1] j := by rfl

/-- Every column `j` is reachable from `loopAncestor A j` in `signDepDigraph A`. -/
theorem reflTransGen_loopAncestor [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) : Relation.ReflTransGen (signDepDigraph A).Adj (loopAncestor A j) j := by
  suffices h : ∀ s : ℕ, Relation.ReflTransGen (signDepDigraph A).Adj
      ((fun l ↦ rowDomIdx A (colDomIdx A l))^[s] j) j from h (n - 1)
  intro s; induction s with
  | zero => exact Relation.ReflTransGen.refl
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact Relation.ReflTransGen.head ((signDepDigraph_adj A _ _).mpr rfl) ih

/-- For `1 < m`, `1 < n`, and `PreservesChebyshev A`, `loopAncestor A j` belongs to `loopCols A`. -/
theorem loopAncestor_mem_loopCols [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (j : Fin n) :
    loopAncestor A j ∈ loopCols A := by
  have hdepth : depth (signDepDigraph A) ≤ n := by
    simpa only [Fintype.card_fin] using depth_le_card (signDepDigraph A)
  exact (mem_loopCols_iff A _).mpr (isLoopVertex_iterate_rowDomIdx_colDomIdx hm hn hA j (by omega))

/-- Uniqueness characterization of `loopAncestor A j`: for `1 < m`, `1 < n`, and
`PreservesChebyshev A`, `l ∈ loopCols A` reaches `j` in `signDepDigraph A` iff
`l = loopAncestor A j`. -/
theorem eq_loopAncestor_iff [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (l j : Fin n) :
    l ∈ loopCols A ∧ Relation.ReflTransGen (signDepDigraph A).Adj l j ↔ l = loopAncestor A j :=
  ⟨fun ⟨hl, hreach⟩ ↦ (existsUnique_isLoopVertex_reachable_signDepDigraph hm hn hA j).unique
      ⟨(mem_loopCols_iff A l).mp hl, hreach⟩
      ⟨(mem_loopCols_iff A _).mp (loopAncestor_mem_loopCols hm hn hA j),
        reflTransGen_loopAncestor A j⟩,
    fun h ↦ h ▸ ⟨loopAncestor_mem_loopCols hm hn hA j, reflTransGen_loopAncestor A j⟩⟩

/-- On any loop column `l ∈ loopCols A`, `loopAncestor A l = l`. -/
theorem loopAncestor_of_mem_loopCols [NeZero m] [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    {l : Fin n} (hl : l ∈ loopCols A) : loopAncestor A l = l :=
  Function.iterate_fixed ((isLoopVertex_signDepDigraph_iff A l).mp ((mem_loopCols_iff A l).mp hl)) _

/-- The sign-restriction subset $P(B) \subseteq \prod_{j \in F} \{-1, 1\}$ associated with a boolean
function `B : (loopCols A → Bool) → Bool`, encoding `1 ↦ true` and `-1 ↦ false`. -/
def signRestrictionSet [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (B : (loopCols A → Bool) → Bool) : Set (loopCols A → ℝ) :=
  {x : loopCols A → ℝ | (∀ j : loopCols A, x j = -1 ∨ x j = 1) ∧
    B (fun j ↦ @decide (x j = 1) (Classical.propDecidable _)) = true}

theorem signRestrictionSet_def [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (B : (loopCols A → Bool) → Bool) :
    signRestrictionSet A B =
      {x : loopCols A → ℝ | (∀ j : loopCols A, x j = -1 ∨ x j = 1) ∧
        B (fun j ↦ @decide (x j = 1) (Classical.propDecidable _)) = true} := by rfl

@[simp, grind =]
theorem mem_signRestrictionSet_iff [NeZero m] [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    {B : (loopCols A → Bool) → Bool} {x : loopCols A → ℝ} :
    x ∈ signRestrictionSet A B ↔
      (∀ j : loopCols A, x j = -1 ∨ x j = 1) ∧
        B (fun j ↦ @decide (x j = 1) (Classical.propDecidable _)) = true := Iff.rfl

theorem coe_mem_signRestrictionSet_iff [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (B : (loopCols A → Bool) → Bool) (t : SignVec n) :
    (fun j : loopCols A ↦ t j.1) ∈ signRestrictionSet A B ↔
      B (fun j ↦ @decide (t j.1 = 1) (Classical.propDecidable _)) = true :=
  and_iff_right fun j ↦ t.apply_eq_neg_one_or_one j.1

/-- Elementary DNF conjunction $x_{L_A(s_1)}^{\mathrm{sign}(w_{L_A(s_1)})} \cdots
x_{L_A(s_k)}^{\mathrm{sign}(w_{L_A(s_k)})}$ on `loopCols A → Bool` associated with a limit vector
`w` and alternance columns `colSeq : Fin k → Fin n`. -/
noncomputable def alternanceConj [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin n → ℝ) {k : ℕ} (colSeq : Fin k → Fin n) (b : loopCols A → Bool) : Bool :=
  @decide (∀ s : Fin k, ∃ hl : loopAncestor A (colSeq s) ∈ loopCols A,
    (if b ⟨loopAncestor A (colSeq s), hl⟩ then (1 : ℝ) else -1) =
      Real.sign (w (loopAncestor A (colSeq s)))) (Classical.propDecidable _)

theorem alternanceConj_def [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin n → ℝ) {k : ℕ} (colSeq : Fin k → Fin n) (b : loopCols A → Bool) :
    alternanceConj A w colSeq b =
      @decide (∀ s : Fin k, ∃ hl : loopAncestor A (colSeq s) ∈ loopCols A,
        (if b ⟨loopAncestor A (colSeq s), hl⟩ then (1 : ℝ) else -1) =
          Real.sign (w (loopAncestor A (colSeq s)))) (Classical.propDecidable _) := by rfl

@[simp, grind =]
theorem alternanceConj_eq_true_iff [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin n → ℝ) {k : ℕ} (colSeq : Fin k → Fin n) (b : loopCols A → Bool) :
    alternanceConj A w colSeq b = true ↔
      ∀ s : Fin k, ∃ hl : loopAncestor A (colSeq s) ∈ loopCols A,
        (if b ⟨loopAncestor A (colSeq s), hl⟩ then (1 : ℝ) else -1) =
          Real.sign (w (loopAncestor A (colSeq s))) := by simp [alternanceConj]

/-- For `1 < m`, `1 < n`, and `PreservesChebyshev A`, the restriction of `t : SignVec n` to
`loopCols A` lies in `signRestrictionSet A (alternanceConj A w colSeq)` iff `t` matches
`Real.sign ∘ w` at `loopAncestor A (colSeq s)` for all `s : Fin k`. -/
theorem mem_signRestrictionSet_alternanceConj_iff [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (w : Fin n → ℝ)
    {k : ℕ} (colSeq : Fin k → Fin n) (t : SignVec n) :
    (fun j : loopCols A ↦ t j.1) ∈ signRestrictionSet A (alternanceConj A w colSeq) ↔
      ∀ s : Fin k, t (loopAncestor A (colSeq s)) = Real.sign (w (loopAncestor A (colSeq s))) := by
  rw [coe_mem_signRestrictionSet_iff, alternanceConj_eq_true_iff]
  have hval : ∀ l : Fin n,
      (if @decide (t l = 1) (Classical.propDecidable _) then (1 : ℝ) else -1) = t l := fun l ↦ by
    rcases t.apply_eq_neg_one_or_one l with h | h
    · rw [h, decide_eq_false (by norm_num)]; norm_num
    · rw [h, decide_eq_true rfl]; norm_num
  exact ⟨fun h s ↦ (hval _).symm.trans (h s).2,
    fun h s ↦ ⟨loopAncestor_mem_loopCols hm hn hA (colSeq s), (hval _).trans (h s)⟩⟩

/-- Disjunction of a finite family of boolean functions on `loopCols A → Bool` (initialized at
`false` when the index set is empty). -/
noncomputable def dnfDisj [NeZero m] [NeZero n] {α : Type*} (A : Matrix (Fin m) (Fin n) ℝ)
    (runs : Finset α) (conj : α → (loopCols A → Bool) → Bool)
    (b : loopCols A → Bool) : Bool :=
  @decide (∃ r ∈ runs, conj r b = true) (Classical.propDecidable _)

theorem dnfDisj_def [NeZero m] [NeZero n] {α : Type*} (A : Matrix (Fin m) (Fin n) ℝ)
    (runs : Finset α) (conj : α → (loopCols A → Bool) → Bool) (b : loopCols A → Bool) :
    dnfDisj A runs conj b =
      @decide (∃ r ∈ runs, conj r b = true) (Classical.propDecidable _) := by rfl

@[simp, grind =]
theorem dnfDisj_eq_true_iff [NeZero m] [NeZero n] {α : Type*} (A : Matrix (Fin m) (Fin n) ℝ)
    (runs : Finset α) (conj : α → (loopCols A → Bool) → Bool) (b : loopCols A → Bool) :
    dnfDisj A runs conj b = true ↔ ∃ r ∈ runs, conj r b = true := by simp [dnfDisj]

/-- Membership of `t|_F` in `signRestrictionSet A (dnfDisj A runs conj)` holds iff `t|_F` belongs
to `signRestrictionSet A (conj r)` for some `r ∈ runs`. -/
theorem mem_signRestrictionSet_dnfDisj_iff [NeZero m] [NeZero n] {α : Type*}
    (A : Matrix (Fin m) (Fin n) ℝ) (runs : Finset α) (conj : α → (loopCols A → Bool) → Bool)
    (t : SignVec n) :
    (fun j : loopCols A ↦ t j.1) ∈ signRestrictionSet A (dnfDisj A runs conj) ↔
      ∃ r ∈ runs, (fun j : loopCols A ↦ t j.1) ∈ signRestrictionSet A (conj r) := by
  rw [coe_mem_signRestrictionSet_iff, dnfDisj_eq_true_iff]
  simp_rw [coe_mem_signRestrictionSet_iff]

/-- DNF pruning theorem: if `w` is a cluster point of `normalizedAltMinV A v₀` for a Chebyshev
vector `v₀` (`1 < m`, `1 < n`, `PreservesChebyshev A`) and `(rowSeq, colSeq)` is a two-dimensional
alternance for `(A, chebyshevPhi A w, w)`, then `hv₀.toSignVec|_F` belongs to
`signRestrictionSet A (alternanceConj A w colSeq)`, and any Chebyshev vector `v` whose sign vector
on `loopCols A` (or that of `-v`) belongs to `signRestrictionSet A (alternanceConj A w colSeq)`
satisfies `altMinEnergy A v₀ ≤ altMinEnergy A v`. -/
theorem mem_signRestrictionSet_and_altMinEnergy_le_of_alternanceConj [NeZero m] [NeZero n]
    (hm : 1 < m) (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) {w : Fin n → ℝ}
    (hw : MapClusterPt w Filter.atTop (normalizedAltMinV A v₀))
    {k : ℕ} {rowSeq : Fin k → Fin m} {colSeq : Fin k → Fin n}
    (hAlt : IsTwoDimAlternance A (chebyshevPhi A w) w rowSeq colSeq) :
    (fun j : loopCols A ↦ hv₀.toSignVec j.1) ∈
        signRestrictionSet A (alternanceConj A w colSeq) ∧
      ∀ {v : Fin n → ℝ} (hv : IsChebyshevVec v),
        ((fun j : loopCols A ↦ hv.toSignVec j.1) ∈
            signRestrictionSet A (alternanceConj A w colSeq) ∨
          (fun j : loopCols A ↦ (-hv.toSignVec) j.1) ∈
            signRestrictionSet A (alternanceConj A w colSeq)) →
        altMinEnergy A v₀ ≤ altMinEnergy A v := by
  have hw_reg := isChebyshevVec_and_altMinEnergy_eq_of_mapClusterPt hm hn hA hv₀ hw
  have hw_sign := chebyshevSign_eq_stabilizedSign_of_mapClusterPt hm hn hA hv₀ hw
  let t₀ : SignVec n := stabilizedSign A hv₀.toSignVec
  have ht₀_loop := isLoopVertex_stabilizedSign hm hn hA hv₀.toSignVec
  have hself : (fun j : loopCols A ↦ hv₀.toSignVec j.1) ∈
      signRestrictionSet A (alternanceConj A w colSeq) := by
    rw [mem_signRestrictionSet_alternanceConj_iff hm hn hA]; intro s
    have hl := (mem_loopCols_iff A _).mp (loopAncestor_mem_loopCols hm hn hA (colSeq s))
    have h1 : Real.sign (w (loopAncestor A (colSeq s))) = t₀ (loopAncestor A (colSeq s)) := by
      simpa only [chebyshevSign_apply] using congrFun hw_sign (loopAncestor A (colSeq s))
    exact (stabilizedSign_apply_of_isLoopVertex_signDepDigraph hm hn hA hv₀.toSignVec hl).symm.trans
      h1.symm
  have hpos_branch : ∀ {v : Fin n → ℝ} (hv : IsChebyshevVec v),
      (fun j : loopCols A ↦ hv.toSignVec j.1) ∈
        signRestrictionSet A (alternanceConj A w colSeq) →
      altMinEnergy A v₀ ≤ altMinEnergy A v := fun hv hmem ↦ by
    rw [mem_signRestrictionSet_alternanceConj_iff hm hn hA] at hmem
    obtain ⟨w', hw'_cl, -, -, -, hnorm_w', -⟩ :=
      exists_limit_chebyshevVec_hasTwoDimAlternance hm hn hA hv
    have hw'_sign := chebyshevSign_eq_stabilizedSign_of_mapClusterPt hm hn hA hv hw'_cl
    let t : SignVec n := stabilizedSign A hv.toSignVec
    have ht_loop := isLoopVertex_stabilizedSign hm hn hA hv.toSignVec
    have hcol_sign : ∀ s : Fin k, Real.sign (w (colSeq s)) = Real.sign (w' (colSeq s)) := fun s ↦ by
      set j := colSeq s; set l := loopAncestor A j
      have hl := (mem_loopCols_iff A l).mp (loopAncestor_mem_loopCols hm hn hA j)
      have h2 : Real.sign (w l) = t₀ l := by
        simpa only [chebyshevSign_apply] using congrFun hw_sign l
      have htl : t l = t₀ l :=
        (stabilizedSign_apply_of_isLoopVertex_signDepDigraph hm hn hA hv.toSignVec hl).trans
          ((hmem s).trans h2)
      have hdiv := div_eq_div_of_isLoopVertex_of_reachable hm hn hA ht₀_loop ht_loop hl
        (reflTransGen_loopAncestor A j)
      rw [htl, div_eq_div_iff (t₀.apply_ne_zero j) (t.apply_ne_zero j)] at hdiv
      have hw_j : Real.sign (w j) = t₀ j := by
        simpa only [chebyshevSign_apply] using congrFun hw_sign j
      have hw'_j : Real.sign (w' j) = t j := by
        simpa only [chebyshevSign_apply] using congrFun hw'_sign j
      rw [hw_j, hw'_j, (mul_left_cancel₀ (t₀.apply_ne_zero l) hdiv).symm]
    exact hw_reg.2.2.2 ▸ hnorm_w' ▸ daugavet_of_sign_v_eq hAlt (chebyshevPhi A w') w' hcol_sign
  refine ⟨hself, fun {v} hv hmem ↦ hmem.elim (hpos_branch hv) fun hneg ↦ ?_⟩
  have hneg_to : hv.neg.toSignVec = -hv.toSignVec := by
    ext j; rw [IsChebyshevVec.toSignVec_apply, Pi.neg_apply, Real.sign_neg, SignVec.neg_apply,
      IsChebyshevVec.toSignVec_apply]
  simpa only [altMinEnergy_neg] using hpos_branch hv.neg (by simpa only [hneg_to] using hneg)

/-- If a finite family `runs` of boolean functions on `loopCols A → Bool` covers every sign vector
`t : SignVec n` up to negation via `dnfDisj A runs conj`, then `runs` is nonempty. -/
theorem nonempty_of_dnf_antipodal_cover [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    {α : Type*} {runs : Finset α} {conj : α → (loopCols A → Bool) → Bool}
    (hcov : ∀ t : SignVec n,
      (fun j : loopCols A ↦ t j.1) ∈ signRestrictionSet A (dnfDisj A runs conj) ∨
        (fun j : loopCols A ↦ (-t) j.1) ∈ signRestrictionSet A (dnfDisj A runs conj)) :
    runs.Nonempty :=
  (hcov 1).elim
    (fun h ↦ let ⟨r, hr, _⟩ := (mem_signRestrictionSet_dnfDisj_iff A runs conj 1).mp h; ⟨r, hr⟩)
    (fun h ↦ let ⟨r, hr, _⟩ := (mem_signRestrictionSet_dnfDisj_iff A runs conj (-1)).mp h; ⟨r, hr⟩)

/-- Correctness of the DNF-pruned optimal rank-1 Chebyshev approximation algorithm: given any
finite family `runs` of alternating minimization runs `(v r, w r, rowSeq r, colSeq r)` whose DNF
disjunction covers all `t : SignVec n` up to sign negation on `loopCols A`, the minimum of
`altMinEnergy A (v r)` over `r ∈ runs` equals the global rank-1 Chebyshev distance. -/
theorem sInf_norm_sub_vecMulVec_eq_inf'_of_dnf_antipodal_cover [NeZero m] [NeZero n]
    (hm : 1 < m) (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    {α : Type*} {runs : Finset α} {v : α → Fin n → ℝ} {w : α → Fin n → ℝ} {k : α → ℕ}
    {rowSeq : ∀ r, Fin (k r) → Fin m} {colSeq : ∀ r, Fin (k r) → Fin n}
    (hv : ∀ r ∈ runs, IsChebyshevVec (v r))
    (hw : ∀ r ∈ runs, MapClusterPt (w r) Filter.atTop (normalizedAltMinV A (v r)))
    (hAlt : ∀ r ∈ runs, IsTwoDimAlternance A (chebyshevPhi A (w r)) (w r) (rowSeq r) (colSeq r))
    (hcov : ∀ t : SignVec n,
      (fun j : loopCols A ↦ t j.1) ∈
          signRestrictionSet A (dnfDisj A runs fun r ↦ alternanceConj A (w r) (colSeq r)) ∨
        (fun j : loopCols A ↦ (-t) j.1) ∈
          signRestrictionSet A (dnfDisj A runs fun r ↦ alternanceConj A (w r) (colSeq r))) :
    sInf ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ‖A - vecMulVec p.1 p.2‖) '' Set.univ) =
      runs.inf' (nonempty_of_dnf_antipodal_cover A hcov) (fun r ↦ altMinEnergy A (v r)) := by
  refine le_antisymm
    ((Finset.le_inf'_iff _ _).mpr fun r _ ↦ sInf_rank_one_le_altMinEnergy A (v r)) ?_
  rw [sInf_norm_sub_vecMulVec_eq_inf'_loopSignSet hm hn hA]
  obtain ⟨t₀, -, hmin⟩ :=
    Finset.exists_mem_eq_inf' (loopSignSet_nonempty hm hn hA) (fun t ↦ altMinEnergy A t)
  rw [hmin]
  rcases hcov t₀ with hpos | hneg
  · obtain ⟨r, hr, hmr⟩ := (mem_signRestrictionSet_dnfDisj_iff A runs _ t₀).mp hpos
    exact (Finset.inf'_le (fun r ↦ altMinEnergy A (v r)) hr).trans
      ((mem_signRestrictionSet_and_altMinEnergy_le_of_alternanceConj hm hn hA (hv r hr) (hw r hr)
        (hAlt r hr)).2 t₀.isChebyshevVec (Or.inl (by rwa [SignVec.toSignVec_isChebyshevVec])))
  · obtain ⟨r, hr, hmr⟩ := (mem_signRestrictionSet_dnfDisj_iff A runs _ (-t₀)).mp hneg
    exact (Finset.inf'_le (fun r ↦ altMinEnergy A (v r)) hr).trans
      ((mem_signRestrictionSet_and_altMinEnergy_le_of_alternanceConj hm hn hA (hv r hr) (hw r hr)
        (hAlt r hr)).2 t₀.isChebyshevVec (Or.inr (by rwa [SignVec.toSignVec_isChebyshevVec])))

/-- Existence of a valid finite collection `runs : Finset (SignVec n)` with
`2 * runs.card ≤ 2 ^ (loopCols A).card` whose DNF disjunction covers all `t : SignVec n` up to sign
negation and whose minimum `altMinEnergy` attains the global rank-1 Chebyshev distance. -/
theorem exists_dnf_runs_achieving_sInf [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    ∃ (runs : Finset (SignVec n)) (w : SignVec n → Fin n → ℝ) (k : SignVec n → ℕ)
      (rowSeq : ∀ r, Fin (k r) → Fin m) (colSeq : ∀ r, Fin (k r) → Fin n),
      2 * runs.card ≤ 2 ^ (loopCols A).card ∧
      (∀ r ∈ runs, MapClusterPt (w r) Filter.atTop (normalizedAltMinV A r)) ∧
      (∀ r ∈ runs, IsTwoDimAlternance A (chebyshevPhi A (w r)) (w r) (rowSeq r) (colSeq r)) ∧
      (∃ hcov : ∀ t : SignVec n,
          (fun j : loopCols A ↦ t j.1) ∈
              signRestrictionSet A (dnfDisj A runs fun r ↦ alternanceConj A (w r) (colSeq r)) ∨
            (fun j : loopCols A ↦ (-t) j.1) ∈
              signRestrictionSet A (dnfDisj A runs fun r ↦ alternanceConj A (w r) (colSeq r)),
        sInf ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ‖A - vecMulVec p.1 p.2‖) '' Set.univ) =
          runs.inf' (nonempty_of_dnf_antipodal_cover A hcov) (fun r ↦ altMinEnergy A r)) := by
  obtain ⟨L', -, hL'_cov, hL'_card⟩ := exists_antipodal_half_loopSignSet (by omega) hA
  have hex : ∀ r : SignVec n, ∃ (wr : Fin n → ℝ) (kr : ℕ) (rs : Fin kr → Fin m)
      (cs : Fin kr → Fin n), MapClusterPt wr Filter.atTop (normalizedAltMinV A r) ∧
        IsTwoDimAlternance A (chebyshevPhi A wr) wr rs cs := fun r ↦ by
    obtain ⟨wr, hcl, -, -, -, -, hAlt⟩ :=
      exists_limit_chebyshevVec_hasTwoDimAlternance hm hn hA r.isChebyshevVec
    obtain ⟨kr, rs, cs, hIsAlt⟩ := (hasTwoDimAlternance_def _ _ _).mp hAlt
    exact ⟨wr, kr, rs, cs, hcl, hIsAlt⟩
  let w : SignVec n → Fin n → ℝ := fun r ↦ (hex r).choose
  let k : SignVec n → ℕ := fun r ↦ (hex r).choose_spec.choose
  let rowSeq : ∀ r, Fin (k r) → Fin m := fun r ↦ (hex r).choose_spec.choose_spec.choose
  let colSeq : ∀ r, Fin (k r) → Fin n := fun r ↦ (hex r).choose_spec.choose_spec.choose_spec.choose
  have hw : ∀ r, MapClusterPt (w r) Filter.atTop (normalizedAltMinV A r) :=
    fun r ↦ (hex r).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hAlt : ∀ r, IsTwoDimAlternance A (chebyshevPhi A (w r)) (w r) (rowSeq r) (colSeq r) :=
    fun r ↦ (hex r).choose_spec.choose_spec.choose_spec.choose_spec.2
  have hself : ∀ r : SignVec n, (fun j : loopCols A ↦ r j.1) ∈
      signRestrictionSet A (alternanceConj A (w r) (colSeq r)) := fun r ↦ by
    simpa only [SignVec.toSignVec_isChebyshevVec] using
      (mem_signRestrictionSet_and_altMinEnergy_le_of_alternanceConj hm hn hA r.isChebyshevVec
        (hw r) (hAlt r)).1
  have hcov : ∀ t : SignVec n,
      (fun j : loopCols A ↦ t j.1) ∈
          signRestrictionSet A (dnfDisj A L' fun r ↦ alternanceConj A (w r) (colSeq r)) ∨
        (fun j : loopCols A ↦ (-t) j.1) ∈
          signRestrictionSet A (dnfDisj A L' fun r ↦ alternanceConj A (w r) (colSeq r)) := by
    intro t
    let f : SignVec n := stabilizedSign A t
    have htf_eq : (fun j : loopCols A ↦ t j.1) = (fun j : loopCols A ↦ f j.1) := by
      ext ⟨l, hl⟩; exact (stabilizedSign_apply_of_isLoopVertex_signDepDigraph hm hn hA t
        ((mem_loopCols_iff A l).mp hl)).symm
    have hnegtf_eq : (fun j : loopCols A ↦ (-t) j.1) = (fun j : loopCols A ↦ (-f) j.1) := by
      ext ⟨l, hl⟩; exact congrArg Neg.neg (congrFun htf_eq ⟨l, hl⟩)
    exact (hL'_cov f (mem_loopSignSet_iff.mpr (isLoopVertex_stabilizedSign hm hn hA t))).imp
      (fun hf ↦ htf_eq.symm ▸ (mem_signRestrictionSet_dnfDisj_iff A L' _ f).mpr ⟨f, hf, hself f⟩)
      (fun hf ↦ hnegtf_eq.symm ▸ (mem_signRestrictionSet_dnfDisj_iff A L' _ (-f)).mpr
        ⟨-f, hf, hself (-f)⟩)
  refine ⟨L', w, k, rowSeq, colSeq, ?_, fun r _ ↦ hw r, fun r _ ↦ hAlt r, hcov,
    sInf_norm_sub_vecMulVec_eq_inf'_of_dnf_antipodal_cover hm hn hA
      (fun r _ ↦ r.isChebyshevVec) (fun r _ ↦ hw r) (fun r _ ↦ hAlt r) hcov⟩
  rw [hL'_card, card_loopSignSet hm hn hA]

end DNFPruning

/-! ### Part 2: Intended-domain non-vacuity benchmarks -/

section Benchmarks

/-- Non-vacuity instantiation of the global rank-1 Chebyshev approximation and attainment theorems
on the nonsingular benchmark matrix `benchmarkMatrix3 ∈ PC_{3,3}` (`det = 896 ≠ 0`). -/
theorem benchmarkMatrix3_global_min_and_attainment :
    PreservesChebyshev benchmarkMatrix3 ∧
      benchmarkMatrix3.det ≠ 0 ∧
      sInf ((fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
          ‖benchmarkMatrix3 - vecMulVec p.1 p.2‖) '' Set.univ) =
        (loopSignSet benchmarkMatrix3).inf'
          (loopSignSet_nonempty (by decide) (by decide) benchmarkMatrix3_preservesChebyshev)
          (fun t ↦ altMinEnergy benchmarkMatrix3 t) ∧
      ∃ t ∈ loopSignSet benchmarkMatrix3, ∃ w : Fin 3 → ℝ,
        MapClusterPt w Filter.atTop (normalizedAltMinV benchmarkMatrix3 t) ∧
        IsChebyshevVec w ∧ ‖w‖ = 1 ∧
        ‖benchmarkMatrix3 - vecMulVec (chebyshevPhi benchmarkMatrix3 w) w‖ =
          sInf ((fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
            ‖benchmarkMatrix3 - vecMulVec p.1 p.2‖) '' Set.univ) ∧
        HasTwoDimAlternance benchmarkMatrix3 (chebyshevPhi benchmarkMatrix3 w) w :=
  ⟨benchmarkMatrix3_preservesChebyshev, benchmarkMatrix3_det_ne_zero,
    sInf_norm_sub_vecMulVec_eq_inf'_loopSignSet (by decide) (by decide)
      benchmarkMatrix3_preservesChebyshev,
    exists_chebyshevVec_norm_sub_vecMulVec_eq_sInf (by decide) (by decide)
      benchmarkMatrix3_preservesChebyshev⟩

/-- Concrete nonsingular $3 \times 3$ matrix with rows `(16, 8, 7)`, `(8, 5, 3)`, and `(7, 3, 4)`,
belonging to a connected component of `preservesChebyshevSet 3 3` that contains a rank-1 matrix. -/
def rankOneCompBenchmark3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 16 | 0, 1 => 8 | 0, 2 => 7
    | 1, 0 => 8 | 1, 1 => 5 | 1, 2 => 3
    | 2, 0 => 7 | 2, 1 => 3 | 2, 2 => 4

private lemma isAlternanceFree_and_norm_zero_of_strict {v : Fin 3 → ℝ}
    (hdom : ∀ j : Fin 3, j ≠ 0 → |v j| < |v 0|) :
    IsAlternanceFree v ∧ |v 0| = ‖v‖ := by
  have hnorm : |v 0| = ‖v‖ := le_antisymm
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 0)
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ by
      rw [Real.norm_eq_abs]; exact if hj : j = 0 then hj ▸ le_rfl else (hdom j hj).le)
  exact ⟨(isAlternanceFree_def v).mpr
    ⟨0, hnorm, fun j hj ↦ by_contra fun hne ↦ (hdom j hne).ne (hj.trans hnorm.symm)⟩, hnorm⟩

private lemma rankOneCompBenchmark3_transpose :
    rankOneCompBenchmark3ᵀ = rankOneCompBenchmark3 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma rankOneCompBenchmark3_row_strict (i : Fin 3) :
    ∀ j : Fin 3, j ≠ 0 → |rankOneCompBenchmark3 i j| < |rankOneCompBenchmark3 i 0| := by
  intro j hj
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | norm_num [rankOneCompBenchmark3]

/-- `rankOneCompBenchmark3` preserves Chebyshev systems. -/
theorem rankOneCompBenchmark3_preservesChebyshev : PreservesChebyshev rankOneCompBenchmark3 := by
  rw [preservesChebyshev_iff_row_col_isAlternanceFree (by decide) (by decide),
    rankOneCompBenchmark3_transpose]
  have h := fun i ↦ (isAlternanceFree_and_norm_zero_of_strict
    (rankOneCompBenchmark3_row_strict i)).1
  exact ⟨h, h⟩

/-- The determinant of `rankOneCompBenchmark3` equals `11`. -/
theorem rankOneCompBenchmark3_det : rankOneCompBenchmark3.det = 11 := by
  rw [Matrix.det_fin_three]; simp [rankOneCompBenchmark3]; norm_num

/-- `rankOneCompBenchmark3` is nonsingular (`det ≠ 0`). -/
theorem rankOneCompBenchmark3_det_ne_zero : rankOneCompBenchmark3.det ≠ 0 := by
  rw [rankOneCompBenchmark3_det]; norm_num

/-- Joint non-vacuity on `rankOneCompBenchmark3`: it is a nonsingular matrix in
`preservesChebyshevSet 3 3` whose connected component contains a rank-1 matrix, so every Chebyshev
starting vector `v` achieves the global rank-1 Chebyshev distance in the limit. -/
theorem rankOneCompBenchmark3_joint_nonvacuity :
    PreservesChebyshev rankOneCompBenchmark3 ∧
      rankOneCompBenchmark3.det ≠ 0 ∧
      (∃ R ∈ connectedComponentIn (preservesChebyshevSet 3 3) rankOneCompBenchmark3,
        R.rank = 1) ∧
      ∀ v : Fin 3 → ℝ, IsChebyshevVec v →
        sInf ((fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
            ‖rankOneCompBenchmark3 - vecMulVec p.1 p.2‖) '' Set.univ) =
          altMinEnergy rankOneCompBenchmark3 v := by
  have hPC := rankOneCompBenchmark3_preservesChebyshev
  have hdom : ∀ i : Fin 3, rowDomIdx rankOneCompBenchmark3 i = 0 := fun i ↦ by
    rw [rowDomIdx_def]
    exact (((hPC.row_isAlternanceFree (by decide) i).abs_eq_norm_iff 0).mp
      (isAlternanceFree_and_norm_zero_of_strict (rankOneCompBenchmark3_row_strict i)).2).symm
  have hcol : ∀ j : Fin 3, colDomIdx rankOneCompBenchmark3 j = 0 := fun j ↦ by
    rw [colDomIdx_eq_rowDomIdx_transpose, rankOneCompBenchmark3_transpose, hdom j]
  have hrank : ∃ R ∈ connectedComponentIn (preservesChebyshevSet 3 3) rankOneCompBenchmark3,
      R.rank = 1 :=
    (exists_rank_one_mem_connectedComponentIn_iff (by decide) (by decide)
      (mem_preservesChebyshevSet_iff.mpr hPC)).mpr
      ⟨fun i₁ i₂ ↦ (hdom i₁).trans (hdom i₂).symm, fun j₁ j₂ ↦ (hcol j₁).trans (hcol j₂).symm⟩
  exact ⟨hPC, rankOneCompBenchmark3_det_ne_zero, hrank,
    fun v hv ↦ sInf_norm_sub_vecMulVec_eq_altMinEnergy_of_rank_one_component (by decide)
      (by decide) hPC hrank hv⟩

end Benchmarks

end Matrix

end Papers.arxiv_2212_01438

end
