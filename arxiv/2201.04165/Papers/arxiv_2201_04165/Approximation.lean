module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giannis Alonistiotis, Antonis Antonopoulos,
   Nikolaos Melissinos, Aris Pagourtzis, Stavros Petsalakis, Manolis Vasilakis, "Approximating
   Subset Sum Ratio via Partition Computations", arXiv:2201.04165,
   https://arxiv.org/abs/2201.04165. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Papers.arxiv_2201_04165.Bins
public import Papers.arxiv_2201_04165.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemmas 2–3, Binary Search for Small Elements, and Algorithms 1–2

Formalizes Sections 3.2, 3.3, and 4 (`main.tex:248–272, 332–550`) of `arXiv:2201.04165`:
- Lemma 2 (`lem:large_apx`, `main.tex:338–358`): `(1 + ε)`-approximation when the optimal
  constrained solution uses only large elements.
- Efficient greedy addition of small elements via prefix sums and `Cslib.Algorithms.Lean.lowerBound`
  / `Cslib.Query.lowerBoundQ` (`main.tex:508–515`).
- Lemma 3 (`lem:general`, `main.tex:385–506`): `(1 + ε)`-approximation when the optimal
  constrained solution includes small elements, together with a concrete counterexample
  (`case2a_partition_equality_counterexample`) showing that the intermediate equality
  `L₁* = L*_p` asserted inside the Case 2.a proof (`main.tex:461–462`) can fail while
  Lemma 3 itself holds unconditionally via a clean case split on `Σ(L*_p) + Σ(M)` vs `Σ(L̄*_p)`.
- Algorithm 1 (`constrainedSSR`, `alg:outline`, `main.tex:248–272`) and Algorithm 2
  (`ssr`, `alg:final`, `main.tex:521–550`) and their `(1 + ε)`-approximation theorems.
-/

public section

namespace Papers.arxiv_2201_04165

open Cslib (FreeM)
open Cslib.Algorithms.Lean Cslib.Query

/-! ### Lemma 2 (`lem:large_apx`, `main.tex:338–358`) -/

/-- If `(S₁, S₂)` is an optimal constrained SSR pair with `Σ(S₁) ≤ Σ(S₂)`, then `S₁` is an optimal
`Partition` solution on `S₁ ∪ S₂` (`main.tex:347`). -/
theorem isOptPartition_of_isOptConstrainedSSR {A S₁ S₂ : Finset ℕ} (hA : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) (hOpt : IsOptConstrainedSSR A hA S₁ S₂)
    (hle : setSum S₁ ≤ setSum S₂) :
    IsOptPartition (S₁ ∪ S₂) S₁ := by
  have hvalid := hOpt.constrained.valid
  have hdisj : Disjoint S₁ S₂ := hvalid.disjoint
  have hsumU : setSum (S₁ ∪ S₂) = setSum S₁ + setSum S₂ := setSum_union_disjoint hdisj
  have hS₁_pos : 0 < setSum S₁ :=
    setSum_pos_of_nonempty (fun a ha ↦ hpos a (hvalid.subset_left ha)) hvalid.nonempty_left
  refine ⟨Finset.subset_union_left, by omega, ?_⟩
  intro Z hZU h2Z
  by_contra hlt
  push Not at hlt
  have hZ_pos : 0 < setSum Z := lt_trans hS₁_pos hlt
  have hZ_ne : Z.Nonempty := nonempty_of_setSum_pos hZ_pos
  set Zbar := (S₁ ∪ S₂) \ Z
  have hZsum : setSum Zbar + setSum Z = setSum (S₁ ∪ S₂) := setSum_sdiff_add_subset hZU
  have hZ_le_bar : setSum Z ≤ setSum Zbar := by omega
  have hZbar_ne : Zbar.Nonempty := nonempty_of_setSum_pos (lt_of_lt_of_le hZ_pos hZ_le_bar)
  have hZbar_lt : setSum Zbar < setSum S₂ := by omega
  have hZ_pair : IsConstrainedSSRPair A hA Z Zbar := by
    refine ⟨⟨hZU.trans (Finset.union_subset hvalid.subset_left hvalid.subset_right),
        Finset.sdiff_subset.trans (Finset.union_subset hvalid.subset_left hvalid.subset_right),
        Finset.disjoint_sdiff, hZ_ne, hZbar_ne⟩, ?_⟩
    rw [Finset.union_sdiff_of_subset hZU]
    exact hOpt.constrained.max_mem
  have hOpt_le := hOpt.le_ratio Z Zbar hZ_pair
  rw [subsetSumRatio_eq_div_of_le hle, subsetSumRatio_eq_div_of_le hZ_le_bar] at hOpt_le
  have hS₁R : (0 : ℝ) < (setSum S₁ : ℝ) := by exact_mod_cast hS₁_pos
  have hZR : (0 : ℝ) < (setSum Z : ℝ) := by exact_mod_cast hZ_pos
  have hltR : (setSum S₁ : ℝ) < (setSum Z : ℝ) := by exact_mod_cast hlt
  have hbar_ltR : (setSum Zbar : ℝ) < (setSum S₂ : ℝ) := by exact_mod_cast hZbar_lt
  have hstrict : (setSum Zbar : ℝ) / (setSum Z : ℝ) < (setSum S₂ : ℝ) / (setSum S₁ : ℝ) := by
    rw [div_lt_div_iff₀ hZR hS₁R]
    nlinarith
  linarith

/-- **Lemma 2** (`lem:large_apx`, `main.tex:338–358`): If an optimal constrained SSR solution
`(S₁*, S₂*)` consists exclusively of large elements (`S* = S₁* ∪ S₂* ⊆ L`), and `Sp` is a
`(1 - ε')`-approximate Partition solution on `S*` with `(1 + ε') / (1 - ε') ≤ 1 + ε`, then
`(Sp, S* \ Sp)` is a valid SSR pair of large elements with ratio at most `(1 + ε) · r_opt`. -/
theorem lem_large_apx {A S₁ S₂ Sp : Finset ℕ} (hA : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) {ε ε' : ℝ} (hε'0 : 0 ≤ ε') (hε'1 : ε' < 1)
    (hε'_bound : (1 + ε') / (1 - ε') ≤ 1 + ε)
    (hS₁L : S₁ ⊆ largeElems A hA ε) (hS₂L : S₂ ⊆ largeElems A hA ε)
    (hOpt : IsOptConstrainedSSR A hA S₁ S₂)
    (hApx : IsApproxPartition ε' (S₁ ∪ S₂) Sp) :
    IsValidSSRPair A Sp (partComplement (S₁ ∪ S₂) Sp) ∧
      Sp ⊆ largeElems A hA ε ∧ partComplement (S₁ ∪ S₂) Sp ⊆ largeElems A hA ε ∧
      subsetSumRatio Sp (partComplement (S₁ ∪ S₂) Sp) ≤ (1 + ε) * subsetSumRatio S₁ S₂ := by
  -- WLOG assume Σ(S₁) ≤ Σ(S₂) by symmetry (`main.tex:346`).
  wlog hle : setSum S₁ ≤ setSum S₂ generalizing S₁ S₂
  · push Not at hle
    have hcomm : S₁ ∪ S₂ = S₂ ∪ S₁ := Finset.union_comm S₁ S₂
    rw [hcomm] at hApx ⊢
    have hres := this hS₂L hS₁L hOpt.symm hApx hle.le
    rw [subsetSumRatio_comm S₂ S₁] at hres
    exact hres
  set Sstar := S₁ ∪ S₂
  set SpBar := partComplement Sstar Sp
  have hSstarL : Sstar ⊆ largeElems A hA ε := Finset.union_subset hS₁L hS₂L
  have hSpL : Sp ⊆ largeElems A hA ε := hApx.subset.trans hSstarL
  have hSpBarL : SpBar ⊆ largeElems A hA ε := (partComplement_subset Sstar Sp).trans hSstarL
  have hOptP : IsOptPartition Sstar S₁ := isOptPartition_of_isOptConstrainedSSR hA hpos hOpt hle
  have hS₁_pos : 0 < setSum S₁ :=
    setSum_pos_of_nonempty (fun a ha ↦ hpos a (hOpt.constrained.valid.subset_left ha))
      hOpt.constrained.valid.nonempty_left
  have hS₁R : (0 : ℝ) < (setSum S₁ : ℝ) := by exact_mod_cast hS₁_pos
  have hEqOpt : setSum S₁ = optPartitionSum Sstar := hOptP.setSum_eq
  have hSp_ge : (1 - ε') * (setSum S₁ : ℝ) ≤ (setSum Sp : ℝ) := by
    rw [hEqOpt]
    exact hApx.approx_lower
  have hSp_posR : (0 : ℝ) < (setSum Sp : ℝ) := lt_of_lt_of_le (by nlinarith) hSp_ge
  have hSp_pos : 0 < setSum Sp := by exact_mod_cast hSp_posR
  have hSp_le_bar : setSum Sp ≤ setSum SpBar := hApx.setSum_le_complement
  have hSp_ne : Sp.Nonempty := nonempty_of_setSum_pos hSp_pos
  have hSpBar_ne : SpBar.Nonempty := nonempty_of_setSum_pos (lt_of_lt_of_le hSp_pos hSp_le_bar)
  have hvalid : IsValidSSRPair A Sp SpBar :=
    ⟨hSpL.trans (largeElems_subset A hA ε), hSpBarL.trans (largeElems_subset A hA ε),
      disjoint_partComplement Sstar Sp, hSp_ne, hSpBar_ne⟩
  refine ⟨hvalid, hSpL, hSpBarL, ?_⟩
  -- Complement of S₁ in S₁ ∪ S₂ is S₂ (`S₁` and `S₂` are disjoint).
  have hcomp_eq : partComplement Sstar S₁ = S₂ :=
    partComplement_union_left hOpt.constrained.valid.disjoint
  have hcb := hApx.complement_bounds hε'0 hOptP
  rw [hcomp_eq] at hcb
  have hSpBar_le : (setSum SpBar : ℝ) ≤ (1 + ε') * (setSum S₂ : ℝ) := hcb.2.1.trans hcb.2.2
  rw [subsetSumRatio_eq_div_of_le hSp_le_bar, subsetSumRatio_eq_div_of_le hle]
  have h1m : 0 < 1 - ε' := by linarith
  have hstep1 :
      (setSum SpBar : ℝ) / (setSum Sp : ℝ) ≤
        ((1 + ε') * (setSum S₂ : ℝ)) / ((1 - ε') * (setSum S₁ : ℝ)) := by
    rw [div_le_div_iff₀ hSp_posR (mul_pos h1m hS₁R)]
    nlinarith
  have hstep2 :
      ((1 + ε') * (setSum S₂ : ℝ)) / ((1 - ε') * (setSum S₁ : ℝ)) =
        ((1 + ε') / (1 - ε')) * ((setSum S₂ : ℝ) / (setSum S₁ : ℝ)) :=
    (div_mul_div_comm (1 + ε') (1 - ε') (setSum S₂ : ℝ) (setSum S₁ : ℝ)).symm
  have hstep3 :
      ((1 + ε') / (1 - ε')) * ((setSum S₂ : ℝ) / (setSum S₁ : ℝ)) ≤
        (1 + ε) * ((setSum S₂ : ℝ) / (setSum S₁ : ℝ)) := by
    have hr_nonneg : 0 ≤ (setSum S₂ : ℝ) / (setSum S₁ : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right hε'_bound hr_nonneg
  linarith

/-! ### Prefix Sums & Binary Search for Small Elements (`main.tex:508–515, 544`) -/

/-- Prefix sum table `T[k] = ∑_{j < k} a_j` computed in `|as|` steps (`main.tex:544`). -/
def buildPrefixSumTableAux : List ℕ → ℕ → TimeM ℕ (List ℕ)
  | [], acc => pure [acc]
  | a :: rest, acc =>
    TimeM.tick 1 >>= fun _ ↦ do
      let tail ← buildPrefixSumTableAux rest (acc + a)
      pure (acc :: tail)

/-- Build the prefix-sum array `T` in `Θ(n)` time (`main.tex:544`). -/
def buildPrefixSumTableM (as : List ℕ) : TimeM ℕ (List ℕ) :=
  buildPrefixSumTableAux as 0

private theorem buildPrefixSumTableAux_time (as : List ℕ) (acc : ℕ) :
    (buildPrefixSumTableAux as acc).time = as.length := by
  induction as generalizing acc with
  | nil => simp [buildPrefixSumTableAux]
  | cons a rest ih =>
    simp only [buildPrefixSumTableAux, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      add_zero, List.length_cons]
    rw [ih (acc + a)]
    omega

/-- Building the prefix-sum table takes exactly `as.length` steps (`Θ(n)`, `main.tex:544`). -/
theorem buildPrefixSumTableM_time (as : List ℕ) :
    (buildPrefixSumTableM as).time = as.length :=
  buildPrefixSumTableAux_time as 0

private theorem buildPrefixSumTableAux_getD (as : List ℕ) (acc k : ℕ) (hk : k ≤ as.length) :
    (buildPrefixSumTableAux as acc).ret.getD k 0 = acc + (as.take k).sum := by
  induction as generalizing acc k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [buildPrefixSumTableAux]
  | cons a rest ih =>
    cases k with
    | zero =>
      simp [buildPrefixSumTableAux]
    | succ j =>
      simp only [buildPrefixSumTableAux, TimeM.ret_bind, TimeM.ret_pure, List.getD_cons_succ,
        List.take_succ_cons, List.sum_cons]
      rw [ih (acc + a) j (by simpa using hk)]
      omega

/-- Entry `k` of `buildPrefixSumTableM as` equals `(as.take k).sum` for `k ≤ as.length`. -/
theorem buildPrefixSumTableM_getD (as : List ℕ) {k : ℕ} (hk : k ≤ as.length) :
    (buildPrefixSumTableM as).ret.getD k 0 = (as.take k).sum := by
  simpa [buildPrefixSumTableM] using buildPrefixSumTableAux_getD as 0 k hk

/-- The `k`-th prefix subset `M_k = {a_1, ..., a_k}` of a sorted list `as`. -/
def prefixSet (as : List ℕ) (k : ℕ) : Finset ℕ :=
  (as.take k).toFinset

theorem setSum_prefixSet {as : List ℕ} (hnodup : as.Nodup) (k : ℕ) :
    setSum (prefixSet as k) = (as.take k).sum :=
  setSum_toFinset hnodup.take

theorem prefixSet_subset_toFinset (as : List ℕ) (k : ℕ) :
    prefixSet as k ⊆ as.toFinset := by
  intro x hx
  exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))

theorem prefixSet_mono (as : List ℕ) {j k : ℕ} (hjk : j ≤ k) :
    prefixSet as j ⊆ prefixSet as k := by
  intro x hx
  rw [prefixSet, List.mem_toFinset] at hx ⊢
  rw [List.mem_iff_getElem] at hx ⊢
  obtain ⟨i, hi, rfl⟩ := hx
  rw [List.length_take] at hi
  refine ⟨i, by rw [List.length_take]; omega, ?_⟩
  rw [List.getElem_take, List.getElem_take]

/-- For a strictly sorted list `as` representing `A = as.toFinset`, the small elements `M(A, ε)`
form the initial prefix `prefixSet as m` of length `m = (smallElems A hA ε).card`. -/
theorem smallElems_eq_prefixSet {as : List ℕ} (hsorted : as.Pairwise (· < ·))
    (hA : as.toFinset.Nonempty) (ε : ℝ) :
    smallElems as.toFinset hA ε = prefixSet as (smallElems as.toFinset hA ε).card := by
  set A := as.toFinset
  set M := smallElems A hA ε
  set m := M.card
  have hnodup : as.Nodup := hsorted.nodup
  have hm_le : m ≤ as.length := by
    have hsub : M ⊆ A := smallElems_subset A hA ε
    have hcard := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnodup] at hcard
  have hcard_pref : (prefixSet as m).card = m := by
    rw [prefixSet, List.toFinset_card_of_nodup hnodup.take, List.length_take, Nat.min_eq_left hm_le]
  -- Every element of M precedes every element of L in the sorted list `as`.
  -- Hence `M ⊆ prefixSet as m` (or equivalently `prefixSet as m ⊆ M`), and equal cardinalities
  -- yield equality.
  suffices hsub : prefixSet as m ⊆ M by
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_pref])).symm
  by_contra hnot
  obtain ⟨x, hxP, hxnotM⟩ := Finset.not_subset.mp hnot
  -- Since `|prefixSet as m| = |M|`, there must also be some `y ∈ M \ prefixSet as m`.
  have hM_not_sub : ¬ M ⊆ prefixSet as m := by
    intro hMsub
    have heq := Finset.eq_of_subset_of_card_le hMsub (by rw [hcard_pref])
    exact hxnotM (heq ▸ hxP)
  obtain ⟨y, hyM, hynotP⟩ := Finset.not_subset.mp hM_not_sub
  -- `x ∈ as.take m` and `y ∈ as` with `y ∉ as.take m`, so `x` appears before `y` in `as`.
  have hx_take : x ∈ as.take m := List.mem_toFinset.mp hxP
  have hy_mem : y ∈ as := List.mem_toFinset.mp (smallElems_subset A hA ε hyM)
  obtain ⟨ix, hix, hix_eq⟩ := List.mem_iff_getElem.mp hx_take
  obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hy_mem
  have hix_lt_m : ix < m := by
    rw [List.length_take] at hix
    omega
  have hix_len : ix < as.length := by omega
  have hx_eq : as[ix] = x := by simpa [List.getElem_take] using hix_eq
  subst hx_eq
  have hm_le_iy : m ≤ iy := by
    by_contra hlt
    push Not at hlt
    apply hynotP
    rw [prefixSet, List.mem_toFinset]
    exact List.mem_iff_getElem.mpr ⟨iy, by rw [List.length_take]; omega, by simp⟩
  have hxy : as[ix] < as[iy] := List.pairwise_iff_getElem.mp hsorted ix iy hix_len hiy (by omega)
  have hxA : as[ix] ∈ A := List.mem_toFinset.mpr (List.getElem_mem hix_len)
  have hx_ge : ε * (A.max' hA : ℝ) ≤ (as[ix] : ℝ) := by
    by_contra hlt
    push Not at hlt
    exact hxnotM (mem_smallElems.mpr ⟨hxA, hlt⟩)
  have hy_lt : (as[iy] : ℝ) < ε * (A.max' hA : ℝ) := (mem_smallElems.mp hyM).2
  have hxyR : (as[ix] : ℝ) < (as[iy] : ℝ) := by exact_mod_cast hxy
  linarith

/-- Binary search index `k ∈ [0, m]` via `Cslib.Algorithms.Lean.lowerBound` finding the first
prefix `M_k` such that `Σ(L_p) + T[k] ≥ Σ(L̄_p)` (`main.tex:508–515`). -/
def smallPrefixIdx (T : ℕ → ℕ) (sumLp sumLpBar m : ℕ) : ℕ :=
  lowerBound (fun k ↦ decide (sumLp + T k < sumLpBar)) 0 (m + 1)

/-- Query-monad binary search over `Cslib.Query.ProbeQuery` for finding `k` in `O(log n)` probes
(`main.tex:514, 568`). -/
def smallPrefixIdxQ (m : ℕ) : FreeM ProbeQuery ℕ :=
  lowerBoundQ 0 (m + 1)

/-- The query-monad binary search evaluates to `smallPrefixIdx` against the threshold oracle. -/
theorem eval_smallPrefixIdxQ (T : ℕ → ℕ) (sumLp sumLpBar m : ℕ) :
    (smallPrefixIdxQ m).eval
        (ProbeQuery.oracleOf fun k ↦ decide (sumLp + T k < sumLpBar)) =
      smallPrefixIdx T sumLp sumLpBar m := by
  simp [smallPrefixIdxQ, smallPrefixIdx]

/-- Query complexity of adding small elements via `smallPrefixIdxQ`: at most
`⌊log₂(m + 1)⌋ + 1` threshold probes (hence `≤ ⌊log₂ n⌋ + 1` whenever `m < n`,
`main.tex:514, 568`). -/
theorem countQueries_smallPrefixIdxQ_le (oracle : {ι : Type} → ProbeQuery ι → ι) (m : ℕ) :
    (smallPrefixIdxQ m).countQueries oracle ≤ Nat.log 2 (m + 1) + 1 := by
  simpa [smallPrefixIdxQ] using countQueries_lowerBoundQ_le oracle 0 (m + 1)

/-- Correctness of `smallPrefixIdx` on a sorted list `as`: when `Σ(L_p) ≤ Σ(L̄_p)` and
`Σ(L_p) + Σ(M) ≥ Σ(L̄_p)`, binary search returns `k ≤ m` with
`0 ≤ (Σ(L_p) + Σ(M_k)) - Σ(L̄_p) ≤ ε · a_n` (`main.tex:426, 475, 510–514`). -/
theorem smallPrefixIdx_spec {as : List ℕ} (hsorted : as.Pairwise (· < ·))
    (hA : as.toFinset.Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε)
    {sumLp sumLpBar : ℕ} (hle : sumLp ≤ sumLpBar)
    (hge : sumLpBar ≤ sumLp + setSum (smallElems as.toFinset hA ε)) :
    let m := (smallElems as.toFinset hA ε).card
    let k := smallPrefixIdx (fun j ↦ (as.take j).sum) sumLp sumLpBar m
    k ≤ m ∧
      sumLpBar ≤ sumLp + setSum (prefixSet as k) ∧
      ((sumLp + setSum (prefixSet as k) : ℕ) : ℝ) - (sumLpBar : ℝ) ≤
        ε * (as.toFinset.max' hA : ℝ) := by
  set A := as.toFinset
  set M := smallElems A hA ε
  set m := M.card
  set T : ℕ → ℕ := fun j ↦ (as.take j).sum
  set pred : ℕ → Bool := fun j ↦ decide (sumLp + T j < sumLpBar)
  have hnodup : as.Nodup := hsorted.nodup
  have hM_eq : M = prefixSet as m := smallElems_eq_prefixSet hsorted hA ε
  have hT_mono : ∀ j j', j ≤ j' → T j ≤ T j' := by
    intro j j' hjj'
    change (as.take j).sum ≤ (as.take j').sum
    rw [← setSum_prefixSet hnodup j, ← setSum_prefixSet hnodup j']
    exact setSum_mono (prefixSet_mono as hjj')
  have hpred_anti :
      ∀ j j', 0 ≤ j → j ≤ j' → j' < m + 1 → pred j' = true → pred j = true := by
    intro j j' _ hjj' _ hj'
    simp only [pred, decide_eq_true_eq] at hj' ⊢
    have := hT_mono j j' hjj'
    omega
  obtain ⟨_, hk_le_succ, hk_lt, hk_ge⟩ := lowerBound_spec pred hpred_anti
  set k := lowerBound pred 0 (m + 1)
  have hTm : T m = setSum M := by
    rw [hM_eq, setSum_prefixSet hnodup m]
  have hpred_m : pred m = false := by
    simp only [pred, decide_eq_false_iff_not, not_lt, hTm]
    exact hge
  have hk_le_m : k ≤ m := by
    by_contra hgt
    push Not at hgt
    have := hk_lt m (Nat.zero_le m) hgt
    rw [hpred_m] at this
    exact Bool.false_ne_true this
  have hge_k : sumLpBar ≤ sumLp + T k := by
    have hfk := hk_ge k le_rfl (by omega)
    simp only [pred, decide_eq_false_iff_not, not_lt] at hfk
    exact hfk
  dsimp only [smallPrefixIdx]
  refine ⟨hk_le_m, ?_, ?_⟩
  · change sumLpBar ≤ sumLp + setSum (prefixSet as k)
    rwa [setSum_prefixSet hnodup k]
  · change ((sumLp + setSum (prefixSet as k) : ℕ) : ℝ) - (sumLpBar : ℝ) ≤
      ε * (as.toFinset.max' hA : ℝ)
    rw [setSum_prefixSet hnodup k]
    cases hk_eq : k with
    | zero =>
      have hT0 : T 0 = 0 := by simp [T]
      have hge0 : sumLpBar ≤ sumLp + T 0 := hk_eq ▸ hge_k
      have heq : sumLp + (as.take 0).sum = sumLpBar := by simp; omega
      rw [heq, sub_self]
      have h0 : (0 : ℝ) ≤ (A.max' hA : ℝ) := Nat.cast_nonneg _
      exact mul_nonneg hε0 h0
    | succ j =>
      have hj_true := hk_lt j (Nat.zero_le j) (hk_eq ▸ Nat.lt_succ_self j)
      simp only [pred, decide_eq_true_eq] at hj_true
      have hm_le_len : m ≤ as.length := by
        have hle' := Finset.card_le_card (smallElems_subset A hA ε)
        rwa [List.toFinset_card_of_nodup hnodup] at hle'
      have hj_lt_m : j < m := by omega
      have hj_lt_len : j < as.length := by omega
      have hT_succ : (as.take (j + 1)).sum = T j + as[j] := by
        dsimp only [T]
        rw [List.take_succ_eq_append_getElem hj_lt_len, List.sum_append, List.sum_singleton]
      have haj_mem_M : as[j] ∈ M := by
        rw [hM_eq, prefixSet, List.mem_toFinset]
        exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; omega, by simp⟩
      have haj_lt : (as[j] : ℝ) < ε * (A.max' hA : ℝ) := (mem_smallElems.mp haj_mem_M).2
      have h1 : (sumLp + T j : ℝ) + 1 ≤ (sumLpBar : ℝ) := by
        have : sumLp + T j + 1 ≤ sumLpBar := hj_true
        exact_mod_cast this
      have h2 : ((sumLp + (as.take (j + 1)).sum : ℕ) : ℝ) = (sumLp + T j : ℝ) + (as[j] : ℝ) := by
        rw [hT_succ]
        push_cast
        ring
      linarith

/-- Greedy small-element addition procedure (`main.tex:269, 425–436, 508–515`):
given a Partition pair `(Lp, LpBar)` of a large subset `L' ⊆ L`, if `Σ(Lp) + Σ(M) ≥ Σ(LpBar)` add
the binary-search prefix `M_k`; otherwise add all of `M`. -/
def addSmallElems (as : List ℕ) (m : ℕ) (Lp LpBar : Finset ℕ) : Finset ℕ × Finset ℕ :=
  let M := prefixSet as m
  if setSum LpBar ≤ setSum Lp + setSum M then
    let k := smallPrefixIdx (fun j ↦ (as.take j).sum) (setSum Lp) (setSum LpBar) m
    (Lp ∪ prefixSet as k, LpBar)
  else
    (Lp ∪ M, LpBar)

/-! ### Lemma 3 (`lem:general`, `main.tex:385–506`) -/

/-- Helper covering both Case A.1 (`main.tex:425–433, 474–482`) and Case A.2
(`main.tex:435–455, 484–505`) whenever `Σ(L̄*_p) ≤ Σ(L*_p) + Σ(M)` and `M` is nonempty. -/
private theorem addSmallElems_ratio_le_one_add {as : List ℕ} (hsorted : as.Pairwise (· < ·))
    (hA : as.toFinset.Nonempty) (hpos : ∀ a ∈ as.toFinset, 0 < a)
    {ε ε' : ℝ} (hε0 : 0 < ε) (hε'0 : 0 ≤ ε') (hε'1 : ε' < 1)
    (hε'_bound : (1 + ε') / (1 - ε') ≤ 1 + ε)
    {Lstar Lp LpOpt : Finset ℕ}
    (hLstar : Lstar ⊆ largeElems as.toFinset hA ε) (hmax_in : as.toFinset.max' hA ∈ Lstar)
    (hOptP : IsOptPartition Lstar LpOpt) (hApx : IsApproxPartition ε' Lstar Lp)
    (hM_ne : (smallElems as.toFinset hA ε).Nonempty)
    (hcover : setSum (partComplement Lstar LpOpt) ≤
      setSum LpOpt + setSum (smallElems as.toFinset hA ε)) :
    let P := addSmallElems as (smallElems as.toFinset hA ε).card Lp (partComplement Lstar Lp)
    IsValidSSRPair as.toFinset P.1 P.2 ∧ subsetSumRatio P.1 P.2 ≤ 1 + ε := by
  set A := as.toFinset
  set L := largeElems A hA ε
  set M := smallElems A hA ε
  set a_n := A.max' hA
  set LpBar := partComplement Lstar Lp
  have hM_eq : M = prefixSet as M.card := smallElems_eq_prefixSet hsorted hA ε
  have ha_pos : 0 < a_n := hpos a_n (A.max'_mem hA)
  have ha_posR : (0 : ℝ) < (a_n : ℝ) := by exact_mod_cast ha_pos
  have hLpBar_ge : a_n ≤ setSum LpBar := hApx.mem_le_complement hmax_in
  have hLpBar_pos : 0 < setSum LpBar := lt_of_lt_of_le ha_pos hLpBar_ge
  have hLpBar_posR : (0 : ℝ) < (setSum LpBar : ℝ) := by exact_mod_cast hLpBar_pos
  have hLpBar_ne : LpBar.Nonempty := nonempty_of_setSum_pos hLpBar_pos
  have hLp_le_bar : setSum Lp ≤ setSum LpBar := hApx.setSum_le_complement
  have hdisj_LM : Disjoint L M := disjoint_largeElems_smallElems A hA ε
  have hLp_sub_L : Lp ⊆ L := hApx.subset.trans hLstar
  have hLpBar_sub_L : LpBar ⊆ L := (partComplement_subset Lstar Lp).trans hLstar
  dsimp only [addSmallElems]
  rw [← hM_eq]
  split_ifs with hge
  · -- Subcase A.1: Σ(Lp) + Σ(M) ≥ Σ(LpBar), binary search finds M_k (`main.tex:425–433`).
    obtain ⟨hk_le, hsum_ge, hsum_diff⟩ :=
      smallPrefixIdx_spec hsorted hA hε0.le hLp_le_bar hge
    set k := smallPrefixIdx (fun j ↦ (as.take j).sum) (setSum Lp) (setSum LpBar) M.card
    set Mk := prefixSet as k
    have hMk_sub_M : Mk ⊆ M := by
      rw [hM_eq]
      exact prefixSet_mono as hk_le
    have hdisj_Lp_Mk : Disjoint Lp Mk := hdisj_LM.mono hLp_sub_L hMk_sub_M
    have hdisj_Mk_Bar : Disjoint Mk LpBar := (hdisj_LM.mono hLpBar_sub_L hMk_sub_M).symm
    have hsum_union : setSum (Lp ∪ Mk) = setSum Lp + setSum Mk :=
      setSum_union_disjoint hdisj_Lp_Mk
    have hvalid : IsValidSSRPair A (Lp ∪ Mk) LpBar := by
      refine isValidSSRPair_iff.mpr
        ⟨Finset.union_subset (hLp_sub_L.trans (largeElems_subset A hA ε))
          (hMk_sub_M.trans (smallElems_subset A hA ε)),
          hLpBar_sub_L.trans (largeElems_subset A hA ε),
          Finset.disjoint_union_left.mpr ⟨disjoint_partComplement Lstar Lp, hdisj_Mk_Bar⟩,
          nonempty_of_setSum_pos (by omega), hLpBar_ne⟩
    refine ⟨hvalid, ?_⟩
    rw [subsetSumRatio_eq_div_of_ge (by omega : setSum LpBar ≤ setSum (Lp ∪ Mk))]
    rw [hsum_union, div_le_iff₀ hLpBar_posR]
    have hgeR : (a_n : ℝ) ≤ (setSum LpBar : ℝ) := by exact_mod_cast hLpBar_ge
    have hcast : ((setSum Lp + setSum Mk : ℕ) : ℝ) = (setSum Lp : ℝ) + (setSum Mk : ℝ) := by
      push_cast; rfl
    rw [Nat.cast_add]
    nlinarith
  · -- Subcase A.2: Σ(Lp) + Σ(M) < Σ(LpBar), take (Lp ∪ M, LpBar) (`main.tex:435–455`).
    push Not at hge
    have hdisj_Lp_M : Disjoint Lp M := hdisj_LM.mono_left hLp_sub_L
    have hdisj_M_Bar : Disjoint M LpBar := (hdisj_LM.mono_left hLpBar_sub_L).symm
    have hsum_union : setSum (Lp ∪ M) = setSum Lp + setSum M := setSum_union_disjoint hdisj_Lp_M
    have hM_pos : 0 < setSum M :=
      setSum_pos_of_nonempty (fun a ha ↦ hpos a (smallElems_subset A hA ε ha)) hM_ne
    have hden_pos : 0 < setSum (Lp ∪ M) := by omega
    have hden_posR : (0 : ℝ) < (setSum (Lp ∪ M) : ℝ) := by exact_mod_cast hden_pos
    have hvalid : IsValidSSRPair A (Lp ∪ M) LpBar :=
      isValidSSRPair_iff.mpr
        ⟨Finset.union_subset (hLp_sub_L.trans (largeElems_subset A hA ε))
          (smallElems_subset A hA ε),
          hLpBar_sub_L.trans (largeElems_subset A hA ε),
          Finset.disjoint_union_left.mpr ⟨disjoint_partComplement Lstar Lp, hdisj_M_Bar⟩,
          nonempty_of_setSum_pos hden_pos, hLpBar_ne⟩
    refine ⟨hvalid, ?_⟩
    rw [subsetSumRatio_eq_div_of_le (by omega : setSum (Lp ∪ M) ≤ setSum LpBar)]
    rw [div_le_iff₀ hden_posR, hsum_union, Nat.cast_add]
    have h1m : 0 < 1 - ε' := by linarith
    have hmul_eps : 1 + ε' ≤ (1 + ε) * (1 - ε') := (div_le_iff₀ h1m).mp hε'_bound
    have hε'_le_ε : ε' ≤ ε := by nlinarith
    have hEqOpt : setSum LpOpt = optPartitionSum Lstar := hOptP.setSum_eq
    have hLp_ge : (1 - ε') * (setSum LpOpt : ℝ) ≤ (setSum Lp : ℝ) := by
      rw [hEqOpt]
      exact hApx.approx_lower
    have hcb := hApx.complement_bounds hε'0 hOptP
    have hBar_le : (setSum LpBar : ℝ) ≤ (1 + ε') * (setSum (partComplement Lstar LpOpt) : ℝ) :=
      hcb.2.1.trans hcb.2.2
    have hcovR : (setSum (partComplement Lstar LpOpt) : ℝ) ≤
        (setSum LpOpt : ℝ) + (setSum M : ℝ) := by exact_mod_cast hcover
    have hLpOpt_nonneg : (0 : ℝ) ≤ (setSum LpOpt : ℝ) := Nat.cast_nonneg _
    have hM_nonneg : (0 : ℝ) ≤ (setSum M : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- **Lemma 3** (`lem:general`, `main.tex:385–506`): Given `(1 - ε')`-approximate Partition
solutions on every subset of `L(A, ε)` containing `max(A)`, if an optimal constrained SSR solution
`(S₁*, S₂*)` involves at least one small element (`((S₁* ∪ S₂*) ∩ M).Nonempty`), then applying
`addSmallElems` to the approximate Partition `(L_p, L̄_p)` of `L* = (S₁* ∪ S₂*) ∩ L` yields a valid
SSR pair with ratio at most `(1 + ε) · r_opt`. -/
theorem lem_general {as : List ℕ} (hsorted : as.Pairwise (· < ·))
    (hA : as.toFinset.Nonempty) (hpos : ∀ a ∈ as.toFinset, 0 < a)
    {ε ε' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hε'0 : 0 ≤ ε') (hε'1 : ε' < 1)
    (hε'_bound : (1 + ε') / (1 - ε') ≤ 1 + ε)
    {S₁ S₂ : Finset ℕ} (hOpt : IsOptConstrainedSSR as.toFinset hA S₁ S₂)
    (hsmall : ((S₁ ∪ S₂) ∩ smallElems as.toFinset hA ε).Nonempty)
    {partSolver : Finset ℕ → Finset ℕ}
    (hpart : ∀ L' ⊆ largeElems as.toFinset hA ε,
      as.toFinset.max' hA ∈ L' → IsApproxPartition ε' L' (partSolver L')) :
    let Lstar := (S₁ ∪ S₂) ∩ largeElems as.toFinset hA ε
    let Lp := partSolver Lstar
    let P := addSmallElems as (smallElems as.toFinset hA ε).card Lp (partComplement Lstar Lp)
    IsValidSSRPair as.toFinset P.1 P.2 ∧
      subsetSumRatio P.1 P.2 ≤ (1 + ε) * subsetSumRatio S₁ S₂ := by
  -- WLOG assume Σ(S₁) ≤ Σ(S₂) (`main.tex:394`).
  wlog hle : setSum S₁ ≤ setSum S₂ generalizing S₁ S₂
  · push Not at hle
    have hcomm : S₁ ∪ S₂ = S₂ ∪ S₁ := Finset.union_comm S₁ S₂
    have hres := this hOpt.symm (by rwa [← hcomm]) hle.le
    dsimp only at hres ⊢
    rw [hcomm, subsetSumRatio_comm S₁ S₂]
    exact hres
  set A := as.toFinset
  set L := largeElems A hA ε
  set M := smallElems A hA ε
  set a_n := A.max' hA
  set L₁ := S₁ ∩ L
  set L₂ := S₂ ∩ L
  set M₁ := S₁ ∩ M
  set M₂ := S₂ ∩ M
  set Lstar := (S₁ ∪ S₂) ∩ L
  have hLstar_eq : Lstar = L₁ ∪ L₂ := Finset.union_inter_distrib_right S₁ S₂ L
  have hLstar_sub : Lstar ⊆ L := Finset.inter_subset_right
  have ha_mem_Lstar : a_n ∈ Lstar :=
    Finset.mem_inter.mpr ⟨hOpt.constrained.max_mem, max'_mem_largeElems hA hε1.le⟩
  have hM_ne : M.Nonempty := hsmall.mono Finset.inter_subset_right
  have hApx : IsApproxPartition ε' Lstar (partSolver Lstar) := hpart Lstar hLstar_sub ha_mem_Lstar
  obtain ⟨LpOpt, hOptP⟩ := exists_isOptPartition Lstar
  set Lp := partSolver Lstar
  set LpBar := partComplement Lstar Lp
  set LpOptBar := partComplement Lstar LpOpt
  -- Decompose S₁ = L₁ ∪ M₁ and S₂ = L₂ ∪ M₂.
  have hS₁_decomp : S₁ = L₁ ∪ M₁ := by
    rw [← Finset.inter_union_distrib_left, largeElems_union_smallElems,
      Finset.inter_eq_left.mpr hOpt.constrained.valid.subset_left]
  have hS₂_decomp : S₂ = L₂ ∪ M₂ := by
    rw [← Finset.inter_union_distrib_left, largeElems_union_smallElems,
      Finset.inter_eq_left.mpr hOpt.constrained.valid.subset_right]
  have hdisj_LM : Disjoint L M := disjoint_largeElems_smallElems A hA ε
  have hsumS₁ : setSum S₁ = setSum L₁ + setSum M₁ := by
    conv_lhs => rw [hS₁_decomp]
    exact setSum_union_disjoint (hdisj_LM.mono Finset.inter_subset_right Finset.inter_subset_right)
  have hsumS₂ : setSum S₂ = setSum L₂ + setSum M₂ := by
    conv_lhs => rw [hS₂_decomp]
    exact setSum_union_disjoint (hdisj_LM.mono Finset.inter_subset_right Finset.inter_subset_right)
  have hdisj_L₁₂ : Disjoint L₁ L₂ :=
    hOpt.constrained.valid.disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
  -- Clean case split: Σ(LpOptBar) ≤ Σ(LpOpt) + Σ(M) vs Σ(LpOpt) + Σ(M) < Σ(LpOptBar).
  by_cases hcover : setSum LpOptBar ≤ setSum LpOpt + setSum M
  · -- Case A (covers paper Cases 1, 2.b, and the overlapping subcase of Case 2.a):
    -- ratio is already ≤ 1 + ε ≤ (1 + ε) · r_opt.
    obtain ⟨hvalid, hr⟩ :=
      addSmallElems_ratio_le_one_add hsorted hA hpos hε0 hε'0 hε'1 hε'_bound
        hLstar_sub ha_mem_Lstar hOptP hApx hM_ne hcover
    exact ⟨hvalid, ratio_le_one_add_mul_of_le_one_add hpos hε0.le hr hOpt.constrained.valid⟩
  · -- Case B (strict Case 2.a): Σ(LpOpt) + Σ(M) < Σ(LpOptBar).
    push Not at hcover
    -- First show Σ(L₁) < Σ(L₂); otherwise Σ(LpOptBar) - Σ(LpOpt) ≤ Σ(M), contradicting hcover.
    have hLstar_sum : setSum Lstar = setSum L₁ + setSum L₂ := by
      rw [hLstar_eq]
      exact setSum_union_disjoint hdisj_L₁₂
    have hOpt_sum : setSum LpOpt + setSum LpOptBar = setSum Lstar :=
      setSum_add_partComplement hOptP.subset
    have hL₁_lt_L₂ : setSum L₁ < setSum L₂ := by
      by_contra hge
      push Not at hge
      have hL₂_le_Opt : setSum L₂ ≤ setSum LpOpt :=
        hOptP.le_of_two_mul_le L₂ (by rw [hLstar_eq]; exact Finset.subset_union_right) (by omega)
      have hM₂_le_M : setSum M₂ ≤ setSum M := setSum_mono Finset.inter_subset_right
      omega
    have hL₁_le_Opt : setSum L₁ ≤ setSum LpOpt :=
      hOptP.le_of_two_mul_le L₁ (by rw [hLstar_eq]; exact Finset.subset_union_left) (by omega)
    have hOptBar_le_L₂ : setSum LpOptBar ≤ setSum L₂ := by omega
    have hM₁_le_M : setSum M₁ ≤ setSum M := setSum_mono Finset.inter_subset_right
    -- Hence Σ(S₁) ≤ Σ(LpOpt) + Σ(M) and Σ(LpOptBar) ≤ Σ(S₂).
    have hS₁_le : setSum S₁ ≤ setSum LpOpt + setSum M := by omega
    have hOptBar_le_S₂ : setSum LpOptBar ≤ setSum S₂ := by omega
    -- Now analyze `addSmallElems`: since Σ(Lp) ≤ Σ(LpOpt) and Σ(LpOptBar) ≤ Σ(LpBar),
    -- we are strictly in the else branch `Σ(Lp) + Σ(M) < Σ(LpBar)`.
    have hEqOpt : setSum LpOpt = optPartitionSum Lstar := hOptP.setSum_eq
    have hLp_le_Opt : setSum Lp ≤ setSum LpOpt := by rw [hEqOpt]; exact hApx.le_opt
    have hcb := hApx.complement_bounds hε'0 hOptP
    have hOptBar_le_Bar : setSum LpOptBar ≤ setSum LpBar := by exact_mod_cast hcb.1
    have hstrict : setSum Lp + setSum M < setSum LpBar := by omega
    have hM_eq : M = prefixSet as M.card := smallElems_eq_prefixSet hsorted hA ε
    have hLp_sub_L : Lp ⊆ L := hApx.subset.trans hLstar_sub
    have hLpBar_sub_L : LpBar ⊆ L := (partComplement_subset Lstar Lp).trans hLstar_sub
    have hdisj_Lp_M : Disjoint Lp M := hdisj_LM.mono_left hLp_sub_L
    have hdisj_M_Bar : Disjoint M LpBar := (hdisj_LM.mono_left hLpBar_sub_L).symm
    have hsum_union : setSum (Lp ∪ M) = setSum Lp + setSum M := setSum_union_disjoint hdisj_Lp_M
    have hM_pos : 0 < setSum M :=
      setSum_pos_of_nonempty (fun a ha ↦ hpos a (smallElems_subset A hA ε ha)) hM_ne
    have hden_pos : 0 < setSum (Lp ∪ M) := by omega
    have hLpBar_pos : 0 < setSum LpBar := by omega
    have hvalid : IsValidSSRPair A (Lp ∪ M) LpBar :=
      ⟨Finset.union_subset (hLp_sub_L.trans (largeElems_subset A hA ε))
          (smallElems_subset A hA ε),
        hLpBar_sub_L.trans (largeElems_subset A hA ε),
        Finset.disjoint_union_left.mpr ⟨disjoint_partComplement Lstar Lp, hdisj_M_Bar⟩,
        nonempty_of_setSum_pos hden_pos, nonempty_of_setSum_pos hLpBar_pos⟩
    dsimp only [addSmallElems]
    rw [← hM_eq, ite_eq_right (not_le.mpr hstrict)]
    refine ⟨hvalid, ?_⟩
    rw [subsetSumRatio_eq_div_of_le (by omega : setSum (Lp ∪ M) ≤ setSum LpBar),
      subsetSumRatio_eq_div_of_le hle, hsum_union, Nat.cast_add]
    have hS₁_pos : 0 < setSum S₁ :=
      setSum_pos_of_nonempty (fun a ha ↦ hpos a (hOpt.constrained.valid.subset_left ha))
        hOpt.constrained.valid.nonempty_left
    have hS₁_posR : (0 : ℝ) < (setSum S₁ : ℝ) := by exact_mod_cast hS₁_pos
    have hden_posR : (0 : ℝ) < (setSum Lp : ℝ) + (setSum M : ℝ) := by
      have : (0 : ℝ) < ((setSum Lp + setSum M : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < setSum Lp + setSum M)
      simpa using this
    have hOptDen_posR : (0 : ℝ) < (setSum LpOpt : ℝ) + (setSum M : ℝ) := by
      have : (0 : ℝ) < ((setSum LpOpt + setSum M : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < setSum LpOpt + setSum M)
      simpa using this
    have h1m : 0 < 1 - ε' := by linarith
    have hLp_ge : (1 - ε') * (setSum LpOpt : ℝ) ≤ (setSum Lp : ℝ) := by
      rw [hEqOpt]; exact hApx.approx_lower
    have hBar_le : (setSum LpBar : ℝ) ≤ (1 + ε') * (setSum LpOptBar : ℝ) :=
      hcb.2.1.trans hcb.2.2
    have hM_nonneg : (0 : ℝ) ≤ (setSum M : ℝ) := Nat.cast_nonneg _
    have hden_lower :
        (1 - ε') * ((setSum LpOpt : ℝ) + (setSum M : ℝ)) ≤ (setSum Lp : ℝ) + (setSum M : ℝ) := by
      nlinarith
    have hstep1 :
        (setSum LpBar : ℝ) / ((setSum Lp : ℝ) + (setSum M : ℝ)) ≤
          ((1 + ε') / (1 - ε')) *
            ((setSum LpOptBar : ℝ) / ((setSum LpOpt : ℝ) + (setSum M : ℝ))) := by
      rw [div_mul_div_comm]
      rw [div_le_div_iff₀ hden_posR (mul_pos h1m hOptDen_posR)]
      have hBar_nonneg : (0 : ℝ) ≤ (setSum LpOptBar : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hstep2 :
        (setSum LpOptBar : ℝ) / ((setSum LpOpt : ℝ) + (setSum M : ℝ)) ≤
          (setSum S₂ : ℝ) / (setSum S₁ : ℝ) := by
      rw [div_le_div_iff₀ hOptDen_posR hS₁_posR]
      have h1R : (setSum S₁ : ℝ) ≤ (setSum LpOpt : ℝ) + (setSum M : ℝ) := by exact_mod_cast hS₁_le
      have h2R : (setSum LpOptBar : ℝ) ≤ (setSum S₂ : ℝ) := by exact_mod_cast hOptBar_le_S₂
      nlinarith
    have h1p_nonneg : 0 ≤ (1 + ε') / (1 - ε') := by positivity
    have hstep3 :
        ((1 + ε') / (1 - ε')) * ((setSum LpOptBar : ℝ) / ((setSum LpOpt : ℝ) + (setSum M : ℝ))) ≤
          (1 + ε) * ((setSum S₂ : ℝ) / (setSum S₁ : ℝ)) := by
      calc ((1 + ε') / (1 - ε')) *
            ((setSum LpOptBar : ℝ) / ((setSum LpOpt : ℝ) + (setSum M : ℝ)))
          ≤ ((1 + ε') / (1 - ε')) * ((setSum S₂ : ℝ) / (setSum S₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep2 h1p_nonneg
        _ ≤ (1 + ε) * ((setSum S₂ : ℝ) / (setSum S₁ : ℝ)) :=
            mul_le_mul_of_nonneg_right hε'_bound (by positivity)
    linarith

/-- Concrete counterexample to the intermediate claim `L₁* = L*_p` inside the Case 2.a proof of
Lemma 3 (`main.tex:461–462`): on `A = {4, 5, 6, 18, 21}` with `ε = 1/5`, all `16` subsets of
`L = {5, 6, 18, 21}` have pairwise distinct integer sums (hence lie in distinct bins of width
`l = 21/25 < 1`), `(S₁*, S₂*) = ({4, 5, 18}, {6, 21})` is an optimal constrained SSR solution
achieving ratio `27 / 27 = 1` with `Σ(L₁*) + Σ(M) = 23 + 4 = 27 ≤ 27 = Σ(L₂*)` (Case 2.a), yet
`Σ(L₁*) = 23 < 24 = optPartitionSum {5, 6, 18, 21}` (achieved by `{6, 18}`). -/
theorem case2a_partition_equality_counterexample :
    let A : Finset ℕ := {4, 5, 6, 18, 21}
    let hA : A.Nonempty := by decide
    let ε : ℝ := 1 / 5
    let S₁ : Finset ℕ := {4, 5, 18}
    let S₂ : Finset ℕ := {6, 21}
    let L := largeElems A hA ε
    let M := smallElems A hA ε
    (∀ a ∈ A, 0 < a) ∧
    (Set.InjOn (fun S ↦ binIndex (A.max' hA) ε (setSum S)) (L.powerset : Set (Finset ℕ))) ∧
    IsOptConstrainedSSR A hA S₁ S₂ ∧
    ((S₁ ∪ S₂) ∩ M).Nonempty ∧
    setSum (S₁ ∩ L) < setSum (S₂ ∩ L) ∧
    setSum (S₁ ∩ L) + setSum M ≤ setSum (S₂ ∩ L) ∧
    setSum (S₁ ∩ L) < optPartitionSum ((S₁ ∪ S₂) ∩ L) := by
  intro A hA ε S₁ S₂ L M
  have hmax : A.max' hA = 21 := by decide
  have hL : L = {5, 6, 18, 21} := by
    ext x
    rw [mem_largeElems, hmax]
    simp only [A, ε, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hx⟩
      · norm_num at hx
      · simp
      · simp
      · simp
      · simp
    · rintro (rfl | rfl | rfl | rfl) <;> (refine ⟨by simp, by norm_num⟩)
  have hM : M = {4} := by
    ext x
    rw [mem_smallElems, hmax]
    simp only [A, ε, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hx⟩
      · rfl
      · norm_num at hx
      · norm_num at hx
      · norm_num at hx
      · norm_num at hx
    · rintro rfl
      exact ⟨by simp, by norm_num⟩
  have hpos : ∀ a ∈ A, 0 < a := by decide
  refine ⟨hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- All 16 subsets of L have distinct integer sums, and binWidth 21 (1/5) = 21/25 < 1.
    intro T₁ hT₁ T₂ hT₂ hbin
    have hdiff := sameBin_abs_sub_le (by omega : 0 < A.max' hA) (by norm_num : (0 : ℝ) < ε) hbin
    rw [hmax] at hdiff
    have hl : binWidth 21 ε < 1 := binWidth_lt_of_sq_mul_lt (by norm_num [ε])
    have hsum_eq : setSum T₁ = setSum T₂ := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : (1 : ℝ) ≤ (setSum T₂ : ℝ) - (setSum T₁ : ℝ) := by
          have : setSum T₁ + 1 ≤ setSum T₂ := hlt
          have hR : (setSum T₁ : ℝ) + 1 ≤ (setSum T₂ : ℝ) := by exact_mod_cast this
          linarith
        linarith [le_abs_self ((setSum T₂ : ℝ) - (setSum T₁ : ℝ))]
      · have : (1 : ℝ) ≤ (setSum T₁ : ℝ) - (setSum T₂ : ℝ) := by
          have : setSum T₂ + 1 ≤ setSum T₁ := hgt
          have hR : (setSum T₂ : ℝ) + 1 ≤ (setSum T₁ : ℝ) := by exact_mod_cast this
          linarith
        linarith [neg_le_abs ((setSum T₂ : ℝ) - (setSum T₁ : ℝ))]
    have hT₁' : T₁ ∈ ({5, 6, 18, 21} : Finset ℕ).powerset := hL ▸ hT₁
    have hT₂' : T₂ ∈ ({5, 6, 18, 21} : Finset ℕ).powerset := hL ▸ hT₂
    have hinj_sum : ∀ U ∈ ({5, 6, 18, 21} : Finset ℕ).powerset,
        ∀ V ∈ ({5, 6, 18, 21} : Finset ℕ).powerset, setSum U = setSum V → U = V := by
      decide
    exact hinj_sum T₁ hT₁' T₂ hT₂' hsum_eq
  · -- Ratio of ({4, 5, 18}, {6, 21}) is 27 / 27 = 1, hence optimal.
    refine isOptConstrainedSSR_iff.mpr ⟨isConstrainedSSRPair_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · exact isValidSSRPair_iff.mpr (by decide)
    · rw [hmax]; decide
    · intro T₁ T₂ hT
      have h1 : subsetSumRatio S₁ S₂ = 1 :=
        subsetSumRatio_eq_one_of_eq (by decide) (by decide)
      rw [h1]
      exact hT.valid.one_le_ratio hpos
  · rw [hM]; decide
  · rw [hL]; decide
  · rw [hL, hM]; decide
  · rw [hL]
    have hle : setSum ({6, 18} : Finset ℕ) ≤ optPartitionSum ((S₁ ∪ S₂) ∩ {5, 6, 18, 21}) :=
      setSum_le_optPartitionSum (by decide) (by decide)
    have h23 : setSum (S₁ ∩ {5, 6, 18, 21}) = 23 := by decide
    have h24 : setSum ({6, 18} : Finset ℕ) = 24 := by decide
    omega

/-! ### Algorithm 1 (`ConstrainedSSR`, `alg:outline`, `main.tex:248–272`) -/

/-- Select the pair with smaller `subsetSumRatio` from two optional pairs. -/
noncomputable def pickBetterPair (p q : Option (Finset ℕ × Finset ℕ)) :
    Option (Finset ℕ × Finset ℕ) :=
  match p, q with
  | none, y => y
  | x, none => x
  | some a, some b =>
    if subsetSumRatio a.1 a.2 ≤ subsetSumRatio b.1 b.2 then some a else some b

/-- Select a valid SSR pair of minimum `subsetSumRatio` from a finite list of candidate pairs. -/
noncomputable def bestValidPair (A : Finset ℕ) (cands : List (Finset ℕ × Finset ℕ)) :
    Option (Finset ℕ × Finset ℕ) := by
  classical
  exact cands.foldl
    (fun acc p ↦ if IsValidSSRPair A p.1 p.2 then pickBetterPair acc (some p) else acc)
    none

private theorem bestValidPair_foldl_spec {A : Finset ℕ}
    {cands : List (Finset ℕ × Finset ℕ)} {acc : Option (Finset ℕ × Finset ℕ)}
    (hacc : ∀ p, acc = some p → IsValidSSRPair A p.1 p.2) :
    let res := cands.foldl
      (fun a p ↦ by
        classical
        exact if IsValidSSRPair A p.1 p.2 then pickBetterPair a (some p) else a)
      acc
    (∀ q, res = some q → IsValidSSRPair A q.1 q.2) ∧
    (∀ p, acc = some p → ∃ q, res = some q ∧ subsetSumRatio q.1 q.2 ≤ subsetSumRatio p.1 p.2) ∧
    (∀ p ∈ cands, IsValidSSRPair A p.1 p.2 →
      ∃ q, res = some q ∧ subsetSumRatio q.1 q.2 ≤ subsetSumRatio p.1 p.2) := by
  classical
  induction cands generalizing acc with
  | nil =>
    refine ⟨hacc, fun p hp ↦ ⟨p, hp, le_rfl⟩, fun _ h ↦ by cases h⟩
  | cons c rest ih =>
    simp only [List.foldl_cons]
    set acc' := if IsValidSSRPair A c.1 c.2 then pickBetterPair acc (some c) else acc
    have hacc' : ∀ p, acc' = some p → IsValidSSRPair A p.1 p.2 := by
      intro p hp
      dsimp only [acc'] at hp
      split_ifs at hp with hc
      · cases acc with
        | none =>
          simp only [pickBetterPair, Option.some.injEq] at hp
          exact hp ▸ hc
        | some a =>
          simp only [pickBetterPair] at hp
          split_ifs at hp
          · simp only [Option.some.injEq] at hp
            exact hp ▸ hacc a rfl
          · simp only [Option.some.injEq] at hp
            exact hp ▸ hc
      · exact hacc p hp
    obtain ⟨hres_valid, hres_acc, hres_rest⟩ := ih hacc'
    refine ⟨hres_valid, ?_, ?_⟩
    · intro p hp
      have hle_acc' : ∃ p', acc' = some p' ∧ subsetSumRatio p'.1 p'.2 ≤ subsetSumRatio p.1 p.2 := by
        dsimp only [acc']
        split_ifs with hc
        · rw [hp]
          simp only [pickBetterPair]
          split_ifs with hr
          · exact ⟨p, rfl, le_rfl⟩
          · push Not at hr
            exact ⟨c, rfl, hr.le⟩
        · exact ⟨p, hp, le_rfl⟩
      obtain ⟨p', hp', hle'⟩ := hle_acc'
      obtain ⟨q, hq, hqle⟩ := hres_acc p' hp'
      exact ⟨q, hq, hqle.trans hle'⟩
    · intro p hp hpv
      rcases List.mem_cons.mp hp with rfl | hprest
      · have hle_acc' : ∃ p', acc' = some p' ∧
            subsetSumRatio p'.1 p'.2 ≤ subsetSumRatio p.1 p.2 := by
          dsimp only [acc']
          rw [ite_eq_left hpv]
          cases acc with
          | none => exact ⟨p, rfl, le_rfl⟩
          | some a =>
            simp only [pickBetterPair]
            split_ifs with hr
            · exact ⟨a, rfl, hr⟩
            · exact ⟨p, rfl, le_rfl⟩
        obtain ⟨p', hp', hle'⟩ := hle_acc'
        obtain ⟨q, hq, hqle⟩ := hres_acc p' hp'
        exact ⟨q, hq, hqle.trans hle'⟩
      · exact hres_rest p hprest hpv

theorem bestValidPair_spec {A : Finset ℕ} {cands : List (Finset ℕ × Finset ℕ)} :
    (∀ q, bestValidPair A cands = some q → IsValidSSRPair A q.1 q.2) ∧
    (∀ p ∈ cands, IsValidSSRPair A p.1 p.2 →
      ∃ q, bestValidPair A cands = some q ∧
        subsetSumRatio q.1 q.2 ≤ subsetSumRatio p.1 p.2) := by
  classical
  have h := bestValidPair_foldl_spec (A := A) (cands := cands) (acc := none) (fun _ h ↦ by cases h)
  exact ⟨h.1, h.2.2⟩

/-- **Algorithm 1** (`ConstrainedSSR`, `alg:outline`, `main.tex:248–272`):
given a sorted list `as` representing `A = {a_1, ..., a_n}` (`hA : as.toFinset.Nonempty`),
error margin `ε`, and a Partition solver `partSolver`, either finds two subsets of `L(A, ε)` in
the same bin of width `ε² · a_n` and returns `(L₁ \ L₂, L₂ \ L₁)`, or enumerates every subset
`L' ⊆ L(A, ε)` containing `a_n`, solves Partition via `partSolver`, adds small elements greedily
via binary search (`addSmallElems`), and returns the valid candidate with minimum ratio. -/
noncomputable def constrainedSSR (as : List ℕ) (hA : as.toFinset.Nonempty) (ε : ℝ)
    (partSolver : Finset ℕ → Finset ℕ) : Option (Finset ℕ × Finset ℕ) :=
  let A := as.toFinset
  let a_n := A.max' hA
  let L := largeElems A hA ε
  let m := (smallElems A hA ε).card
  match (findBinCollisionM (fun S ↦ binIndex a_n ε (setSum S)) L.powerset.toList).ret with
  | some (L₁, L₂) => some (L₁ \ L₂, L₂ \ L₁)
  | none =>
    let largeSubsets := (L.powerset.filter fun S ↦ a_n ∈ S).toList
    let cands := largeSubsets.map fun L' ↦
      let Lp := partSolver L'
      addSmallElems as m Lp (partComplement L' Lp)
    bestValidPair A cands

/-- **Correctness of Algorithm 1** (`alg:outline`, `main.tex:248–272, 338–506`):
For any strictly sorted positive set `A` with `|A| ≥ 2`, error margin `ε ∈ (0, 1)`, and
`(1 - ε')`-approximate Partition solver `partSolver` with `(1 + ε') / (1 - ε') ≤ 1 + ε`,
`constrainedSSR` returns a valid SSR pair `(P₁, P₂)` on `A` whose ratio is at most
`(1 + ε) · r_opt` for every constrained SSR pair `(S₁, S₂)` on `A`. -/
theorem constrainedSSR_correct {as : List ℕ} (hsorted : as.Pairwise (· < ·))
    (hA : as.toFinset.Nonempty) (hcard : 2 ≤ as.toFinset.card)
    (hpos : ∀ a ∈ as.toFinset, 0 < a)
    {ε ε' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hε'0 : 0 ≤ ε') (hε'1 : ε' < 1)
    (hε'_bound : (1 + ε') / (1 - ε') ≤ 1 + ε)
    {partSolver : Finset ℕ → Finset ℕ}
    (hpart : ∀ L' ⊆ largeElems as.toFinset hA ε,
      as.toFinset.max' hA ∈ L' → IsApproxPartition ε' L' (partSolver L')) :
    ∃ P₁ P₂, constrainedSSR as hA ε partSolver = some (P₁, P₂) ∧
      IsValidSSRPair as.toFinset P₁ P₂ ∧
      ∀ S₁ S₂, IsConstrainedSSRPair as.toFinset hA S₁ S₂ →
        subsetSumRatio P₁ P₂ ≤ (1 + ε) * subsetSumRatio S₁ S₂ := by
  set A := as.toFinset
  set a_n := A.max' hA
  set L := largeElems A hA ε
  set M := smallElems A hA ε
  unfold constrainedSSR
  dsimp only
  have hspec :=
    findBinCollisionM_spec (bin := fun S ↦ binIndex a_n ε (setSum S)) (L.powerset.nodup_toList)
  cases hcol : (findBinCollisionM (fun S ↦ binIndex a_n ε (setSum S)) L.powerset.toList).ret with
  | some pair =>
    obtain ⟨L₁, L₂⟩ := pair
    rw [hcol] at hspec
    obtain ⟨hL₁_mem, hL₂_mem, hne, hbin⟩ := hspec
    have hL₁ : L₁ ⊆ L := Finset.mem_powerset.mp (Finset.mem_toList.mp hL₁_mem)
    have hL₂ : L₂ ⊆ L := Finset.mem_powerset.mp (Finset.mem_toList.mp hL₂_mem)
    obtain ⟨hvalid, hr⟩ := lem_two_sets_one_bin hA hpos hε0 hε1 hL₁ hL₂ hne hbin
    exact ⟨L₁ \ L₂, L₂ \ L₁, rfl, hvalid, fun S₁ S₂ hS ↦
      ratio_le_one_add_mul_of_le_one_add hpos hε0.le hr hS.valid⟩
  | none =>
    -- Obtain an optimal constrained SSR pair `(S₁*, S₂*)` on `A`.
    obtain ⟨S₁, S₂, hOpt⟩ := exists_isOptConstrainedSSR hA hcard
    set largeSubsets := (L.powerset.filter fun S ↦ a_n ∈ S).toList
    set cands := largeSubsets.map fun L' ↦
      addSmallElems as M.card (partSolver L') (partComplement L' (partSolver L'))
    -- Show that the candidate generated for `L* = (S₁ ∪ S₂) ∩ L` is valid and achieves
    -- ratio `≤ (1 + ε) * subsetSumRatio S₁ S₂`.
    set Lstar := (S₁ ∪ S₂) ∩ L
    have hLstar_mem : Lstar ∈ largeSubsets := by
      rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right,
        Finset.mem_inter.mpr ⟨hOpt.constrained.max_mem, max'_mem_largeElems hA hε1.le⟩⟩
    set cand := addSmallElems as M.card (partSolver Lstar) (partComplement Lstar (partSolver Lstar))
    have hcand_mem : cand ∈ cands := List.mem_map.mpr ⟨Lstar, hLstar_mem, rfl⟩
    have hcand_good :
        IsValidSSRPair A cand.1 cand.2 ∧
          subsetSumRatio cand.1 cand.2 ≤ (1 + ε) * subsetSumRatio S₁ S₂ := by
      by_cases hsmall : ((S₁ ∪ S₂) ∩ M).Nonempty
      · -- Optimal constrained pair involves small elements: apply Lemma 3!
        exact lem_general hsorted hA hpos hε0 hε1 hε'0 hε'1 hε'_bound hOpt hsmall hpart
      · -- Optimal constrained pair uses ONLY large elements: combine Lemma 2 with `addSmallElems`!
        have hsmall_empty : (S₁ ∪ S₂) ∩ M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsmall
        have hsub_L : S₁ ∪ S₂ ⊆ L := by
          intro x hx
          have hxA : x ∈ A :=
            Finset.union_subset hOpt.constrained.valid.subset_left
              hOpt.constrained.valid.subset_right hx
          rw [← largeElems_union_smallElems A hA ε, Finset.mem_union] at hxA
          rcases hxA with hxL | hxM
          · exact hxL
          · exfalso
            have : x ∈ (S₁ ∪ S₂) ∩ M := Finset.mem_inter.mpr ⟨hx, hxM⟩
            rw [hsmall_empty] at this
            exact Finset.notMem_empty x this
        have hS₁L : S₁ ⊆ L := Finset.subset_union_left.trans hsub_L
        have hS₂L : S₂ ⊆ L := Finset.subset_union_right.trans hsub_L
        have hLstar_eq : Lstar = S₁ ∪ S₂ := Finset.inter_eq_left.mpr hsub_L
        have hApx : IsApproxPartition ε' (S₁ ∪ S₂) (partSolver Lstar) := by
          rw [← hLstar_eq]
          exact hpart Lstar Finset.inter_subset_right
            (Finset.mem_inter.mpr ⟨hOpt.constrained.max_mem, max'_mem_largeElems hA hε1.le⟩)
        obtain ⟨hvalidP, hSpL, hSpBarL, hr2⟩ :=
          lem_large_apx hA hpos hε'0 hε'1 hε'_bound hS₁L hS₂L hOpt hApx
        set Lp := partSolver Lstar
        set LpBar := partComplement Lstar Lp
        have hLpBar_eq : LpBar = partComplement (S₁ ∪ S₂) Lp :=
          congrArg (fun X ↦ partComplement X Lp) hLstar_eq
        have hM_eq : M = prefixSet as M.card := smallElems_eq_prefixSet hsorted hA ε
        have hLp_le_bar : setSum Lp ≤ setSum LpBar := by
          rw [hLpBar_eq]; exact hApx.setSum_le_complement
        have hLp_pos : 0 < setSum Lp :=
          setSum_pos_of_nonempty (fun a ha ↦ hpos a (hvalidP.subset_left ha)) hvalidP.nonempty_left
        have hLpBar_ge_max : a_n ≤ setSum LpBar := by
          rw [hLpBar_eq]; exact hApx.mem_le_complement hOpt.constrained.max_mem
        have hLpBar_pos : 0 < setSum LpBar :=
          lt_of_lt_of_le (hpos a_n (A.max'_mem hA)) hLpBar_ge_max
        have hdisj_LM : Disjoint L M := disjoint_largeElems_smallElems A hA ε
        dsimp only [cand, addSmallElems]
        change IsValidSSRPair A
            (if setSum LpBar ≤ setSum Lp + setSum (prefixSet as M.card) then
              (Lp ∪ prefixSet as
                (smallPrefixIdx (fun j ↦ (as.take j).sum) (setSum Lp) (setSum LpBar) M.card),
                LpBar)
            else (Lp ∪ prefixSet as M.card, LpBar)).1
            (if setSum LpBar ≤ setSum Lp + setSum (prefixSet as M.card) then
              (Lp ∪ prefixSet as
                (smallPrefixIdx (fun j ↦ (as.take j).sum) (setSum Lp) (setSum LpBar) M.card),
                LpBar)
            else (Lp ∪ prefixSet as M.card, LpBar)).2 ∧ _
        rw [← hM_eq]
        split_ifs with hge
        · -- `Σ(Lp) + Σ(M) ≥ Σ(LpBar)`: binary search yields ratio `≤ 1 + ε ≤ (1 + ε) · r_opt`.
          obtain ⟨hk_le, hsum_ge, hsum_diff⟩ :=
            smallPrefixIdx_spec hsorted hA hε0.le hLp_le_bar hge
          set k := smallPrefixIdx (fun j ↦ (as.take j).sum) (setSum Lp) (setSum LpBar) M.card
          set Mk := prefixSet as k
          have hMk_sub_M : Mk ⊆ M := by rw [hM_eq]; exact prefixSet_mono as hk_le
          have hdisj_Lp_Mk : Disjoint Lp Mk := hdisj_LM.mono hSpL hMk_sub_M
          have hdisj_Mk_Bar : Disjoint Mk LpBar :=
            (hdisj_LM.mono (hLpBar_eq ▸ hSpBarL) hMk_sub_M).symm
          have hsum_union : setSum (Lp ∪ Mk) = setSum Lp + setSum Mk :=
            setSum_union_disjoint hdisj_Lp_Mk
          have hvalid : IsValidSSRPair A (Lp ∪ Mk) LpBar :=
            ⟨Finset.union_subset (hSpL.trans (largeElems_subset A hA ε))
                (hMk_sub_M.trans (smallElems_subset A hA ε)),
              (hLpBar_eq ▸ hSpBarL).trans (largeElems_subset A hA ε),
              Finset.disjoint_union_left.mpr ⟨disjoint_partComplement Lstar Lp, hdisj_Mk_Bar⟩,
              nonempty_of_setSum_pos (by omega), nonempty_of_setSum_pos hLpBar_pos⟩
          refine ⟨hvalid, ?_⟩
          have hr1 : subsetSumRatio (Lp ∪ Mk) LpBar ≤ 1 + ε := by
            rw [subsetSumRatio_eq_div_of_ge (by omega : setSum LpBar ≤ setSum (Lp ∪ Mk)),
              hsum_union]
            have hLpBar_posR : (0 : ℝ) < (setSum LpBar : ℝ) := by exact_mod_cast hLpBar_pos
            rw [div_le_iff₀ hLpBar_posR, Nat.cast_add]
            have hgeR : (a_n : ℝ) ≤ (setSum LpBar : ℝ) := by exact_mod_cast hLpBar_ge_max
            have hcast : ((setSum Lp + setSum Mk : ℕ) : ℝ) = (setSum Lp : ℝ) + (setSum Mk : ℝ) := by
              push_cast; rfl
            nlinarith
          exact ratio_le_one_add_mul_of_le_one_add hpos hε0.le hr1 hOpt.constrained.valid
        · -- `Σ(Lp) + Σ(M) < Σ(LpBar)`: adding `M` to `Lp` only decreases the ratio!
          push Not at hge
          have hdisj_Lp_M : Disjoint Lp M := hdisj_LM.mono_left hSpL
          have hdisj_M_Bar : Disjoint M LpBar := (hdisj_LM.mono_left (hLpBar_eq ▸ hSpBarL)).symm
          have hsum_union : setSum (Lp ∪ M) = setSum Lp + setSum M :=
            setSum_union_disjoint hdisj_Lp_M
          have hvalid : IsValidSSRPair A (Lp ∪ M) LpBar :=
            ⟨Finset.union_subset (hSpL.trans (largeElems_subset A hA ε))
                (smallElems_subset A hA ε),
              (hLpBar_eq ▸ hSpBarL).trans (largeElems_subset A hA ε),
              Finset.disjoint_union_left.mpr ⟨disjoint_partComplement Lstar Lp, hdisj_M_Bar⟩,
              nonempty_of_setSum_pos (by omega), nonempty_of_setSum_pos hLpBar_pos⟩
          refine ⟨hvalid, ?_⟩
          have hr_imp : subsetSumRatio (Lp ∪ M) LpBar ≤ subsetSumRatio Lp LpBar := by
            rw [subsetSumRatio_eq_div_of_le (by omega : setSum (Lp ∪ M) ≤ setSum LpBar),
              subsetSumRatio_eq_div_of_le hLp_le_bar, hsum_union]
            have hLp_posR : (0 : ℝ) < (setSum Lp : ℝ) := by exact_mod_cast hLp_pos
            have hden_posR : (0 : ℝ) < ((setSum Lp + setSum M : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < setSum Lp + setSum M)
            rw [div_le_div_iff₀ hden_posR hLp_posR, Nat.cast_add]
            have hM_nonneg : (0 : ℝ) ≤ (setSum M : ℝ) := Nat.cast_nonneg _
            have hBar_nonneg : (0 : ℝ) ≤ (setSum LpBar : ℝ) := Nat.cast_nonneg _
            nlinarith
          change subsetSumRatio (Lp ∪ M) LpBar ≤ (1 + ε) * subsetSumRatio S₁ S₂
          rw [hLpBar_eq] at hr_imp ⊢
          exact hr_imp.trans hr2
    obtain ⟨hbest_valid, hbest_le⟩ := bestValidPair_spec (A := A) (cands := cands)
    obtain ⟨⟨P₁, P₂⟩, hres_eq, hres_le⟩ := hbest_le cand hcand_mem hcand_good.1
    refine ⟨P₁, P₂, hres_eq, hbest_valid (P₁, P₂) hres_eq, fun T₁ T₂ hT ↦ ?_⟩
    have hopt_le : subsetSumRatio S₁ S₂ ≤ subsetSumRatio T₁ T₂ := hOpt.le_ratio T₁ T₂ hT
    have h1p : (0 : ℝ) ≤ 1 + ε := by linarith
    calc subsetSumRatio P₁ P₂
        ≤ subsetSumRatio cand.1 cand.2 := hres_le
      _ ≤ (1 + ε) * subsetSumRatio S₁ S₂ := hcand_good.2
      _ ≤ (1 + ε) * subsetSumRatio T₁ T₂ := mul_le_mul_of_nonneg_left hopt_le h1p

/-! ### Algorithm 2 (`SSR`, `alg:final`, `main.tex:521–550`) -/

/-- **Algorithm 2** (`SSR`, `alg:final`, `main.tex:537–549`):
given a sorted list `as` representing `A = {a_1, ..., a_n}`, error margin `ε`, and a Partition
solver `partSolver`, runs `constrainedSSR` on every prefix `A_i = {a_1, ..., a_i}` (`2 ≤ i ≤ n`)
and returns the valid SSR pair of minimum ratio. -/
noncomputable def ssr (as : List ℕ) (ε : ℝ) (partSolver : Finset ℕ → Finset ℕ) :
    Option (Finset ℕ × Finset ℕ) :=
  let indices := (List.range (as.length + 1)).filter (fun i ↦ 2 ≤ i)
  let cands := indices.filterMap fun i ↦
    let pref := as.take i
    if h : pref.toFinset.Nonempty then
      constrainedSSR pref h ε partSolver
    else
      none
  bestValidPair as.toFinset cands

/-- **Correctness of Algorithm 2** (`alg:final`, `main.tex:521–550`):
For any strictly sorted positive set `A` with `|A| ≥ 2`, error margin `ε ∈ (0, 1)`, and
`(1 - ε')`-approximate Partition solver `partSolver` with `(1 + ε') / (1 - ε') ≤ 1 + ε`,
`ssr` returns a valid SSR pair `(P₁, P₂)` on `A` achieving a `(1 + ε)`-approximation to every
valid SSR pair (and in particular to the optimal unconstrained SSR solution). -/
theorem ssr_correct {as : List ℕ} (hsorted : as.Pairwise (· < ·))
    (hcard : 2 ≤ as.length) (hpos : ∀ a ∈ as.toFinset, 0 < a)
    {ε ε' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hε'0 : 0 ≤ ε') (hε'1 : ε' < 1)
    (hε'_bound : (1 + ε') / (1 - ε') ≤ 1 + ε)
    {partSolver : Finset ℕ → Finset ℕ}
    (hpart : ∀ i, 2 ≤ i → i ≤ as.length →
      ∀ hAi : (as.take i).toFinset.Nonempty,
      ∀ L' ⊆ largeElems (as.take i).toFinset hAi ε,
        (as.take i).toFinset.max' hAi ∈ L' → IsApproxPartition ε' L' (partSolver L')) :
    ∃ P₁ P₂, ssr as ε partSolver = some (P₁, P₂) ∧
      IsValidSSRPair as.toFinset P₁ P₂ ∧
      ∀ S₁ S₂, IsValidSSRPair as.toFinset S₁ S₂ →
        subsetSumRatio P₁ P₂ ≤ (1 + ε) * subsetSumRatio S₁ S₂ := by
  set A := as.toFinset
  have hnodup : as.Nodup := hsorted.nodup
  have hA_card : 2 ≤ A.card := by
    rwa [List.toFinset_card_of_nodup hnodup]
  -- Obtain an optimal unconstrained SSR solution `(S₁*, S₂*)` on `A`.
  obtain ⟨S₁, S₂, hOpt⟩ := exists_isOptSSR hA_card
  have hU_ne : (S₁ ∪ S₂).Nonempty := hOpt.valid.nonempty_left.mono Finset.subset_union_left
  set ak := (S₁ ∪ S₂).max' hU_ne
  have hak_mem_U : ak ∈ S₁ ∪ S₂ := Finset.max'_mem (S₁ ∪ S₂) hU_ne
  have hak_mem_A : ak ∈ A :=
    Finset.union_subset hOpt.valid.subset_left hOpt.valid.subset_right hak_mem_U
  have hak_mem_as : ak ∈ as := List.mem_toFinset.mp hak_mem_A
  obtain ⟨k0, hk0_lt, hk0_eq⟩ := List.mem_iff_getElem.mp hak_mem_as
  -- Iteration `k = k0 + 1` considers the prefix `A_k = {a_1, ..., a_k}` with max element `a_k`.
  set k := k0 + 1
  have hk_le : k ≤ as.length := by omega
  set pref := as.take k
  have hpref_sorted : pref.Pairwise (· < ·) := hsorted.take
  have hpref_nodup : pref.Nodup := hpref_sorted.nodup
  have hpref_len : pref.length = k := by simp [pref, List.length_take, Nat.min_eq_left hk_le]
  -- Every element of `S₁ ∪ S₂` is `≤ ak = as[k0]`, hence lies in `pref.toFinset`.
  have hU_sub_pref : S₁ ∪ S₂ ⊆ pref.toFinset := by
    intro x hx
    have hx_le : x ≤ ak := Finset.le_max' (S₁ ∪ S₂) x hx
    have hx_as : x ∈ as :=
      List.mem_toFinset.mp (Finset.union_subset hOpt.valid.subset_left hOpt.valid.subset_right hx)
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hx_as
    have hj_le : j ≤ k0 := by
      by_contra hgt
      push Not at hgt
      have hlt := List.pairwise_iff_getElem.mp hsorted k0 j hk0_lt hj_lt hgt
      rw [hk0_eq] at hlt
      omega
    rw [List.mem_toFinset]
    exact List.mem_iff_getElem.mpr ⟨j, by rw [hpref_len]; omega, by simp [pref]⟩
  have hpref_ne : pref.toFinset.Nonempty := hU_ne.mono hU_sub_pref
  -- Since `S₁` and `S₂` are disjoint and nonempty, `|S₁ ∪ S₂| ≥ 2`, hence `k ≥ 2`.
  have hU_card : 2 ≤ (S₁ ∪ S₂).card := by
    rw [Finset.card_union_of_disjoint hOpt.valid.disjoint]
    have h1 := Finset.card_pos.mpr hOpt.valid.nonempty_left
    have h2 := Finset.card_pos.mpr hOpt.valid.nonempty_right
    omega
  have hpref_card : 2 ≤ pref.toFinset.card :=
    hU_card.trans (Finset.card_le_card hU_sub_pref)
  have hk_ge2 : 2 ≤ k := by
    rwa [List.toFinset_card_of_nodup hpref_nodup, hpref_len] at hpref_card
  -- `ak` is the maximum element of `pref.toFinset`.
  have hpref_max : pref.toFinset.max' hpref_ne = ak := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      have hj_le : j ≤ k0 := by rw [hpref_len] at hj; omega
      have hj_len : j < as.length := by omega
      have hget : pref[j] = as[j] := by simp [pref]
      rw [hget]
      rcases eq_or_lt_of_le hj_le with rfl | hlt
      · exact hk0_eq.le
      · exact (hk0_eq ▸ List.pairwise_iff_getElem.mp hsorted j k0 hj_len hk0_lt hlt).le
    · exact Finset.le_max' _ ak (hU_sub_pref hak_mem_U)
  -- Apply `constrainedSSR_correct` to iteration `k`.
  have hpref_pos : ∀ a ∈ pref.toFinset, 0 < a := fun a ha ↦
    hpos a (prefixSet_subset_toFinset as k ha)
  obtain ⟨Q₁, Q₂, hQ_eq, hQ_valid_pref, hQ_apx⟩ :=
    constrainedSSR_correct hpref_sorted hpref_ne hpref_card hpref_pos
      hε0 hε1 hε'0 hε'1 hε'_bound (hpart k hk_ge2 hk_le hpref_ne)
  have hS_constr : IsConstrainedSSRPair pref.toFinset hpref_ne S₁ S₂ :=
    ⟨⟨Finset.subset_union_left.trans hU_sub_pref,
        Finset.subset_union_right.trans hU_sub_pref,
        hOpt.valid.disjoint, hOpt.valid.nonempty_left, hOpt.valid.nonempty_right⟩,
      hpref_max.symm ▸ hak_mem_U⟩
  have hQ_ratio : subsetSumRatio Q₁ Q₂ ≤ (1 + ε) * subsetSumRatio S₁ S₂ :=
    hQ_apx S₁ S₂ hS_constr
  have hQ_valid_A : IsValidSSRPair A Q₁ Q₂ :=
    hQ_valid_pref.mono (prefixSet_subset_toFinset as k)
  -- Show `(Q₁, Q₂)` is in the candidate list of `ssr`, so `bestValidPair` achieves its ratio.
  unfold ssr
  dsimp only
  set indices := (List.range (as.length + 1)).filter (fun i ↦ 2 ≤ i)
  set cands := indices.filterMap fun i ↦
    if h : (as.take i).toFinset.Nonempty then constrainedSSR (as.take i) h ε partSolver else none
  have hQ_mem : (Q₁, Q₂) ∈ cands := by
    rw [List.mem_filterMap]
    refine ⟨k, ?_, ?_⟩
    · rw [List.mem_filter, List.mem_range]
      exact ⟨by omega, by simpa using hk_ge2⟩
    · rw [dite_eq_left hpref_ne]
      exact hQ_eq
  obtain ⟨hbest_valid, hbest_le⟩ := bestValidPair_spec (A := A) (cands := cands)
  obtain ⟨⟨P₁, P₂⟩, hres_eq, hres_le⟩ := hbest_le (Q₁, Q₂) hQ_mem hQ_valid_A
  refine ⟨P₁, P₂, hres_eq, hbest_valid (P₁, P₂) hres_eq, fun T₁ T₂ hT ↦ ?_⟩
  have hopt_le : subsetSumRatio S₁ S₂ ≤ subsetSumRatio T₁ T₂ := hOpt.le_ratio T₁ T₂ hT
  have h1p : (0 : ℝ) ≤ 1 + ε := by linarith
  calc subsetSumRatio P₁ P₂
      ≤ subsetSumRatio Q₁ Q₂ := hres_le
    _ ≤ (1 + ε) * subsetSumRatio S₁ S₂ := hQ_ratio
    _ ≤ (1 + ε) * subsetSumRatio T₁ T₂ := mul_le_mul_of_nonneg_left hopt_le h1p

end Papers.arxiv_2201_04165
