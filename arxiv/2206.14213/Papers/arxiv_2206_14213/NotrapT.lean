module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas PD Sawaya, Joonsuk Huh, "Improved
   resource-tunable near-term quantum algorithms for transition probabilities, with applications
   in physics and variational quantum linear algebra", arXiv:2206.14213,
   https://arxiv.org/abs/2206.14213, DOI: https://doi.org/10.1002/qute.202300042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14213.NotrapHD
public import Papers.arxiv_2206_14213.NotrapSD

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Tunable Interpolation Algorithm: NOTraP-T (`arXiv:2206.14213`)

Formalizes Section 3.4 (`\label{sec:interpmethod}`, `main.tex:504-604`) of Nicolas PD Sawaya and
Joonsuk Huh (`arXiv:2206.14213`), interpolating between short-depth NOTraP-SD and high-depth
NOTraP-HD via a partition of the `N_P` Pauli terms into `N_G` arbitrary (not necessarily
commuting) groups `G_u`:

- Partition decomposition `A = ∑_u G_u = ∑_u ∑_{k ∈ S_u} g_k P_k` (Eq. `\eqref{eq:interp_decomp}`,
  `main.tex:520-523`), including equivalence between `∑_u |S_u| = N_P` (with covering) and pairwise
  disjointness.
- Single-group and pair observables `S_+^(u)`, `S_-^(u)`, `S_-^(uv)`, `S_+^(uv)`
  (`main.tex:529-550`), their `[0, 1]` bounds on unit states, exact single-group expansion
  `S_+^(u) + S_-^(u) = 2 τ² |⟨a|G_u|b⟩|² + O(τ⁴)` (`main.tex:555`), exact pair expansion
  `S_+^(uv) + S_-^(uv) = 4 τ² Re(⟨a|G_u|b⟩⟨b|G_v|a⟩) + 2 τ² |⟨a|G_u|b⟩|² + 2 τ² |⟨a|G_v|b⟩|² +
  O(τ⁴)` (`main.tex:563-568`), and the Trotterized-group generalization (`main.tex:525`).
- The `N_G = 2` formula (`main.tex:570-571`) with its sharp `O(τ²)` error bound and a concrete
  counterexample `notrapT_two_groups_not_bigO_pow_four` refuting the literal `O(τ⁴)` remainder
  printed at `main.tex:571` (before dividing `O(τ⁴)` by `τ²`).
- General `N_G` NOTraP-T estimators in both unsimplified (`main.tex:576-579`) and rearranged
  (Eq. `\eqref{eq:aAb_interp}`, `main.tex:588-590`) forms, all-orders convergent even power series,
  `O(τ²)` asymptotic accuracy, and arbitrary-`n_τ` `O(τ^(2 n_τ))` Richardson extrapolation
  convergence via `PaperLib.NumericalAnalysis.RichardsonExtrapolation`.
- Exact circuit evaluation count `n_τ (N_G² + N_G)` (`main.tex:600`) and a concrete joint
  non-vacuity witness on non-orthogonal states with non-commuting Pauli groups.

## Main definitions

- `groupedOp`: group sum `G_u = ∑_{k ∈ S_u} g_k P_k`.
- `notrapTSPlus`, `notrapTSMinus`, `notrapTSPairMinus`, `notrapTSPairPlus`: the four circuit
  observables `S_+^(u)`, `S_-^(u)`, `S_-^(uv)`, `S_+^(uv)`.
- `notrapTRaw`, `notrapTRawUnsimplified`, `notrapTRawCoeff`: analytic `2 τ²`-scaled NOTraP-T
  numerators and their exact even Taylor coefficients.
- `notrapTEstimator`, `notrapTEstimatorUnsimplified`: Eq. `\eqref{eq:aAb_interp}` and the
  unsimplified NOTraP-T estimator.
- `notrapTCircuitCount`: circuit evaluation count `n_τ (N_G² + N_G)`.

## Main results

- `pairwiseDisjoint_of_biUnion_eq_univ_of_sum_card`, `pauliLinearComb_eq_sum_groups`.
- `notrapTS_mem_Icc_of_unit`, `notrapTS_single_asymptotics`, `notrapTS_pair_asymptotics`,
  `notrapTS_trotterized_pair_asymptotics`.
- `notrapT_two_groups_asymptotics`, `notrapT_two_groups_not_bigO_pow_four`.
- `hasSum_notrapTRaw`, `notrapTRawCoeff_one`, `notrapTEstimator_asymptotics`,
  `notrapTEstimatorUnsimplified_asymptotics`, `notrapT_richardsonCombine_isBigO`.
- `notrapTCircuitCount_eq`, `notrapT_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2206_14213

open Asymptotics Complex Filter Matrix NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator Topology

/-! ### Grouping Decomposition (Eq. `\eqref{eq:interp_decomp}`, `main.tex:519-525`) -/

section GroupingDecomposition

variable {ι : Type*}

/-- Sum of Pauli strings belonging to a subset `S ⊆ {0, ..., N_P - 1}`
(Eq. `\eqref{eq:interp_decomp}`, `main.tex:521`). -/
noncomputable def groupedOp {m : ℕ} (g : Fin m → ℝ) (P : Fin m → Matrix ι ι ℂ)
    (S : Finset (Fin m)) : Matrix ι ι ℂ :=
  ∑ k ∈ S, (g k : ℂ) • P k

/-- A covering family of subsets `S_u ⊆ Fin m` whose cardinalities sum to `m` (`main.tex:523`) is
necessarily pairwise disjoint. -/
theorem pairwiseDisjoint_of_biUnion_eq_univ_of_sum_card {nG m : ℕ}
    {S : Fin nG → Finset (Fin m)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    (hcard : ∑ u : Fin nG, (S u).card = m) :
    ((Finset.univ : Finset (Fin nG)) : Set (Fin nG)).PairwiseDisjoint S := by
  intro u₁ _ u₂ _ hne
  rw [Function.onFun, Finset.disjoint_iff_inter_eq_empty]
  by_contra hinter
  have hpos : 0 < (S u₁ ∩ S u₂).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hinter)
  have hunion : (S u₁ ∪ S u₂).card < (S u₁).card + (S u₂).card := by
    have h := Finset.card_union_add_card_inter (S u₁) (S u₂)
    omega
  set R : Finset (Fin nG) := (Finset.univ.erase u₁).erase u₂
  have hdecomp_univ : (Finset.univ : Finset (Fin nG)) = insert u₁ (insert u₂ R) := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, R, true_iff]
    by_cases h1 : u = u₁
    · exact Or.inl h1
    · by_cases h2 : u = u₂
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h2, h1, trivial⟩)
  have hu₂_notMem : u₂ ∉ R := Finset.notMem_erase u₂ _
  have hu₁_notMem : u₁ ∉ insert u₂ R := by
    simp [R, hne]
  have hsum_eq : ∑ u : Fin nG, (S u).card =
      (S u₁).card + (S u₂).card + ∑ u ∈ R, (S u).card := by
    conv_lhs => rw [hdecomp_univ]
    rw [Finset.sum_insert hu₁_notMem, Finset.sum_insert hu₂_notMem, add_assoc]
  have hbiU_eq : Finset.univ.biUnion S = (S u₁ ∪ S u₂) ∪ R.biUnion S := by
    conv_lhs => rw [hdecomp_univ]
    rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_assoc]
  have hcard_le : m ≤ (S u₁ ∪ S u₂).card + ∑ u ∈ R, (S u).card := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.biUnion S).card := by rw [hcov]
      _ = ((S u₁ ∪ S u₂) ∪ R.biUnion S).card := by rw [hbiU_eq]
      _ ≤ (S u₁ ∪ S u₂).card + (R.biUnion S).card := Finset.card_union_le _ _
      _ ≤ (S u₁ ∪ S u₂).card + ∑ u ∈ R, (S u).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  omega

/-- **Eq. `\eqref{eq:interp_decomp}` (`main.tex:520-523`)**: partitioning `{0, ..., N_P - 1}` into
`N_G` subsets `S_u` with `⋃_u S_u = univ` and `∑_u |S_u| = N_P` yields
`A = ∑_u G_u = ∑_u ∑_{k ∈ S_u} g_k P_k`. -/
theorem pauliLinearComb_eq_sum_groups {nG m : ℕ} (g : Fin m → ℝ)
    (P : Fin m → Matrix ι ι ℂ) {S : Fin nG → Finset (Fin m)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    (hcard : ∑ u : Fin nG, (S u).card = m) :
    pauliLinearComb g P = ∑ u : Fin nG, groupedOp g P (S u) := by
  have hdisj := pairwiseDisjoint_of_biUnion_eq_univ_of_sum_card hcov hcard
  rw [pauliLinearComb_eq_sum, ← hcov, Finset.sum_biUnion hdisj]
  rfl

/-- Every group operator `G_u = ∑_{k ∈ S_u} g_k P_k` of real-weighted Hermitian Pauli strings is
Hermitian. -/
theorem groupedOp_isHermitian {m : ℕ} (g : Fin m → ℝ) {P : Fin m → Matrix ι ι ℂ}
    {S : Finset (Fin m)} (hP : ∀ k ∈ S, (P k).IsHermitian) :
    (groupedOp g P S).IsHermitian := by
  unfold groupedOp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Matrix.conjTranspose_smul, (hP k hk).eq, Complex.star_def, Complex.conj_ofReal]

end GroupingDecomposition

/-! ### NOTraP-T Observables and Pair Expansions (`main.tex:528-571`) -/

section NotrapTObservables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-group observable `S_+^(u)(τ) = |⟨acute a | exp(-i τ dot G_u) | grave b⟩|²`
(`main.tex:531`). -/
noncomputable def notrapTSPlus (a b : EuclideanSpace ℂ ι) (G : Matrix ι ι ℂ) (τ : ℝ) : ℝ :=
  transProb (acuteState a) (graveState b)
    (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp G))

/-- Single-group observable `S_-^(u)(τ) = |⟨acute a | exp(+i τ dot G_u) | grave b⟩|²`
(`main.tex:536`). -/
noncomputable def notrapTSMinus (a b : EuclideanSpace ℂ ι) (G : Matrix ι ι ℂ) (τ : ℝ) : ℝ :=
  transProb (acuteState a) (graveState b)
    (NormedSpace.exp ((Complex.I * (τ : ℂ)) • dotOp G))

/-- Pair observable `S_-^(uv)(τ) = |⟨acute a | exp(-i τ dot G_u) exp(-i τ dot G_v) | grave b⟩|²`
(`main.tex:542`). -/
noncomputable def notrapTSPairMinus (a b : EuclideanSpace ℂ ι) (Gu Gv : Matrix ι ι ℂ)
    (τ : ℝ) : ℝ :=
  transProb (acuteState a) (graveState b)
    (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp Gu) *
      NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp Gv))

/-- Pair observable `S_+^(uv)(τ) = |⟨acute a | exp(+i τ dot G_u) exp(+i τ dot G_v) | grave b⟩|²`
(`main.tex:547`). -/
noncomputable def notrapTSPairPlus (a b : EuclideanSpace ℂ ι) (Gu Gv : Matrix ι ι ℂ)
    (τ : ℝ) : ℝ :=
  transProb (acuteState a) (graveState b)
    (NormedSpace.exp ((Complex.I * (τ : ℂ)) • dotOp Gu) *
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • dotOp Gv))

/-- Single-group sum `S_+^(u) + S_-^(u)` coincides identically with `notrapHDFunc`. -/
theorem notrapTSPlus_add_notrapTSMinus (a b : EuclideanSpace ℂ ι) (G : Matrix ι ι ℂ) (τ : ℝ) :
    notrapTSPlus a b G τ + notrapTSMinus a b G τ = notrapHDFunc a b G τ := by
  rw [notrapTSPlus, notrapTSMinus, notrapHDFunc_eq_add, notrapHDMinus_eq_transProb,
    notrapHDPlus_eq_transProb]

/-- Pair sum `S_+^(uv) + S_-^(uv)` coincides identically with the 2-factor 1st-order
Suzuki--Trotter observable `notrapHDApproxFunc a b (trotterFirstOrder [Gu, Gv]) τ`. -/
theorem notrapTSPairPlus_add_notrapTSPairMinus (a b : EuclideanSpace ℂ ι)
    (Gu Gv : Matrix ι ι ℂ) (τ : ℝ) :
    notrapTSPairPlus a b Gu Gv τ + notrapTSPairMinus a b Gu Gv τ =
      notrapHDApproxFunc a b (trotterFirstOrder [Gu, Gv]) τ := by
  rw [add_comm, notrapTSPairMinus, notrapTSPairPlus, notrapHDApproxFunc_eq_add,
    trotterFirstOrder_two, trotterFirstOrder_two]
  simp only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]

/-- All four NOTraP-T circuit observables lie in `[0, 1]` on unit states whenever `Gu` and `Gv`
are Hermitian. -/
theorem notrapTS_mem_Icc_of_unit {a b : EuclideanSpace ℂ ι} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {Gu Gv : Matrix ι ι ℂ} (hGu : Gu.IsHermitian) (hGv : Gv.IsHermitian) (τ : ℝ) :
    notrapTSPlus a b Gu τ ∈ Set.Icc (0 : ℝ) 1 ∧
      notrapTSMinus a b Gu τ ∈ Set.Icc (0 : ℝ) 1 ∧
      notrapTSPairMinus a b Gu Gv τ ∈ Set.Icc (0 : ℝ) 1 ∧
      notrapTSPairPlus a b Gu Gv τ ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := notrapHD_mem_Icc_of_unit ha hb hGu τ
  have hSplus : notrapTSPlus a b Gu τ = notrapHDMinus a b Gu τ := by
    rw [notrapTSPlus, notrapHDMinus_eq_transProb]
  have hSminus : notrapTSMinus a b Gu τ = notrapHDPlus a b Gu τ := by
    rw [notrapTSMinus, notrapHDPlus_eq_transProb]
  have ha' : ‖acuteState a‖ = 1 := by rw [norm_acuteState, ha]
  have hb' : ‖graveState b‖ = 1 := by rw [norm_graveState, hb]
  have hU_neg : NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp Gu) *
      NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp Gv) ∈
      Matrix.unitaryGroup (Bool × ι) ℂ :=
    (Matrix.unitaryGroup (Bool × ι) ℂ).mul_mem
      (exp_neg_I_smul_mem_unitaryGroup (dotOp_isHermitian hGu) τ)
      (exp_neg_I_smul_mem_unitaryGroup (dotOp_isHermitian hGv) τ)
  have hU_pos : NormedSpace.exp ((Complex.I * (τ : ℂ)) • dotOp Gu) *
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • dotOp Gv) ∈
      Matrix.unitaryGroup (Bool × ι) ℂ :=
    (Matrix.unitaryGroup (Bool × ι) ℂ).mul_mem
      (exp_pos_I_smul_mem_unitaryGroup (dotOp_isHermitian hGu) τ)
      (exp_pos_I_smul_mem_unitaryGroup (dotOp_isHermitian hGv) τ)
  exact ⟨hSplus ▸ h1.1, hSminus ▸ h1.2,
    ⟨transProb_nonneg _ _ _, transProb_le_one_of_mem_unitaryGroup ha' hb' hU_neg⟩,
    ⟨transProb_nonneg _ _ _, transProb_le_one_of_mem_unitaryGroup ha' hb' hU_pos⟩⟩

/-- **Single-group expansion (`main.tex:555`)**:
`S_+^(u)(τ) + S_-^(u)(τ) = 2 τ² |⟨a | G_u | b⟩|² + O(τ⁴)`. -/
theorem notrapTS_single_asymptotics (a b : EuclideanSpace ℂ ι) (G : Matrix ι ι ℂ) :
    (fun τ : ℝ ↦ (notrapTSPlus a b G τ + notrapTSMinus a b G τ) -
      2 * τ ^ 2 * transProb a b G) =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 4) := by
  have h := notrapHDFunc_asymptotics_order a b G 1
  refine h.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [notrapTSPlus_add_notrapTSMinus, Finset.Icc_self, Finset.sum_singleton, notrapHDCoeff_one]
  ring

/-- **Pair expansion in combined form (`main.tex:563-568`)**: for arbitrary (not necessarily
commuting) operators `Gu`, `Gv`,
`S_+^(uv)(τ) + S_-^(uv)(τ) = 2 τ² |⟨a | G_u + G_v | b⟩|² + O(τ⁴)`. -/
theorem notrapTS_pair_asymptotics_sum (a b : EuclideanSpace ℂ ι) (Gu Gv : Matrix ι ι ℂ) :
    (fun τ : ℝ ↦ (notrapTSPairPlus a b Gu Gv τ + notrapTSPairMinus a b Gu Gv τ) -
      2 * τ ^ 2 * transProb a b (Gu + Gv)) =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 4) := by
  have h := notrapHDApproxFunc_trotter_asymptotics_order a b [Gu, Gv] 1
  refine h.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [notrapTSPairPlus_add_notrapTSPairMinus, Finset.Icc_self, Finset.sum_singleton,
    trotterEvenCoeff_one, List.sum_cons, List.sum_singleton]
  ring

/-- **Expanded pair identity (`main.tex:563-568`)**: for any operator `Gu` and Hermitian `Gv`
(with no commutativity requirement),
`S_+^(uv) + S_-^(uv) = 4 τ² Re(⟨a|G_u|b⟩⟨b|G_v|a⟩) + 2 τ² |⟨a|G_u|b⟩|² + 2 τ² |⟨a|G_v|b⟩|² +
O(τ⁴)`. -/
theorem notrapTS_pair_asymptotics (a b : EuclideanSpace ℂ ι) (Gu : Matrix ι ι ℂ)
    {Gv : Matrix ι ι ℂ} (hGv : Gv.IsHermitian) :
    (fun τ : ℝ ↦ (notrapTSPairPlus a b Gu Gv τ + notrapTSPairMinus a b Gu Gv τ) -
      (4 * τ ^ 2 * (transAmp a b Gu * transAmp b a Gv).re +
        2 * τ ^ 2 * transProb a b Gu + 2 * τ ^ 2 * transProb a b Gv))
      =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 4) := by
  have h := notrapTS_pair_asymptotics_sum a b Gu Gv
  refine h.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  have hsq : transProb a b (Gu + Gv) =
      transProb a b Gu + transProb a b Gv + 2 * (transAmp a b Gu * transAmp b a Gv).re := by
    rw [transProb_eq_norm_sq, transProb_eq_norm_sq, transProb_eq_norm_sq, transAmp_add,
      ← star_transAmp_of_isHermitian a b hGv]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hsq]
  ring

/-- **Trotterized-group pair expansion (`main.tex:525`)**: replacing `exp(-i τ dot G_u)` and
`exp(-i τ dot G_v)` by 1st-order Suzuki--Trotter products of arbitrary non-commuting Pauli strings
`Gs_u` and `Gs_v` preserves the `O(τ⁴)` pair expansion identically. -/
theorem notrapTS_trotterized_pair_asymptotics (a b : EuclideanSpace ℂ ι)
    (Gs_u Gs_v : List (Matrix ι ι ℂ)) :
    (fun τ : ℝ ↦ notrapHDApproxFunc a b (trotterFirstOrder (Gs_u ++ Gs_v)) τ -
      2 * τ ^ 2 * transProb a b (Gs_u.sum + Gs_v.sum)) =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 4) := by
  have h := notrapHDApproxFunc_trotter_asymptotics_order a b (Gs_u ++ Gs_v) 1
  refine h.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [Finset.Icc_self, Finset.sum_singleton, trotterEvenCoeff_one, List.sum_append]
  ring

/-- Helper: dividing an `O(τ⁴)` error at `𝓝 0` by `2 τ²` yields an `O(τ²)` error on `𝓝[≠] 0`. -/
private theorem isBigO_div_two_sq_of_isBigO_pow_four {f : ℝ → ℝ} {Q : ℝ}
    (hf : (fun τ : ℝ ↦ f τ - 2 * τ ^ 2 * Q) =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 4)) :
    (fun τ : ℝ ↦ f τ / (2 * τ ^ 2) - Q) =O[𝓝[≠] (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 2) := by
  rw [Asymptotics.isBigO_iff] at hf ⊢
  rcases hf with ⟨C, hC⟩
  refine ⟨C / 2, ?_⟩
  have hC' := hC.filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  filter_upwards [hC', self_mem_nhdsWithin] with τ hτ hne
  have hτne : τ ≠ 0 := hne
  have h2sq : 0 < 2 * τ ^ 2 := by positivity
  have heq : f τ / (2 * τ ^ 2) - Q = (f τ - 2 * τ ^ 2 * Q) / (2 * τ ^ 2) := by
    field_simp [hτne]
  rw [heq, norm_div, Real.norm_of_nonneg h2sq.le]
  have hpow4 : ‖τ ^ 4‖ = τ ^ 2 * ‖τ ^ 2‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
      show |τ| ^ 4 = |τ| ^ 2 * |τ| ^ 2 by ring, sq_abs]
  calc ‖f τ - 2 * τ ^ 2 * Q‖ / (2 * τ ^ 2)
      ≤ (C * ‖τ ^ 4‖) / (2 * τ ^ 2) := div_le_div_of_nonneg_right hτ h2sq.le
    _ = C / 2 * ‖τ ^ 2‖ := by
        rw [hpow4]
        field_simp [hτne]

/-- **Sharp `N_G = 2` NOTraP-T accuracy (`main.tex:570-571`, repaired remainder)**:
`(S_+^(uv)(τ) + S_-^(uv)(τ)) / (2 τ²) = |⟨a | G_u + G_v | b⟩|² + O(τ²)` as `τ → 0, τ ≠ 0`.
(The literal `main.tex:571` omits dividing `O(τ⁴)` by `τ²`; see
`notrapT_two_groups_not_bigO_pow_four` below.) -/
theorem notrapT_two_groups_asymptotics (a b : EuclideanSpace ℂ ι) (Gu Gv : Matrix ι ι ℂ) :
    (fun τ : ℝ ↦ (notrapTSPairPlus a b Gu Gv τ + notrapTSPairMinus a b Gu Gv τ) / (2 * τ ^ 2) -
      transProb a b (Gu + Gv)) =O[𝓝[≠] (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 2) :=
  isBigO_div_two_sq_of_isBigO_pow_four (notrapTS_pair_asymptotics_sum a b Gu Gv)

/-- Limit convergence of the `N_G = 2` NOTraP-T estimator as `τ → 0, τ ≠ 0`. -/
theorem notrapT_two_groups_tendsto (a b : EuclideanSpace ℂ ι) (Gu Gv : Matrix ι ι ℂ) :
    Tendsto
      (fun τ : ℝ ↦ (notrapTSPairPlus a b Gu Gv τ + notrapTSPairMinus a b Gu Gv τ) / (2 * τ ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (transProb a b (Gu + Gv))) := by
  have hbig := notrapT_two_groups_asymptotics a b Gu Gv
  have hsq0 : Tendsto (fun τ : ℝ ↦ τ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcont : Tendsto (fun τ : ℝ ↦ τ ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) :=
      (continuous_pow 2).tendsto 0
    simpa using hcont.mono_left nhdsWithin_le_nhds
  have hdiff0 : Tendsto
      (fun τ : ℝ ↦ (notrapTSPairPlus a b Gu Gv τ + notrapTSPairMinus a b Gu Gv τ) / (2 * τ ^ 2) -
        transProb a b (Gu + Gv)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    hbig.trans_tendsto hsq0
  simpa using hdiff0.add_const (transProb a b (Gu + Gv))

end NotrapTObservables

/-! ### General `N_G` NOTraP-T Algorithm & Extrapolation (Eq. `\eqref{eq:aAb_interp}`) -/

section NotrapTGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Double-sum single-term reduction: summing `f u + f v` over all strictly ordered pairs `v < u`
in `Fin nG` counts each index `nG - 1` times. -/
private theorem sum_filter_lt_add_self {nG : ℕ} (f : Fin nG → ℝ) :
    ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u), (f u + f v) =
      ∑ u : Fin nG, ((nG : ℝ) - 1) * f u := by
  have hsplit :
      ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u), (f u + f v) =
      (∑ u : Fin nG, ∑ _v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u), f u) +
      (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u), f v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_add_distrib
  rw [hsplit, sum_filter_lt_swap (fun _ v ↦ f v), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hnG : 1 ≤ nG := Fin.pos u
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hdisj : Disjoint (Finset.univ.filter (fun v : Fin nG ↦ v < u))
      (Finset.univ.filter (fun v : Fin nG ↦ u < v)) := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    exact lt_asymm h1 h2
  have hunion : Finset.univ.filter (fun v : Fin nG ↦ v < u) ∪
      Finset.univ.filter (fun v : Fin nG ↦ u < v) = Finset.univ.erase u := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true]
    exact ne_iff_lt_or_gt.symm
  have hcard : (Finset.univ.filter (fun v : Fin nG ↦ v < u)).card +
      (Finset.univ.filter (fun v : Fin nG ↦ u < v)).card = nG - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
  have hcardR : ((Finset.univ.filter (fun v : Fin nG ↦ v < u)).card : ℝ) +
      ((Finset.univ.filter (fun v : Fin nG ↦ u < v)).card : ℝ) = (nG : ℝ) - 1 := by
    have hcast : (((Finset.univ.filter (fun v : Fin nG ↦ v < u)).card +
        (Finset.univ.filter (fun v : Fin nG ↦ u < v)).card : ℕ) : ℝ) = ((nG - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    rw [Nat.cast_add, Nat.cast_sub hnG, Nat.cast_one] at hcast
    exact hcast
  linear_combination f u * hcardR

/-- Analytic `2 τ²`-scaled numerator of the unsimplified NOTraP-T formula (`main.tex:576-579`). -/
noncomputable def notrapTRawUnsimplified {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) (τ : ℝ) : ℝ :=
  ∑ u : Fin nG, (notrapTSPlus a b (G u) τ + notrapTSMinus a b (G u) τ) +
  ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
    (notrapTSPairPlus a b (G u) (G v) τ + notrapTSPairMinus a b (G u) (G v) τ -
      notrapTSPlus a b (G u) τ - notrapTSPlus a b (G v) τ -
      notrapTSMinus a b (G u) τ - notrapTSMinus a b (G v) τ)

/-- Analytic `2 τ²`-scaled numerator of the rearranged NOTraP-T formula
(Eq. `\eqref{eq:aAb_interp}`, `main.tex:588-590`). -/
noncomputable def notrapTRaw {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) (τ : ℝ) : ℝ :=
  (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v),
    (notrapTSPairPlus a b (G u) (G v) τ + notrapTSPairMinus a b (G u) (G v) τ)) -
  ∑ u : Fin nG, ((nG : ℝ) - 2) * (notrapTSPlus a b (G u) τ + notrapTSMinus a b (G u) τ)

/-- Unsimplified NOTraP-T estimator (`main.tex:576-579`). -/
noncomputable def notrapTEstimatorUnsimplified {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) (τ : ℝ) : ℝ :=
  notrapTRawUnsimplified a b G τ / (2 * τ ^ 2)

/-- Rearranged NOTraP-T estimator (Eq. `\eqref{eq:aAb_interp}`, `main.tex:588-590`):
`∑_u ∑_{u < v} (S_+^(uv) + S_-^(uv)) / (2 τ²) - ∑_u (N_G - 2)(S_+^(u) + S_-^(u)) / (2 τ²)`. -/
noncomputable def notrapTEstimator {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) (τ : ℝ) : ℝ :=
  notrapTRaw a b G τ / (2 * τ ^ 2)

/-- Exact algebraic simplification of the unsimplified NOTraP-T numerator (`main.tex:576-589`). -/
theorem notrapTRawUnsimplified_eq {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) (τ : ℝ) :
    notrapTRawUnsimplified a b G τ =
      (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
        (notrapTSPairPlus a b (G u) (G v) τ + notrapTSPairMinus a b (G u) (G v) τ)) -
      ∑ u : Fin nG, ((nG : ℝ) - 2) * (notrapTSPlus a b (G u) τ + notrapTSMinus a b (G u) τ) := by
  set S : Fin nG → ℝ := fun u ↦ notrapTSPlus a b (G u) τ + notrapTSMinus a b (G u) τ
  have hsub :
      ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
        (notrapTSPairPlus a b (G u) (G v) τ + notrapTSPairMinus a b (G u) (G v) τ -
          notrapTSPlus a b (G u) τ - notrapTSPlus a b (G v) τ -
          notrapTSMinus a b (G u) τ - notrapTSMinus a b (G v) τ) =
      (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
        (notrapTSPairPlus a b (G u) (G v) τ + notrapTSPairMinus a b (G u) (G v) τ)) -
      ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u), (S u + S v) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by simp only [S]; ring
  rw [notrapTRawUnsimplified, hsub, sum_filter_lt_add_self S]
  have hcomb : (∑ u : Fin nG, S u) - (∑ u : Fin nG, ((nG : ℝ) - 1) * S u) =
      -(∑ u : Fin nG, ((nG : ℝ) - 2) * S u) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  linarith

/-- For `N_G = 2`, Eq. `\eqref{eq:aAb_interp}` reduces identically to the 2-group formula
`(S_+^(01) + S_-^(01)) / (2 τ²)` (`main.tex:571, 589`). -/
theorem notrapTEstimator_two_eq (a b : EuclideanSpace ℂ ι)
    (G : Fin 2 → Matrix ι ι ℂ) (τ : ℝ) :
    notrapTEstimator a b G τ =
      (notrapTSPairPlus a b (G 0) (G 1) τ + notrapTSPairMinus a b (G 0) (G 1) τ) /
        (2 * τ ^ 2) := by
  have hf0 : Finset.univ.filter (fun v : Fin 2 ↦ (0 : Fin 2) < v) = {1} := by decide
  have hf1 : Finset.univ.filter (fun v : Fin 2 ↦ (1 : Fin 2) < v) = ∅ := by decide
  simp only [notrapTEstimator, notrapTRaw, Fin.sum_univ_two, hf0, hf1, Finset.sum_singleton,
    Finset.sum_empty, add_zero, Nat.cast_ofNat, sub_self, zero_mul, sub_zero]

/-- For `N_G = 1`, Eq. `\eqref{eq:aAb_interp}` reduces identically to NOTraP-HD
`(S_+^(0) + S_-^(0)) / (2 τ²)`. -/
theorem notrapTEstimator_one_eq (a b : EuclideanSpace ℂ ι)
    (G : Fin 1 → Matrix ι ι ℂ) (τ : ℝ) :
    notrapTEstimator a b G τ = notrapHDFunc a b (G 0) τ / (2 * τ ^ 2) := by
  have hf0 : Finset.univ.filter (fun v : Fin 1 ↦ (0 : Fin 1) < v) = ∅ := by decide
  simp only [notrapTEstimator, notrapTRaw, Fin.sum_univ_one, hf0, Finset.sum_empty, Nat.cast_one,
    notrapTSPlus_add_notrapTSMinus]
  ring

/-- Exact even Taylor coefficients of the rearranged NOTraP-T numerator `notrapTRaw`. -/
noncomputable def notrapTRawCoeff {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) (m : ℕ) : ℝ :=
  (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v),
    trotterEvenCoeff a b [G u, G v] m) -
  ∑ u : Fin nG, ((nG : ℝ) - 2) * notrapHDCoeff a b (G u) m

/-- Exact even Taylor coefficients of the unsimplified NOTraP-T numerator
`notrapTRawUnsimplified`. -/
noncomputable def notrapTRawUnsimplifiedCoeff {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) (m : ℕ) : ℝ :=
  (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
    trotterEvenCoeff a b [G u, G v] m) -
  ∑ u : Fin nG, ((nG : ℝ) - 2) * notrapHDCoeff a b (G u) m

/-- Constant (`m = 0`) coefficient of `notrapTRaw` vanishes identically. -/
theorem notrapTRawCoeff_zero {nG : ℕ} (a b : EuclideanSpace ℂ ι) (G : Fin nG → Matrix ι ι ℂ) :
    notrapTRawCoeff a b G 0 = 0 := by
  simp [notrapTRawCoeff, trotterEvenCoeff_zero, notrapHDCoeff_zero]

/-- Constant (`m = 0`) coefficient of `notrapTRawUnsimplified` vanishes identically. -/
theorem notrapTRawUnsimplifiedCoeff_zero {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) :
    notrapTRawUnsimplifiedCoeff a b G 0 = 0 := by
  simp [notrapTRawUnsimplifiedCoeff, trotterEvenCoeff_zero, notrapHDCoeff_zero]

/-- Algebraic core of NOTraP-T: for any complex family `z : Fin nG → ℂ`,
`∑_{u < v} ‖z_u + z_v‖² - ∑_u (nG - 2) ‖z_u‖² = ‖∑_u z_u‖²`. -/
private theorem sum_pair_norm_sq_sub_diag {nG : ℕ} (z : Fin nG → ℂ) :
    (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v), ‖z u + z v‖ ^ 2) -
      ∑ u : Fin nG, ((nG : ℝ) - 2) * ‖z u‖ ^ 2 = ‖∑ u : Fin nG, z u‖ ^ 2 := by
  have hexpand : ∀ u v : Fin nG,
      ‖z u + z v‖ ^ 2 = ‖z u‖ ^ 2 + ‖z v‖ ^ 2 + 2 * (z u * star (z v)).re := by
    intro u v
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hpair :
      ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v), ‖z u + z v‖ ^ 2 =
      (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v),
        (‖z u‖ ^ 2 + ‖z v‖ ^ 2)) +
      2 * ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v),
        (z u * star (z v)).re := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ hexpand u v
  have hdiag :
      ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v), (‖z u‖ ^ 2 + ‖z v‖ ^ 2) =
      ∑ u : Fin nG, ((nG : ℝ) - 1) * ‖z u‖ ^ 2 := by
    rw [← sum_filter_lt_swap (fun u v ↦ ‖z v‖ ^ 2 + ‖z u‖ ^ 2)]
    have hcomm :
        ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
          (‖z v‖ ^ 2 + ‖z u‖ ^ 2) =
        ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
          (‖z u‖ ^ 2 + ‖z v‖ ^ 2) := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ add_comm _ _
    rw [hcomm]
    exact sum_filter_lt_add_self (fun u ↦ ‖z u‖ ^ 2)
  have hcross :
      ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v), (z u * star (z v)).re =
      ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u), (z u * star (z v)).re := by
    rw [sum_filter_lt_swap (fun u v ↦ (z u * star (z v)).re)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hpair, hdiag, hcross, norm_sq_sum_eq_diag_add_cross z]
  have hsub :
      (∑ u : Fin nG, ((nG : ℝ) - 1) * ‖z u‖ ^ 2) - (∑ u : Fin nG, ((nG : ℝ) - 2) * ‖z u‖ ^ 2) =
      ∑ u : Fin nG, ‖z u‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  have h2 : 2 * ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
        (z u * star (z v)).re =
      ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
        2 * (z u * star (z v)).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
  linarith

/-- **Leading quadratic coefficient of `notrapTRaw` (`main.tex:588-590`)**:
`notrapTRawCoeff a b G 1 = 2 * |⟨a | ∑_u G_u | b⟩|²`, with zero commutativity assumptions. -/
theorem notrapTRawCoeff_one {nG : ℕ} (a b : EuclideanSpace ℂ ι) (G : Fin nG → Matrix ι ι ℂ) :
    notrapTRawCoeff a b G 1 = 2 * transProb a b (∑ u : Fin nG, G u) := by
  unfold notrapTRawCoeff
  have h1 : ∀ u v : Fin nG,
      trotterEvenCoeff a b [G u, G v] 1 = 2 * ‖transAmp a b (G u) + transAmp a b (G v)‖ ^ 2 := by
    intro u v
    rw [trotterEvenCoeff_one, List.sum_cons, List.sum_singleton, transProb_eq_norm_sq,
      transAmp_add]
  have h2 : ∀ u : Fin nG, notrapHDCoeff a b (G u) 1 = 2 * ‖transAmp a b (G u)‖ ^ 2 := by
    intro u
    rw [notrapHDCoeff_one, transProb_eq_norm_sq]
  simp_rw [h1, h2]
  have hpull :
      (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v),
        2 * ‖transAmp a b (G u) + transAmp a b (G v)‖ ^ 2) -
      ∑ u : Fin nG, ((nG : ℝ) - 2) * (2 * ‖transAmp a b (G u)‖ ^ 2) =
      2 * ((∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v),
        ‖transAmp a b (G u) + transAmp a b (G v)‖ ^ 2) -
        ∑ u : Fin nG, ((nG : ℝ) - 2) * ‖transAmp a b (G u)‖ ^ 2) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ by rw [Finset.mul_sum]
    · refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hpull, sum_pair_norm_sq_sub_diag (fun u ↦ transAmp a b (G u)), transProb_eq_norm_sq,
    transAmp_sum]

/-- Leading quadratic coefficient of `notrapTRawUnsimplified` (`main.tex:576-579`) also equals
`2 * |⟨a | ∑_u G_u | b⟩|²`. -/
theorem notrapTRawUnsimplifiedCoeff_one {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) :
    notrapTRawUnsimplifiedCoeff a b G 1 = 2 * transProb a b (∑ u : Fin nG, G u) := by
  have heq : notrapTRawUnsimplifiedCoeff a b G 1 = notrapTRawCoeff a b G 1 := by
    unfold notrapTRawUnsimplifiedCoeff notrapTRawCoeff
    congr 1
    rw [sum_filter_lt_swap (fun u v ↦ trotterEvenCoeff a b [G u, G v] 1)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [trotterEvenCoeff_one, trotterEvenCoeff_one, List.sum_cons, List.sum_singleton,
      List.sum_cons, List.sum_singleton, add_comm]
  rw [heq, notrapTRawCoeff_one]

/-- Exact all-orders convergent even power series for `notrapTRaw` (`main.tex:589, 597`). -/
theorem hasSum_notrapTRaw {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) (τ : ℝ) :
    HasSum (fun m : ℕ ↦ notrapTRawCoeff a b G m * τ ^ (2 * m)) (notrapTRaw a b G τ) := by
  have hpairTerm : ∀ u v : Fin nG,
      HasSum (fun m : ℕ ↦ trotterEvenCoeff a b [G u, G v] m * τ ^ (2 * m))
        (notrapTSPairPlus a b (G u) (G v) τ + notrapTSPairMinus a b (G u) (G v) τ) := by
    intro u v
    rw [notrapTSPairPlus_add_notrapTSPairMinus]
    exact hasSum_notrapHDApproxFunc_trotter a b [G u, G v] τ
  have hpair : HasSum
      (fun m : ℕ ↦ (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v),
        trotterEvenCoeff a b [G u, G v] m) * τ ^ (2 * m))
      (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v),
        (notrapTSPairPlus a b (G u) (G v) τ + notrapTSPairMinus a b (G u) (G v) τ)) := by
    have hsum := hasSum_sum fun u (_ : u ∈ Finset.univ) ↦
      hasSum_sum fun v (_ : v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v)) ↦ hpairTerm u v
    refine hsum.congr_fun fun m ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_mul _ _ _
  have hsingleTerm : ∀ u : Fin nG,
      HasSum (fun m : ℕ ↦ ((nG : ℝ) - 2) * (notrapHDCoeff a b (G u) m * τ ^ (2 * m)))
        (((nG : ℝ) - 2) * (notrapTSPlus a b (G u) τ + notrapTSMinus a b (G u) τ)) := by
    intro u
    rw [notrapTSPlus_add_notrapTSMinus]
    exact (hasSum_notrapHDFunc a b (G u) τ).mul_left ((nG : ℝ) - 2)
  have hsingle : HasSum
      (fun m : ℕ ↦ (∑ u : Fin nG, ((nG : ℝ) - 2) * notrapHDCoeff a b (G u) m) * τ ^ (2 * m))
      (∑ u : Fin nG, ((nG : ℝ) - 2) * (notrapTSPlus a b (G u) τ + notrapTSMinus a b (G u) τ)) := by
    have hsum := hasSum_sum fun u (_ : u ∈ Finset.univ) ↦ hsingleTerm u
    refine hsum.congr_fun fun m ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  refine (hpair.sub hsingle).congr_fun fun m ↦ ?_
  unfold notrapTRawCoeff
  ring

/-- Exact all-orders convergent even power series for `notrapTRawUnsimplified`
(`main.tex:576-579`). -/
theorem hasSum_notrapTRawUnsimplified {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) (τ : ℝ) :
    HasSum (fun m : ℕ ↦ notrapTRawUnsimplifiedCoeff a b G m * τ ^ (2 * m))
      (notrapTRawUnsimplified a b G τ) := by
  rw [notrapTRawUnsimplified_eq]
  have hpairTerm : ∀ u v : Fin nG,
      HasSum (fun m : ℕ ↦ trotterEvenCoeff a b [G u, G v] m * τ ^ (2 * m))
        (notrapTSPairPlus a b (G u) (G v) τ + notrapTSPairMinus a b (G u) (G v) τ) := by
    intro u v
    rw [notrapTSPairPlus_add_notrapTSPairMinus]
    exact hasSum_notrapHDApproxFunc_trotter a b [G u, G v] τ
  have hpair : HasSum
      (fun m : ℕ ↦ (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
        trotterEvenCoeff a b [G u, G v] m) * τ ^ (2 * m))
      (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
        (notrapTSPairPlus a b (G u) (G v) τ + notrapTSPairMinus a b (G u) (G v) τ)) := by
    have hsum := hasSum_sum fun u (_ : u ∈ Finset.univ) ↦
      hasSum_sum fun v (_ : v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u)) ↦ hpairTerm u v
    refine hsum.congr_fun fun m ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_mul _ _ _
  have hsingleTerm : ∀ u : Fin nG,
      HasSum (fun m : ℕ ↦ ((nG : ℝ) - 2) * (notrapHDCoeff a b (G u) m * τ ^ (2 * m)))
        (((nG : ℝ) - 2) * (notrapTSPlus a b (G u) τ + notrapTSMinus a b (G u) τ)) := by
    intro u
    rw [notrapTSPlus_add_notrapTSMinus]
    exact (hasSum_notrapHDFunc a b (G u) τ).mul_left ((nG : ℝ) - 2)
  have hsingle : HasSum
      (fun m : ℕ ↦ (∑ u : Fin nG, ((nG : ℝ) - 2) * notrapHDCoeff a b (G u) m) * τ ^ (2 * m))
      (∑ u : Fin nG, ((nG : ℝ) - 2) * (notrapTSPlus a b (G u) τ + notrapTSMinus a b (G u) τ)) := by
    have hsum := hasSum_sum fun u (_ : u ∈ Finset.univ) ↦ hsingleTerm u
    refine hsum.congr_fun fun m ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  refine (hpair.sub hsingle).congr_fun fun m ↦ ?_
  unfold notrapTRawUnsimplifiedCoeff
  ring

/-- Absolute summability of the even Taylor coefficients of `notrapTRaw`. -/
theorem summable_abs_notrapTRawCoeff {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) :
    Summable fun m : ℕ ↦ |notrapTRawCoeff a b G m| := by
  have h1 : Summable fun m : ℕ ↦
      ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v),
        |trotterEvenCoeff a b [G u, G v] m| :=
    summable_sum fun u _ ↦ summable_sum fun v _ ↦
      summable_abs_trotterEvenCoeff a b [G u, G v]
  have h2 : Summable fun m : ℕ ↦
      ∑ u : Fin nG, |(nG : ℝ) - 2| * |notrapHDCoeff a b (G u) m| :=
    summable_sum fun u _ ↦ (summable_abs_notrapHDCoeff a b (G u)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) (h1.add h2)
  unfold notrapTRawCoeff
  calc |(∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v),
          trotterEvenCoeff a b [G u, G v] m) -
        ∑ u : Fin nG, ((nG : ℝ) - 2) * notrapHDCoeff a b (G u) m|
      ≤ |∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v),
          trotterEvenCoeff a b [G u, G v] m| +
        |∑ u : Fin nG, ((nG : ℝ) - 2) * notrapHDCoeff a b (G u) m| := abs_sub _ _
    _ ≤ (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ u < v),
          |trotterEvenCoeff a b [G u, G v] m|) +
        ∑ u : Fin nG, |(nG : ℝ) - 2| * |notrapHDCoeff a b (G u) m| := by
      refine add_le_add ?_ ?_
      · exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _)
      · exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun u _ ↦ by rw [abs_mul])

/-- Absolute summability of the even Taylor coefficients of `notrapTRawUnsimplified`. -/
theorem summable_abs_notrapTRawUnsimplifiedCoeff {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) :
    Summable fun m : ℕ ↦ |notrapTRawUnsimplifiedCoeff a b G m| := by
  have h1 : Summable fun m : ℕ ↦
      ∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
        |trotterEvenCoeff a b [G u, G v] m| :=
    summable_sum fun u _ ↦ summable_sum fun v _ ↦
      summable_abs_trotterEvenCoeff a b [G u, G v]
  have h2 : Summable fun m : ℕ ↦
      ∑ u : Fin nG, |(nG : ℝ) - 2| * |notrapHDCoeff a b (G u) m| :=
    summable_sum fun u _ ↦ (summable_abs_notrapHDCoeff a b (G u)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) (h1.add h2)
  unfold notrapTRawUnsimplifiedCoeff
  calc |(∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
          trotterEvenCoeff a b [G u, G v] m) -
        ∑ u : Fin nG, ((nG : ℝ) - 2) * notrapHDCoeff a b (G u) m|
      ≤ |∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
          trotterEvenCoeff a b [G u, G v] m| +
        |∑ u : Fin nG, ((nG : ℝ) - 2) * notrapHDCoeff a b (G u) m| := abs_sub _ _
    _ ≤ (∑ u : Fin nG, ∑ v ∈ Finset.univ.filter (fun v : Fin nG ↦ v < u),
          |trotterEvenCoeff a b [G u, G v] m|) +
        ∑ u : Fin nG, |(nG : ℝ) - 2| * |notrapHDCoeff a b (G u) m| := by
      refine add_le_add ?_ ?_
      · exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _)
      · exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun u _ ↦ by rw [abs_mul])

/-- Arbitrary-order even asymptotic expansion of `notrapTRaw`. -/
theorem notrapTRaw_asymptotics_order {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) (M : ℕ) :
    (fun τ : ℝ ↦ notrapTRaw a b G τ -
      ∑ m ∈ Finset.Icc 1 M, notrapTRawCoeff a b G m * τ ^ (2 * m)) =O[𝓝 (0 : ℝ)]
      (fun τ : ℝ ↦ τ ^ (2 * M + 2)) :=
  evenSeries_truncation_isBigO (notrapTRawCoeff_zero a b G) (summable_abs_notrapTRawCoeff a b G)
    (fun τ _ ↦ hasSum_notrapTRaw a b G τ) M

/-- Arbitrary-order even asymptotic expansion of `notrapTRawUnsimplified`. -/
theorem notrapTRawUnsimplified_asymptotics_order {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) (M : ℕ) :
    (fun τ : ℝ ↦ notrapTRawUnsimplified a b G τ -
      ∑ m ∈ Finset.Icc 1 M, notrapTRawUnsimplifiedCoeff a b G m * τ ^ (2 * m)) =O[𝓝 (0 : ℝ)]
      (fun τ : ℝ ↦ τ ^ (2 * M + 2)) :=
  evenSeries_truncation_isBigO (notrapTRawUnsimplifiedCoeff_zero a b G)
    (summable_abs_notrapTRawUnsimplifiedCoeff a b G)
    (fun τ _ ↦ hasSum_notrapTRawUnsimplified a b G τ) M

/-- **Main NOTraP-T theorem (Eq. `\eqref{eq:aAb_interp}`, `main.tex:588-590`)**: for arbitrary
(possibly non-orthogonal) states `|a⟩`, `|b⟩` and arbitrary (possibly non-commuting) group
operators `G_u`,
`notrapTEstimator a b G τ = |⟨a | ∑_u G_u | b⟩|² + O(τ²)` as `τ → 0, τ ≠ 0`. -/
theorem notrapTEstimator_asymptotics {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) :
    (fun τ : ℝ ↦ notrapTEstimator a b G τ - transProb a b (∑ u : Fin nG, G u))
      =O[𝓝[≠] (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 2) := by
  have h1 : (fun τ : ℝ ↦ notrapTRaw a b G τ - 2 * τ ^ 2 * transProb a b (∑ u : Fin nG, G u))
      =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 4) := by
    have h := notrapTRaw_asymptotics_order a b G 1
    refine h.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [Finset.Icc_self, Finset.sum_singleton, notrapTRawCoeff_one]
    ring
  exact isBigO_div_two_sq_of_isBigO_pow_four h1

/-- Limit convergence of the NOTraP-T estimator (Eq. `\eqref{eq:aAb_interp}`) as `τ → 0, τ ≠ 0`. -/
theorem notrapTEstimator_tendsto {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) :
    Tendsto (notrapTEstimator a b G) (𝓝[≠] (0 : ℝ)) (𝓝 (transProb a b (∑ u : Fin nG, G u))) := by
  have hbig := notrapTEstimator_asymptotics a b G
  have hsq0 : Tendsto (fun τ : ℝ ↦ τ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcont : Tendsto (fun τ : ℝ ↦ τ ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) :=
      (continuous_pow 2).tendsto 0
    simpa using hcont.mono_left nhdsWithin_le_nhds
  simpa using (hbig.trans_tendsto hsq0).add_const (transProb a b (∑ u : Fin nG, G u))

/-- **Unsimplified NOTraP-T theorem (`main.tex:576-579`)**: the `v < u` unsimplified estimator also
recovers `|⟨a | ∑_u G_u | b⟩|²` up to `O(τ²)` as `τ → 0, τ ≠ 0`. -/
theorem notrapTEstimatorUnsimplified_asymptotics {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) :
    (fun τ : ℝ ↦ notrapTEstimatorUnsimplified a b G τ - transProb a b (∑ u : Fin nG, G u))
      =O[𝓝[≠] (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 2) := by
  have h1 : (fun τ : ℝ ↦ notrapTRawUnsimplified a b G τ -
      2 * τ ^ 2 * transProb a b (∑ u : Fin nG, G u)) =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 4) := by
    have h := notrapTRawUnsimplified_asymptotics_order a b G 1
    refine h.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [Finset.Icc_self, Finset.sum_singleton, notrapTRawUnsimplifiedCoeff_one]
    ring
  exact isBigO_div_two_sq_of_isBigO_pow_four h1

/-- **Arbitrary-`n_τ` Richardson extrapolation for NOTraP-T (`main.tex:597`)** via
`PaperLib.NumericalAnalysis.RichardsonExtrapolation`: combining `m` geometric-grid evaluations of
`notrapTEstimator` at `h_j = r^j τ²` (`τ_j = r^(j/2) τ`) achieves `O(τ^(2m))` accuracy as
`τ → 0⁺`. -/
theorem notrapT_richardsonCombine_isBigO {nG : ℕ} (a b : EuclideanSpace ℂ ι)
    (G : Fin nG → Matrix ι ι ℂ) {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r ≠ 1) :
    (fun τ : ℝ ↦
      NumericalAnalysis.richardsonCombine r m
        (fun h ↦ notrapTEstimator a b G (Real.sqrt h)) (τ ^ 2) -
      transProb a b (∑ u : Fin nG, G u)) =O[𝓝[>] (0 : ℝ)] (fun τ : ℝ ↦ τ ^ (2 * m)) := by
  have hraw := evenSeries_richardsonCombine_isBigO hm hr0 hr1 (notrapTRawCoeff_one a b G)
    (notrapTRaw_asymptotics_order a b G m)
  refine hraw.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  congr 1
  rw [NumericalAnalysis.richardsonCombine_def, NumericalAnalysis.richardsonCombine_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hhpos : 0 < r ^ (j : ℕ) * τ ^ 2 := by positivity
  rw [notrapTEstimator, Real.sq_sqrt hhpos.le]

end NotrapTGeneral

/-! ### Circuit Evaluation Count (`main.tex:600`) -/

section NotrapTCircuitCount

/-- Number of unordered distinct group pairs `{(u, v) : u < v}` equals `N_G.choose 2`. -/
theorem card_filter_lt_eq_choose_two (nG : ℕ) :
    (Finset.univ.filter (fun p : Fin nG × Fin nG ↦ p.1 < p.2)).card = nG.choose 2 := by
  have h2 : 2 * (Finset.univ.filter (fun p : Fin nG × Fin nG ↦ p.1 < p.2)).card =
      nG * (nG - 1) := by
    have hswap : (Finset.univ.filter (fun p : Fin nG × Fin nG ↦ p.1 < p.2)).card =
        (Finset.univ.filter (fun p : Fin nG × Fin nG ↦ p.2 < p.1)).card := by
      refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
      · intro p hp
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
          Prod.snd_swap] using hp
      · intro p₁ _ p₂ _ h
        exact Prod.swap_injective h
      · intro p hp
        exact ⟨p.swap, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
          Prod.snd_swap] using hp, Prod.swap_swap p⟩
    have hdisj : Disjoint (Finset.univ.filter (fun p : Fin nG × Fin nG ↦ p.1 < p.2))
        (Finset.univ.filter (fun p : Fin nG × Fin nG ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact lt_asymm h1 h2
    have hunion : Finset.univ.filter (fun p : Fin nG × Fin nG ↦ p.1 < p.2) ∪
        Finset.univ.filter (fun p : Fin nG × Fin nG ↦ p.2 < p.1) =
        Finset.univ.filter (fun p : Fin nG × Fin nG ↦ p.1 ≠ p.2) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt.symm
    have hdiag : (Finset.univ.filter (fun p : Fin nG × Fin nG ↦ p.1 ≠ p.2)).card =
        nG * nG - nG := by
      have hpart : (Finset.univ.filter (fun p : Fin nG × Fin nG ↦ p.1 ≠ p.2)).card +
          (Finset.univ.filter (fun p : Fin nG × Fin nG ↦ p.1 = p.2)).card = nG * nG := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin nG × Fin nG)))
          (p := fun p : Fin nG × Fin nG ↦ p.1 = p.2)
        simpa [Fintype.card_prod, add_comm] using h
      have hdiag_eq : (Finset.univ.filter (fun p : Fin nG × Fin nG ↦ p.1 = p.2)).card = nG := by
        have : Finset.univ.filter (fun p : Fin nG × Fin nG ↦ p.1 = p.2) =
            Finset.univ.image (fun u : Fin nG ↦ (u, u)) := by
          ext ⟨u, v⟩
          simp [eq_comm]
        rw [this, Finset.card_image_of_injective _ (fun u₁ u₂ h ↦ (Prod.mk.inj h).1)]
        simp
      omega
    have hcard_union := Finset.card_union_of_disjoint hdisj
    rw [hunion, hdiag, ← hswap] at hcard_union
    have hmul : nG * (nG - 1) = nG * nG - nG := by
      cases nG with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    omega
  rw [Nat.choose_two_right]
  omega

/-- Number of distinct NOTraP-T circuits across `nTau` extrapolation points (`main.tex:600`):
`n_τ * (N_G [for S_+^(u)] + N_G [for S_-^(u)] + C(N_G, 2) [for S_+^(uv)] +
C(N_G, 2) [for S_-^(uv)])`. -/
def notrapTCircuitCount (nTau nG : ℕ) : ℕ :=
  nTau * (nG + nG + nG.choose 2 + nG.choose 2)

/-- **Circuit evaluation count (`main.tex:600`)**:
`notrapTCircuitCount nTau nG = n_τ (N_G² + N_G)`. -/
theorem notrapTCircuitCount_eq (nTau nG : ℕ) :
    notrapTCircuitCount nTau nG = nTau * (nG ^ 2 + nG) := by
  unfold notrapTCircuitCount
  congr 1
  have h2 : 2 * nG.choose 2 = nG * (nG - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self nG).two_dvd
  cases nG with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel] at h2
    have hsq : (k + 1) ^ 2 = (k + 1) * k + (k + 1) := by ring
    omega

end NotrapTCircuitCount

/-! ### Counterexample to Literal `main.tex:571` (`O(τ⁴)` vs `O(τ²)`) and Non-Vacuity Witness -/

section CounterexampleAndWitness

open Cslib.Quantum

/-- **Counterexample to the literal `O(τ⁴)` remainder printed at `main.tex:571`**:
for `N_G = 2`, unit states `|a⟩ = |b⟩ = |0⟩` on 1 qubit, and `G_0 = G_1 = (1/2) I`
(both Hermitian, `G_0 + G_1 = I`, `|⟨a|G_0 + G_1|b⟩|² = 1`), we have
`(S_+^(01)(τ) + S_-^(01)(τ)) / (2 τ²) - 1 = -(1/3) τ² + O(τ⁴)`, which is `O(τ²)` (as proved in
`notrapT_two_groups_asymptotics`) and **not** `O(τ⁴)` on `𝓝[≠] 0`. -/
theorem notrapT_two_groups_not_bigO_pow_four :
    let a : EuclideanSpace ℂ Bool := ket false
    let G0 : Matrix Bool Bool ℂ := (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)
    ‖a‖ = 1 ∧ G0.IsHermitian ∧ G0 + G0 = 1 ∧ transProb a a (G0 + G0) = 1 ∧
      ¬ ((fun τ : ℝ ↦
          (notrapTSPairPlus a a G0 G0 τ + notrapTSPairMinus a a G0 G0 τ) / (2 * τ ^ 2) -
            transProb a a (G0 + G0)) =O[𝓝[≠] (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 4)) := by
  dsimp only
  set a : EuclideanSpace ℂ Bool := ket false
  set G0 : Matrix Bool Bool ℂ := (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)
  have ha : ‖a‖ = 1 := norm_ket false
  have hG0_herm : G0.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    congr 1
    norm_num
  have hsumG : G0 + G0 = (1 : Matrix Bool Bool ℂ) := by
    simp only [G0, ← add_smul]
    norm_num
  have hTP : transProb a a (G0 + G0) = 1 := by
    rw [hsumG, transProb_eq_norm_sq, transAmp_ket]
    simp
  refine ⟨ha, hG0_herm, hsumG, hTP, ?_⟩
  -- Exact reduction: `S_+^(01)(τ) + S_-^(01)(τ) = notrapHDFunc a a 1 τ`
  have hdot_half : dotOp G0 = (1 / 2 : ℂ) • dotOp (1 : Matrix Bool Bool ℂ) :=
    dotOp_smul (1 / 2 : ℂ) (1 : Matrix Bool Bool ℂ)
  have hpair_eq : ∀ τ : ℝ,
      notrapTSPairPlus a a G0 G0 τ + notrapTSPairMinus a a G0 G0 τ =
        notrapHDFunc a a (1 : Matrix Bool Bool ℂ) τ := by
    intro τ
    let _ : NormedAlgebra ℝ (Matrix (Bool × Bool) (Bool × Bool) ℂ) := Matrix.l2OpNormedAlgebraReal
    let _ : NormedAlgebra ℚ (Matrix (Bool × Bool) (Bool × Bool) ℂ) :=
      TauCeti.normedAlgebraRatOfReal
    have hneg :
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp G0) *
          NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp G0) =
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp (1 : Matrix Bool Bool ℂ)) := by
      rw [← NormedSpace.exp_add_of_commute (Commute.refl _), hdot_half, smul_smul, ← add_smul]
      congr 2
      ring
    have hpos :
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • dotOp G0) *
          NormedSpace.exp ((Complex.I * (τ : ℂ)) • dotOp G0) =
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • dotOp (1 : Matrix Bool Bool ℂ)) := by
      rw [← NormedSpace.exp_add_of_commute (Commute.refl _), hdot_half, smul_smul, ← add_smul]
      congr 2
      ring
    rw [notrapTSPairPlus, notrapTSPairMinus, hpos, hneg, add_comm, notrapHDFunc_eq_add,
      notrapHDMinus_eq_transProb, notrapHDPlus_eq_transProb]
  -- Exact fourth-order coefficient `notrapHDCoeff a a 1 2 = -2 / 3`
  have hK2 : notrapHDCoeff a a (1 : Matrix Bool Bool ℂ) 2 = -(2 / 3 : ℝ) := by
    rw [notrapHDCoeff_two, one_pow, transAmp_ket]
    simp
  -- Extract `O(τ⁶)` truncation of `notrapHDFunc a a 1`
  have htrunc := notrapHDFunc_asymptotics_order a a (1 : Matrix Bool Bool ℂ) 2
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hK1 : notrapHDCoeff a a (1 : Matrix Bool Bool ℂ) 1 = 2 := by
    rw [notrapHDCoeff_one, ← hsumG, hTP, mul_one]
  intro hbad
  rw [Asymptotics.isBigO_iff] at hbad htrunc
  rcases hbad with ⟨C₁, hC₁⟩
  rcases htrunc with ⟨C₂, hC₂⟩
  have hC₂' := hC₂.filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hev : ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
      |((notrapTSPairPlus a a G0 G0 τ + notrapTSPairMinus a a G0 G0 τ) / (2 * τ ^ 2) - 1)| ≤
        C₁ * τ ^ 4 ∧
      |notrapHDFunc a a (1 : Matrix Bool Bool ℂ) τ - (2 * τ ^ 2 - (2 / 3 : ℝ) * τ ^ 4)| ≤
        C₂ * τ ^ 6 := by
    filter_upwards [hC₁, hC₂'] with τ h1 h2
    rw [hTP, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1
    have hpow6 : (2 * 2 + 2 : ℕ) = 6 := by norm_num
    rw [hIcc, Finset.sum_pair (by decide), hK1, hK2, hpow6, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity)] at h2
    refine ⟨h1, ?_⟩
    convert h2 using 2
    ring
  -- Extract an explicit radius `δ > 0` on which both bounds hold
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hball⟩
  set M : ℝ := max (|C₁| + |C₂| / 2) 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set τ : ℝ := min (δ / 2) (1 / (6 * M))
  have hτpos : 0 < τ := lt_min (by positivity) (by positivity)
  have hτltδ : dist τ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτpos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hτle : τ ≤ 1 / (6 * M) := min_le_right _ _
  have ⟨hb1, hb2⟩ := hball hτltδ hτpos.ne'
  rw [hpair_eq τ] at hb1
  have h2τ2 : 0 < 2 * τ ^ 2 := by positivity
  have hident :
      (1 / 3 : ℝ) * τ ^ 2 =
        (notrapHDFunc a a (1 : Matrix Bool Bool ℂ) τ - (2 * τ ^ 2 - (2 / 3 : ℝ) * τ ^ 4)) /
          (2 * τ ^ 2) -
        (notrapHDFunc a a (1 : Matrix Bool Bool ℂ) τ / (2 * τ ^ 2) - 1) := by
    field_simp [hτpos.ne']
    ring
  have hle_tri : (1 / 3 : ℝ) * τ ^ 2 ≤ (C₁ + C₂ / 2) * τ ^ 4 := by
    have h1 := calc (1 / 3 : ℝ) * τ ^ 2
        = |(1 / 3 : ℝ) * τ ^ 2| := (abs_of_nonneg (by positivity)).symm
      _ ≤ |(notrapHDFunc a a (1 : Matrix Bool Bool ℂ) τ -
              (2 * τ ^ 2 - (2 / 3 : ℝ) * τ ^ 4)) / (2 * τ ^ 2)| +
          |notrapHDFunc a a (1 : Matrix Bool Bool ℂ) τ / (2 * τ ^ 2) - 1| := by
          rw [hident]; exact abs_sub _ _
      _ = |notrapHDFunc a a (1 : Matrix Bool Bool ℂ) τ -
              (2 * τ ^ 2 - (2 / 3 : ℝ) * τ ^ 4)| / (2 * τ ^ 2) +
          |notrapHDFunc a a (1 : Matrix Bool Bool ℂ) τ / (2 * τ ^ 2) - 1| := by
          rw [abs_div, abs_of_pos h2τ2]
      _ ≤ (C₂ * τ ^ 6) / (2 * τ ^ 2) + C₁ * τ ^ 4 :=
          add_le_add (div_le_div_of_nonneg_right hb2 h2τ2.le) hb1
      _ = (C₁ + C₂ / 2) * τ ^ 4 := by
          field_simp [hτpos.ne']
          ring
    exact h1
  have hCbound : C₁ + C₂ / 2 ≤ M := by
    calc C₁ + C₂ / 2 ≤ |C₁| + |C₂| / 2 := by linarith [le_abs_self C₁, le_abs_self C₂]
      _ ≤ M := le_max_left _ _
  have hτ2_bound : M * τ ^ 2 ≤ 1 / 36 := by
    have hτM : τ * M ≤ 1 / 6 := by
      have := mul_le_mul_of_nonneg_right hτle hMpos.le
      rwa [div_mul_eq_mul_div, one_mul, show M / (6 * M) = 1 / 6 by field_simp [hMpos.ne']] at this
    have hMge1 : 1 ≤ M := le_max_right _ _
    have hsq : M * τ ^ 2 ≤ (τ * M) ^ 2 := by
      nlinarith [sq_nonneg τ, hMge1]
    nlinarith
  have hcontra : (1 / 3 : ℝ) * τ ^ 2 ≤ M * τ ^ 4 :=
    hle_tri.trans (mul_le_mul_of_nonneg_right hCbound (by positivity))
  have hdiv : (1 / 3 : ℝ) ≤ M * τ ^ 2 := by
    nlinarith [sq_pos_of_pos hτpos]
  linarith

/-- **Joint non-vacuity witness for NOTraP-T**: `N_P = 3` non-commuting Pauli strings `[X, Y, Z]`
with weights `g = ![1, 1, 2]` partitioned into `N_G = 2` non-commuting groups `S_0 = {0, 1}`
(`G_0 = X + Y`) and `S_1 = {2}` (`G_1 = 2 Z`), evaluated on non-orthogonal unit states
`|a⟩ = |0⟩` and `|b⟩ = (3/5)|0⟩ + (4/5)|1⟩`. -/
theorem notrapT_nonvacuity_witness :
    let a : EuclideanSpace ℂ Bool := ket false
    let b : EuclideanSpace ℂ Bool := (3 / 5 : ℂ) • ket false + (4 / 5 : ℂ) • ket true
    let g : Fin 3 → ℝ := ![1, 1, 2]
    let P : Fin 3 → Matrix Bool Bool ℂ := ![pauliX, pauliY, pauliZ]
    let S : Fin 2 → Finset (Fin 3) := ![{0, 1}, {2}]
    let G : Fin 2 → Matrix Bool Bool ℂ := fun u ↦ groupedOp g P (S u)
    ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ inner ℂ a b ≠ 0 ∧
      Finset.univ.biUnion S = Finset.univ ∧
      (∑ u : Fin 2, (S u).card) = 3 ∧
      pauliLinearComb g P = ∑ u : Fin 2, G u ∧
      (∀ u, (G u).IsHermitian) ∧
      G 0 * G 1 ≠ G 1 * G 0 ∧
      notrapTRawCoeff a b G 1 = 2 * transProb a b (pauliLinearComb g P) ∧
      notrapTRawCoeff a b G 1 = 232 / 25 := by
  dsimp only
  set a : EuclideanSpace ℂ Bool := ket false
  set b : EuclideanSpace ℂ Bool := (3 / 5 : ℂ) • ket false + (4 / 5 : ℂ) • ket true
  set g : Fin 3 → ℝ := ![1, 1, 2]
  set P : Fin 3 → Matrix Bool Bool ℂ := ![pauliX, pauliY, pauliZ]
  set S : Fin 2 → Finset (Fin 3) := ![{0, 1}, {2}]
  set G : Fin 2 → Matrix Bool Bool ℂ := fun u ↦ groupedOp g P (S u)
  have ha : ‖a‖ = 1 := norm_ket false
  have hb_sq : ‖b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    have h0 : b.ofLp false = (3 / 5 : ℂ) := by simp [b, ket_apply]
    have h1 : b.ofLp true = (4 / 5 : ℂ) := by simp [b, ket_apply]
    rw [h0, h1]
    norm_num
  have hb : ‖b‖ = 1 := by nlinarith [norm_nonneg b]
  have hab : inner ℂ a b = (3 / 5 : ℂ) := by
    have horth : inner ℂ (ket false) (ket true) = 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ha,
      horth]
    norm_num
  have hcov : Finset.univ.biUnion S = Finset.univ := by decide
  have hcard : (∑ u : Fin 2, (S u).card) = 3 := by decide
  have hdecomp : pauliLinearComb g P = ∑ u : Fin 2, G u :=
    pauliLinearComb_eq_sum_groups g P hcov hcard
  have hP_herm : ∀ k : Fin 3, (P k).IsHermitian := by
    intro k
    fin_cases k
    · exact pauliX_isHermitian
    · exact pauliY_isHermitian
    · exact pauliZ_isHermitian
  have hG_herm : ∀ u : Fin 2, (G u).IsHermitian :=
    fun u ↦ groupedOp_isHermitian g (fun k _ ↦ hP_herm k)
  have hG0 : G 0 = pauliX + pauliY := by
    simp [G, groupedOp, S, g, P]
  have hG1 : G 1 = (2 : ℂ) • pauliZ := by
    simp only [G, groupedOp, S, g, P, Matrix.cons_val_one,
      Finset.sum_singleton, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_fin_one]
    norm_num
  have hnc : G 0 * G 1 ≠ G 1 * G 0 := by
    rw [hG0, hG1]
    intro h
    have h01 := congrFun (congrFun h false) true
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_bool, pauliX_apply, pauliY_apply, pauliZ_apply] at h01
    have hre := congrArg Complex.re h01
    norm_num at hre
  have hX : transAmp a b pauliX = (4 / 5 : ℂ) := by
    rw [transAmp_add_right, transAmp_smul_right, transAmp_smul_right, transAmp_ket, transAmp_ket]
    simp [pauliX_apply]
  have hY : transAmp a b pauliY = -(4 / 5 : ℂ) * Complex.I := by
    rw [transAmp_add_right, transAmp_smul_right, transAmp_smul_right, transAmp_ket, transAmp_ket]
    simp [pauliY_apply]
  have hZ : transAmp a b pauliZ = (3 / 5 : ℂ) := by
    rw [transAmp_add_right, transAmp_smul_right, transAmp_smul_right, transAmp_ket, transAmp_ket]
    simp [pauliZ_apply]
  have hamp : transAmp a b (pauliLinearComb g P) = (2 : ℂ) - (4 / 5 : ℂ) * Complex.I := by
    rw [transAmp_pauliLinearComb, Fin.sum_univ_three]
    simp only [g, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hX, hY, hZ]
    push_cast
    ring
  have hTP : transProb a b (pauliLinearComb g P) = 116 / 25 := by
    rw [transProb_eq_norm_sq, hamp, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hcoeff1 : notrapTRawCoeff a b G 1 = 2 * transProb a b (pauliLinearComb g P) := by
    rw [notrapTRawCoeff_one, ← hdecomp]
  refine ⟨ha, hb, ?_, hcov, hcard, hdecomp, hG_herm, hnc, hcoeff1, ?_⟩
  · rw [hab]; norm_num
  · rw [hcoeff1, hTP]; norm_num

end CounterexampleAndWitness

end Papers.arxiv_2206_14213
