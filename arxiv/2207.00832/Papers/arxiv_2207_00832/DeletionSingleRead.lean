module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongsheng Wu, Xiande Zhang, "Balanced
   reconstruction codes for single edits", arXiv:2207.00832 (v1),
   https://arxiv.org/abs/2207.00832. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00832.DeletionRunCounts
public import Papers.arxiv_2207_00832.HypergraphFractional

import Mathlib.Analysis.Asymptotics.Defs
import TauCeti.Data.Nat.Choose.Central

/-!
# Balanced Single-Deletion, Single-Insertion, and Deletion-Insertion Reconstruction ($N = 1$)

Formalizes Section 3.1 (`main.tex:368-520`) of Wu and Zhang (`arXiv:2207.00832v1`), determining
the optimal redundancy $\rho_b(n, 1; B_2) = \frac{3}{2}\log_2 n + \Theta(1)$ for single-deletion
($B^{\mathrm{D}}$), single-insertion ($B^{\mathrm{I}}$), and combined single-deletion/insertion
($B^{\mathrm{DI}}$) channels over balanced binary words.

## Main declarations

- `Papers.arxiv_2207_00832.deletion1_counterexample_two`, `deletion1_repaired`:
  Theorem `deletion1` (`main.tex:437-444`), including the `n = 2` zero-denominator witness and
  the sharp upper bound $A^{\mathrm{D}}(n) \le 2(\binom{n}{n/2} - 2) / (n - 2)$ for even $n \ge 4$.
- `Papers.arxiv_2207_00832.bvtCode_isBalancedReconstructionCode_one`,
  `pigeonhole_maxBalancedReconSize_D`, `redundancy_DI1_bounds`, `redundancy_DI1_isBigO`:
  Remark `re1` (`main.tex:500-511`) and Theorem `DI1` (`main.tex:517-520`).

## Source correspondence

- `main.tex:437-498`: upper bound on $A^{\mathrm{D}}(n)$
  and lower bound $\rho_b(n, 1; B^{\mathrm{D}}) \ge \frac{3}{2}\log_2 n - 2$ for even $n \ge 4$.
- `main.tex:500-520`: BVT lower bound and asymptotic
  characterization $\rho_b(n, 1; B_2) = \frac{3}{2}\log_2 n + \Theta(1)$ for
  $B_2 \in \{B^{\mathrm{D}}, B^{\mathrm{I}}, B^{\mathrm{DI}}\}$.

## Formalization Notes

1. `main.tex:437-444`: Theorem `deletion1` states
   $A^{\mathrm{D}}(n) \le \frac{2(\binom{n}{n/2}-2)}{n-2}$ for all even $n \ge 2$, but $n - 2 = 0$
   at $n = 2$ (where $A^{\mathrm{D}}(2) = 1$). Formalized via `deletion1_counterexample_two` and
   `deletion1_repaired` (for even $n \ge 4$). Also `main.tex:443,497` writes $N$ in
   $\rho_b(n, N; B^{\mathrm{D}})$ when proving this $N = 1$ bound (`optBalancedRedundancy n 1 .D`).
2. `main.tex:454,463`: the source writes $\sum_{i=1}^{n-1}$ using the
   convention $\binom{m}{-1} = 0$ so the $i = 1$ term vanishes; under truncated natural
   subtraction $1/2 - 1 = 0$, the sum over $V_{n-1}$ runs over $2 \le i \le n - 1$.
-/

public section

namespace Papers.arxiv_2207_00832

open Finset

/-! ### 1. Upper bound on $A^{\mathrm{D}}(n)$ -/

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left
    exact (ZMod.val_eq_zero a).mp (by omega)
  · right
    have hcast : a = ((a.val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val a).symm
    rw [hcast, h1]
    norm_num

private theorem hammingNorm_eq_sum_val {m : ℕ} (u : Fin m → ZMod 2) :
    hammingNorm u = ∑ i : Fin m, (u i).val := by
  simp only [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_cases (u i) with h | h <;> rw [h]
  · rw [ZMod.val_zero]; simp
  · rw [ZMod.val_one]; simp

private theorem runCount_cast {n m : ℕ} (h : n = m) (x : Fin n → ZMod 2) :
    runCount x = runCount (x ∘ Fin.cast h.symm) := by
  subst h
  rfl

private abbrev DelBallVertex (n : ℕ) :=
  {y : Fin (n - 1) → ZMod 2 // hammingNorm y = n / 2 ∨ hammingNorm y = n / 2 - 1}

private def delHypergraph (n : ℕ) : Hypergraph (DelBallVertex n) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ x ∈ balancedWords n, e = {y : DelBallVertex n | y.1 ∈ ballD x}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private theorem delHypergraph_hasNonemptyEdges {n : ℕ} (hn : 1 ≤ n) :
    (delHypergraph n).HasNonemptyEdges := by
  rintro e ⟨x, hx, rfl⟩
  have hbx := mem_balancedWords.mp hx
  let d0 : Fin n := ⟨0, hn⟩
  have hwt : hammingNorm (TauCeti.deleteAt x d0) = n / 2 ∨
      hammingNorm (TauCeti.deleteAt x d0) = n / 2 - 1 := by
    have hsum : (∑ i : Fin (n - 1), (TauCeti.deleteAt x d0 i).val) + (x d0).val =
        ∑ i : Fin n, (x i).val := by
      simpa [TauCeti.deleteAt_apply] using Fin.sum_univ_deleteIdx (fun i ↦ (x i).val) d0
    simp only [hammingNorm_eq_sum_val] at hbx ⊢
    have h0lt : (x d0).val < 2 := ZMod.val_lt _
    omega
  exact ⟨⟨TauCeti.deleteAt x d0, hwt⟩, mem_ballD.mpr ⟨d0, rfl⟩⟩

/-- Genuine-carrier counterexample to the literal $n = 2$ case of Theorem `deletion1`
(`main.tex:437-444`): at $n = 2$, $n - 2 = 0$ makes the denominator zero while
$A^{\mathrm{D}}(2) = 1$. -/
theorem deletion1_counterexample_two :
    Even 2 ∧ maxBalancedReconSize 2 1 .D = 1 ∧ (2 : ℕ) - 2 = 0 := by
  refine ⟨⟨1, rfl⟩, le_antisymm ?_ (one_le_maxBalancedReconSize 2 le_rfl .D), rfl⟩
  obtain ⟨C, hC, hCcard⟩ := exists_isBalancedReconstructionCode_card_eq (n := 2) le_rfl .D
  rw [← hCcard, Finset.card_le_one]
  rw [isBalancedReconstructionCode_iff le_rfl] at hC
  intro x hx y hy
  by_contra hxy
  have hbx := mem_balancedWords.mp (hC.1 hx)
  have hby := mem_balancedWords.mp (hC.1 hy)
  have hdisj := hC.2 x hx y hy hxy
  simp only [EditChannel.ballInterCard_D, Nat.lt_one_iff, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, mem_inter, mem_ballD] at hdisj
  have hx_cases : (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = 1) := by
    simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_two] at hbx
    rcases zmod2_cases (x 0) with h0 | h0 <;> rcases zmod2_cases (x 1) with h1 | h1 <;> simp_all
  have hy_cases : (y 0 = 1 ∧ y 1 = 0) ∨ (y 0 = 0 ∧ y 1 = 1) := by
    simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_two] at hby
    rcases zmod2_cases (y 0) with h0 | h0 <;> rcases zmod2_cases (y 1) with h1 | h1 <;> simp_all
  rcases hx_cases with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ <;>
    rcases hy_cases with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
  · exact hxy (by ext i; fin_cases i <;> simp [hx0, hx1, hy0, hy1])
  · refine hdisj (TauCeti.deleteAt x 0) ⟨⟨0, rfl⟩, ⟨1, ?_⟩⟩
    ext i; fin_cases i
    rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, Fin.deleteIdx_succ, Fin.deleteIdx_succ,
      Fin.succAbove_of_castSucc_lt _ _ (by decide), Fin.succAbove_of_le_castSucc _ _ (by decide)]
    simp [hx1, hy0]
  · refine hdisj (TauCeti.deleteAt x 1) ⟨⟨1, rfl⟩, ⟨0, ?_⟩⟩
    ext i; fin_cases i
    rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, Fin.deleteIdx_succ, Fin.deleteIdx_succ,
      Fin.succAbove_of_le_castSucc _ _ (by decide), Fin.succAbove_of_castSucc_lt _ _ (by decide)]
    simp [hx0, hy1]
  · exact hxy (by ext i; fin_cases i <;> simp [hx0, hx1, hy0, hy1])

/-- **Theorem `deletion1` (repaired, `main.tex:437-444`)**: For all even $n \ge 4$,
$A^{\mathrm{D}}(n) \le \frac{2(\binom{n}{n/2} - 2)}{n - 2}$ and
$\rho_b(n, 1; B^{\mathrm{D}}) \ge \frac{3}{2}\log_2 n - 2$ (source writes $N$ for $1$ in
$\rho_b(n, N; B^{\mathrm{D}})$ at `main.tex:443,497`). -/
theorem deletion1_repaired (n : ℕ) (heven : Even n) (hn : 4 ≤ n) :
    (maxBalancedReconSize n 1 .D : ℝ) ≤
      2 * ((n.choose (n / 2) : ℝ) - 2) / ((n : ℝ) - 2) ∧
    3 / 2 * Real.logb 2 (n : ℝ) - 2 ≤ optBalancedRedundancy n 1 .D := by
  classical
  have hne := delHypergraph_hasNonemptyEdges (by omega : 1 ≤ n)
  -- Step 1: `maxBalancedReconSize n 1 .D ≤ matchingNumber (delHypergraph n)`
  have hsize_le_match : maxBalancedReconSize n 1 .D ≤ matchingNumber (delHypergraph n) := by
    obtain ⟨C, hC, hCcard⟩ := exists_isBalancedReconstructionCode_card_eq le_rfl .D
    rw [isBalancedReconstructionCode_iff le_rfl] at hC
    rw [← hCcard]
    let edgeOf : (Fin n → ZMod 2) → Set (DelBallVertex n) := fun x ↦ {y | y.1 ∈ ballD x}
    have hinj : Set.InjOn edgeOf (C : Set (Fin n → ZMod 2)) := by
      intro x hx y hy heq
      by_contra hxy
      obtain ⟨v, hv⟩ := hne (edgeOf x) ⟨x, hC.1 hx, rfl⟩
      have hv' : v ∈ edgeOf y := heq ▸ hv
      have hcov := hC.2 x hx y hy hxy
      simp only [EditChannel.ballInterCard_D, Nat.lt_one_iff, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem, mem_inter] at hcov
      exact hcov v.1 ⟨hv, hv'⟩
    calc C.card = (C.image edgeOf).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ matchingNumber (delHypergraph n) := by
        refine card_le_matchingNumber ?_ ?_
        · intro e he
          simp only [mem_image] at he
          obtain ⟨x, hx, rfl⟩ := he
          rw [mem_hyperedgeFinset_iff]
          exact ⟨x, hC.1 hx, rfl⟩
        · intro e₁ he₁ e₂ he₂ hne_e
          simp only [Finset.coe_image, Set.mem_image] at he₁ he₂
          obtain ⟨x₁, hx₁, rfl⟩ := he₁
          obtain ⟨x₂, hx₂, rfl⟩ := he₂
          have hxne : x₁ ≠ x₂ := fun h ↦ hne_e (congrArg edgeOf h)
          rw [Set.disjoint_left]
          intro v hv1 hv2
          have hcov := hC.2 x₁ hx₁ x₂ hx₂ hxne
          simp only [EditChannel.ballInterCard_D, Nat.lt_one_iff, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem, mem_inter] at hcov
          exact hcov v.1 ⟨hv1, hv2⟩
  -- Step 2: Fractional cover weight `w y = 1 / runCount y.1`
  let w : DelBallVertex n → ℝ := fun y ↦ 1 / (runCount y.1 : ℝ)
  have hw_feas : LinearProgramming.IsIneqPrimalFeasible
      (incidenceMatrix (delHypergraph n)) (fun _ ↦ 1) w := by
    refine ⟨fun e ↦ ?_, fun y ↦ by dsimp [w]; positivity⟩
    rw [incidence_mulVec_eq]
    obtain ⟨x, hx, heq⟩ := mem_hyperedgeFinset_iff.mp e.2
    have hrx_pos : (0 : ℝ) < (runCount x : ℝ) :=
      Nat.cast_pos.mpr (one_le_runCount (by omega) x)
    have hterm : ∀ y ∈ (Set.toFinite (e : Set (DelBallVertex n))).toFinset,
        1 / (runCount x : ℝ) ≤ w y := by
      intro y hy
      rw [Set.Finite.mem_toFinset, heq] at hy
      obtain ⟨d, hd⟩ := mem_ballD.mp hy
      have hry1 : 1 ≤ runCount y.1 := one_le_runCount (by omega) y.1
      have hry2 : runCount y.1 ≤ runCount x := hd ▸ runCount_deleteAt_le x d
      dsimp [w]
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hry1) (Nat.cast_le.mpr hry2)
    have hcard_e : ((Set.toFinite (e : Set (DelBallVertex n))).toFinset).card = runCount x := by
      rw [← card_ballD_eq_runCount (by omega) x]
      refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
      · intro y hy; rw [Set.Finite.mem_toFinset, heq] at hy; exact hy
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro z hz
        have hz_wt : hammingNorm z = n / 2 ∨ hammingNorm z = n / 2 - 1 := by
          obtain ⟨d, rfl⟩ := mem_ballD.mp hz
          have hsum : (∑ i : Fin (n - 1), (TauCeti.deleteAt x d i).val) + (x d).val =
              ∑ i : Fin n, (x i).val := by
            simpa [TauCeti.deleteAt_apply] using Fin.sum_univ_deleteIdx (fun i ↦ (x i).val) d
          have hbx := mem_balancedWords.mp hx
          simp only [hammingNorm_eq_sum_val] at hbx ⊢
          have hdlt : (x d).val < 2 := ZMod.val_lt _
          omega
        refine ⟨⟨z, hz_wt⟩, ?_, rfl⟩
        rw [Set.Finite.mem_toFinset, heq]; exact hz
    calc (1 : ℝ) = (runCount x : ℝ) * (1 / (runCount x : ℝ)) := by field_simp
      _ = ∑ _y ∈ (Set.toFinite (e : Set (DelBallVertex n))).toFinset, 1 / (runCount x : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_e]
      _ ≤ ∑ y ∈ (Set.toFinite (e : Set (DelBallVertex n))).toFinset, w y := Finset.sum_le_sum hterm
  -- Step 3: Evaluate `∑ y, w y` via `card_delBallAmbient_runCount_eq` and `estimate_sum_ineq`
  obtain ⟨k, rfl⟩ := heven
  have hk : 2 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  have h2k : k + k = 2 * k := by omega
  have hruns_range : ∀ y : DelBallVertex (k + k), runCount y.1 ∈ Finset.Icc 2 (k + k - 1) := by
    intro y
    rw [Finset.mem_Icc]
    refine ⟨?_, runCount_le_length y.1⟩
    by_contra hlt
    have hr1 : runCount y.1 = 1 := by
      have := one_le_runCount (by omega : 1 ≤ k + k - 1) y.1; omega
    obtain ⟨m, hm⟩ : ∃ m, k + k - 1 = m + 1 := ⟨k + k - 2, by omega⟩
    have hconst : ∀ j : Fin (k + k - 1), y.1 j = y.1 ⟨0, by omega⟩ := by
      intro j
      obtain ⟨j', rfl⟩ : ∃ j' : Fin (m + 1), j = Fin.cast hm.symm j' :=
        ⟨Fin.cast hm j, by ext; simp⟩
      induction j' using Fin.induction with
      | zero => rfl
      | succ r ih =>
        have hstep : y.1 (Fin.cast hm.symm r.castSucc) = y.1 (Fin.cast hm.symm r.succ) := by
          by_contra hne_bit
          have hmem : r ∈ Finset.univ.filter (fun r : Fin m ↦
              (y.1 ∘ Fin.cast hm.symm) r.castSucc ≠ (y.1 ∘ Fin.cast hm.symm) r.succ) := by
            simp [hne_bit]
          have hcard := Finset.card_pos.mpr ⟨r, hmem⟩
          have hr_eq : runCount y.1 = runCount (y.1 ∘ Fin.cast hm.symm) := runCount_cast hm y.1
          rw [hr_eq, runCount_succ] at hr1
          omega
        exact hstep.symm.trans ih
    have hwt_const : hammingNorm y.1 = 0 ∨ hammingNorm y.1 = k + k - 1 := by
      rcases zmod2_cases (y.1 ⟨0, by omega⟩) with hb | hb
      · left; simp only [hammingNorm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; rw [hconst j, hb]; simp
      · right; simp only [hammingNorm]
        have huniv : (Finset.univ.filter fun j : Fin (k + k - 1) ↦ y.1 j ≠ 0) = Finset.univ := by
          ext j; simp [hconst j, hb]
        rw [huniv, Finset.card_univ, Fintype.card_fin]
    rcases y.2 with hy | hy <;> omega
  have hsum_w : ∑ y : DelBallVertex (k + k), w y =
      ∑ i ∈ Finset.Icc 2 (k + k - 1),
        (2 * ((k - 1).choose ((i + 1) / 2 - 1) * (k - 2).choose (i / 2 - 1) +
          (k - 1).choose (i / 2 - 1) * (k - 2).choose ((i + 1) / 2 - 1)) : ℝ) / (i : ℝ) := by
    have hfiber : ∑ y : DelBallVertex (k + k), w y =
        ∑ i ∈ Finset.Icc 2 (k + k - 1),
          ∑ y ∈ Finset.univ.filter (fun y : DelBallVertex (k + k) ↦ runCount y.1 = i), w y := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext y
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨fun _ ↦ ⟨runCount y.1, hruns_range y, rfl⟩, fun _ ↦ trivial⟩
      · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro y h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
    rw [hfiber]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hconst_sum : ∑ y ∈ Finset.univ.filter (fun y : DelBallVertex (k + k) ↦ runCount y.1 = i),
        w y = (((Finset.univ.filter (fun y : DelBallVertex (k + k) ↦
          runCount y.1 = i)).card : ℕ) : ℝ) / (i : ℝ) := by
      have hterm : ∀ y ∈ Finset.univ.filter (fun y : DelBallVertex (k + k) ↦ runCount y.1 = i),
          w y = 1 / (i : ℝ) := by
        intro y hy; simp only [mem_filter, mem_univ, true_and] at hy; simp [w, hy]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hconst_sum]
    have hcard_fiber :
        (Finset.univ.filter (fun y : DelBallVertex (k + k) ↦ runCount y.1 = i)).card =
        (Finset.univ.filter fun x : Fin (k + k - 1) → ZMod 2 ↦
          (hammingNorm x = (k + k) / 2 ∨ hammingNorm x = (k + k) / 2 - 1) ∧
            runCount x = i).card := by
      refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
      · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact ⟨y.2, hy⟩
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
        exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩
    rw [hcard_fiber, card_delBallAmbient_runCount_eq (k + k) i ⟨k, rfl⟩ (by omega)
      (Finset.mem_Icc.mp hi).1, hdiv]
    push_cast; rfl
  -- Algebraic identity `(k - 1) * (choose_sum) = (2k - i) * a_i`
  have hbinom_id : ∀ i ∈ Finset.Icc 2 (k + k - 1),
      (2 * ((k - 1).choose ((i + 1) / 2 - 1) * (k - 2).choose (i / 2 - 1) +
        (k - 1).choose (i / 2 - 1) * (k - 2).choose ((i + 1) / 2 - 1)) : ℝ) / (i : ℝ) =
      (4 / (((k + k : ℕ) : ℝ) - 2)) *
        ((((k + k) / 2 - 1).choose ((i + 1) / 2 - 1) *
          ((k + k) / 2 - 1).choose (i / 2 - 1) : ℕ) : ℝ) *
        ((((k + k : ℕ) : ℝ) - (i : ℝ)) / (i : ℝ)) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    rw [hdiv]
    set p := (i + 1) / 2 - 1
    set q := i / 2 - 1
    have hp : p ≤ k - 1 := by omega
    have hq : q ≤ k - 1 := by omega
    have hchoose_mul : ∀ m j : ℕ, 1 ≤ m →
        m * (m - 1).choose j = (m - j) * m.choose j := by
      intro m j hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have h1 := Nat.choose_mul_succ_eq m' j
      simp only [Nat.add_sub_cancel]
      rw [mul_comm, h1, mul_comm]
    have hid_nat : (k - 1) * ((k - 1).choose p * (k - 2).choose q +
        (k - 1).choose q * (k - 2).choose p) =
        (k + k - i) * ((k - 1).choose p * (k - 1).choose q) := by
      have hk2 : k - 1 - 1 = k - 2 := by omega
      have h1 := hchoose_mul (k - 1) q (by omega)
      have h2 := hchoose_mul (k - 1) p (by omega)
      rw [hk2] at h1 h2
      have hsub_eq : (k - 1 - q) + (k - 1 - p) = k + k - i := by omega
      calc (k - 1) * ((k - 1).choose p * (k - 2).choose q +
            (k - 1).choose q * (k - 2).choose p)
          = (k - 1).choose p * ((k - 1) * (k - 2).choose q) +
            (k - 1).choose q * ((k - 1) * (k - 2).choose p) := by ring
        _ = (k - 1).choose p * ((k - 1 - q) * (k - 1).choose q) +
            (k - 1).choose q * ((k - 1 - p) * (k - 1).choose p) := by rw [h1, h2]
        _ = ((k - 1 - q) + (k - 1 - p)) * ((k - 1).choose p * (k - 1).choose q) := by ring
        _ = (k + k - i) * ((k - 1).choose p * (k - 1).choose q) := by rw [hsub_eq]
    have hid_real : ((k - 1 : ℕ) : ℝ) * (((k - 1).choose p * (k - 2).choose q +
        (k - 1).choose q * (k - 2).choose p : ℕ) : ℝ) =
        ((k + k - i : ℕ) : ℝ) * (((k - 1).choose p * (k - 1).choose q : ℕ) : ℝ) := by
      exact_mod_cast hid_nat
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hki_cast : ((k + k - i : ℕ) : ℝ) = ((k + k : ℕ) : ℝ) - (i : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hk1_cast, hki_cast] at hid_real
    have hipos : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2k_eq : (k : ℝ) + (k : ℝ) - 2 = 2 * ((k : ℝ) - 1) := by ring
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    push_cast at hid_real ⊢
    rw [h2k_eq]
    field_simp
    linarith
  -- Step 4: Total balanced count `2 * ∑_{i=2}^{n-1} a_i = choose n (n/2) - 2`
  have hsum_bal : 2 * ∑ i ∈ Finset.Icc 2 (k + k - 1),
      (((k + k) / 2 - 1).choose ((i + 1) / 2 - 1) *
        ((k + k) / 2 - 1).choose (i / 2 - 1) : ℕ) = (k + k).choose ((k + k) / 2) - 2 := by
    have hruns_bal : ∀ x ∈ balancedWords (k + k), runCount x ∈ Finset.Icc 2 (k + k) := by
      intro x hx
      rw [Finset.mem_Icc]
      refine ⟨?_, runCount_le_length x⟩
      by_contra hlt
      have hr1 : runCount x = 1 := by
        have := one_le_runCount (by omega : 1 ≤ k + k) x; omega
      obtain ⟨m, hm⟩ : ∃ m, k + k = m + 1 := ⟨k + k - 1, by omega⟩
      have hconst : ∀ j : Fin (k + k), x j = x ⟨0, by omega⟩ := by
        intro j
        obtain ⟨j', rfl⟩ : ∃ j' : Fin (m + 1), j = Fin.cast hm.symm j' :=
          ⟨Fin.cast hm j, by ext; simp⟩
        induction j' using Fin.induction with
        | zero => rfl
        | succ r ih =>
          have hstep : x (Fin.cast hm.symm r.castSucc) = x (Fin.cast hm.symm r.succ) := by
            by_contra hne_bit
            have hmem : r ∈ Finset.univ.filter (fun r : Fin m ↦
                (x ∘ Fin.cast hm.symm) r.castSucc ≠ (x ∘ Fin.cast hm.symm) r.succ) := by
              simp [hne_bit]
            have hcard := Finset.card_pos.mpr ⟨r, hmem⟩
            have hr_eq : runCount x = runCount (x ∘ Fin.cast hm.symm) := runCount_cast hm x
            rw [hr_eq, runCount_succ] at hr1
            omega
          exact hstep.symm.trans ih
      have hbx := mem_balancedWords.mp hx
      rcases zmod2_cases (x ⟨0, by omega⟩) with hb | hb
      · have hz : hammingNorm x = 0 := by
          simp only [hammingNorm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _; rw [hconst j, hb]; simp
        omega
      · have ho : hammingNorm x = k + k := by
          simp only [hammingNorm]
          have huniv : (Finset.univ.filter fun j : Fin (k + k) ↦ x j ≠ 0) = Finset.univ := by
            ext j; simp [hconst j, hb]
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        omega
    have hpart_bal : (balancedWords (k + k)).card =
        ∑ i ∈ Finset.Icc 2 (k + k),
          ((balancedWords (k + k)).filter fun x ↦ runCount x = i).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp only [mem_biUnion, mem_filter]
        exact ⟨fun hx ↦ ⟨runCount x, hruns_bal x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro x h1 h2
        simp only [mem_filter] at h1 h2; omega
    have hsplit_top : Finset.Icc 2 (k + k) = insert (k + k) (Finset.Icc 2 (k + k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + k ∉ Finset.Icc 2 (k + k - 1) := by simp; omega
    rw [card_balancedWords, hsplit_top, Finset.sum_insert hnotmem] at hpart_bal
    have htop : ((balancedWords (k + k)).filter fun x ↦ runCount x = k + k).card = 2 := by
      rw [card_balancedWords_runCount_eq (k + k) (k + k) ⟨k, rfl⟩ (by omega) (by omega),
        hdiv, show (k + k + 1) / 2 - 1 = k - 1 by omega, Nat.choose_self]
    rw [htop] at hpart_bal
    have hsum_eq : ∑ i ∈ Finset.Icc 2 (k + k - 1),
        ((balancedWords (k + k)).filter fun x ↦ runCount x = i).card =
        2 * ∑ i ∈ Finset.Icc 2 (k + k - 1),
          (((k + k) / 2 - 1).choose ((i + 1) / 2 - 1) *
            ((k + k) / 2 - 1).choose (i / 2 - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact card_balancedWords_runCount_eq (k + k) i ⟨k, rfl⟩ (by omega)
        (Finset.mem_Icc.mp hi).1
    rw [hsum_eq] at hpart_bal
    omega
  -- Combine Steps 1–4 for the first bound
  have hupper : (maxBalancedReconSize (k + k) 1 .D : ℝ) ≤
      2 * (((k + k).choose ((k + k) / 2) : ℝ) - 2) / (((k + k : ℕ) : ℝ) - 2) := by
    obtain ⟨h1, h2, _⟩ := fractional_duality hne
    have hle1 : (maxBalancedReconSize (k + k) 1 .D : ℝ) ≤
        fractionalTransversalNumber (delHypergraph (k + k)) := by
      calc (maxBalancedReconSize (k + k) 1 .D : ℝ)
          ≤ (matchingNumber (delHypergraph (k + k)) : ℝ) := Nat.cast_le.mpr hsize_le_match
        _ ≤ fractionalMatchingNumber (delHypergraph (k + k)) := h1
        _ = fractionalTransversalNumber (delHypergraph (k + k)) := h2
    have hle2 := le_trans hle1 (fractionalTransversalNumber_le_of_feasible hw_feas)
    rw [hsum_w, Finset.sum_congr rfl hbinom_id] at hle2
    simp_rw [mul_assoc] at hle2
    rw [← Finset.mul_sum] at hle2
    have hden_nonneg : (0 : ℝ) ≤ ((k + k : ℕ) : ℝ) - 2 := by
      have : (4 : ℝ) ≤ ((k + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k + k)
      linarith
    have hpos4 : (0 : ℝ) ≤ 4 / (((k + k : ℕ) : ℝ) - 2) :=
      div_nonneg (by norm_num) hden_nonneg
    have hest := mul_le_mul_of_nonneg_left (estimate_sum_ineq (k + k) ⟨k, rfl⟩ (by omega)) hpos4
    have hsum_bal_R : 2 * ∑ i ∈ Finset.Icc 2 (k + k - 1),
        ((((k + k) / 2 - 1).choose ((i + 1) / 2 - 1) *
          ((k + k) / 2 - 1).choose (i / 2 - 1) : ℕ) : ℝ) =
        ((k + k).choose ((k + k) / 2) : ℝ) - 2 := by
      have hcast : ((2 * ∑ i ∈ Finset.Icc 2 (k + k - 1),
          (((k + k) / 2 - 1).choose ((i + 1) / 2 - 1) *
            ((k + k) / 2 - 1).choose (i / 2 - 1)) : ℕ) : ℝ) =
          (((k + k).choose ((k + k) / 2) - 2 : ℕ) : ℝ) := by exact_mod_cast hsum_bal
      have h2le : 2 ≤ (k + k).choose ((k + k) / 2) := by
        rw [hdiv, h2k, ← Nat.centralBinom_eq_two_mul_choose]
        exact Nat.two_le_centralBinom k (by omega)
      rw [Nat.cast_sub h2le] at hcast
      push_cast at hcast ⊢
      exact hcast
    refine le_trans (le_trans hle2 hest) (le_of_eq ?_)
    have hden : (((k + k : ℕ) : ℝ) - 2) ≠ 0 := by
      have : (4 : ℝ) ≤ ((k + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k + k)
      linarith
    calc (4 / (((k + k : ℕ) : ℝ) - 2)) * ∑ i ∈ Finset.Icc 2 (k + k - 1),
          ((((k + k) / 2 - 1).choose ((i + 1) / 2 - 1) *
            ((k + k) / 2 - 1).choose (i / 2 - 1) : ℕ) : ℝ)
        = (2 / (((k + k : ℕ) : ℝ) - 2)) * (2 * ∑ i ∈ Finset.Icc 2 (k + k - 1),
            ((((k + k) / 2 - 1).choose ((i + 1) / 2 - 1) *
              ((k + k) / 2 - 1).choose (i / 2 - 1) : ℕ) : ℝ)) := by ring
      _ = (2 / (((k + k : ℕ) : ℝ) - 2)) * (((k + k).choose ((k + k) / 2) : ℝ) - 2) := by
        rw [hsum_bal_R]
      _ = 2 * (((k + k).choose ((k + k) / 2) : ℝ) - 2) / (((k + k : ℕ) : ℝ) - 2) := by ring
  refine ⟨hupper, ?_⟩
  -- Step 5: Asymptotic lower bound on `optBalancedRedundancy (k + k) 1 .D`
  set N : ℝ := ((k + k : ℕ) : ℝ)
  have hN4 : (4 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by omega : 4 ≤ k + k)
  have hNpos : (0 : ℝ) < N := by linarith
  have hMpos : (0 : ℝ) < (maxBalancedReconSize (k + k) 1 .D : ℝ) :=
    Nat.cast_pos.mpr (one_le_maxBalancedReconSize (k + k) le_rfl .D)
  have hchoose_ub : ((k + k).choose ((k + k) / 2) : ℝ) * √N ≤ (2 : ℝ) ^ (k + k) := by
    have htc := Nat.choose_middle_mul_sqrt_le_two_pow (k + k)
    have hsq : √N ≤ √(N + 1) := Real.sqrt_le_sqrt (by linarith)
    nlinarith [show (0 : ℝ) ≤ ((k + k).choose ((k + k) / 2) : ℝ) by positivity]
  have hM_ub : (maxBalancedReconSize (k + k) 1 .D : ℝ) ≤
      (2 : ℝ) ^ (k + k + 2) / (N * √N) := by
    have hden_le : 2 / (N - 2) ≤ 4 / N := by
      rw [div_le_div_iff₀ (by linarith) hNpos]
      linarith
    have hch_nonneg : (0 : ℝ) ≤ ((k + k).choose ((k + k) / 2) : ℝ) := Nat.cast_nonneg _
    have hsq_pos : (0 : ℝ) < √N := Real.sqrt_pos.mpr hNpos
    have h1 : 2 * (((k + k).choose ((k + k) / 2) : ℝ) - 2) / (N - 2) ≤
        (4 / N) * ((k + k).choose ((k + k) / 2) : ℝ) := by
      have : 2 * (((k + k).choose ((k + k) / 2) : ℝ) - 2) / (N - 2) =
          (2 / (N - 2)) * (((k + k).choose ((k + k) / 2) : ℝ) - 2) := by ring
      have hpos2 : (0 : ℝ) ≤ 2 / (N - 2) := div_nonneg (by norm_num) (by linarith)
      rw [this]
      nlinarith
    refine le_trans (le_trans hupper h1) ?_
    rw [le_div_iff₀ (mul_pos hNpos hsq_pos)]
    calc (4 / N) * ((k + k).choose ((k + k) / 2) : ℝ) * (N * √N)
        = 4 * (((k + k).choose ((k + k) / 2) : ℝ) * √N) := by field_simp
      _ ≤ 4 * (2 : ℝ) ^ (k + k) := by linarith
      _ = (2 : ℝ) ^ (k + k + 2) := by rw [pow_add]; ring
  have hlog_ub : Real.logb 2 (maxBalancedReconSize (k + k) 1 .D : ℝ) ≤
      ((k + k : ℕ) : ℝ) + 2 - 3 / 2 * Real.logb 2 N := by
    have hpos_rhs : (0 : ℝ) < (2 : ℝ) ^ (k + k + 2) / (N * √N) := by positivity
    have hmono := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hMpos hpos_rhs).mpr hM_ub
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      Real.logb_mul hNpos.ne' (Real.sqrt_pos.mpr hNpos).ne',
      Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hNpos] at hmono
    push_cast at hmono ⊢
    linarith
  rw [optBalancedRedundancy_def]
  linarith

/-! ### 2. BVT lower bound and asymptotic redundancy -/

private theorem deleteAt_insertAt_of_le {n : ℕ} {A : Type*} (x : Fin (n + 1) → A)
    (d₁ d₂ : Fin (n + 1)) (h : d₁.val ≤ d₂.val) (b : A) :
    TauCeti.deleteAt (insertAt x d₁.castSucc b) d₂.succ =
      insertAt (TauCeti.deleteAt x d₂) d₁ b := by
  ext j
  refine Fin.succAboveCases (i := d₁) ?_ ?_ j
  · rw [TauCeti.deleteAt_apply, insertAt_apply_self]
    have hidx : d₂.succ.deleteIdx d₁ = d₁.castSucc := by
      ext; rw [Fin.deleteIdx_of_lt (by simp only [Fin.val_succ]; omega)]; rfl
    rw [hidx, insertAt_apply_self]
  · intro j'
    rw [TauCeti.deleteAt_apply, insertAt_apply_succAbove, TauCeti.deleteAt_apply]
    have hidx : d₂.succ.deleteIdx (d₁.succAbove j') =
        d₁.castSucc.succAbove (d₂.deleteIdx j') := by
      ext
      by_cases hj1 : j'.val < d₁.val
      · have hsa : d₁.succAbove j' = j'.castSucc :=
          Fin.succAbove_of_castSucc_lt d₁ j' (Fin.lt_def.mpr hj1)
        have h1 : (d₂.deleteIdx j').val = j'.val := Fin.deleteIdx_of_lt (by omega)
        have h2 : (d₂.succ.deleteIdx (d₁.succAbove j')).val = j'.val := by
          rw [hsa]
          exact Fin.deleteIdx_of_lt (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
        have hca : d₁.castSucc.succAbove (d₂.deleteIdx j') = (d₂.deleteIdx j').castSucc :=
          Fin.succAbove_of_castSucc_lt d₁.castSucc _
            (Fin.lt_def.mpr (by simp only [Fin.val_castSucc, h1]; omega))
        rw [h2, hca, Fin.val_castSucc, h1]
      · have hsa : d₁.succAbove j' = j'.succ :=
          Fin.succAbove_of_le_castSucc d₁ j'
            (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))
        have hca : d₁.castSucc.succAbove (d₂.deleteIdx j') = (d₂.deleteIdx j').succ := by
          refine Fin.succAbove_of_le_castSucc d₁.castSucc _ (Fin.le_def.mpr ?_)
          simp only [Fin.val_castSucc]
          by_cases hjd : j'.val < d₂.val
          · rw [Fin.deleteIdx_of_lt (by omega)]; omega
          · rw [Fin.deleteIdx_of_ge (by omega)]; omega
        rw [hsa, hca, Fin.val_succ]
        by_cases hjd : j'.val < d₂.val
        · have h1 : (d₂.deleteIdx j').val = j'.val := Fin.deleteIdx_of_lt (by omega)
          have h2 : (d₂.succ.deleteIdx j'.succ).val = j'.succ.val :=
            Fin.deleteIdx_of_lt (by simp only [Fin.val_succ]; omega)
          rw [h1, h2, Fin.val_succ]
        · have h1 : (d₂.deleteIdx j').val = j'.val + 1 := Fin.deleteIdx_of_ge (by omega)
          have h2 : (d₂.succ.deleteIdx j'.succ).val = j'.succ.val + 1 :=
            Fin.deleteIdx_of_ge (by simp only [Fin.val_succ]; omega)
          rw [h1, h2, Fin.val_succ]
    rw [hidx, insertAt_apply_succAbove]

private theorem deleteAt_castSucc_insertAt_succ {n : ℕ} {A : Type*} (x : Fin (n + 1) → A)
    (d : Fin (n + 1)) (b : A) :
    TauCeti.deleteAt (insertAt x d.succ b) d.castSucc =
      insertAt (TauCeti.deleteAt x d) d b := by
  ext j
  refine Fin.succAboveCases (i := d) ?_ ?_ j
  · rw [TauCeti.deleteAt_apply, insertAt_apply_self]
    have hidx : d.castSucc.deleteIdx d = d.succ := by
      ext; rw [Fin.deleteIdx_of_ge (by simp only [Fin.val_castSucc]; omega)]; rfl
    rw [hidx, insertAt_apply_self]
  · intro j'
    rw [TauCeti.deleteAt_apply, insertAt_apply_succAbove, TauCeti.deleteAt_apply]
    have hidx : d.castSucc.deleteIdx (d.succAbove j') =
        d.succ.succAbove (d.deleteIdx j') := by
      ext
      by_cases hj : j'.val < d.val
      · have hsa : d.succAbove j' = j'.castSucc :=
          Fin.succAbove_of_castSucc_lt d j' (Fin.lt_def.mpr hj)
        have h1 : (d.deleteIdx j').val = j'.val := Fin.deleteIdx_of_lt hj
        have h2 : (d.castSucc.deleteIdx (d.succAbove j')).val = j'.val := by
          rw [hsa]
          exact Fin.deleteIdx_of_lt (by simp only [Fin.val_castSucc]; omega)
        have hca : d.succ.succAbove (d.deleteIdx j') = (d.deleteIdx j').castSucc :=
          Fin.succAbove_of_castSucc_lt d.succ _
            (Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ, h1]; omega))
        rw [h2, hca, Fin.val_castSucc, h1]
      · have hsa : d.succAbove j' = j'.succ :=
          Fin.succAbove_of_le_castSucc d j'
            (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))
        have h1 : (d.deleteIdx j').val = j'.val + 1 := Fin.deleteIdx_of_ge (by omega)
        have h2 : (d.castSucc.deleteIdx (d.succAbove j')).val = j'.val + 2 := by
          rw [hsa]
          exact Fin.deleteIdx_of_ge (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
        have hca : d.succ.succAbove (d.deleteIdx j') = (d.deleteIdx j').succ :=
          Fin.succAbove_of_le_castSucc d.succ _
            (Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ, h1]; omega))
        rw [h2, hca, Fin.val_succ, h1]
    rw [hidx, insertAt_apply_succAbove]

private theorem deleteAt_deleteAt_comm {n : ℕ} {A : Type*} (w : Fin (n + 1) → A)
    (d₁ d₂ : Fin n) (h : d₁.val ≤ d₂.val) :
    TauCeti.deleteAt (TauCeti.deleteAt w d₁.castSucc) d₂ =
      TauCeti.deleteAt (TauCeti.deleteAt w d₂.succ) d₁ := by
  ext j; simp only [TauCeti.deleteAt_apply]; congr 1; ext
  by_cases hj1 : j.val < d₁.val
  · have hL1 : (d₂.deleteIdx j).val = j.val := Fin.deleteIdx_of_lt (by omega)
    have hR1 : (d₁.deleteIdx j).val = j.val := Fin.deleteIdx_of_lt (by omega)
    have hL2 : (d₁.castSucc.deleteIdx (d₂.deleteIdx j)).val = (d₂.deleteIdx j).val :=
      Fin.deleteIdx_of_lt (by simp only [Fin.val_castSucc, hL1]; omega)
    have hR2 : (d₂.succ.deleteIdx (d₁.deleteIdx j)).val = (d₁.deleteIdx j).val :=
      Fin.deleteIdx_of_lt (by simp only [Fin.val_succ, hR1]; omega)
    rw [hL2, hR2, hL1, hR1]
  · by_cases hj2 : j.val < d₂.val
    · have hL1 : (d₂.deleteIdx j).val = j.val := Fin.deleteIdx_of_lt (by omega)
      have hR1 : (d₁.deleteIdx j).val = j.val + 1 := Fin.deleteIdx_of_ge (by omega)
      have hL2 : (d₁.castSucc.deleteIdx (d₂.deleteIdx j)).val = (d₂.deleteIdx j).val + 1 :=
        Fin.deleteIdx_of_ge (by simp only [Fin.val_castSucc, hL1]; omega)
      have hR2 : (d₂.succ.deleteIdx (d₁.deleteIdx j)).val = (d₁.deleteIdx j).val :=
        Fin.deleteIdx_of_lt (by simp only [Fin.val_succ, hR1]; omega)
      rw [hL2, hR2, hL1, hR1]
    · have hL1 : (d₂.deleteIdx j).val = j.val + 1 := Fin.deleteIdx_of_ge (by omega)
      have hR1 : (d₁.deleteIdx j).val = j.val + 1 := Fin.deleteIdx_of_ge (by omega)
      have hL2 : (d₁.castSucc.deleteIdx (d₂.deleteIdx j)).val = (d₂.deleteIdx j).val + 1 :=
        Fin.deleteIdx_of_ge (by simp only [Fin.val_castSucc, hL1]; omega)
      have hR2 : (d₂.succ.deleteIdx (d₁.deleteIdx j)).val = (d₁.deleteIdx j).val + 1 :=
        Fin.deleteIdx_of_ge (by simp only [Fin.val_succ, hR1]; omega)
      rw [hL2, hR2, hL1, hR1]

private theorem ballD_inter_eq_zero_iff_ballI_inter_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (x y : Fin n → ZMod 2) :
    (ballD x ∩ ballD y).card = 0 ↔ (ballI x ∩ ballI y).card = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_inter, mem_ballD,
    mem_ballI]
  constructor
  · intro hD w ⟨⟨i₁, b₁, hw1⟩, ⟨i₂, b₂, hw2⟩⟩
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · obtain ⟨d₁, rfl⟩ : ∃ d₁ : Fin (m + 1), i₁ = d₁.castSucc :=
        ⟨⟨i₁.val, by omega⟩, by ext; simp⟩
      obtain ⟨d₂, rfl⟩ : ∃ d₂ : Fin (m + 1), i₂ = d₂.succ :=
        ⟨⟨i₂.val - 1, by omega⟩, by ext; simp; omega⟩
      have hd12 : d₁.val ≤ d₂.val := Nat.le_of_lt_succ (Fin.lt_def.mp hlt)
      have hx : TauCeti.deleteAt w d₁.castSucc = x := by rw [← hw1, deleteAt_insertAt_self]
      have hy : TauCeti.deleteAt w d₂.succ = y := by rw [← hw2, deleteAt_insertAt_self]
      refine hD (TauCeti.deleteAt x d₂) ⟨⟨d₂, rfl⟩, ⟨d₁, ?_⟩⟩
      rw [← hx, ← hy, deleteAt_deleteAt_comm w d₁ d₂ hd12]
    · have hxy : x = y := by
        rw [← deleteAt_insertAt_self x i₁ b₁, hw1, ← hw2, deleteAt_insertAt_self]
      subst hxy
      exact hD (TauCeti.deleteAt x 0) ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
    · obtain ⟨d₂, rfl⟩ : ∃ d₂ : Fin (m + 1), i₂ = d₂.castSucc :=
        ⟨⟨i₂.val, by omega⟩, by ext; simp⟩
      obtain ⟨d₁, rfl⟩ : ∃ d₁ : Fin (m + 1), i₁ = d₁.succ :=
        ⟨⟨i₁.val - 1, by omega⟩, by ext; simp; omega⟩
      have hd21 : d₂.val ≤ d₁.val := Nat.le_of_lt_succ (Fin.lt_def.mp hgt)
      have hx : TauCeti.deleteAt w d₁.succ = x := by rw [← hw1, deleteAt_insertAt_self]
      have hy : TauCeti.deleteAt w d₂.castSucc = y := by rw [← hw2, deleteAt_insertAt_self]
      refine hD (TauCeti.deleteAt y d₁) ⟨⟨d₂, ?_⟩, ⟨d₁, rfl⟩⟩
      rw [← hx, ← hy, deleteAt_deleteAt_comm w d₂ d₁ hd21]
  · intro hI z ⟨⟨d₁, hz1⟩, ⟨d₂, hz2⟩⟩
    rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
    · have hd12 : d₁.val ≤ d₂.val := le_of_lt hlt
      let w := insertAt y d₁.castSucc (x d₁)
      have hx : TauCeti.deleteAt w d₂.succ = x := by
        rw [deleteAt_insertAt_of_le y d₁ d₂ hd12 (x d₁), hz2, ← hz1, insertAt_deleteAt_self]
      refine hI w ⟨⟨d₂.succ, w d₂.succ, ?_⟩, ⟨d₁.castSucc, x d₁, rfl⟩⟩
      rw [← hx, insertAt_deleteAt_self]
    · let w := insertAt x d₁.succ (y d₁)
      have hy : TauCeti.deleteAt w d₁.castSucc = y := by
        rw [deleteAt_castSucc_insertAt_succ x d₁ (y d₁), hz1, ← hz2, insertAt_deleteAt_self]
      refine hI w ⟨⟨d₁.succ, y d₁, rfl⟩, ⟨d₁.castSucc, w d₁.castSucc, ?_⟩⟩
      rw [← hy, insertAt_deleteAt_self]
    · have hd21 : d₂.val ≤ d₁.val := le_of_lt hgt
      let w := insertAt x d₂.castSucc (y d₂)
      have hy : TauCeti.deleteAt w d₁.succ = y := by
        rw [deleteAt_insertAt_of_le x d₂ d₁ hd21 (y d₂), hz1, ← hz2, insertAt_deleteAt_self]
      refine hI w ⟨⟨d₂.castSucc, y d₂, rfl⟩, ⟨d₁.succ, w d₁.succ, ?_⟩⟩
      rw [← hy, insertAt_deleteAt_self]

/-- **Remark `re1` (`main.tex:500-511`, first part)**: Every balanced Varshamov–Tenengolts code
$BVT_a(n)$ is a balanced $(n, 1; B^{\mathrm{D}})$-reconstruction code. -/
theorem bvtCode_isBalancedReconstructionCode_one (n : ℕ) (a : ZMod (n + 1)) :
    IsBalancedReconstructionCode n 1 .D (bvtCode n a) := by
  rw [isBalancedReconstructionCode_iff le_rfl]
  refine ⟨fun x hx ↦ (mem_bvtCode.mp hx).1, fun x hx y hy hxy ↦ ?_⟩
  simp only [EditChannel.ballInterCard_D, Nat.lt_one_iff, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, mem_inter, mem_ballD]
  rintro z ⟨⟨d₁, h1⟩, ⟨d₂, h2⟩⟩
  exact hxy (TauCeti.vtCode_single_deletion_unique
    (mem_vtCode_of_mem_bvtCode hx) (mem_vtCode_of_mem_bvtCode hy) (h1.trans h2.symm))

/-- **Remark `re1` (`main.tex:500-511`, pigeonhole bound)**: For every $n : \mathbb{N}$,
$A^{\mathrm{D}}(n) \ge \binom{n}{n/2} / (n + 1)$. -/
theorem pigeonhole_maxBalancedReconSize_D (n : ℕ) :
    (n.choose (n / 2) : ℝ) / ((n : ℝ) + 1) ≤ (maxBalancedReconSize n 1 .D : ℝ) := by
  have hpart : (balancedWords n).card = ∑ a : ZMod (n + 1), (bvtCode n a).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [mem_biUnion, mem_univ, true_and, mem_bvtCode]
      exact ⟨fun hx ↦ ⟨_, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxa hxb
      exact hab ((mem_bvtCode.mp hxa).2.symm.trans (mem_bvtCode.mp hxb).2)
  have hle_sum : ∑ a : ZMod (n + 1), (bvtCode n a).card ≤
      ∑ _a : ZMod (n + 1), maxBalancedReconSize n 1 .D :=
    Finset.sum_le_sum fun a _ ↦
      card_le_maxBalancedReconSize (bvtCode_isBalancedReconstructionCode_one n a)
  rw [card_balancedWords] at hpart
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hle_sum
  have hnat : n.choose (n / 2) ≤ (n + 1) * maxBalancedReconSize n 1 .D := by omega
  have hreal : (n.choose (n / 2) : ℝ) ≤ ((n : ℝ) + 1) * (maxBalancedReconSize n 1 .D : ℝ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rwa [div_le_iff₀ hpos, mul_comm]

/-- **Theorem `DI1` (`main.tex:517-520`, explicit bounds)**: For
$B_2 \in \{B^{\mathrm{D}}, B^{\mathrm{I}}, B^{\mathrm{DI}}\}$ and every even $n \ge 4$,
$\frac{3}{2}\log_2 n - 2 \le \rho_b(n, 1; B_2) \le \frac{3}{2}\log_2 n + 2$. -/
theorem redundancy_DI1_bounds {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {B : EditChannel} (hB : B ∈ ({.D, .I, .DI} : Finset EditChannel)) :
    3 / 2 * Real.logb 2 (n : ℝ) - 2 ≤ optBalancedRedundancy n 1 B ∧
      optBalancedRedundancy n 1 B ≤ 3 / 2 * Real.logb 2 (n : ℝ) + 2 := by
  have hsz : maxBalancedReconSize n 1 B = maxBalancedReconSize n 1 .D := by
    refine maxBalancedReconSize_congr le_rfl fun x _ y _ _ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl
    · exact Iff.rfl
    · simp only [EditChannel.ballInterCard_I, EditChannel.ballInterCard_D, Nat.lt_one_iff]
      exact (ballD_inter_eq_zero_iff_ballI_inter_eq_zero (by omega) x y).symm
    · simp only [EditChannel.ballInterCard_DI, EditChannel.ballInterCard_D, card_ballDI_inter,
        Nat.lt_one_iff, Nat.add_eq_zero_iff]
      have heq := ballD_inter_eq_zero_iff_ballI_inter_eq_zero (by omega) x y
      tauto
  have hcongr_D : optBalancedRedundancy n 1 B = optBalancedRedundancy n 1 .D := by
    rw [optBalancedRedundancy_def, optBalancedRedundancy_def, hsz]
  rw [hcongr_D]
  refine ⟨(deletion1_repaired n heven hn).2, ?_⟩
  have hNpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hNpos
  have hch_lb := two_pow_le_sqrt_mul_choose_middle heven (by omega)
  have hpig := pigeonhole_maxBalancedReconSize_D n
  have h2sq : √(2 * (n : ℝ)) = √2 * √(n : ℝ) := Real.sqrt_mul (by norm_num) _
  have h2le : √2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hM_lb : (2 : ℝ) ^ (n - 2) / ((n : ℝ) * √(n : ℝ)) ≤
      (maxBalancedReconSize n 1 .D : ℝ) := by
    have hch_nonneg : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) := Nat.cast_nonneg _
    have h1 : (2 : ℝ) ^ n ≤ 2 * √(n : ℝ) * (n.choose (n / 2) : ℝ) := by
      rw [h2sq] at hch_lb
      calc (2 : ℝ) ^ n ≤ √2 * √(n : ℝ) * (n.choose (n / 2) : ℝ) := hch_lb
        _ ≤ 2 * √(n : ℝ) * (n.choose (n / 2) : ℝ) := by gcongr
    have h2 : ((n : ℝ) + 1) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have h3 : (2 : ℝ) ^ (n - 2) / ((n : ℝ) * √(n : ℝ)) ≤
        (n.choose (n / 2) : ℝ) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (mul_pos hNpos hsq_pos) (by positivity)]
      have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 2) * 4 := by
        have hn_eq : n = n - 2 + 2 := by omega
        conv_lhs => rw [hn_eq, pow_add]; norm_num
      calc (2 : ℝ) ^ (n - 2) * ((n : ℝ) + 1)
          ≤ (2 : ℝ) ^ (n - 2) * (2 * (n : ℝ)) := by gcongr
        _ = 1 / 2 * ((2 : ℝ) ^ n * (n : ℝ)) := by rw [hpow]; ring
        _ ≤ 1 / 2 * ((2 * √(n : ℝ) * (n.choose (n / 2) : ℝ)) * (n : ℝ)) := by gcongr
        _ = (n.choose (n / 2) : ℝ) * ((n : ℝ) * √(n : ℝ)) := by ring
    exact le_trans h3 hpig
  have hpos_lhs : (0 : ℝ) < (2 : ℝ) ^ (n - 2) / ((n : ℝ) * √(n : ℝ)) := by positivity
  have hpos_rhs : (0 : ℝ) < (maxBalancedReconSize n 1 .D : ℝ) := lt_of_lt_of_le hpos_lhs hM_lb
  have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos_lhs hpos_rhs).mpr hM_lb
  rw [Real.logb_div (by positivity) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    Real.logb_mul hNpos.ne' hsq_pos.ne',
    Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hNpos,
    Nat.cast_sub (by omega)] at hlog
  push_cast at hlog
  rw [optBalancedRedundancy_def]
  linarith

/-- **Theorem `DI1` (`main.tex:517-520`, asymptotic form)**: For
$B_2 \in \{B^{\mathrm{D}}, B^{\mathrm{I}}, B^{\mathrm{DI}}\}$,
$\rho_b(2k, 1; B_2) = \frac{3}{2}\log_2(2k) + \Theta(1)$ as $k \to \infty$. -/
theorem redundancy_DI1_isBigO {B : EditChannel}
    (hB : B ∈ ({.D, .I, .DI} : Finset EditChannel)) :
    (fun k : ℕ ↦ optBalancedRedundancy (2 * k) 1 B - 3 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  rw [Filter.eventually_atTop]
  refine ⟨2, fun k hk ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := redundancy_DI1_bounds (n := 2 * k) ⟨k, two_mul k⟩ (by omega) hB
  rw [Real.norm_eq_abs, abs_le, norm_one, mul_one]
  exact ⟨by linarith, by linarith⟩

/-- Literal negation of the $n = 2$ inequality in Theorem `deletion1` (`main.tex:437-444`):
`(maxBalancedReconSize 2 1 .D : ℝ) = 1`, whereas the literal RHS evaluates to `0` in `ℝ`. -/
theorem deletion1_counterexample_two_false :
    ¬ ((maxBalancedReconSize 2 1 .D : ℝ) ≤
      2 * ((Nat.choose 2 (2 / 2) : ℝ) - 2) / ((2 : ℝ) - 2)) := by
  have hM : maxBalancedReconSize 2 1 .D = 1 := deletion1_counterexample_two.2.1
  rw [hM]
  norm_num

/-- **Remark `re1` (`main.tex:500-511`, ratio lower bound)**:
For every $k \ge 1$, $\frac{A^{\mathrm{D}}(2k)}{\binom{2k}{k} / (2k)} \ge \frac{2k}{2k + 1}$. -/
theorem re1_lower_ratio_ge {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ≤
      (maxBalancedReconSize (2 * k) 1 .D : ℝ) /
        (((2 * k).choose k : ℝ) / ((2 * k : ℕ) : ℝ)) := by
  have hpig := pigeonhole_maxBalancedReconSize_D (2 * k)
  rw [show (2 * k) / 2 = k by omega] at hpig
  have hpos_k : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * k)
  have hpos_ch : (0 : ℝ) < ((2 * k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * k)
  have hpos_den : (0 : ℝ) < ((2 * k).choose k : ℝ) / ((2 * k : ℕ) : ℝ) :=
    div_pos hpos_ch hpos_k
  rw [le_div_iff₀ hpos_den]
  have heq :
      ((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) + 1) *
          (((2 * k).choose k : ℝ) / ((2 * k : ℕ) : ℝ)) =
        ((2 * k).choose k : ℝ) / (((2 * k : ℕ) : ℝ) + 1) := by
    field_simp
  linarith

/-- **Remark `re1` (`main.tex:500-511`, ratio upper bound)**:
For every $k \ge 2$, $\frac{A^{\mathrm{D}}(2k)}{2\binom{2k}{k} / (2k)} \le \frac{2k}{2k - 2}$. -/
theorem re1_upper_ratio_le {k : ℕ} (hk : 2 ≤ k) :
    (maxBalancedReconSize (2 * k) 1 .D : ℝ) /
        (2 * ((2 * k).choose k : ℝ) / ((2 * k : ℕ) : ℝ)) ≤
      ((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) - 2) := by
  have hrep := (deletion1_repaired (2 * k) ⟨k, two_mul k⟩ (by omega)).1
  rw [show (2 * k) / 2 = k by omega] at hrep
  have hpos_k : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * k)
  have hpos_sub : (0 : ℝ) < ((2 * k : ℕ) : ℝ) - 2 := by
    have : (4 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * k)
    linarith
  have hpos_ch : (0 : ℝ) < ((2 * k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * k)
  have hpos_den : (0 : ℝ) < 2 * ((2 * k).choose k : ℝ) / ((2 * k : ℕ) : ℝ) :=
    div_pos (by positivity) hpos_k
  rw [div_le_iff₀ hpos_den]
  have hdrop :
      2 * (((2 * k).choose k : ℝ) - 2) / (((2 * k : ℕ) : ℝ) - 2) ≤
        2 * ((2 * k).choose k : ℝ) / (((2 * k : ℕ) : ℝ) - 2) := by
    gcongr
    linarith
  have heq :
      ((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) - 2) *
          (2 * ((2 * k).choose k : ℝ) / ((2 * k : ℕ) : ℝ)) =
        2 * ((2 * k).choose k : ℝ) / (((2 * k : ℕ) : ℝ) - 2) := by
    field_simp
  exact le_trans hrep (heq ▸ hdrop)

/-- **Remark `re1` (`main.tex:500-511`, asymptotic ratio limits)**:
The lower and upper bounding ratios $\frac{2k}{2k + 1}$ and $\frac{2k}{2k - 2}$ both tend to $1$
as $k \to \infty$. -/
theorem re1_ratio_limits :
    Filter.Tendsto (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) + 1))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) - 2))
        Filter.atTop (nhds 1) := by
  have hnat2k : Filter.Tendsto (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    have h2 : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    exact tendsto_natCast_atTop_atTop.comp h2
  have hinv_add :
      Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (hnat2k.atTop_add tendsto_const_nhds)
  have hinv_sub :
      Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) / (((2 * k : ℕ) : ℝ) - 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ (-2 : ℝ) hnat2k)
  refine ⟨?_, ?_⟩
  · have hlim :
        Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / (((2 * k : ℕ) : ℝ) + 1))
          Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hinv_add
    rw [sub_zero] at hlim
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) + 1 := by positivity
    field_simp
    ring
  · have hlim :
        Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + 2 / (((2 * k : ℕ) : ℝ) - 2))
          Filter.atTop (nhds (1 + 0)) := tendsto_const_nhds.add hinv_sub
    rw [add_zero] at hlim
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩)
    have h4 : (4 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * k)
    have hne : ((2 * k : ℕ) : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring

end Papers.arxiv_2207_00832
