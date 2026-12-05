module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Dahiya, Meena Mahajan, "On (Simple)
   Decision Tree Rank", arXiv:2209.12877, https://arxiv.org/abs/2209.12877, DOI:
   https://doi.org/10.1016/j.tcs.2023.114177. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12877.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Table 1, Section 4, & Section 8: Standard Symmetric Functions, Tribes, and `AND ∘ Parity`

Formalizes Table 1 (*Some simple symmetric functions and their associated complexity measures*),
Section 4 (*The Rank of some natural functions*), and Section 8 (*Tightness of Rank and Size
relation for Tribes*) of Yogesh Dahiya and Meena Mahajan, *"On (Simple) Decision Tree Rank"*
(`arXiv:2209.12877`), under standard Lean axioms:

* Table 1 (`tab_const`, `tab_and`, `tab_or`, `tab_parity`, `tab_maj_even`, `tab_maj_odd`,
  `tab_thr`): exact `Depth`, `C_0`, `C_1`, `C`, `Gap`, and `Rank` of `0/1`, `AND_n`, `OR_n`,
  `Parity_n`, `Maj_{2k}`, `Maj_{2k+1}`, and `Thr^k_n`.
* Remark 4.4 (`rem_and_composed_f_ub`): `Rank(AND_n ∘ f) ≤ n * Rank(f)`.
* Lemma 4.3 (`lem_rank_tribes_ub`): `Rank(Tribes^d_{n, m}) ≤ n` for `n, m ≥ 1`.
* Lemma 4.5 (`lem_rank_tribes_lb`): `Rank(Tribes^d_{n, m}) ≥ n` for `n ≥ 1, m ≥ 2`.
* Lemma 4.6 (`lem_and_parity_ub`): `Rank(AND_n ∘ Parity_m) ≤ n(m - 1) + 1` for `n, m ≥ 1`.
* Lemma 4.7 (`lem_and_parity_lb`): heterogeneous and homogeneous lower bounds
  `Rank(AND_n ∘ (g_1, …, g_n)) ≥ (∑_i (m_i - 1)) + 1` for `g_i ∈ {Parity_{m_i}, ¬Parity_{m_i}}`.
* Theorem 4.1 (`thm_rank_tribes`): exact rank formulas for `Tribes_{n, m}`, `Tribes^d_{n, m}`,
  and `AND_n ∘ Parity_m`.
* Lemma 8.1 (`lem_size_lb_tribes`): every decision tree for `Tribes^d_{n, m}` (`n, m ≥ 1`) has at
  least `m^n` `1`-leaves and `n` `0`-leaves.
-/

public section

open scoped BigOperators
open PaperLib Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2209_12877

/-! ## Table 1: Complexity Measures of Standard Symmetric Functions -/

/-- One-sided `1`-certificate complexity of `Thr^k_n` (`k ≤ n`): `C_1(Thr^k_n) = k`. -/
theorem certOne_thrFn {n k : ℕ} (hkn : k ≤ n) :
    certOne (thrFn n k) = k := by
  refine le_antisymm (Finset.sup_le fun x hx ↦ ?_) ?_
  · have hwx : k ≤ weight x := threshold_eq_true_iff.mp (Finset.mem_filter.mp hx).2
    obtain ⟨S, hS, hcard⟩ :=
      Finset.exists_subset_card_eq (s := Finset.univ.filter fun i ↦ x i = true)
        (n := k) (by rwa [← weight])
    refine (certificateComplexityAt_le (S := S) fun y hy ↦ ?_).trans hcard.le
    have hle : S.card ≤ weight y :=
      Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hy i hi).trans (Finset.mem_filter.mp (hS hi)).2⟩
    simp only [threshold_apply, decide_eq_decide]
    omega
  · let x := canonicalInput n k
    have hwx : weight x = k := weight_canonicalInput hkn
    have hfx : thrFn n k x = true := threshold_eq_true_iff.mpr hwx.ge
    have hs : sensitivityAt (threshold n k) x = k := sensitivityAt_threshold_of_weight_eq hwx
    exact hs.symm.trans_le ((sensitivityAt_le_blockSensitivityAt _ x).trans
      ((blockSensitivityAt_le_certificateComplexityAt _ x).trans
        (certificateComplexityAt_le_certificateComplexityFor hfx)))

/-- One-sided `0`-certificate complexity of `Thr^k_n` (`1 ≤ k ≤ n`):
`C_0(Thr^k_n) = n - k + 1`. -/
theorem certZero_thrFn {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    certZero (thrFn n k) = n - k + 1 := by
  refine le_antisymm (Finset.sup_le fun x hx ↦ ?_) ?_
  · have hfx : thrFn n k x = false := (Finset.mem_filter.mp hx).2
    have hwx : ¬ k ≤ weight x := by
      have hfx' : threshold n k x = false := hfx
      rw [← threshold_eq_true_iff, hfx']
      decide
    have hwx_le := weight_le_length x
    obtain ⟨S, hS, hcard⟩ :=
      Finset.exists_subset_card_eq (s := Finset.univ.filter fun i ↦ x i = false)
        (n := n - k + 1) (by
          rw [card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin]
          omega)
    refine (certificateComplexityAt_le (S := S) fun y hy ↦ ?_).trans hcard.le
    have hle : S.card ≤ (Finset.univ.filter fun i ↦ y i = false).card :=
      Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hy i hi).trans (Finset.mem_filter.mp (hS hi)).2⟩
    rw [card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin] at hle
    have := weight_le_length y
    change threshold n k y = threshold n k x
    simp only [threshold_apply, decide_eq_decide]; omega
  · let x := canonicalInput n (k - 1)
    have hwx : weight x = k - 1 := weight_canonicalInput (by omega)
    have hfx : thrFn n k x = false := by
      change threshold n k x = false
      rw [← Bool.not_eq_true, threshold_eq_true_iff]
      omega
    have hs : sensitivityAt (threshold n k) x = n + 1 - k :=
      sensitivityAt_threshold_of_weight_add_one_eq (by omega)
    rw [show n - k + 1 = n + 1 - k by omega]
    exact hs.symm.trans_le ((sensitivityAt_le_blockSensitivityAt _ x).trans
      ((blockSensitivityAt_le_certificateComplexityAt _ x).trans
        (certificateComplexityAt_le_certificateComplexityFor hfx)))

/-- Gap of `Thr^k_n` (`1 ≤ k ≤ n`): `Gap(Thr^k_n) = max (k - 1) (n - k)`. -/
theorem symmGap_thrFn {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    symmGap (thrFn n k) = max (k - 1) (n - k) := by
  have heval : ∀ w ≤ n, symmEval (thrFn n k) w = decide (k ≤ w) := fun w hw ↦ by
    rw [symmEval_canonical]
    change threshold n k (canonicalInput n w) = decide (k ≤ w)
    rw [threshold_apply, weight_canonicalInput hw]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · obtain ⟨a, b, hci, hba⟩ := exists_isConstInterval_symmGap (thrFn n k)
    rw [← hba]
    by_cases hbk : b < k
    · exact (by omega : b - a ≤ k - 1).trans (le_max_left _ _)
    · by_cases hak : k ≤ a
      · exact (by have := hci.2.1; omega : b - a ≤ n - k).trans (le_max_right _ _)
      · exfalso
        have h := hci.2.2 b hci.1 le_rfl
        rw [heval b hci.2.1, heval a (hci.1.trans hci.2.1),
          decide_eq_true (by omega : k ≤ b), decide_eq_false (by omega : ¬ k ≤ a)] at h
        cases h
  · simpa using sub_le_symmGap (f := thrFn n k) (a := 0) (b := k - 1) ⟨Nat.zero_le _, by omega,
      fun w _ hw ↦ by
        rw [heval w (by omega), heval 0 (Nat.zero_le n),
          decide_eq_false (by omega), decide_eq_false (by omega)]⟩
  · exact sub_le_symmGap ⟨hkn, le_rfl, fun w hkw hwn ↦ by
      rw [heval w hwn, heval k hkn]; simp [hkw]⟩

/-- **Table 1, Row 1** (`0` or `1`, `constFn n b`):
`Depth = 0`, `C_0 = 0`, `C_1 = 0`, `C = 0`, `Gap = n`, `Rank = 0`. -/
theorem tab_const (n : ℕ) (b : Bool) :
    dtDepth (constFn n b) = 0 ∧ certZero (constFn n b) = 0 ∧ certOne (constFn n b) = 0 ∧
      cert (constFn n b) = 0 ∧ symmGap (constFn n b) = n ∧ dtRank (constFn n b) = 0 := by
  have hc : Function.IsConst (constFn n b) := fun _ _ ↦ rfl
  have cz : certZero (constFn n b) = 0 := certZero_eq_zero_iff_isConst.mpr hc
  have co : certOne (constFn n b) = 0 := certOne_eq_zero_iff_isConst.mpr hc
  have hgap : symmGap (constFn n b) = n := le_antisymm
    (by obtain ⟨a, c, hci, hba⟩ := exists_isConstInterval_symmGap (constFn n b)
        have := hci.2.1; omega)
    (by simpa using sub_le_symmGap (f := constFn n b) (a := 0) (b := n)
          ⟨Nat.zero_le n, le_rfl, fun _ _ _ ↦ by
            rw [symmEval_canonical, symmEval_canonical]; rfl⟩)
  exact ⟨Cslib.DecisionTree.complexity_eq_zero_iff.mpr hc, cz, co,
    by rw [cert_eq_max_certZero_certOne, cz, co, max_self], hgap,
    PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mpr hc⟩

/-- **Table 1, Row 7** (`Thr^k_n`, `1 ≤ k ≤ n`):
`Depth = n`, `C_0 = n - k + 1`, `C_1 = k`, `C = max (n - k + 1) k`,
`Gap = max (k - 1) (n - k)`, `Rank = n - Gap`. -/
theorem tab_thr {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    dtDepth (thrFn n k) = n ∧ certZero (thrFn n k) = n - k + 1 ∧ certOne (thrFn n k) = k ∧
      cert (thrFn n k) = max (n - k + 1) k ∧ symmGap (thrFn n k) = max (k - 1) (n - k) ∧
      dtRank (thrFn n k) = n - symmGap (thrFn n k) := by
  have hcz := certZero_thrFn hk hkn
  have hco := certOne_thrFn hkn
  exact ⟨Cslib.DecisionTree.complexity_threshold hk hkn, hcz, hco,
    by rw [cert_eq_max_certZero_certOne, hcz, hco], symmGap_thrFn hk hkn,
    lem_ABDORU (isSymmetric_threshold k)⟩

/-- **Table 1, Row 2** (`AND_n`, `1 ≤ n`):
`Depth = n`, `C_0 = 1`, `C_1 = n`, `C = n`, `Gap = n - 1`, `Rank = 1`. -/
theorem tab_and {n : ℕ} (hn : 1 ≤ n) :
    dtDepth (andFn n) = n ∧ certZero (andFn n) = 1 ∧ certOne (andFn n) = n ∧
      cert (andFn n) = n ∧ symmGap (andFn n) = n - 1 ∧ dtRank (andFn n) = 1 := by
  obtain ⟨hd, hcz, hco, hc, hgap, hrk⟩ := tab_thr hn (le_refl n)
  rw [show n - n + 1 = 1 by omega] at hcz hc
  rw [max_eq_right hn] at hc
  rw [show max (n - 1) (n - n) = n - 1 by simp] at hgap
  rw [hgap] at hrk
  exact ⟨hd, hcz, hco, hc, hgap, by change dtRank (thrFn n n) = 1; omega⟩

/-- **Table 1, Row 3** (`OR_n`, `1 ≤ n`):
`Depth = n`, `C_0 = n`, `C_1 = 1`, `C = n`, `Gap = n - 1`, `Rank = 1`. -/
theorem tab_or {n : ℕ} (hn : 1 ≤ n) :
    dtDepth (orFn n) = n ∧ certZero (orFn n) = n ∧ certOne (orFn n) = 1 ∧
      cert (orFn n) = n ∧ symmGap (orFn n) = n - 1 ∧ dtRank (orFn n) = 1 := by
  obtain ⟨hd, hcz, hco, hc, hgap, hrk⟩ := tab_thr (le_refl 1) hn
  rw [show n - 1 + 1 = n by omega] at hcz hc
  rw [max_eq_left hn] at hc
  rw [show max (1 - 1) (n - 1) = n - 1 by simp] at hgap
  rw [hgap] at hrk
  exact ⟨hd, hcz, hco, hc, hgap, by change dtRank (thrFn n 1) = 1; omega⟩

/-- Pointwise certificate complexity of `Parity_n` is `n` at every input `x : BitString n`. -/
theorem certAt_parityFn (n : ℕ) (x : BitString n) : certAt (parityFn n) x = n :=
  le_antisymm (certificateComplexityAt_le_card _ x)
    ((sensitivityAt_parity x).symm.trans_le
      ((sensitivityAt_le_blockSensitivityAt _ x).trans
        (blockSensitivityAt_le_certificateComplexityAt _ x)))

/-- **Table 1, Row 4** (`Parity_n`, `1 ≤ n`):
`Depth = n`, `C_0 = n`, `C_1 = n`, `C = n`, `Gap = 0`, `Rank = n`. -/
theorem tab_parity {n : ℕ} (hn : 1 ≤ n) :
    dtDepth (parityFn n) = n ∧
      certZero (parityFn n) = n ∧
      certOne (parityFn n) = n ∧
      cert (parityFn n) = n ∧
      symmGap (parityFn n) = 0 ∧
      dtRank (parityFn n) = n := by
  have hcz : certZero (parityFn n) = n := by
    refine le_antisymm (Finset.sup_le fun x _ ↦ (certAt_parityFn n x).le) ?_
    have h0 : parityFn n (canonicalInput n 0) = false := by
      rw [parityFn_eq_decide_weight, weight_canonicalInput (Nat.zero_le n)]
      rfl
    exact (certAt_parityFn n (canonicalInput n 0)).symm.trans_le
      (certificateComplexityAt_le_certificateComplexityFor h0)
  have hco : certOne (parityFn n) = n := by
    refine le_antisymm (Finset.sup_le fun x _ ↦ (certAt_parityFn n x).le) ?_
    have h1 : parityFn n (canonicalInput n 1) = true := by
      rw [parityFn_eq_decide_weight, weight_canonicalInput hn]
      rfl
    exact (certAt_parityFn n (canonicalInput n 1)).symm.trans_le
      (certificateComplexityAt_le_certificateComplexityFor h1)
  have hgap : symmGap (parityFn n) = 0 := by
    obtain ⟨a, b, hci, hba⟩ := exists_isConstInterval_symmGap (parityFn n)
    rw [← hba]
    by_contra hne
    have hab : a + 1 ≤ b := by omega
    have h := hci.2.2 (a + 1) (by omega) hab
    have h1 : symmEval (parityFn n) (a + 1) = decide ((a + 1) % 2 = 1) := by
      rw [symmEval_canonical, parityFn_eq_decide_weight,
        weight_canonicalInput (hab.trans hci.2.1)]
    have h0 : symmEval (parityFn n) a = decide (a % 2 = 1) := by
      rw [symmEval_canonical, parityFn_eq_decide_weight,
        weight_canonicalInput (hci.1.trans hci.2.1)]
    rw [h1, h0] at h
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · have ha1 : (a + 1) % 2 = 1 := by omega
      simp [ha, ha1] at h
    · have ha1 : (a + 1) % 2 = 0 := by omega
      simp [ha, ha1] at h
  have hrk : dtRank (parityFn n) = n := by
    rw [lem_ABDORU (isSymmetric_parityFn n), hgap, Nat.sub_zero]
  exact ⟨Cslib.DecisionTree.complexity_parity, hcz, hco, certificateComplexity_parity, hgap, hrk⟩

/-- **Table 1, Row 5** (`Maj_{2k}`, `1 ≤ k`):
`Depth = 2k`, `C_0 = k`, `C_1 = k + 1`, `C = k + 1`, `Gap = k`, `Rank = k`. -/
theorem tab_maj_even {k : ℕ} (hk : 1 ≤ k) :
    dtDepth (majFn (2 * k)) = 2 * k ∧
      certZero (majFn (2 * k)) = k ∧
      certOne (majFn (2 * k)) = k + 1 ∧
      cert (majFn (2 * k)) = k + 1 ∧
      symmGap (majFn (2 * k)) = k ∧
      dtRank (majFn (2 * k)) = k := by
  have heq : majFn (2 * k) = thrFn (2 * k) (k + 1) := by
    ext x
    rw [Bool.eq_iff_iff, majFn_eq_true_iff, threshold_eq_true_iff]
    omega
  rw [heq]
  obtain ⟨hd, hcz, hco, hc, hgap, hrk⟩ :=
    tab_thr (n := 2 * k) (k := k + 1) (by omega) (by omega)
  have h1 : 2 * k - (k + 1) + 1 = k := by omega
  have h2 : max k (k + 1) = k + 1 := by omega
  have h3 : max (k + 1 - 1) (2 * k - (k + 1)) = k := by omega
  rw [h1] at hcz hc
  rw [h2] at hc
  rw [h3] at hgap
  rw [hgap] at hrk
  exact ⟨hd, hcz, hco, hc, hgap, by omega⟩

/-- **Table 1, Row 6** (`Maj_{2k+1}`):
`Depth = 2k + 1`, `C_0 = k + 1`, `C_1 = k + 1`, `C = k + 1`, `Gap = k`, `Rank = k + 1`. -/
theorem tab_maj_odd (k : ℕ) :
    dtDepth (majFn (2 * k + 1)) = 2 * k + 1 ∧
      certZero (majFn (2 * k + 1)) = k + 1 ∧
      certOne (majFn (2 * k + 1)) = k + 1 ∧
      cert (majFn (2 * k + 1)) = k + 1 ∧
      symmGap (majFn (2 * k + 1)) = k ∧
      dtRank (majFn (2 * k + 1)) = k + 1 := by
  have heq : majFn (2 * k + 1) = thrFn (2 * k + 1) (k + 1) := by
    ext x
    rw [Bool.eq_iff_iff, majFn_eq_true_iff, threshold_eq_true_iff]
    omega
  rw [heq]
  obtain ⟨hd, hcz, hco, hc, hgap, hrk⟩ :=
    tab_thr (n := 2 * k + 1) (k := k + 1) (by omega) (by omega)
  have h1 : 2 * k + 1 - (k + 1) + 1 = k + 1 := by omega
  have h2 : max (k + 1 - 1) (2 * k + 1 - (k + 1)) = k := by omega
  rw [h1] at hcz hc
  rw [max_self] at hc
  rw [h2] at hgap
  rw [hgap] at hrk
  exact ⟨hd, hcz, hco, hc, hgap, by omega⟩

/-! ## Section 4: `Tribes`, `Tribes^d`, and `AND_n ∘ f` -/

/-- **Remark 4.4**:
For every `n : ℕ` and Boolean function `f : BooleanFunction m`,
`Rank(AND_n ∘ f) ≤ n * Rank(f)`. -/
theorem rem_and_composed_f_ub (n : ℕ) {m : ℕ} (f : BooleanFunction m) :
    dtRank (comp (andFn n) f) ≤ n * dtRank f := by
  rw [dtRank_comp_eq_blockComp]
  induction n with
  | zero =>
    have hc : Function.IsConst (blockComp (andFn 0) (fun _ : Fin 0 ↦ f)) := fun x y ↦ by
      rw [Bool.eq_iff_iff, blockComp_andFn_eq_true_iff, blockComp_andFn_eq_true_iff]
      simp
    have h0 : dtRank (blockComp (andFn 0) (fun _ : Fin 0 ↦ f)) = 0 :=
      PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mpr hc
    rw [h0, Nat.zero_mul]
  | succ n ih =>
    obtain ⟨tf, _, hcf, hrf⟩ := PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity f
    obtain ⟨ttail, _, hctail, hrtail⟩ :=
      PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity
        (blockComp (andFn n) (fun _ : Fin n ↦ f))
    let thead := tf.mapQueries (fun j : Fin m ↦ (⟨0, j⟩ : Σ _ : Fin (n + 1), Fin m))
    let ttail' := ttail.mapQueries
      (fun p : Σ _ : Fin n, Fin m ↦ (⟨p.1.succ, p.2⟩ : Σ _ : Fin (n + 1), Fin m))
    let T := PaperLib.DecisionTree.graftBool thead (.leaf false) ttail'
    have hT : T.Computes (blockComp (andFn (n + 1)) (fun _ : Fin (n + 1) ↦ f)) := fun x ↦ by
      dsimp [T, thead, ttail']
      rw [PaperLib.DecisionTree.eval_graftBool, Cslib.DecisionTree.eval_mapQueries, hcf,
        Cslib.DecisionTree.eval_mapQueries, hctail, Cslib.DecisionTree.eval_leaf]
      simp only [Function.comp_def]
      have hand : blockComp (andFn (n + 1)) (fun _ : Fin (n + 1) ↦ f) x =
          (f (fun j ↦ x ⟨0, j⟩) &&
            blockComp (andFn n) (fun _ : Fin n ↦ f) (fun p ↦ x ⟨p.1.succ, p.2⟩)) := by
        rw [Bool.eq_iff_iff, blockComp_andFn_eq_true_iff, Bool.and_eq_true,
          blockComp_andFn_eq_true_iff]
        exact ⟨fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩, fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i⟩
      rw [hand]
      cases f (fun j ↦ x ⟨0, j⟩) <;> rfl
    refine (PaperLib.DecisionTree.rankComplexity_le_rank hT).trans ?_
    have hrf' : tf.rank = dtRank f := hrf
    have hrtail' : ttail.rank = dtRank (blockComp (andFn n) (fun _ : Fin n ↦ f)) := hrtail
    have hr_le := PaperLib.DecisionTree.rank_graftBool_le thead (.leaf false) ttail'
    simp only [thead, ttail', Cslib.DecisionTree.rank_mapQueries, Cslib.DecisionTree.rank_leaf,
      hrf', hrtail', Nat.zero_max] at hr_le
    have hmul : (n + 1) * dtRank f = n * dtRank f + dtRank f := Nat.succ_mul n (dtRank f)
    dsimp only [T, thead, ttail']
    omega

/-- **Lemma 4.3**:
For every `n, m ≥ 1`, `Rank(Tribes^d_{n, m}) ≤ n`. -/
theorem lem_rank_tribes_ub {n m : ℕ} (_hn : 1 ≤ n) (hm : 1 ≤ m) :
    dtRank (dualTribes n m) ≤ n := by
  rw [dualTribes_eq_comp]
  have hor : dtRank (orFn m) = 1 := (tab_or hm).2.2.2.2.2
  exact (rem_and_composed_f_ub n (orFn m)).trans_eq (by rw [hor, Nat.mul_one])

private def planInput {α γ : Type*} (plan : α → Bool ⊕ γ) (z : γ → Bool) (a : α) : Bool :=
  Sum.elim id z (plan a)

@[simp] private lemma planInput_apply {α γ : Type*} (plan : α → Bool ⊕ γ) (z : γ → Bool)
    (a : α) : planInput plan z a = Sum.elim id z (plan a) := by rfl

private lemma eval_pullbackTree_planInput {α γ β : Type*} (plan : α → Bool ⊕ γ)
    (t : Cslib.DecisionTree α β) (z : γ → Bool) :
    (pullbackTree plan t).eval z = t.eval (planInput plan z) := by
  rw [eval_pullbackTree]
  congr 1; ext a
  cases h : plan a <;> simp [planInput, h]

private def prodDualTribes (n m : ℕ) (y : Fin n × Fin m → Bool) : Bool :=
  decide (∀ i : Fin n, ∃ j : Fin m, y (i, j) = true)

private lemma dtRank_prodDualTribes_ge (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    n ≤ dtRank (prodDualTribes n m) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨Q, _, hQ, hrQ⟩ :=
      PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity (prodDualTribes (n + 1) m)
    have hrQ' : Q.rank = dtRank (prodDualTribes (n + 1) m) := hrQ
    rw [← hrQ']
    cases Q with
    | leaf b =>
      exfalso
      have h0 : prodDualTribes (n + 1) m (fun _ ↦ false) = false := by
        simp [prodDualTribes]
      have h1 : prodDualTribes (n + 1) m (fun _ ↦ true) = true := by
        simp only [prodDualTribes, decide_eq_true_eq]
        exact fun _ ↦ ⟨⟨0, by omega⟩, trivial⟩
      have hb0 := (hQ (fun _ ↦ false)).trans h0
      have hb1 := (hQ (fun _ ↦ true)).trans h1
      rw [Cslib.DecisionTree.eval_leaf] at hb0 hb1
      exact Bool.false_ne_true (hb0.symm.trans hb1)
    | node p Q₀ Q₁ =>
      obtain ⟨i₀, j₀⟩ := p
      let rowIndex (i : Fin (n + 1)) (h : i ≠ i₀) : Fin n :=
        if hlt : i.1 < i₀.1 then ⟨i.1, by have := i₀.2; omega⟩
        else ⟨i.1 - 1, by have := i.2; have : i.1 ≠ i₀.1 := fun he ↦ h (Fin.ext he); omega⟩
      let rowEmbed (k : Fin n) : Fin (n + 1) :=
        if k.1 < i₀.1 then ⟨k.1, by have := k.2; omega⟩ else ⟨k.1 + 1, by have := k.2; omega⟩
      have hrow_ne : ∀ k : Fin n, rowEmbed k ≠ i₀ := fun k ↦ by
        dsimp [rowEmbed]; split_ifs <;> intro he <;> have := congrArg Fin.val he <;>
          dsimp at this <;> omega
      have hrow_left : ∀ k : Fin n, rowIndex (rowEmbed k) (hrow_ne k) = k := fun k ↦ by
        dsimp [rowEmbed, rowIndex]
        by_cases hlt : k.1 < i₀.1
        · simp [hlt]
        · have hnot : ¬ k.1 + 1 < i₀.1 := by omega
          simp [hlt, hnot]
      have hrow_right : ∀ (i : Fin (n + 1)) (h : i ≠ i₀), rowEmbed (rowIndex i h) = i :=
        fun i h ↦ by
          have hval : i.1 ≠ i₀.1 := fun he ↦ h (Fin.ext he)
          by_cases hlt : i.1 < i₀.1
          · dsimp only [rowIndex]; rw [dite_eq_left hlt]
            dsimp only [rowEmbed]; rw [ite_eq_left hlt]
          · have hnot : ¬ i.1 - 1 < i₀.1 := by omega
            dsimp only [rowIndex]; rw [dite_eq_right hlt]
            dsimp only [rowEmbed]; rw [ite_eq_right hnot]
            ext; dsimp; omega
      let plan₀ : Fin (n + 1) × Fin m → Bool ⊕ (Fin n × Fin m) := fun ⟨i, j⟩ ↦
        if h : i = i₀ then Sum.inl (decide (j ≠ j₀))
        else Sum.inr (rowIndex i h, j)
      let plan₁ : Fin (n + 1) × Fin m → Bool ⊕ (Fin n × Fin m) := fun ⟨i, j⟩ ↦
        if h : i = i₀ then Sum.inl true
        else Sum.inr (rowIndex i h, j)
      have hcomp₀ : (pullbackTree plan₀ Q₀).Computes (prodDualTribes n m) := fun z ↦ by
        rw [eval_pullbackTree_planInput]
        set y := planInput plan₀ z
        have hy_root : y (i₀, j₀) = false := by simp [y, plan₀]
        have hQ_eval := hQ y
        rw [Cslib.DecisionTree.eval_node, hy_root, Bool.cond_false] at hQ_eval
        rw [hQ_eval]
        rw [Bool.eq_iff_iff]
        simp only [prodDualTribes, decide_eq_true_eq]
        refine ⟨fun hall k ↦ ?_, fun hall i ↦ ?_⟩
        · obtain ⟨j, hj⟩ := hall (rowEmbed k)
          refine ⟨j, ?_⟩
          simpa [y, plan₀, hrow_ne k, hrow_left k] using hj
        · by_cases hi : i = i₀
          · subst hi
            let j₁ : Fin m := if j₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
            have hj₁_ne : j₁ ≠ j₀ := by
              dsimp [j₁]; split_ifs with h0 <;> intro he <;>
                have := congrArg Fin.val he <;> dsimp at this <;> omega
            exact ⟨j₁, by simp [y, plan₀, hj₁_ne]⟩
          · obtain ⟨j, hj⟩ := hall (rowIndex i hi)
            exact ⟨j, by simpa [y, plan₀, hi] using hj⟩
      have hcomp₁ : (pullbackTree plan₁ Q₁).Computes (prodDualTribes n m) := fun z ↦ by
        rw [eval_pullbackTree_planInput]
        set y := planInput plan₁ z
        have hy_root : y (i₀, j₀) = true := by simp [y, plan₁]
        have hQ_eval := hQ y
        rw [Cslib.DecisionTree.eval_node, hy_root, Bool.cond_true] at hQ_eval
        rw [hQ_eval, Bool.eq_iff_iff]
        simp only [prodDualTribes, decide_eq_true_eq]
        refine ⟨fun hall k ↦ ?_, fun hall i ↦ ?_⟩
        · obtain ⟨j, hj⟩ := hall (rowEmbed k)
          exact ⟨j, by simpa [y, plan₁, hrow_ne k, hrow_left k] using hj⟩
        · by_cases hi : i = i₀
          · subst hi
            exact ⟨j₀, by simp [y, plan₁]⟩
          · obtain ⟨j, hj⟩ := hall (rowIndex i hi)
            exact ⟨j, by simpa [y, plan₁, hi] using hj⟩
      have hr₀ : n ≤ Q₀.rank :=
        ih.trans ((PaperLib.DecisionTree.rankComplexity_le_rank hcomp₀).trans
          (rank_pullbackTree_le plan₀ Q₀))
      have hr₁ : n ≤ Q₁.rank :=
        ih.trans ((PaperLib.DecisionTree.rankComplexity_le_rank hcomp₁).trans
          (rank_pullbackTree_le plan₁ Q₁))
      have hmin := PaperLib.DecisionTree.one_add_min_rank_le_rank_node (i₀, j₀) Q₀ Q₁
      omega

/-- **Lemma 4.5**:
For every `n ≥ 1` and `m ≥ 2`, `Rank(Tribes^d_{n, m}) ≥ n`. -/
theorem lem_rank_tribes_lb {n m : ℕ} (_hn : 1 ≤ n) (hm : 2 ≤ m) :
    n ≤ dtRank (dualTribes n m) := by
  have heq : dualTribes n m = fun x ↦ prodDualTribes n m (x ∘ finProdFinEquiv) := by
    ext x
    rw [Bool.eq_iff_iff, dualTribes_eq_true_iff]
    simp [prodDualTribes]
  rw [heq]
  exact (dtRank_prodDualTribes_ge n hm).trans_eq
    (PaperLib.DecisionTree.rankComplexity_comp_equiv finProdFinEquiv (prodDualTribes n m)).symm

/-! ## Section 4: `AND_n ∘ Parity_m` Upper and Lower Bounds -/

private def completeParityTreeAux (m : ℕ) : (k : ℕ) → (hk : k ≤ m) → Bool →
    Cslib.DecisionTree (Fin m) Bool
  | 0, _, acc => .leaf acc
  | k + 1, hk, acc =>
    let idx : Fin m := ⟨m - (k + 1), by omega⟩
    .node idx (completeParityTreeAux m k (by omega) acc)
      (completeParityTreeAux m k (by omega) (!acc))

private def completeParityTree (m : ℕ) : Cslib.DecisionTree (Fin m) Bool :=
  completeParityTreeAux m m le_rfl false

private lemma depth_completeParityTreeAux (m k : ℕ) (hk : k ≤ m) (acc : Bool) :
    (completeParityTreeAux m k hk acc).depth = k := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    simp [completeParityTreeAux, ih]

private lemma isComplete_completeParityTreeAux (m k : ℕ) (hk : k ≤ m) (acc : Bool) :
    PaperLib.DecisionTree.IsComplete (completeParityTreeAux m k hk acc) := by
  induction k generalizing acc with
  | zero => trivial
  | succ k ih =>
    refine ⟨ih _ acc, ih _ (!acc), ?_⟩
    rw [depth_completeParityTreeAux, depth_completeParityTreeAux]

private lemma hasLeafVal_completeParityTreeAux (m k : ℕ) (hk : k ≤ m) (hk_pos : 1 ≤ k)
    (acc b : Bool) :
    PaperLib.DecisionTree.HasLeafVal b (completeParityTreeAux m k hk acc) := by
  induction k generalizing acc with
  | zero => simp at hk_pos
  | succ k ih =>
    cases k with
    | zero =>
      dsimp [completeParityTreeAux]
      cases acc <;> cases b <;> simp
    | succ k' =>
      exact Or.inl (ih (by omega) (by omega) acc)

private lemma allSubtreesBivalent_completeParityTreeAux (m k : ℕ) (hk : k ≤ m) (acc : Bool) :
    PaperLib.DecisionTree.AllSubtreesBivalent (completeParityTreeAux m k hk acc) := by
  induction k generalizing acc with
  | zero => trivial
  | succ k ih =>
    exact ⟨hasLeafVal_completeParityTreeAux m (k + 1) hk (by omega) acc false,
      hasLeafVal_completeParityTreeAux m (k + 1) hk (by omega) acc true,
      ih (by omega) acc, ih (by omega) (!acc)⟩

private lemma eval_completeParityTreeAux (m k : ℕ) (hk : k ≤ m) (acc : Bool) (x : Fin m → Bool) :
    (completeParityTreeAux m k hk acc).eval x =
      (acc ^^ parityOn (Finset.univ.filter fun i : Fin m ↦ m - k ≤ i.1) x) := by
  induction k generalizing acc with
  | zero =>
    have hemp : (Finset.univ.filter fun i : Fin m ↦ m ≤ i.1) = ∅ := by
      ext i; simp [i.2.not_ge]
    simp [completeParityTreeAux, hemp]
  | succ k ih =>
    let idx : Fin m := ⟨m - (k + 1), by omega⟩
    have hnot : idx ∉ (Finset.univ.filter fun i : Fin m ↦ m - k ≤ i.1) := by
      simp [idx]; omega
    have hins : (Finset.univ.filter fun i : Fin m ↦ m - (k + 1) ≤ i.1) =
        insert idx (Finset.univ.filter fun i : Fin m ↦ m - k ≤ i.1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, idx, Fin.ext_iff]
      omega
    rw [hins, parityOn_insert hnot]
    dsimp [completeParityTreeAux]
    cases x idx <;> simp [ih]

private lemma computes_completeParityTree (m : ℕ) :
    (completeParityTree m).Computes (parityFn m) := fun x ↦ by
  dsimp [completeParityTree]
  rw [eval_completeParityTreeAux]
  have huniv : (Finset.univ.filter fun i : Fin m ↦ m - m ≤ i.1) = Finset.univ := by
    ext i; simp
  rw [huniv, Bool.false_xor, ← parityFn_eq_parityOn]

/-- **Lemma 4.6**:
For every `n, m ≥ 1`, `Rank(AND_n ∘ Parity_m) ≤ n * (m - 1) + 1`. -/
theorem lem_and_parity_ub {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    dtRank (comp (andFn n) (parityFn m)) ≤ n * (m - 1) + 1 := by
  rw [dtRank_comp_eq_blockComp]
  suffices htree : ∀ k ≥ 1, ∃ T : Cslib.DecisionTree (Σ _ : Fin k, Fin m) Bool,
      T.Computes (blockComp (andFn k) (fun _ ↦ parityFn m)) ∧ T.rank ≤ k * (m - 1) + 1 by
    obtain ⟨T, hT, hrT⟩ := htree n hn
    exact (PaperLib.DecisionTree.rankComplexity_le_rank hT).trans hrT
  intro k hk
  induction k with
  | zero => simp at hk
  | succ k ih =>
    cases k with
    | zero =>
      let T := (completeParityTree m).mapQueries (fun j : Fin m ↦ (⟨0, j⟩ : Σ _ : Fin 1, Fin m))
      refine ⟨T, fun x ↦ ?_, ?_⟩
      · dsimp [T]
        rw [Cslib.DecisionTree.eval_mapQueries, computes_completeParityTree]
        rw [Bool.eq_iff_iff, blockComp_andFn_eq_true_iff]
        exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
      · dsimp [T, completeParityTree]
        rw [Cslib.DecisionTree.rank_mapQueries,
          (isComplete_completeParityTreeAux m m le_rfl false).rank_eq_depth,
          depth_completeParityTreeAux]
        omega
    | succ k' =>
      obtain ⟨Ttail, hTtail, hrTtail⟩ := ih (by omega)
      let Thead := (completeParityTree m).mapQueries
        (fun j : Fin m ↦ (⟨0, j⟩ : Σ _ : Fin (k' + 2), Fin m))
      let Ttail' := Ttail.mapQueries
        (fun p : Σ _ : Fin (k' + 1), Fin m ↦ (⟨p.1.succ, p.2⟩ : Σ _ : Fin (k' + 2), Fin m))
      let T := PaperLib.DecisionTree.graftBool Thead (.leaf false) Ttail'
      have hT : T.Computes (blockComp (andFn (k' + 2)) (fun _ ↦ parityFn m)) := fun x ↦ by
        dsimp [T, Thead, Ttail']
        rw [PaperLib.DecisionTree.eval_graftBool, Cslib.DecisionTree.eval_mapQueries,
          computes_completeParityTree, Cslib.DecisionTree.eval_mapQueries, hTtail,
          Cslib.DecisionTree.eval_leaf]
        simp only [Function.comp_def]
        have hand : blockComp (andFn (k' + 2)) (fun _ ↦ parityFn m) x =
            (parityFn m (fun j ↦ x ⟨0, j⟩) &&
              blockComp (andFn (k' + 1)) (fun _ ↦ parityFn m) (fun p ↦ x ⟨p.1.succ, p.2⟩)) := by
          rw [Bool.eq_iff_iff, blockComp_andFn_eq_true_iff, Bool.and_eq_true,
            blockComp_andFn_eq_true_iff]
          exact ⟨fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩, fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i⟩
        rw [hand]
        cases parityFn m (fun j ↦ x ⟨0, j⟩) <;> rfl
      refine ⟨T, hT, ?_⟩
      have hhead_comp : PaperLib.DecisionTree.IsComplete Thead := by
        have haux : ∀ u : Cslib.DecisionTree (Fin m) Bool,
            PaperLib.DecisionTree.IsComplete u →
              PaperLib.DecisionTree.IsComplete
                (u.mapQueries fun j : Fin m ↦ (⟨0, j⟩ : Σ _ : Fin (k' + 2), Fin m)) := by
          intro u hu
          induction u with
          | leaf _ => trivial
          | node _ l r ihl ihr =>
            exact ⟨ihl hu.1, ihr hu.2.1, by simp [hu.2.2]⟩
        exact haux _ (isComplete_completeParityTreeAux m m le_rfl false)
      have hhead_biv : PaperLib.DecisionTree.AllSubtreesBivalent Thead := by
        have hhas : ∀ (b : Bool) (u : Cslib.DecisionTree (Fin m) Bool),
            PaperLib.DecisionTree.HasLeafVal b u →
              PaperLib.DecisionTree.HasLeafVal b
                (u.mapQueries fun j : Fin m ↦ (⟨0, j⟩ : Σ _ : Fin (k' + 2), Fin m)) := by
          intro b u hu
          induction u with
          | leaf _ => exact hu
          | node _ _ _ ihl ihr => exact hu.elim (Or.inl ∘ ihl) (Or.inr ∘ ihr)
        have hbiv : ∀ u : Cslib.DecisionTree (Fin m) Bool,
            PaperLib.DecisionTree.AllSubtreesBivalent u →
              PaperLib.DecisionTree.AllSubtreesBivalent
                (u.mapQueries fun j : Fin m ↦ (⟨0, j⟩ : Σ _ : Fin (k' + 2), Fin m)) := by
          intro u hu
          induction u with
          | leaf _ => trivial
          | node _ _ _ ihl ihr =>
            exact ⟨hhas false _ hu.1, hhas true _ hu.2.1, ihl hu.2.2.1, ihr hu.2.2.2⟩
        exact hbiv _ (allSubtreesBivalent_completeParityTreeAux m m le_rfl false)
      have hhead_depth : 1 ≤ Thead.depth := by
        dsimp [Thead, completeParityTree]
        rw [Cslib.DecisionTree.depth_mapQueries, depth_completeParityTreeAux]
        exact hm
      have hhead_rank : Thead.rank = m := by
        rw [hhead_comp.rank_eq_depth]
        dsimp [Thead, completeParityTree]
        rw [Cslib.DecisionTree.depth_mapQueries, depth_completeParityTreeAux]
      rcases eq_or_ne Ttail'.rank 0 with hr0 | hr_ne
      · have hle := PaperLib.DecisionTree.rank_graftBool_le Thead (.leaf false) Ttail'
        rw [hhead_rank, hr0, Cslib.DecisionTree.rank_leaf] at hle
        have hle' : T.rank ≤ m := by dsimp only [T]; omega
        exact hle'.trans (by
          calc m = 1 * (m - 1) + 1 := by omega
            _ ≤ (k' + 2) * (m - 1) + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_right (m - 1) (by omega)) 1)
      · have hne_rk :
            (Cslib.DecisionTree.leaf false :
              Cslib.DecisionTree (Σ _ : Fin (k' + 2), Fin m) Bool).rank ≠ Ttail'.rank := by
          rw [Cslib.DecisionTree.rank_leaf]
          exact hr_ne.symm
        have heq := PaperLib.DecisionTree.rank_graftBool_eq_of_isComplete_of_ne hhead_depth
          hhead_biv hhead_comp hne_rk
        dsimp [T]
        rw [heq, hhead_rank, Cslib.DecisionTree.rank_leaf, Nat.zero_max]
        have hrT' : Ttail'.rank ≤ (k' + 1) * (m - 1) + 1 := by
          simpa [Ttail'] using hrTtail
        calc m + Ttail'.rank - 1 ≤ m + ((k' + 1) * (m - 1) + 1) - 1 := by omega
          _ = (k' + 2) * (m - 1) + 1 := by
            have : (k' + 2) * (m - 1) = (k' + 1) * (m - 1) + (m - 1) := by ring
            omega

private def andSignedParity {n : ℕ} {κ : Fin n → Type*} (s : (i : Fin n) → Finset (κ i))
    (c : Fin n → Bool) (x : (Σ i, κ i) → Bool) : Bool :=
  decide (∀ i : Fin n, (c i ^^ parityOn (s i) (fun j ↦ x ⟨i, j⟩)) = true)

private lemma rank_andSignedParity_ge.{u} :
    ∀ (n : ℕ) (_hn : 1 ≤ n) (M : ℕ) {κ : Fin n → Type u}
      (s : (i : Fin n) → Finset (κ i)) (_hs : ∀ i, 1 ≤ (s i).card)
      (_hM : (∑ i : Fin n, (s i).card) = M) (c : Fin n → Bool)
      (Q : Cslib.DecisionTree (Σ i, κ i) Bool)
      (_hQ : Q.Computes (andSignedParity s c)),
      (∑ i : Fin n, ((s i).card - 1)) + 1 ≤ Q.rank := by
  intro n hn M
  induction n generalizing M with
  | zero => simp at hn
  | succ n ih_n =>
    induction M using Nat.strong_induction_on with
    | ind M ih_M =>
      intro κ s hs hM c Q hQ
      classical
      generalize hK : Q.nodeCount = K
      induction K using Nat.strong_induction_on generalizing Q with
      | ind K ih_K =>
        cases Q with
        | leaf b =>
          exfalso
          have hex_val : ∀ (i : Fin (n + 1)) (target : Bool),
              ∃ y : κ i → Bool, (c i ^^ parityOn (s i) y) = target := fun i target ↦ by
            obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (hs i)
            let y₀ : κ i → Bool := fun _ ↦ false
            by_cases h0 : (c i ^^ parityOn (s i) y₀) = target
            · exact ⟨y₀, h0⟩
            · refine ⟨Function.update y₀ j₀ true, ?_⟩
              have hflip := parityOn_update_not hj₀ y₀
              simp only [y₀, Bool.not_false] at hflip h0
              rw [hflip]
              cases hci : c i <;> cases hp : parityOn (s i) (fun _ ↦ false) <;> cases target <;>
                simp [hci, hp] at h0 ⊢
          choose yTrue hyTrue using fun i ↦ hex_val i true
          choose yFalse hyFalse using fun i ↦ hex_val i false
          let x1 : (Σ i, κ i) → Bool := fun p ↦ yTrue p.1 p.2
          let x0 : (Σ i, κ i) → Bool := fun p ↦ if p.1 = 0 then yFalse p.1 p.2 else yTrue p.1 p.2
          have hx1 : andSignedParity s c x1 = true := by simp [andSignedParity, x1, hyTrue]
          have hx0 : andSignedParity s c x0 = false := by
            rw [← Bool.not_eq_true]
            simp only [andSignedParity, decide_eq_true_eq, not_forall]
            exact ⟨0, by simp [x0, hyFalse 0]⟩
          have hb1 := (hQ x1).trans hx1
          have hb0 := (hQ x0).trans hx0
          rw [Cslib.DecisionTree.eval_leaf] at hb1 hb0
          exact Bool.false_ne_true (hb0.symm.trans hb1)
        | node p Q₀ Q₁ =>
          obtain ⟨i₀, j₀⟩ := p
          by_cases hj₀ : j₀ ∈ s i₀
          · rcases lt_or_eq_of_le (hs i₀) with hcard_gt | hcard_eq
            · let s' : (i : Fin (n + 1)) → Finset (κ i) :=
                fun i ↦ if h : i = i₀ then h ▸ (s i₀).erase j₀ else s i
              have hs'_card_i₀ : (s' i₀).card = (s i₀).card - 1 := by
                simp only [s', ↓reduceDIte]
                have := Finset.card_erase_add_one hj₀; omega
              have hs'_card_ne : ∀ i ≠ i₀, (s' i).card = (s i).card := fun i hi ↦ by simp [s', hi]
              have hs' : ∀ i, 1 ≤ (s' i).card := fun i ↦ by
                rcases eq_or_ne i i₀ with rfl | hne
                · omega
                · rw [hs'_card_ne i hne]; exact hs i
              let M' := ∑ i : Fin (n + 1), (s' i).card
              have hM'_lt : M' < M := by
                have hsum1 := Finset.add_sum_erase Finset.univ (fun i ↦ (s' i).card)
                  (Finset.mem_univ i₀)
                have hsum2 := Finset.add_sum_erase Finset.univ (fun i ↦ (s i).card)
                  (Finset.mem_univ i₀)
                have heq_rest : ∑ i ∈ Finset.univ.erase i₀, (s' i).card =
                    ∑ i ∈ Finset.univ.erase i₀, (s i).card :=
                  Finset.sum_congr rfl fun i hi ↦ hs'_card_ne i (Finset.mem_erase.mp hi).1
                dsimp [M'] at hsum1 ⊢; omega
              let c₀ : Fin (n + 1) → Bool := c
              let c₁ : Fin (n + 1) → Bool := Function.update c i₀ (!c i₀)
              let plan (b : Bool) : (Σ i, κ i) → Bool ⊕ (Σ i, κ i) :=
                fun q ↦ if q = ⟨i₀, j₀⟩ then Sum.inl b else Sum.inr q
              have hcomp_b : ∀ (b : Bool),
                  (pullbackTree (plan b) (cond b Q₁ Q₀)).Computes
                    (andSignedParity s' (cond b c₁ c₀)) := fun b z ↦ by
                rw [eval_pullbackTree_planInput]
                set y := planInput (plan b) z
                have hy_root : y ⟨i₀, j₀⟩ = b := by simp [y, plan]
                have hQ_y := hQ y
                rw [Cslib.DecisionTree.eval_node, hy_root] at hQ_y
                have hval : (cond b Q₁ Q₀).eval y = andSignedParity s c y := by
                  cases b <;> simpa using hQ_y
                rw [hval, Bool.eq_iff_iff]
                simp only [andSignedParity, decide_eq_true_eq]
                refine forall_congr' fun i ↦ ?_
                rcases eq_or_ne i i₀ with rfl | hne
                · simp only [s', ↓reduceDIte]
                  rw [parityOn_eq_xor_erase hj₀]
                  have hcong : parityOn ((s i).erase j₀) (fun j ↦ y ⟨i, j⟩) =
                      parityOn ((s i).erase j₀) (fun j ↦ z ⟨i, j⟩) :=
                    parityOn_congr fun j hj ↦ by
                      have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
                      have hq_ne : (⟨i, j⟩ : Σ k, κ k) ≠ ⟨i, j₀⟩ :=
                        fun he ↦ hj_ne (Sigma.mk.inj_iff.mp he |>.2 |> eq_of_heq)
                      simp [y, plan, hq_ne]
                  rw [hcong, hy_root]
                  cases b <;>
                    simp only [Bool.cond_false, Bool.cond_true, c₀, c₁, Function.update_self] <;>
                    cases c i <;>
                    cases parityOn ((s i).erase j₀) (fun j ↦ z ⟨i, j⟩) <;> decide
                · have hs'_eq : s' i = s i := dite_eq_right hne
                  have hc_eq : (cond b c₁ c₀) i = c i := by cases b <;> simp [c₀, c₁, hne]
                  rw [hs'_eq, hc_eq]
                  have hcong : parityOn (s i) (fun j ↦ y ⟨i, j⟩) =
                      parityOn (s i) (fun j ↦ z ⟨i, j⟩) :=
                    parityOn_congr fun j _ ↦ by
                      have hq_ne : (⟨i, j⟩ : Σ k, κ k) ≠ ⟨i₀, j₀⟩ :=
                        fun he ↦ hne (Sigma.mk.inj_iff.mp he |>.1)
                      simp [y, plan, hq_ne]
                  rw [hcong]
              have hr₀ : (∑ i : Fin (n + 1), ((s' i).card - 1)) + 1 ≤ Q₀.rank :=
                (ih_M M' hM'_lt s' hs' rfl c₀ (pullbackTree (plan false) Q₀)
                  (hcomp_b false)).trans (rank_pullbackTree_le _ Q₀)
              have hr₁ : (∑ i : Fin (n + 1), ((s' i).card - 1)) + 1 ≤ Q₁.rank :=
                (ih_M M' hM'_lt s' hs' rfl c₁ (pullbackTree (plan true) Q₁)
                  (hcomp_b true)).trans (rank_pullbackTree_le _ Q₁)
              have hsum_sub : (∑ i : Fin (n + 1), ((s' i).card - 1)) + 1 =
                  ∑ i : Fin (n + 1), ((s i).card - 1) := by
                have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (s' i).card - 1)
                  (Finset.mem_univ i₀)
                have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ (s i).card - 1)
                  (Finset.mem_univ i₀)
                have heq_rest : ∑ i ∈ Finset.univ.erase i₀, ((s' i).card - 1) =
                    ∑ i ∈ Finset.univ.erase i₀, ((s i).card - 1) :=
                  Finset.sum_congr rfl fun i hi ↦ by
                    rw [hs'_card_ne i (Finset.mem_erase.mp hi).1]
                omega
              rw [hsum_sub] at hr₀ hr₁
              have hmin := PaperLib.DecisionTree.one_add_min_rank_le_rank_node ⟨i₀, j₀⟩ Q₀ Q₁
              omega
            · have hs_sing : s i₀ = {j₀} :=
                Finset.eq_singleton_iff_unique_mem.mpr
                  ⟨hj₀, fun j hj ↦ Finset.card_le_one.mp hcard_eq.ge j hj j₀ hj₀⟩
              cases n with
              | zero =>
                have hi₀_eq : i₀ = 0 := Fin.ext (by have := i₀.2; omega)
                subst hi₀_eq
                have hsum0 : (∑ i : Fin 1, ((s i).card - 1)) + 1 = 1 := by
                  rw [Fin.sum_univ_one]; omega
                rw [hsum0]
                have := PaperLib.DecisionTree.one_add_min_rank_le_rank_node ⟨0, j₀⟩ Q₀ Q₁
                omega
              | succ n' =>
                let bGood : Bool := !c i₀
                have hbGood : (c i₀ ^^ bGood) = true := by dsimp [bGood]; cases c i₀ <;> rfl
                let rowIndex (i : Fin (n' + 2)) (h : i ≠ i₀) : Fin (n' + 1) :=
                  if hlt : i.1 < i₀.1 then ⟨i.1, by have := i₀.2; omega⟩
                  else ⟨i.1 - 1, by
                    have := i.2; have : i.1 ≠ i₀.1 := fun he ↦ h (Fin.ext he); omega⟩
                let rowEmbed (k : Fin (n' + 1)) : Fin (n' + 2) :=
                  if k.1 < i₀.1 then ⟨k.1, by have := k.2; omega⟩
                  else ⟨k.1 + 1, by have := k.2; omega⟩
                have hrow_ne : ∀ k, rowEmbed k ≠ i₀ := fun k ↦ by
                  dsimp [rowEmbed]; split_ifs <;> intro he <;> have := congrArg Fin.val he <;>
                    dsimp at this <;> omega
                have hrow_left : ∀ k, rowIndex (rowEmbed k) (hrow_ne k) = k := fun k ↦ by
                  dsimp [rowEmbed, rowIndex]
                  by_cases hlt : k.1 < i₀.1
                  · simp [hlt]
                  · have hnot : ¬ k.1 + 1 < i₀.1 := by omega
                    simp [hlt, hnot]
                have hrow_right : ∀ (i : Fin (n' + 2)) (h : i ≠ i₀),
                    rowEmbed (rowIndex i h) = i := fun i h ↦ by
                  have hval : i.1 ≠ i₀.1 := fun he ↦ h (Fin.ext he)
                  by_cases hlt : i.1 < i₀.1
                  · dsimp only [rowIndex]; rw [dite_eq_left hlt]
                    dsimp only [rowEmbed]; rw [ite_eq_left hlt]
                  · have hnot : ¬ i.1 - 1 < i₀.1 := by omega
                    dsimp only [rowIndex]; rw [dite_eq_right hlt]
                    dsimp only [rowEmbed]; rw [ite_eq_right hnot]
                    ext; dsimp; omega
                let κ' : Fin (n' + 1) → Type _ := fun k ↦ κ (rowEmbed k)
                let s' : (k : Fin (n' + 1)) → Finset (κ' k) := fun k ↦ s (rowEmbed k)
                let c' : Fin (n' + 1) → Bool := fun k ↦ c (rowEmbed k)
                let plan : (Σ i : Fin (n' + 2), κ i) → Bool ⊕ (Σ k : Fin (n' + 1), κ' k) :=
                  fun ⟨i, j⟩ ↦
                    if h : i = i₀ then Sum.inl bGood
                    else Sum.inr ⟨rowIndex i h, cast (congrArg κ (hrow_right i h).symm) j⟩
                let Qbranch := cond bGood Q₁ Q₀
                have hcomp' : (pullbackTree plan Qbranch).Computes (andSignedParity s' c') :=
                  fun z ↦ by
                    rw [eval_pullbackTree_planInput]
                    set y := planInput plan z
                    have hy_root : y ⟨i₀, j₀⟩ = bGood := by simp [y, plan]
                    have hQ_y := hQ y
                    rw [Cslib.DecisionTree.eval_node, hy_root] at hQ_y
                    have hval : Qbranch.eval y = andSignedParity s c y := by
                      dsimp [Qbranch]
                      rcases hb : bGood with _ | _ <;> (rw [hb] at hQ_y; exact hQ_y)
                    rw [hval, Bool.eq_iff_iff]
                    simp only [andSignedParity, decide_eq_true_eq]
                    have hrow_eq : ∀ k : Fin (n' + 1),
                        (c (rowEmbed k) ^^ parityOn (s (rowEmbed k)) fun j ↦ y ⟨rowEmbed k, j⟩) =
                          (c' k ^^ parityOn (s' k) fun j ↦ z ⟨k, j⟩) := fun k ↦ by
                      dsimp only [c', s']
                      congr 2; ext j
                      simp only [y, planInput_apply, plan, dite_eq_right (hrow_ne k), Sum.elim_inr]
                      congr 1
                      exact Sigma.ext (hrow_left k) (cast_heq _ j)
                    refine ⟨fun hall k ↦ ?_, fun hall i ↦ ?_⟩
                    · rw [← hrow_eq k]
                      exact hall (rowEmbed k)
                    · by_cases hi : i = i₀
                      · subst hi
                        rw [hs_sing, parityOn_singleton]
                        have hyj : y ⟨i, j₀⟩ = bGood := by simp [y, plan]
                        rw [hyj, hbGood]
                      · obtain ⟨k, rfl⟩ : ∃ k, rowEmbed k = i := ⟨rowIndex i hi, hrow_right i hi⟩
                        rw [hrow_eq k]
                        exact hall k
                have hbranch_rk :
                    (∑ k : Fin (n' + 1), ((s' k).card - 1)) + 1 ≤ Qbranch.rank :=
                  (ih_n (by omega) (∑ k, (s' k).card) s' (fun k ↦ hs (rowEmbed k)) rfl c'
                    (pullbackTree plan Qbranch) hcomp').trans (rank_pullbackTree_le plan Qbranch)
                have hsum_eq : ∑ k : Fin (n' + 1), ((s' k).card - 1) =
                    ∑ i : Fin (n' + 2), ((s i).card - 1) := by
                  have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ (s i).card - 1)
                    (Finset.mem_univ i₀)
                  rw [show (s i₀).card - 1 = 0 by omega, Nat.zero_add] at h2
                  rw [← h2]
                  have hri_congr : ∀ (i₁ i₂ : Fin (n' + 2)) (h₁ : i₁ ≠ i₀) (h₂ : i₂ ≠ i₀),
                      i₁ = i₂ → rowIndex i₁ h₁ = rowIndex i₂ h₂ := by
                    rintro i _ h₁ h₂ rfl; rfl
                  let emb : Fin (n' + 1) ↪ Fin (n' + 2) :=
                    ⟨rowEmbed, fun k₁ k₂ he ↦
                      (hrow_left k₁).symm.trans
                        ((hri_congr _ _ (hrow_ne k₁) (hrow_ne k₂) he).trans (hrow_left k₂))⟩
                  have herase : Finset.univ.erase i₀ = Finset.univ.map emb := by
                    ext i
                    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
                      true_and, emb]
                    exact ⟨fun hi ↦ ⟨rowIndex i hi, hrow_right i hi⟩,
                      fun ⟨k, hk⟩ ↦ hk ▸ hrow_ne k⟩
                  rw [herase, Finset.sum_map]; rfl
                rw [hsum_eq] at hbranch_rk
                have hle_node : Qbranch.rank ≤ (Cslib.DecisionTree.node ⟨i₀, j₀⟩ Q₀ Q₁).rank := by
                  dsimp [Qbranch]
                  cases bGood
                  · exact Cslib.DecisionTree.rank_left_le_rank_node _ Q₀ Q₁
                  · exact Cslib.DecisionTree.rank_right_le_rank_node _ Q₀ Q₁
                exact hbranch_rk.trans hle_node
          · let plan : (Σ i, κ i) → Bool ⊕ (Σ i, κ i) :=
              fun q ↦ if q = ⟨i₀, j₀⟩ then Sum.inl false else Sum.inr q
            have hcomp₀ : (pullbackTree plan Q₀).Computes (andSignedParity s c) := fun z ↦ by
              rw [eval_pullbackTree_planInput]
              set y := planInput plan z
              have hy_root : y ⟨i₀, j₀⟩ = false := by simp [y, plan]
              have hQ_y := hQ y
              rw [Cslib.DecisionTree.eval_node, hy_root, Bool.cond_false] at hQ_y
              rw [hQ_y, Bool.eq_iff_iff]
              simp only [andSignedParity, decide_eq_true_eq]
              refine forall_congr' fun i ↦ ?_
              have hcong : parityOn (s i) (fun j ↦ y ⟨i, j⟩) =
                  parityOn (s i) (fun j ↦ z ⟨i, j⟩) :=
                parityOn_congr fun j hj ↦ by
                  have hq_ne : (⟨i, j⟩ : Σ k, κ k) ≠ ⟨i₀, j₀⟩ := fun he ↦ by
                    obtain ⟨rfl, hje⟩ := Sigma.mk.inj_iff.mp he
                    exact hj₀ (eq_of_heq hje ▸ hj)
                  simp [y, plan, hq_ne]
              rw [hcong]
            have hK_lt : (pullbackTree plan Q₀).nodeCount < K := by
              have hle := nodeCount_pullbackTree_le plan Q₀
              simp only [Cslib.DecisionTree.nodeCount_node] at hK
              omega
            exact (ih_K _ hK_lt (pullbackTree plan Q₀) hcomp₀ rfl).trans
              ((rank_pullbackTree_le plan Q₀).trans
                (Cslib.DecisionTree.rank_left_le_rank_node _ Q₀ Q₁))

/-- **Lemma 4.7** (, heterogeneous form):
For `n ≥ 1`, `m_1, …, m_n ≥ 1`, and `g_i ∈ {Parity_{m_i}, ¬Parity_{m_i}}`,
`Rank(AND_n ∘ (g_1, …, g_n)) ≥ (∑_{i=1}^n (m_i - 1)) + 1`. -/
theorem lem_and_parity_lb_hcomp {n : ℕ} (hn : 1 ≤ n) {m : Fin n → ℕ} (hm : ∀ i, 1 ≤ m i)
    {g : (i : Fin n) → BooleanFunction (m i)}
    (hg : ∀ i, g i = parityFn (m i) ∨ g i = complFn (parityFn (m i))) :
    (∑ i : Fin n, (m i - 1)) + 1 ≤ dtRank (hcomp (andFn n) g) := by
  rw [dtRank_hcomp_eq_blockComp]
  let c : Fin n → Bool := fun i ↦ decide (g i ≠ parityFn (m i))
  let s : (i : Fin n) → Finset (Fin (m i)) := fun _ ↦ Finset.univ
  have heq : blockComp (andFn n) g = andSignedParity s c := by
    ext x
    rw [Bool.eq_iff_iff, blockComp_andFn_eq_true_iff]
    simp only [andSignedParity, decide_eq_true_eq]
    refine forall_congr' fun i ↦ ?_
    rcases hg i with hpar | hcompl
    · have hc : c i = false := decide_eq_false (not_not.mpr hpar)
      rw [hc, hpar, Bool.false_xor, parityFn_eq_parityOn]
    · by_cases hpeq : g i = parityFn (m i)
      · exact (complFn_ne_self (parityFn (m i)) (hcompl.symm.trans hpeq)).elim
      · have hc : c i = true := decide_eq_true hpeq
        dsimp only [s]
        rw [hc, hcompl, ← parityFn_eq_parityOn]
        change (!parityFn (m i) fun j ↦ x ⟨i, j⟩) = true ↔
          (true ^^ parityFn (m i) fun j ↦ x ⟨i, j⟩) = true
        cases parityFn (m i) (fun j ↦ x ⟨i, j⟩) <;> decide
  rw [heq]
  obtain ⟨Q, _, hQ, hrQ⟩ :=
    PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity (andSignedParity s c)
  have hrQ' : Q.rank = dtRank (andSignedParity s c) := hrQ
  rw [← hrQ']
  have hs : ∀ i, 1 ≤ (s i).card := fun i ↦ by simpa [s] using hm i
  have hbound := rank_andSignedParity_ge n hn (∑ i, (s i).card) s hs rfl c Q hQ
  simpa [s] using hbound

/-- **Lemma 4.7** (, homogeneous specialization):
For every `n, m ≥ 1`, `Rank(AND_n ∘ Parity_m) ≥ n * (m - 1) + 1`. -/
theorem lem_and_parity_lb {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    n * (m - 1) + 1 ≤ dtRank (comp (andFn n) (parityFn m)) := by
  rw [dtRank_comp_eq_blockComp, ← dtRank_hcomp_eq_blockComp]
  have h := lem_and_parity_lb_hcomp hn (m := fun _ : Fin n ↦ m) (fun _ ↦ hm)
    (g := fun _ ↦ parityFn m) (fun _ ↦ Or.inl rfl)
  simpa using h

/-- **Theorem 4.1**:
Exact rank formulas for `Tribes_{n, m}`, `Tribes^d_{n, m}` (`n ≥ 1, m ≥ 2`), and
`AND_n ∘ Parity_m` (`n, m ≥ 1`). -/
theorem thm_rank_tribes {n : ℕ} (hn : 1 ≤ n) :
    (∀ {m : ℕ}, 2 ≤ m → dtRank (tribes n m) = n ∧ dtRank (dualTribes n m) = n) ∧
      (∀ {m : ℕ}, 1 ≤ m → dtRank (comp (andFn n) (parityFn m)) = n * (m - 1) + 1) := by
  refine ⟨fun {m} hm ↦ ?_, fun {m} hm ↦ le_antisymm (lem_and_parity_ub hn hm)
    (lem_and_parity_lb hn hm)⟩
  have hd : dtRank (dualTribes n m) = n :=
    le_antisymm (lem_rank_tribes_ub hn (by omega)) (lem_rank_tribes_lb hn hm)
  exact ⟨(dtRank_tribes_eq_dualTribes).trans hd, hd⟩

/-! ## Section 8: Leaf-Size Lower Bound for `Tribes^d_{n, m}` (Lemma 8.1) -/

private lemma eq_on_queries_of_path_eq {ι β : Type*} [DecidableEq ι] (t : Cslib.DecisionTree ι β)
    {x y : ι → Bool} (hp : t.path x = t.path y) :
    ∀ k ∈ t.queries x, x k = y k := by
  induction t with
  | leaf _ => simp
  | node i l r ihl ihr =>
    simp only [Cslib.DecisionTree.path, List.cons.injEq] at hp
    obtain ⟨hxi, htail⟩ := hp
    intro k hk
    simp only [Cslib.DecisionTree.queries_node, Finset.mem_insert] at hk
    rcases hk with rfl | hk_sub
    · exact hxi
    · cases hx : x i
      · rw [hx, ← hxi] at htail
        rw [hx, Bool.cond_false] at hk_sub htail
        exact ihl htail k hk_sub
      · rw [hx, ← hxi] at htail
        rw [hx, Bool.cond_true] at hk_sub htail
        exact ihr htail k hk_sub

/-- **Lemma 8.1**:
For every `n, m ≥ 1`, every decision tree `t` computing `Tribes^d_{n, m}` has at least `m^n`
`1`-leaves and at least `n` `0`-leaves. -/
theorem lem_size_lb_tribes {n m : ℕ} (_hn : 1 ≤ n) (hm : 1 ≤ m)
    {t : Cslib.DecisionTree (Fin (n * m)) Bool} (ht : t.Computes (dualTribes n m)) :
    m ^ n ≤ PaperLib.DecisionTree.leafCountVal t true ∧
      n ≤ PaperLib.DecisionTree.leafCountVal t false := by
  -- `S₁`: `m^n` minimum-weight `1`-inputs with exactly one `true` per row.
  let x₁ (f : Fin n → Fin m) : BitString (n * m) :=
    fun k ↦ decide ((finProdFinEquiv.symm k).2 = f (finProdFinEquiv.symm k).1)
  have hx₁_apply : ∀ (f : Fin n → Fin m) (i : Fin n) (j : Fin m),
      x₁ f (finProdFinEquiv (i, j)) = decide (j = f i) := fun f i j ↦ by
    simp only [x₁, finProdFinEquiv.symm_apply_apply]
  have hx₁_inj : Function.Injective x₁ := fun f₁ f₂ heq ↦ by
    funext i
    have hk := congrFun heq (finProdFinEquiv (i, f₁ i))
    rw [hx₁_apply, hx₁_apply, decide_eq_true rfl, true_eq_decide_iff] at hk
    exact hk
  let S₁ : Finset (BitString (n * m)) := Finset.univ.image x₁
  have hS₁_card : S₁.card = m ^ n := by
    rw [Finset.card_image_of_injective _ hx₁_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hS₁_eval : ∀ x ∈ S₁, t.eval x = true := fun x hx ↦ by
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
    rw [ht, dualTribes_eq_true_iff]
    intro i
    exact ⟨f i, by rw [hx₁_apply, decide_eq_true rfl]⟩
  have hS₁_path : Set.InjOn t.path (S₁ : Set (BitString (n * m))) := by
    intro a ha b hb hp
    obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f₂, _, rfl⟩ := Finset.mem_image.mp hb
    congr 1
    funext i
    let k₀ := finProdFinEquiv (i, f₁ i)
    have hsens : dualTribes n m (Function.update (x₁ f₁) k₀ (!(x₁ f₁ k₀))) ≠
        dualTribes n m (x₁ f₁) := by
      have htrue : dualTribes n m (x₁ f₁) = true :=
        dualTribes_eq_true_iff.mpr fun i' ↦ ⟨f₁ i', by rw [hx₁_apply, decide_eq_true rfl]⟩
      have hfalse : dualTribes n m (Function.update (x₁ f₁) k₀ (!(x₁ f₁ k₀))) = false := by
        rw [← Bool.not_eq_true, dualTribes_eq_true_iff]
        push Not
        refine ⟨i, fun j ↦ ?_⟩
        by_cases hj : j = f₁ i
        · subst hj
          dsimp only [k₀]
          rw [Function.update_self, hx₁_apply, decide_eq_true rfl]
          decide
        · have hne_k : finProdFinEquiv (i, j) ≠ k₀ := fun he ↦
            hj (Prod.mk.inj (finProdFinEquiv.injective he)).2
          rw [Function.update_of_ne hne_k, hx₁_apply, decide_eq_false hj]
          decide
      rw [htrue, hfalse]
      decide
    have hmem_q : k₀ ∈ t.queries (x₁ f₁) :=
      Cslib.DecisionTree.subset_queries_of_forall_update_ne ht (S := {k₀})
        (fun k hk ↦ (Finset.mem_singleton.mp hk) ▸ hsens) (Finset.mem_singleton_self k₀)
    have heq_k₀ := eq_on_queries_of_path_eq t hp k₀ hmem_q
    dsimp only [k₀] at heq_k₀
    rw [hx₁_apply, hx₁_apply, decide_eq_true rfl, true_eq_decide_iff] at heq_k₀
    exact heq_k₀
  -- `S₀`: `n` maximum-weight `0`-inputs with one all-`false` row and `n - 1` all-`true` rows.
  let x₀ (i₀ : Fin n) : BitString (n * m) :=
    fun k ↦ decide ((finProdFinEquiv.symm k).1 ≠ i₀)
  have hx₀_apply : ∀ (i₀ i : Fin n) (j : Fin m),
      x₀ i₀ (finProdFinEquiv (i, j)) = decide (i ≠ i₀) := fun i₀ i j ↦ by
    simp only [x₀, finProdFinEquiv.symm_apply_apply]
  let j₀ : Fin m := ⟨0, hm⟩
  have hx₀_inj : Function.Injective x₀ := fun i₁ i₂ heq ↦ by
    have hk := congrFun heq (finProdFinEquiv (i₁, j₀))
    rw [hx₀_apply, hx₀_apply, decide_eq_false (not_not.mpr rfl), false_eq_decide_iff,
      not_not] at hk
    exact hk
  let S₀ : Finset (BitString (n * m)) := Finset.univ.image x₀
  have hS₀_card : S₀.card = n := by
    rw [Finset.card_image_of_injective _ hx₀_inj, Finset.card_univ, Fintype.card_fin]
  have hS₀_eval : ∀ x ∈ S₀, t.eval x = false := fun x hx ↦ by
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hx
    rw [ht, ← Bool.not_eq_true, dualTribes_eq_true_iff]
    push Not
    exact ⟨i₀, fun j ↦ by rw [hx₀_apply, decide_eq_false (not_not.mpr rfl)]; decide⟩
  have hS₀_path : Set.InjOn t.path (S₀ : Set (BitString (n * m))) := by
    intro a ha b hb hp
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hb
    congr 1
    let k₀ := finProdFinEquiv (i₁, j₀)
    have hsens : dualTribes n m (Function.update (x₀ i₁) k₀ (!(x₀ i₁ k₀))) ≠
        dualTribes n m (x₀ i₁) := by
      have hfalse : dualTribes n m (x₀ i₁) = false := by
        rw [← Bool.not_eq_true, dualTribes_eq_true_iff]
        push Not
        exact ⟨i₁, fun j ↦ by rw [hx₀_apply, decide_eq_false (not_not.mpr rfl)]; decide⟩
      have htrue : dualTribes n m (Function.update (x₀ i₁) k₀ (!(x₀ i₁ k₀))) = true := by
        rw [dualTribes_eq_true_iff]
        intro i'
        by_cases hi' : i' = i₁
        · subst hi'
          refine ⟨j₀, ?_⟩
          dsimp only [k₀]
          rw [Function.update_self, hx₀_apply, decide_eq_false (not_not.mpr rfl)]
          rfl
        · refine ⟨j₀, ?_⟩
          have hne_k : finProdFinEquiv (i', j₀) ≠ k₀ := fun he ↦
            hi' (Prod.mk.inj (finProdFinEquiv.injective he)).1
          rw [Function.update_of_ne hne_k, hx₀_apply, decide_eq_true hi']
      rw [hfalse, htrue]
      decide
    have hmem_q : k₀ ∈ t.queries (x₀ i₁) :=
      Cslib.DecisionTree.subset_queries_of_forall_update_ne ht (S := {k₀})
        (fun k hk ↦ (Finset.mem_singleton.mp hk) ▸ hsens) (Finset.mem_singleton_self k₀)
    have heq_k₀ := eq_on_queries_of_path_eq t hp k₀ hmem_q
    dsimp only [k₀] at heq_k₀
    rw [hx₀_apply, hx₀_apply, decide_eq_false (not_not.mpr rfl), false_eq_decide_iff,
      not_not] at heq_k₀
    exact heq_k₀
  exact ⟨le_trans (by rw [hS₁_card])
      (PaperLib.DecisionTree.card_le_leafCountVal_of_injOn_path t S₁ true hS₁_eval hS₁_path),
    le_trans (by rw [hS₀_card])
      (PaperLib.DecisionTree.card_le_leafCountVal_of_injOn_path t S₀ false hS₀_eval hS₀_path)⟩

/-- Total leaf-size lower bound `m^n + n ≤ DTSize(Tribes^d_{n, m}) = DTSize(Tribes_{n, m})`
(`n, m ≥ 1`) implied by Lemma 8.1. -/
theorem dtSize_tribes_ge {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    m ^ n + n ≤ dtSize (dualTribes n m) ∧ m ^ n + n ≤ dtSize (tribes n m) := by
  obtain ⟨t, _, ht, hs⟩ :=
    PaperLib.DecisionTree.exists_isReduced_computes_sizeComplexity (dualTribes n m)
  obtain ⟨h1, h0⟩ := lem_size_lb_tribes hn hm ht
  have hpart := PaperLib.DecisionTree.leafCountVal_false_add_true t
  have hd : m ^ n + n ≤ dtSize (dualTribes n m) := by
    have hs' : t.leafCount = dtSize (dualTribes n m) := hs
    rw [← hs']
    omega
  exact ⟨hd, dtSize_tribes_eq_dualTribes.symm ▸ hd⟩

end Papers.arxiv_2209_12877
