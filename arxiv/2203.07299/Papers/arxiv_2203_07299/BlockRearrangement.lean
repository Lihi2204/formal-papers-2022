module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lang, Aleš Nekvinda, "Embedding between
   Lebesgue and weak Lebesgue sequence spaces is strictly singular", arXiv:2203.07299 (v1),
   https://arxiv.org/abs/2203.07299. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07299.GlidingHump
public import Papers.arxiv_2203_07299.Preliminaries
public import Papers.arxiv_2203_07299.WeakLpSpace

import PaperLib.MeasureTheory.Function.CalderonNormability
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.Finset.Card

/-!
# Zero-Filled Block Rearrangement and Weak-`ℓ_p` Estimate

This module formalizes the inductive gliding-hump block tower and the zero-filled auxiliary
sequence $\widetilde{z}_N$ from Section 3 of Jan Lang and Aleš Nekvinda, *Embedding between Lebesgue
and weak Lebesgue sequence spaces is strictly singular* (`arXiv:2203.07299v1`), in Lean with
standard axioms:

1. **Gliding-hump block tower (`GlidingHumpTower`, `buildGlidingHumpTower`)**: inductively
   constructs cutoffs `0 = n_0 < n_1 < n_2 < ...`, unit vectors `u_k ∈ tailSubspace X (n_k)`,
   prefix truncations `v_k = lpPrefixCLM p (n_{k+1}) u_k`, tail remainders
   `w_k = lpTailCLM p (n_{k+1}) u_k`, and nonzero block minima `b_k`, using 0-based `k : ℕ` so
   block `k` lives in `Set.Ico (n k) (n (k + 1))`.
2. **Zero-filled sequence (`filledBlock`, `filledSum`)**: fills coordinates where `v_k i = 0` inside
   `Set.Ico (n k) (n (k + 1))` with `(n (k + 1) - n k) ^ (-1 / p)`, proves pointwise domination
   `|v_k i| ≤ filledBlock ...`, inter-block monotonicity across adjacent intervals, and exact
   rearrangement bounds showing `weakLpSeqQuasiNorm p (filledSum T N) ≤ 2 ^ (1 + 1 / p)`
   uniformly in `N : ℕ`.
3. **Uniform `ℓ_{p,∞}` bound vs diverging `ℓ_p` norm**: combines the triangle inequality in
   `WeakLpSeq p`, Calderón's norm equivalence, and `filledSum` domination to obtain a uniform bound
   on `‖lpToWeakLpCLM p hp (∑ k ∈ Finset.range N, T.u k)‖` while
   `‖∑ k ∈ Finset.range N, T.u k‖ ≥ (1 - δ) * N ^ (1 / p) - δ`.

## Main declarations

* `Papers.arxiv_2203_07299.blockMinNonzero`, `Papers.arxiv_2203_07299.GlidingHumpTower`,
  `Papers.arxiv_2203_07299.buildGlidingHumpTower`
* `Papers.arxiv_2203_07299.filledBlock`, `Papers.arxiv_2203_07299.filledSum`
* `Papers.arxiv_2203_07299.filledBlock_antitone_interblock`,
  `Papers.arxiv_2203_07299.seqRearrangement_filledSum_eq_block`
* `Papers.arxiv_2203_07299.weakLpSeqQuasiNorm_filledSum_le`,
  `Papers.arxiv_2203_07299.norm_weakLp_sum_u_le`,
  `Papers.arxiv_2203_07299.norm_lp_sum_u_ge`

## Source correspondence

Corresponds to `arXiv:2203.07299v1`, Section 3, Theorem 3.1.
-/

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal lp

namespace Papers.arxiv_2203_07299

@[expose] public section

/-! ### 1. Nonzero Block Minimum and Inductive Gliding-Hump Tower -/

/-- Minimum nonzero magnitude of `v` on `[n, m)`, defaulting to `1` if `v` vanishes identically
on `[n, m)`. -/
noncomputable def blockMinNonzero (v : ℕ → ℝ) (n m : ℕ) : ℝ :=
  let s := (Finset.Ico n m).filter fun i ↦ v i ≠ 0
  if h : s.Nonempty then s.inf' h fun i ↦ |v i| else 1

/-- Strict positivity of `blockMinNonzero v n m` when `supp v ⊆ [n, m)` and `0 < ‖v‖`. -/
theorem blockMinNonzero_pos_of_norm_pos {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {v : lp (fun _ : ℕ ↦ ℝ) p} {n m : ℕ} (hsupp : Function.support (v : ℕ → ℝ) ⊆ Set.Ico n m)
    (hv_pos : 0 < ‖v‖) : 0 < blockMinNonzero v n m := by
  let s := (Finset.Ico n m).filter fun i ↦ v i ≠ 0
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hv0 : v = 0 := lp.ext (funext fun i ↦ by
      by_cases hi : i ∈ Set.Ico n m
      · by_contra hne
        have him : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hi, hne⟩
        rw [h] at him; exact Finset.notMem_empty _ him
      · by_contra hne; exact hi (hsupp (Function.mem_support.mpr hne)))
    rw [hv0, norm_zero] at hv_pos; exact lt_irrefl 0 hv_pos
  have hdef : blockMinNonzero v n m = s.inf' hs_ne fun i ↦ |v i| := by
    simp [blockMinNonzero, s, hs_ne]
  rw [hdef, Finset.lt_inf'_iff]
  exact fun i hi ↦ abs_pos.mpr (Finset.mem_filter.mp hi).2

/-- `blockMinNonzero v n m` bounds `|v i|` below at every nonzero coordinate `i ∈ [n, m)`. -/
theorem blockMinNonzero_le_abs {v : ℕ → ℝ} {n m i : ℕ}
    (hi : i ∈ Set.Ico n m) (hne : v i ≠ 0) :
    blockMinNonzero v n m ≤ |v i| := by
  let s := (Finset.Ico n m).filter fun j ↦ v j ≠ 0
  have him : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hi, hne⟩
  have hs_ne : s.Nonempty := ⟨i, him⟩
  have hdef : blockMinNonzero v n m = s.inf' hs_ne fun j ↦ |v j| := by
    simp [blockMinNonzero, s, hs_ne]
  rw [hdef]; exact Finset.inf'_le _ him

/-- Inductive gliding-hump block tower in an infinite-dimensional subspace `X ≤ ℓ_p`.
Block `k` has prefix `v k = lpPrefixCLM p (n (k + 1)) (u k)` supported in `[n k, n (k + 1))`. -/
structure GlidingHumpTower {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) (δ : ℝ) where
  /-- Strictly increasing cutoffs with `n 0 = 0` and `2 * n k < n (k + 1)`. -/
  n : ℕ → ℕ
  /-- Unit vectors `u k ∈ tailSubspace X (n k)`. -/
  u : ℕ → lp (fun _ : ℕ ↦ ℝ) p
  /-- `n 0 = 0`. -/
  n_zero : n 0 = 0
  /-- Geometric length growth `2 * n k < n (k + 1)`. -/
  two_mul_lt : ∀ k, 2 * n k < n (k + 1)
  /-- Strict monotonicity `n k < n (k + 1)`. -/
  lt_succ : ∀ k, n k < n (k + 1)
  /-- Tail containment `u k ∈ tailSubspace X (n k)`. -/
  u_mem : ∀ k, u k ∈ tailSubspace X (n k)
  /-- Unit normalization `‖u k‖ = 1`. -/
  u_norm : ∀ k, ‖u k‖ = 1
  /-- Prefix norm lower bound `1 - δ ≤ ‖lpPrefixCLM p (n (k + 1)) (u k)‖`. -/
  v_norm_ge : ∀ k, 1 - δ ≤ ‖lpPrefixCLM p (n (k + 1)) (u k)‖
  /-- Prefix norm upper bound `‖lpPrefixCLM p (n (k + 1)) (u k)‖ ≤ 1`. -/
  v_norm_le : ∀ k, ‖lpPrefixCLM p (n (k + 1)) (u k)‖ ≤ 1
  /-- Tail norm bound `‖lpTailCLM p (n (k + 1)) (u k)‖ ≤ δ / 2 ^ (k + 1)`. -/
  w_norm_le : ∀ k, ‖lpTailCLM p (n (k + 1)) (u k)‖ ≤ δ / (2 : ℝ) ^ (k + 1)
  /-- Block support containment `supp (lpPrefixCLM p (n (k + 1)) (u k)) ⊆ [n k, n (k + 1))`. -/
  v_supp : ∀ k, Function.support (lpPrefixCLM p (n (k + 1)) (u k) : ℕ → ℝ) ⊆
    Set.Ico (n k) (n (k + 1))
  /-- Inter-block coordinate decay bound for `v (k + 1)`. -/
  v_succ_le : ∀ k j, |lpPrefixCLM p (n (k + 2)) (u (k + 1)) j| ≤
    min (blockMinNonzero (lpPrefixCLM p (n (k + 1)) (u k)) (n k) (n (k + 1)))
      ((n (k + 1) - n k : ℝ) ^ (-1 / p.toReal))
  /-- Block length growth `(n (k + 2) - n (k + 1)) ^ (-1 / p) ≤ b_k`. -/
  len_succ_le_min : ∀ k,
    ((n (k + 2) - n (k + 1) : ℝ) ^ (-1 / p.toReal)) ≤
      blockMinNonzero (lpPrefixCLM p (n (k + 1)) (u k)) (n k) (n (k + 1))

private lemma exists_nat_rpow_neg_le {r : ℝ} (hr : 0 < r) {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ N : ℕ, n < N ∧ ((N - n : ℝ) ^ (-1 / r)) ≤ b := by
  obtain ⟨M, hM⟩ := exists_nat_ge (b ^ (-r))
  refine ⟨n + max 1 M, by omega, ?_⟩
  have hsub : ((n + max 1 M : ℕ) - n : ℝ) = (max 1 M : ℕ) := by push_cast; ring
  rw [hsub]
  have hbase : b ^ (-r) ≤ (max 1 M : ℕ) := hM.trans (Nat.cast_le.mpr (le_max_right 1 M))
  have h1 : ((max 1 M : ℕ) : ℝ) ^ (-1 / r) ≤ (b ^ (-r)) ^ (-1 / r) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hb _) hbase
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have h2 : (b ^ (-r)) ^ (-1 / r) = b := by
    rw [← Real.rpow_mul hb.le, show -r * (-1 / r) = 1 by field_simp, Real.rpow_one]
  exact h1.trans_eq h2

private structure TowerState {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) (δ : ℝ) (k : ℕ) where
  nPrev : ℕ
  nCur : ℕ
  uCur : lp (fun _ : ℕ ↦ ℝ) p
  two_mul_lt : 2 * nPrev < nCur
  lt_cur : nPrev < nCur
  u_mem : uCur ∈ tailSubspace X nPrev
  u_norm : ‖uCur‖ = 1
  v_norm_ge : 1 - δ ≤ ‖lpPrefixCLM p nCur uCur‖
  v_norm_le : ‖lpPrefixCLM p nCur uCur‖ ≤ 1
  w_norm_le : ‖lpTailCLM p nCur uCur‖ ≤ δ / (2 : ℝ) ^ (k + 1)
  v_supp : Function.support (lpPrefixCLM p nCur uCur : ℕ → ℝ) ⊆ Set.Ico nPrev nCur

private noncomputable def towerStep {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) (hX : ¬ Module.Finite ℝ X)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) (S : TowerState X δ k) :
    { T : TowerState X δ (k + 1) //
      T.nPrev = S.nCur ∧
      (∀ j, |lpPrefixCLM p T.nCur T.uCur j| ≤
        min (blockMinNonzero (lpPrefixCLM p S.nCur S.uCur) S.nPrev S.nCur)
          ((S.nCur - S.nPrev : ℝ) ^ (-1 / p.toReal))) ∧
      ((T.nCur - S.nCur : ℝ) ^ (-1 / p.toReal)) ≤
        blockMinNonzero (lpPrefixCLM p S.nCur S.uCur) S.nPrev S.nCur } := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  let v := lpPrefixCLM p S.nCur S.uCur
  have hv_pos : 0 < ‖v‖ := h1mδ.trans_le S.v_norm_ge
  let b : ℝ := blockMinNonzero v S.nPrev S.nCur
  have hb_pos : 0 < b := blockMinNonzero_pos_of_norm_pos S.v_supp hv_pos
  have hlen_pos : 0 < (S.nCur - S.nPrev : ℝ) := by
    have : S.nPrev < S.nCur := S.lt_cur; exact sub_pos.mpr (by exact_mod_cast this)
  let ε : ℝ := min b ((S.nCur - S.nPrev : ℝ) ^ (-1 / p.toReal))
  have hε_pos : 0 < ε := lt_min hb_pos (Real.rpow_pos_of_pos hlen_pos _)
  have hN₀_ex := exists_nat_rpow_neg_le hp_pos hb_pos S.nCur
  let N₀ : ℕ := Classical.choose hN₀_ex
  have hN₀_gt : S.nCur < N₀ := (Classical.choose_spec hN₀_ex).1
  have hN₀_le : ((N₀ - S.nCur : ℝ) ^ (-1 / p.toReal)) ≤ b := (Classical.choose_spec hN₀_ex).2
  have hδk0 : 0 < δ / (2 : ℝ) ^ (k + 2) := by positivity
  have hδk1 : δ / (2 : ℝ) ^ (k + 2) < 1 :=
    (div_le_self hδ0.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans_lt hδ1
  let hblk := exists_gliding_hump_block hp X hX S.nCur N₀ hε_pos hδk0 hδk1
  let m : ℕ := Classical.choose hblk
  let u' : lp (fun _ : ℕ ↦ ℝ) p := (Classical.choose_spec hblk).choose
  have hm := (Classical.choose_spec hblk).choose_spec
  have hlt_m : S.nCur < m := lt_of_lt_of_le hN₀_gt hm.2.2.2.1
  have hv'_ge : 1 - δ ≤ ‖lpPrefixCLM p m u'‖ := by
    have hdiv : δ / (2 : ℝ) ^ (k + 2) ≤ δ :=
      div_le_self hδ0.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    linarith [hm.2.2.2.2.2.2.1]
  have hlen_m : ((m - S.nCur : ℝ) ^ (-1 / p.toReal)) ≤ b := by
    have hm_ge : N₀ ≤ m := hm.2.2.2.1
    have hsub_le : (N₀ - S.nCur : ℝ) ≤ (m - S.nCur : ℝ) := by
      linarith [show (N₀ : ℝ) ≤ m from Nat.cast_le.mpr hm_ge]
    exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (by exact_mod_cast hN₀_gt)) hsub_le
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))).trans hN₀_le
  refine ⟨⟨S.nCur, m, u', hm.2.2.1, hlt_m, hm.1, hm.2.1, hv'_ge, hm.2.2.2.2.2.2.2.1,
    by simpa only [show k + 1 + 1 = k + 2 from rfl] using hm.2.2.2.2.2.2.2.2, hm.2.2.2.2.1⟩,
    rfl, hm.2.2.2.2.2.1, hlen_m⟩

end

public section

/-- Existence of a `GlidingHumpTower` inside any infinite-dimensional subspace `X ≤ ℓ_p`
(`1 ≤ p < ∞`) for any `0 < δ < 1`. -/
noncomputable def buildGlidingHumpTower {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) (hX : ¬ Module.Finite ℝ X)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    GlidingHumpTower X δ := by
  let S0 : TowerState X δ 0 :=
    let h0 := exists_gliding_hump_block hp X hX 0 1 zero_lt_one (half_pos hδ0) (by linarith)
    let n₁ : ℕ := Classical.choose h0
    let u₀ : lp (fun _ : ℕ ↦ ℝ) p := (Classical.choose_spec h0).choose
    have hm0 := (Classical.choose_spec h0).choose_spec
    { nPrev := 0
      nCur := n₁
      uCur := u₀
      two_mul_lt := hm0.2.2.1
      lt_cur := Nat.lt_of_lt_of_le (by omega) hm0.2.2.1
      u_mem := hm0.1
      u_norm := hm0.2.1
      v_norm_ge := by linarith [hm0.2.2.2.2.2.2.1]
      v_norm_le := hm0.2.2.2.2.2.2.2.1
      w_norm_le := by simpa only [zero_add, pow_one] using hm0.2.2.2.2.2.2.2.2
      v_supp := hm0.2.2.2.2.1 }
  let seq : ∀ k : ℕ, TowerState X δ k := fun k ↦
    Nat.rec S0 (fun m S ↦ (towerStep hp X hX hδ0 hδ1 m S).1) k
  have hstep_eq : ∀ k : ℕ, seq (k + 1) = (towerStep hp X hX hδ0 hδ1 k (seq k)).1 := fun _ ↦ rfl
  have hprev : ∀ k : ℕ, (seq (k + 1)).nPrev = (seq k).nCur := fun k ↦
    (towerStep hp X hX hδ0 hδ1 k (seq k)).2.1
  refine
    { n := fun k ↦ (seq k).nPrev
      u := fun k ↦ (seq k).uCur
      n_zero := rfl
      two_mul_lt := fun k ↦ by
        have := (seq k).two_mul_lt; rwa [← hprev k] at this
      lt_succ := fun k ↦ by
        have := (seq k).lt_cur; rwa [← hprev k] at this
      u_mem := fun k ↦ (seq k).u_mem
      u_norm := fun k ↦ (seq k).u_norm
      v_norm_ge := fun k ↦ by
        have := (seq k).v_norm_ge; rwa [← hprev k] at this
      v_norm_le := fun k ↦ by
        have := (seq k).v_norm_le; rwa [← hprev k] at this
      w_norm_le := fun k ↦ by
        have := (seq k).w_norm_le; rwa [← hprev k] at this
      v_supp := fun k ↦ by
        have := (seq k).v_supp; rwa [← hprev k] at this
      v_succ_le := fun k j ↦ by
        have hst := (towerStep hp X hX hδ0 hδ1 k (seq k)).2.2.1 j
        have h1 : (seq (k + 1)).nPrev = (seq k).nCur := hprev k
        have h2 : (seq (k + 2)).nPrev = ((towerStep hp X hX hδ0 hδ1 k (seq k)).1).nCur := by
          rw [hprev (k + 1), ← hstep_eq k]
        have hu : (seq (k + 1)).uCur = ((towerStep hp X hX hδ0 hδ1 k (seq k)).1).uCur := by
          rw [← hstep_eq k]
        rw [h2, hu, h1]
        exact hst
      len_succ_le_min := fun k ↦ by
        have hst := (towerStep hp X hX hδ0 hδ1 k (seq k)).2.2.2
        have h1 : (seq (k + 1)).nPrev = (seq k).nCur := hprev k
        have h2 : (seq (k + 2)).nPrev = ((towerStep hp X hX hδ0 hδ1 k (seq k)).1).nCur := by
          rw [hprev (k + 1), ← hstep_eq k]
        rw [h2, h1]
        exact hst }

end

@[expose] public section

namespace GlidingHumpTower

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}

/-- Prefix truncation `v_k = P_{n_{k+1}} u_k`. -/
noncomputable def v (T : GlidingHumpTower X δ) (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) p :=
  lpPrefixCLM p (T.n (k + 1)) (T.u k)

/-- Tail remainder `w_k = R_{n_{k+1}} u_k`. -/
noncomputable def w (T : GlidingHumpTower X δ) (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) p :=
  lpTailCLM p (T.n (k + 1)) (T.u k)

/-- Nonzero minimum `b_k` on block `[n_k, n_{k+1})`. -/
noncomputable def b (T : GlidingHumpTower X δ) (k : ℕ) : ℝ :=
  blockMinNonzero (T.v k) (T.n k) (T.n (k + 1))

/-- Decomposition `v_k + w_k = u_k` at block `k`. -/
theorem v_add_w (T : GlidingHumpTower X δ) (k : ℕ) : T.v k + T.w k = T.u k :=
  lpPrefixCLM_add_lpTailCLM p (T.n (k + 1)) (T.u k)

/-- Strict monotonicity of the tower cutoffs `T.n`. -/
theorem n_strictMono (T : GlidingHumpTower X δ) : StrictMono T.n :=
  strictMono_nat_of_lt_succ T.lt_succ

/-- Monotonicity of the tower cutoffs `T.n`. -/
theorem n_mono (T : GlidingHumpTower X δ) : Monotone T.n := T.n_strictMono.monotone

/-- Positivity of `T.n (k + 1)` for every `k : ℕ`. -/
theorem n_pos_succ (T : GlidingHumpTower X δ) (k : ℕ) : 0 < T.n (k + 1) :=
  (Nat.zero_le (T.n k)).trans_lt (T.lt_succ k)

/-- Successive block lengths `T.n (k + 1) - T.n k` are nondecreasing. -/
theorem two_mul_sub_le_succ_sub (T : GlidingHumpTower X δ) (k : ℕ) :
    T.n (k + 1) - T.n k ≤ T.n (k + 2) - T.n (k + 1) := by
  have h1 : 2 * T.n (k + 1) < T.n (k + 2) := T.two_mul_lt (k + 1)
  have h2 : T.n k < T.n (k + 1) := T.lt_succ k
  omega

/-- Pairwise disjointness of the supports of `T.v k` over `k < N`. -/
theorem v_pairwiseDisjoint (T : GlidingHumpTower X δ) (N : ℕ) :
    (Finset.range N : Set ℕ).PairwiseDisjoint fun k ↦ Function.support (T.v k : ℕ → ℝ) := by
  intro k₁ _ k₂ _ hne
  refine Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
  have h1 := T.v_supp k₁ hi₁
  have h2 := T.v_supp k₂ hi₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact not_lt_of_ge ((T.n_mono (Nat.succ_le_of_lt hlt)).trans h2.1) h1.2
  · exact not_lt_of_ge ((T.n_mono (Nat.succ_le_of_lt hlt)).trans h1.1) h2.2

end GlidingHumpTower

/-! ### 2. Zero-Filled Blocks `filledBlock` and `filledSum` -/

/-- Zero-filled auxiliary block sequence `\widetilde{v}_k`: equals
`|v_k j| + (n_{k+1} - n_k)^{-1/p}` when `j ∈ [n_k, n_{k+1})` and `v_k j = 0`, equals `|v_k j|`
when `j ∈ [n_k, n_{k+1})` and `v_k j ≠ 0`, and equals `0` outside `[n_k, n_{k+1})`. -/
noncomputable def filledBlock {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) (k j : ℕ) : ℝ :=
  if j ∈ Set.Ico (T.n k) (T.n (k + 1)) then
    |T.v k j| + if T.v k j = 0 then ((T.n (k + 1) - T.n k : ℝ) ^ (-1 / p.toReal)) else 0
  else 0

/-- Partial sum `\widetilde{z}_N = ∑_{k < N} \widetilde{v}_k` of the zero-filled blocks. -/
noncomputable def filledSum {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) (N j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, filledBlock T k j

/-- Definitional unfolding of `filledBlock`. -/
theorem filledBlock_def {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) (k j : ℕ) :
    filledBlock T k j =
      if j ∈ Set.Ico (T.n k) (T.n (k + 1)) then
        |T.v k j| + if T.v k j = 0 then ((T.n (k + 1) - T.n k : ℝ) ^ (-1 / p.toReal)) else 0
      else 0 := rfl

/-- Definitional unfolding of `filledSum`. -/
theorem filledSum_def {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) (N j : ℕ) :
    filledSum T N j = ∑ k ∈ Finset.range N, filledBlock T k j := rfl

/-- Nonnegativity of `filledBlock T k j`. -/
theorem filledBlock_nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) (k j : ℕ) : 0 ≤ filledBlock T k j := by
  have hlen : (0 : ℝ) ≤ T.n (k + 1) - T.n k :=
    sub_nonneg.mpr (by exact_mod_cast (T.lt_succ k).le)
  dsimp only [filledBlock]
  split_ifs <;> positivity

/-- Strict positivity of `filledBlock T k j` inside the interval `[n_k, n_{k+1})`. -/
theorem filledBlock_pos_of_mem_Ico {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) {k j : ℕ} (hj : j ∈ Set.Ico (T.n k) (T.n (k + 1))) :
    0 < filledBlock T k j := by
  have hlen : 0 < (T.n (k + 1) - T.n k : ℝ) := by
    have : T.n k < T.n (k + 1) := T.lt_succ k; exact sub_pos.mpr (by exact_mod_cast this)
  dsimp only [filledBlock]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
  by_cases h0 : T.v k j = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim, h0, abs_zero, zero_add]
    exact Real.rpow_pos_of_pos hlen _
  · rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim, add_zero]
    exact abs_pos.mpr h0

/-- `filledBlock T k j` vanishes outside `[n_k, n_{k+1})`. -/
theorem filledBlock_eq_zero_of_notMem {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) {k j : ℕ} (hj : j ∉ Set.Ico (T.n k) (T.n (k + 1))) :
    filledBlock T k j = 0 := by
  dsimp only [filledBlock]; exact ite_eq_right_iff.mpr fun h ↦ (hj h).elim

/-- Pointwise domination `|T.v k j| ≤ filledBlock T k j`. -/
theorem abs_v_le_filledBlock {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) (k j : ℕ) : |T.v k j| ≤ filledBlock T k j := by
  by_cases hj : j ∈ Set.Ico (T.n k) (T.n (k + 1))
  · dsimp only [filledBlock]; rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
    split_ifs <;> linarith [Real.rpow_nonneg (sub_nonneg.mpr
      (by exact_mod_cast (T.lt_succ k).le : (T.n k : ℝ) ≤ T.n (k + 1))) (-1 / p.toReal)]
  · have hv0 : T.v k j = 0 := Function.notMem_support.mp fun h ↦ hj (T.v_supp k h)
    rw [hv0, abs_zero]; exact filledBlock_nonneg T k j

/-- Nonnegativity of `filledSum T N j`. -/
theorem filledSum_nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) (N j : ℕ) : 0 ≤ filledSum T N j :=
  Finset.sum_nonneg fun _ _ ↦ filledBlock_nonneg T _ j

/-- Pointwise domination of `∑_{k < N} T.v k` by `filledSum T N`. -/
theorem abs_sum_v_le_filledSum {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) (N j : ℕ) :
    |(∑ k ∈ Finset.range N, T.v k) j| ≤ filledSum T N j := by
  have hsum : (∑ k ∈ Finset.range N, T.v k) j = ∑ k ∈ Finset.range N, T.v k j := by
    change ((∑ k ∈ Finset.range N, T.v k : lp (fun _ : ℕ ↦ ℝ) p) : ℕ → ℝ) j = _
    rw [lp.coeFn_sum]; simp
  rw [hsum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ ↦ abs_v_le_filledBlock T k j)

/-- On `[n_k, n_{k+1})` (`k < N`), `filledSum T N` agrees with `filledBlock T k`. -/
theorem filledSum_eq_filledBlock {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) {N k j : ℕ} (hk : k < N)
    (hj : j ∈ Set.Ico (T.n k) (T.n (k + 1))) :
    filledSum T N j = filledBlock T k j := by
  refine Finset.sum_eq_single k ?_ ?_
  · intro m _ hmk
    refine filledBlock_eq_zero_of_notMem T fun hm ↦ ?_
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · exact not_lt_of_ge ((T.n_mono (Nat.succ_le_of_lt hlt)).trans hj.1) hm.2
    · exact not_lt_of_ge ((T.n_mono (Nat.succ_le_of_lt hgt)).trans hm.1) hj.2
  · intro hkN; exact absurd (Finset.mem_range.mpr hk) hkN

/-- `filledSum T N j` vanishes for `j ≥ T.n N`. -/
theorem filledSum_eq_zero_of_ge {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) {N j : ℕ} (hj : T.n N ≤ j) :
    filledSum T N j = 0 := by
  refine Finset.sum_eq_zero fun k hk ↦ filledBlock_eq_zero_of_notMem T fun hmem ↦ ?_
  have hle : T.n (k + 1) ≤ T.n N := T.n_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
  exact not_lt_of_ge (hle.trans hj) hmem.2

private lemma exists_block_of_lt {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) {N j : ℕ} (hj : j < T.n N) :
    ∃ k < N, j ∈ Set.Ico (T.n k) (T.n (k + 1)) := by
  induction N with
  | zero => simp [T.n_zero] at hj
  | succ N ih =>
    by_cases hjN : j < T.n N
    · obtain ⟨k, hk, hmem⟩ := ih hjN; exact ⟨k, hk.trans (Nat.lt_succ_self N), hmem⟩
    · exact ⟨N, Nat.lt_succ_self N, not_lt.mp hjN, hj⟩

/-- Exact support `supp (filledSum T N) = [0, T.n N)`. -/
theorem support_filledSum_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) (N : ℕ) :
    Function.support (filledSum T N) = Set.Ico 0 (T.n N) := by
  ext j
  rw [Function.mem_support, Set.mem_Ico, ne_eq]
  refine ⟨fun hne ↦ ⟨Nat.zero_le j, ?_⟩, fun ⟨_, hj⟩ ↦ ?_⟩
  · by_contra! hge; exact hne (filledSum_eq_zero_of_ge T hge)
  · obtain ⟨k, hk, hmem⟩ := exists_block_of_lt T hj
    rw [filledSum_eq_filledBlock T hk hmem]
    exact (filledBlock_pos_of_mem_Ico T hmem).ne'

/-- Inter-block monotonicity: every entry of block `k + 1` is at most every entry of block `k`. -/
theorem filledBlock_antitone_interblock {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) {k i j : ℕ}
    (hi : i ∈ Set.Ico (T.n k) (T.n (k + 1))) (hj : j ∈ Set.Ico (T.n (k + 1)) (T.n (k + 2))) :
    filledBlock T (k + 1) j ≤ filledBlock T k i := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hlen_k : 0 < (T.n (k + 1) - T.n k : ℝ) := by
    have : T.n k < T.n (k + 1) := T.lt_succ k; exact sub_pos.mpr (by exact_mod_cast this)
  have hlen_k1 : (T.n (k + 1) - T.n k : ℝ) ≤ (T.n (k + 2) - T.n (k + 1) : ℝ) := by
    have h2 : T.n k < T.n (k + 1) := T.lt_succ k
    have h3 : T.n (k + 1) < T.n (k + 2) := T.lt_succ (k + 1)
    have h4 : T.n (k + 1) - T.n k ≤ T.n (k + 2) - T.n (k + 1) := T.two_mul_sub_le_succ_sub k
    have h4' : ((T.n (k + 1) - T.n k : ℕ) : ℝ) ≤ ((T.n (k + 2) - T.n (k + 1) : ℕ) : ℝ) :=
      by exact_mod_cast h4
    rwa [Nat.cast_sub h2.le, Nat.cast_sub h3.le] at h4'
  have hrpow_mono : ((T.n (k + 2) - T.n (k + 1) : ℝ) ^ (-1 / p.toReal)) ≤
      ((T.n (k + 1) - T.n k : ℝ) ^ (-1 / p.toReal)) :=
    Real.rpow_le_rpow_of_nonpos hlen_k hlen_k1
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  dsimp only [filledBlock]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
  have hsucc := T.v_succ_le k j
  have hmin : ((T.n (k + 2) - T.n (k + 1) : ℝ) ^ (-1 / p.toReal)) ≤ T.b k := T.len_succ_le_min k
  by_cases hvi : T.v k i = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hvi).elim, hvi, abs_zero, zero_add]
    by_cases hvj : T.v (k + 1) j = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hvj).elim, hvj, abs_zero, zero_add]; exact hrpow_mono
    · rw [ite_eq_right_iff.mpr fun h ↦ (hvj h).elim, add_zero]
      exact hsucc.trans (min_le_right _ _)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hvi h).elim, add_zero]
    have hbi : T.b k ≤ |T.v k i| := blockMinNonzero_le_abs hi hvi
    by_cases hvj : T.v (k + 1) j = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hvj).elim, hvj, abs_zero, zero_add]; exact hmin.trans hbi
    · rw [ite_eq_right_iff.mpr fun h ↦ (hvj h).elim, add_zero]
      exact (hsucc.trans (min_le_left _ _)).trans hbi

/-- Transitive inter-block monotonicity of `filledSum T N` across blocks `k₁ < k₂ < N`. -/
theorem filledSum_antitone_interblock {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) {N k₁ k₂ i j : ℕ}
    (hk : k₁ < k₂) (hk₂ : k₂ < N)
    (hi : i ∈ Set.Ico (T.n k₁) (T.n (k₁ + 1))) (hj : j ∈ Set.Ico (T.n k₂) (T.n (k₂ + 1))) :
    filledSum T N j ≤ filledSum T N i := by
  have hk₁ : k₁ < N := hk.trans hk₂
  rw [filledSum_eq_filledBlock T hk₁ hi, filledSum_eq_filledBlock T hk₂ hj]
  have hchain : ∀ d : ℕ, ∀ m r l,
      l ∈ Set.Ico (T.n m) (T.n (m + 1)) →
      r ∈ Set.Ico (T.n (m + d + 1)) (T.n (m + d + 2)) →
      filledBlock T (m + d + 1) r ≤ filledBlock T m l := by
    intro d
    induction d with
    | zero =>
      intro m r l hl hr
      exact filledBlock_antitone_interblock hp T hl hr
    | succ d ih =>
      intro m r l hl hr
      have hmid : T.n (m + d + 1) ∈ Set.Ico (T.n (m + d + 1)) (T.n (m + d + 2)) :=
        ⟨le_rfl, T.lt_succ (m + d + 1)⟩
      have h1 : filledBlock T (m + d + 2) r ≤ filledBlock T (m + d + 1) (T.n (m + d + 1)) :=
        filledBlock_antitone_interblock hp T hmid hr
      exact h1.trans (ih m (T.n (m + d + 1)) l hl hmid)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hk
  subst hd
  exact hchain d k₁ j i hi (by simpa only [add_assoc] using hj)

/-- Block-wise rearrangement correspondence for `filledSum T N`: for every `k < N` and every
`j ∈ [n_k, n_{k+1})`,
`seqRearrangement (filledSum T N) j = seqRearrangement (filledBlock T k) (j - T.n k)`. -/
theorem seqRearrangement_filledSum_eq_block {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) {N k j : ℕ} (hk : k < N)
    (hj : j ∈ Set.Ico (T.n k) (T.n (k + 1))) :
    seqRearrangement (filledSum T N) j =
      seqRearrangement (filledBlock T k) (j - T.n k) := by
  have hz_dist (lam : ℝ) (hlam : 0 ≤ lam) :
      seqDistFun (filledSum T N) lam ≤ (j : ℕ∞) ↔
        seqDistFun (filledBlock T k) lam ≤ ((j - T.n k : ℕ) : ℕ∞) := by
    have hsplit_z : {i : ℕ | lam < |filledSum T N i|} =
        {i : ℕ | i < T.n k ∧ lam < |filledSum T N i|} ∪
        {i : ℕ | i ∈ Set.Ico (T.n k) (T.n (k + 1)) ∧ lam < |filledSum T N i|} ∪
        {i : ℕ | T.n (k + 1) ≤ i ∧ lam < |filledSum T N i|} := by
      have hnk : T.n k < T.n (k + 1) := T.lt_succ k
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico]
      by_cases h1 : i < T.n k
      · have h2 : ¬ T.n (k + 1) ≤ i := not_le_of_gt (h1.trans hnk)
        simp [h1, not_le.mpr h1, h2]
      · by_cases h2 : i < T.n (k + 1)
        · have hnk' : T.n k ≤ i := not_lt.mp h1
          simp [h1, hnk', h2, not_le.mpr h2]
        · simp [h1, h2, not_lt.mp h2]
    have hdisj12 : Disjoint {i : ℕ | i < T.n k ∧ lam < |filledSum T N i|}
        {i : ℕ | i ∈ Set.Ico (T.n k) (T.n (k + 1)) ∧ lam < |filledSum T N i|} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.1 h2.1.1
    have hsub_block : {i : ℕ | lam < |filledBlock T k i|} =
        {i : ℕ | i ∈ Set.Ico (T.n k) (T.n (k + 1)) ∧ lam < |filledSum T N i|} := by
      ext i
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hi ↦ ?_, fun ⟨him, hi⟩ ↦ ?_⟩
      · have him : i ∈ Set.Ico (T.n k) (T.n (k + 1)) := by
          by_contra hnot
          rw [filledBlock_eq_zero_of_notMem T hnot, abs_zero] at hi
          exact hlam.not_gt hi
        refine ⟨him, ?_⟩
        rwa [filledSum_eq_filledBlock T hk him]
      · rwa [filledSum_eq_filledBlock T hk him] at hi
    by_cases hhi_empty : {i : ℕ | T.n (k + 1) ≤ i ∧ lam < |filledSum T N i|}.Nonempty
    · obtain ⟨i₀, hi₀_ge, hi₀_gt⟩ := hhi_empty
      have hi₀_lt : i₀ < T.n N := by
        by_contra hge
        have hz0 : filledSum T N i₀ = 0 := filledSum_eq_zero_of_ge T (not_lt.mp hge)
        rw [hz0, abs_zero] at hi₀_gt
        exact hlam.not_gt hi₀_gt
      obtain ⟨k₀, hk₀N, hi₀_Ico⟩ := exists_block_of_lt T hi₀_lt
      have hkk₀ : k < k₀ := by
        by_contra hle
        have hle' : k₀ + 1 ≤ k + 1 := Nat.add_le_add_right (not_lt.mp hle) 1
        exact not_lt_of_ge ((T.n_mono hle').trans hi₀_ge) hi₀_Ico.2
      have h_all_lt : ∀ m < T.n (k + 1), lam < |filledSum T N m| := by
        intro m hm
        obtain ⟨km, hkm, hm_Ico⟩ := exists_block_of_lt T hm
        have hkm_lt : km < k₀ := lt_of_le_of_lt (Nat.lt_succ_iff.mp hkm) hkk₀
        have hanti := filledSum_antitone_interblock hp T hkm_lt hk₀N hm_Ico hi₀_Ico
        rw [abs_of_nonneg (filledSum_nonneg T N i₀)] at hi₀_gt
        rw [abs_of_nonneg (filledSum_nonneg T N m)]
        exact hi₀_gt.trans_le hanti
      have hcard_ge_z : ((T.n (k + 1) : ℕ) : ℕ∞) ≤ seqDistFun (filledSum T N) lam := by
        rw [seqDistFun_def, ← Finset.card_range (T.n (k + 1)), ← Set.encard_coe_eq_coe_finsetCard]
        exact Set.encard_le_encard fun m hm ↦
          h_all_lt m (Finset.mem_range.mp (Finset.mem_coe.mp hm))
      have hj1 : ((j + 1 : ℕ) : ℕ∞) ≤ ((T.n (k + 1) : ℕ) : ℕ∞) := by exact_mod_cast hj.2
      have hz_false : ¬ seqDistFun (filledSum T N) lam ≤ (j : ℕ∞) :=
        not_le_of_gt
          ((ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self j)).trans_le (hj1.trans hcard_ge_z))
      have hb_ge : ((T.n (k + 1) - T.n k : ℕ) : ℕ∞) ≤ seqDistFun (filledBlock T k) lam := by
        rw [seqDistFun_def]
        have hsub_set : (Finset.Ico (T.n k) (T.n (k + 1)) : Set ℕ) ⊆
            {i : ℕ | lam < |filledBlock T k i|} := by
          intro m hm
          have hm' := Finset.mem_Ico.mp (Finset.mem_coe.mp hm)
          rw [Set.mem_ofPred_eq, ← filledSum_eq_filledBlock T hk hm']
          exact h_all_lt m hm'.2
        rw [← Nat.card_Ico (T.n k) (T.n (k + 1)), ← Set.encard_coe_eq_coe_finsetCard]
        exact Set.encard_le_encard hsub_set
      have hjb_nat : j - T.n k + 1 ≤ T.n (k + 1) - T.n k := by
        have h1 := hj.1; have h2 := hj.2; omega
      have hjb : ((j - T.n k + 1 : ℕ) : ℕ∞) ≤ ((T.n (k + 1) - T.n k : ℕ) : ℕ∞) := by
        exact_mod_cast hjb_nat
      have hb_false : ¬ seqDistFun (filledBlock T k) lam ≤ ((j - T.n k : ℕ) : ℕ∞) :=
        not_le_of_gt ((ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self (j - T.n k))).trans_le
          (hjb.trans hb_ge))
      simp only [hz_false, hb_false]
    · rw [Set.not_nonempty_iff_eq_empty] at hhi_empty
      rw [seqDistFun_def, hsplit_z, hhi_empty, Set.union_empty,
        Set.encard_union_eq hdisj12, ← hsub_block, ← seqDistFun_def]
      by_cases hmid_empty : {i : ℕ | lam < |filledBlock T k i|}.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hmid_empty
        have hi₀_mem : i₀ ∈ Set.Ico (T.n k) (T.n (k + 1)) := by
          by_contra hnot
          have hi₀' : lam < |filledBlock T k i₀| := hi₀
          rw [filledBlock_eq_zero_of_notMem T hnot, abs_zero] at hi₀'
          exact hlam.not_gt hi₀'
        have hpre_all : {i : ℕ | i < T.n k ∧ lam < |filledSum T N i|} = Set.Iio (T.n k) := by
          ext m; simp only [Set.mem_ofPred_eq, Set.mem_Iio, and_iff_left_iff_imp]; intro hm
          obtain ⟨km, hkm, hm_Ico⟩ := exists_block_of_lt T hm
          have hanti := filledSum_antitone_interblock hp T hkm hk hm_Ico hi₀_mem
          rw [filledSum_eq_filledBlock T hk hi₀_mem] at hanti
          have hi₀' : lam < |filledBlock T k i₀| := hi₀
          rw [abs_of_nonneg (filledBlock_nonneg T k i₀)] at hi₀'
          rw [abs_of_nonneg (filledSum_nonneg T N m)]
          exact hi₀'.trans_le hanti
        rw [hpre_all, ← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
        have hj_eq : (j : ℕ∞) = (T.n k : ℕ∞) + ((j - T.n k : ℕ) : ℕ∞) := by
          have : T.n k + (j - T.n k) = j := Nat.add_sub_cancel' hj.1
          exact_mod_cast this.symm
        rw [hj_eq]
        exact ENat.add_le_add_iff_left (ENat.natCast_ne_top _)
      · rw [Set.not_nonempty_iff_eq_empty] at hmid_empty
        have hsub_iio : {i : ℕ | i < T.n k ∧ lam < |filledSum T N i|} ⊆
            ((Finset.range (T.n k) : Finset ℕ) : Set ℕ) := fun _ h ↦
          Finset.mem_coe.mpr (Finset.mem_range.mpr h.1)
        have hle_nk : {i : ℕ | i < T.n k ∧ lam < |filledSum T N i|}.encard ≤ (T.n k : ℕ∞) := by
          have hcard := Set.encard_le_encard hsub_iio
          rwa [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at hcard
        have hle_j : {i : ℕ | i < T.n k ∧ lam < |filledSum T N i|}.encard ≤ (j : ℕ∞) :=
          hle_nk.trans (by exact_mod_cast hj.1)
        have hdist_b : seqDistFun (filledBlock T k) lam = 0 := by
          rw [seqDistFun_def, hmid_empty, Set.encard_empty]
        rw [hdist_b, add_zero]
        simp [hle_j]
  have hlim_z : Tendsto (filledSum T N) atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := T.n N) fun i hi ↦ filledSum_eq_zero_of_ge T hi
  have hlim_b : Tendsto (filledBlock T k) atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := T.n (k + 1)) fun i hi ↦
      filledBlock_eq_zero_of_notMem T fun hmem ↦ not_le_of_gt hmem.2 hi
  have hl_z := isLeast_seqRearrangement hlim_z j
  have hl_b := isLeast_seqRearrangement hlim_b (j - T.n k)
  refine le_antisymm ?_ ?_
  · exact hl_z.2 ⟨hl_b.1.1, (hz_dist _ hl_b.1.1).mpr hl_b.1.2⟩
  · exact hl_b.2 ⟨hl_z.1.1, (hz_dist _ hl_z.1.1).mp hl_z.1.2⟩

private lemma filledBlock_weakLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) (k : ℕ) :
    weakLpSeqQuasiNorm p (filledBlock T k) ≤ 2 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hlen : 0 < (T.n (k + 1) - T.n k : ℝ) := sub_pos.mpr (by exact_mod_cast T.lt_succ k)
  let c : ℝ := (T.n (k + 1) - T.n k : ℝ) ^ (-1 / p.toReal)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg hlen.le _
  let ind : ℕ → ℝ := (Set.Ico (T.n k) (T.n (k + 1))).indicator (fun _ ↦ c)
  have hle_sum : ∀ i, |filledBlock T k i| ≤ |T.v k i| + |ind i| := fun i ↦ by
    rw [abs_of_nonneg (filledBlock_nonneg T k i)]
    by_cases hi : i ∈ Set.Ico (T.n k) (T.n (k + 1))
    · dsimp only [filledBlock, ind]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim, Set.indicator_of_mem hi, abs_of_nonneg hc_nn]
      split_ifs
      · linarith
      · linarith
    · rw [filledBlock_eq_zero_of_notMem T hi]
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hmem_ind : Memℓp ind p := by
    rw [memℓp_gen_iff hp_pos]
    exact summable_of_ne_finset_zero (s := Finset.Ico (T.n k) (T.n (k + 1))) fun i hi ↦ by
      have hi' : i ∉ Set.Ico (T.n k) (T.n (k + 1)) := fun h ↦ hi (Finset.mem_Ico.mpr h)
      simp [ind, Set.indicator_of_notMem hi', Real.zero_rpow hp_pos.ne']
  have hmem_vabs : Memℓp (fun i ↦ |T.v k i|) p := by
    rw [memℓp_gen_iff hp_pos]
    simpa only [Real.norm_eq_abs, abs_abs] using (lp.memℓp (T.v k)).summable hp_pos
  have hmem_fb : Memℓp (filledBlock T k) p := by
    rw [memℓp_gen_iff hp_pos]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
      (((lp.memℓp (T.v k)).summable hp_pos |>.add
        (hmem_ind.summable hp_pos)).mul_left ((2 : ℝ) ^ p.toReal))
    have h1 : |filledBlock T k i| ^ p.toReal ≤ (|T.v k i| + |ind i|) ^ p.toReal :=
      Real.rpow_le_rpow (abs_nonneg _) (hle_sum i) hp_pos.le
    have h2 : (|T.v k i| + |ind i|) ^ p.toReal ≤
        (2 : ℝ) ^ p.toReal * (|T.v k i| ^ p.toReal + |ind i| ^ p.toReal) := by
      have hm : |T.v k i| + |ind i| ≤ 2 * max |T.v k i| |ind i| := by
        linarith [le_max_left |T.v k i| |ind i|, le_max_right |T.v k i| |ind i|]
      have hmr : (|T.v k i| + |ind i|) ^ p.toReal ≤
          (2 : ℝ) ^ p.toReal * (max |T.v k i| |ind i|) ^ p.toReal := by
        calc (|T.v k i| + |ind i|) ^ p.toReal
            ≤ (2 * max |T.v k i| |ind i|) ^ p.toReal :=
              Real.rpow_le_rpow (by positivity) hm hp_pos.le
          _ = (2 : ℝ) ^ p.toReal * (max |T.v k i| |ind i|) ^ p.toReal :=
              Real.mul_rpow (by positivity) (by positivity)
      have hmax :
          (max |T.v k i| |ind i|) ^ p.toReal ≤ |T.v k i| ^ p.toReal + |ind i| ^ p.toReal := by
        rcases max_choice |T.v k i| |ind i| with h | h <;> rw [h]
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)
      exact hmr.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
    simpa only [Real.norm_eq_abs] using h1.trans h2
  let fb_lp : lp (fun _ : ℕ ↦ ℝ) p := ⟨filledBlock T k, hmem_fb⟩
  let ind_lp : lp (fun _ : ℕ ↦ ℝ) p := ⟨ind, hmem_ind⟩
  let vabs : lp (fun _ : ℕ ↦ ℝ) p := ⟨fun i ↦ |T.v k i|, hmem_vabs⟩
  have hnorm_ind : ‖ind_lp‖ = 1 := by
    rw [lp.norm_eq_tsum_rpow hp_pos]
    have hsum_eq : ∑ i ∈ Finset.Ico (T.n k) (T.n (k + 1)), c ^ p.toReal =
        (T.n (k + 1) - T.n k : ℝ) * c ^ p.toReal := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (T.lt_succ k).le]
    have hcrpow : c ^ p.toReal = (T.n (k + 1) - T.n k : ℝ)⁻¹ := by
      dsimp only [c]
      rw [← Real.rpow_mul hlen.le, show -1 / p.toReal * p.toReal = -1 by field_simp,
        Real.rpow_neg_one]
    have hsum_val : ∑ i ∈ Finset.Ico (T.n k) (T.n (k + 1)), ‖ind_lp i‖ ^ p.toReal = 1 := by
      calc ∑ i ∈ Finset.Ico (T.n k) (T.n (k + 1)), ‖ind_lp i‖ ^ p.toReal
          = ∑ _i ∈ Finset.Ico (T.n k) (T.n (k + 1)), c ^ p.toReal := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi' := Finset.mem_Ico.mp hi
              change ‖ind i‖ ^ p.toReal = c ^ p.toReal
              rw [Real.norm_eq_abs, show ind i = c from Set.indicator_of_mem hi' _,
                abs_of_nonneg hc_nn]
        _ = (T.n (k + 1) - T.n k : ℝ) * (T.n (k + 1) - T.n k : ℝ)⁻¹ := by rw [hsum_eq, hcrpow]
        _ = 1 := mul_inv_cancel₀ hlen.ne'
    have htsum2 : ∑' i : ℕ, ‖ind_lp i‖ ^ p.toReal = 1 := by
      rw [← hsum_val]
      exact tsum_eq_sum (s := Finset.Ico (T.n k) (T.n (k + 1))) fun i hi ↦ by
        have hi' : i ∉ Set.Ico (T.n k) (T.n (k + 1)) := fun h ↦ hi (Finset.mem_Ico.mpr h)
        change ‖ind i‖ ^ p.toReal = 0
        simp [ind, Set.indicator_of_notMem hi', Real.zero_rpow hp_pos.ne']
    rw [htsum2, Real.one_rpow]
  have hvabs_norm : ‖vabs‖ = ‖T.v k‖ := by
    rw [lp.norm_eq_tsum_rpow hp_pos, lp.norm_eq_tsum_rpow hp_pos]
    congr 1; exact tsum_congr fun i ↦ by simp [vabs]
  have hle_lp : ‖fb_lp‖ ≤ ‖T.v k‖ + ‖ind_lp‖ := by
    have hfb_le : ∀ i, ‖fb_lp i‖ ^ p.toReal ≤ ‖(vabs + ind_lp) i‖ ^ p.toReal := fun i ↦ by
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      refine (hle_sum i).trans ?_
      change |T.v k i| + |ind i| ≤ |(|T.v k i| + ind i)|
      have hind_nn : 0 ≤ ind i := Set.indicator_nonneg (fun _ _ ↦ hc_nn) i
      rw [abs_of_nonneg hind_nn, abs_of_nonneg (add_nonneg (abs_nonneg _) hind_nn)]
    have htsum_le : ∑' i : ℕ, ‖fb_lp i‖ ^ p.toReal ≤ ∑' i : ℕ, ‖(vabs + ind_lp) i‖ ^ p.toReal :=
      ((lp.memℓp fb_lp).summable hp_pos).tsum_le_tsum hfb_le
        ((lp.memℓp (vabs + ind_lp)).summable hp_pos)
    have hnorm_mono : ‖fb_lp‖ ≤ ‖vabs + ind_lp‖ := by
      rw [lp.norm_eq_tsum_rpow hp_pos, lp.norm_eq_tsum_rpow hp_pos]
      exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) htsum_le
        (one_div_nonneg.mpr hp_pos.le)
    exact hnorm_mono.trans ((norm_add_le _ _).trans_eq (by rw [hvabs_norm]))
  have hv_le : ‖T.v k‖ ≤ 1 := T.v_norm_le k
  have hind_le : ‖ind_lp‖ = 1 := hnorm_ind
  exact (weakLpSeqQuasiNorm_lp_le hp fb_lp).trans (by linarith)

/-- Uniform bound on `weakLpSeqQuasiNorm p (filledSum T N)` independent of `N`. -/
theorem weakLpSeqQuasiNorm_filledSum_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ}
    (T : GlidingHumpTower X δ) (N : ℕ) :
    weakLpSeqQuasiNorm p (filledSum T N) ≤ (2 : ℝ) ^ (1 + 1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hp_inv_pos : 0 < 1 / p.toReal := one_div_pos.mpr hp_pos
  have hz_fin : (Function.support (filledSum T N)).Finite := by
    rw [support_filledSum_eq T N]; exact Set.finite_Ico 0 (T.n N)
  have hz_enorm_lt : weakLpSeqENorm p (filledSum T N) < ∞ := by
    rw [weakLpSeqENorm_eq_eLorentzNorm]
    exact (MeasureTheory.eLorentzNorm_top_right_le_same _ p Measure.count).trans_lt <| by
      rw [← lpSeqENorm_eq_eLorentzNorm]
      exact isSeqFunctionNorm_lpSeqENorm.lt_top_of_finite_support _ hz_fin
  rw [weakLpSeqQuasiNorm_eq_iSup hp0 hp hz_enorm_lt]
  refine ciSup_le fun j ↦ ?_
  by_cases hj : T.n N ≤ j
  · have hzero : seqRearrangement (filledSum T N) j = 0 :=
      seqRearrangement_eq_zero_of_support_subset (s := Finset.range (T.n N))
        (by rw [support_filledSum_eq T N, Finset.coe_range]; exact Set.Ico_subset_Iio_self)
        (by rw [Finset.card_range]; exact hj)
    rw [hzero, mul_zero]; positivity
  · have hj_lt : j < T.n N := not_le.mp hj
    obtain ⟨k, hk, hj_Ico⟩ := exists_block_of_lt T hj_lt
    rw [seqRearrangement_filledSum_eq_block hp T hk hj_Ico]
    have hb_fin : (Function.support (filledBlock T k)).Finite :=
      (Set.finite_Ico (T.n k) (T.n (k + 1))).subset fun i hi ↦ by
        by_contra hnot; exact hi (filledBlock_eq_zero_of_notMem T hnot)
    have hb_enorm_lt : weakLpSeqENorm p (filledBlock T k) < ∞ := by
      rw [weakLpSeqENorm_eq_eLorentzNorm]
      exact (MeasureTheory.eLorentzNorm_top_right_le_same _ p Measure.count).trans_lt <| by
        rw [← lpSeqENorm_eq_eLorentzNorm]
        exact isSeqFunctionNorm_lpSeqENorm.lt_top_of_finite_support _ hb_fin
    have hmul_b : ((j - T.n k : ℕ) + 1 : ℝ) ^ (1 / p.toReal) *
        seqRearrangement (filledBlock T k) (j - T.n k) ≤ 2 :=
      (mul_seqRearrangement_le_weakLpSeqQuasiNorm hp0 hp hb_enorm_lt (j - T.n k)).trans
        (filledBlock_weakLp_le hp T k)
    by_cases hcase : j < 2 * T.n k
    · have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'; rw [T.n_zero] at hcase; omega
      have hsub_pos : 0 < (T.n k - T.n (k - 1) : ℝ) := by
        have hlt : T.n (k - 1) < T.n k := by
          have := T.lt_succ (k - 1); rwa [Nat.sub_add_cancel hk1] at this
        exact sub_pos.mpr (by exact_mod_cast hlt)
      have h2n_le : (j + 1 : ℝ) ≤ 2 * (T.n k : ℝ) := by exact_mod_cast hcase
      have h2n_sub : (T.n k : ℝ) ≤ 2 * (T.n k - T.n (k - 1) : ℝ) := by
        have h2 : 2 * T.n (k - 1) < T.n k := by
          have := T.two_mul_lt (k - 1); rwa [Nat.sub_add_cancel hk1] at this
        linarith [show (2 * T.n (k - 1) : ℝ) < T.n k from by exact_mod_cast h2]
      have hj_le_len : (j + 1 : ℝ) ≤ 4 * (T.n k - T.n (k - 1) : ℝ) := by linarith
      have hrpow_j : (j + 1 : ℝ) ^ (1 / p.toReal) ≤
          (4 : ℝ) ^ (1 / p.toReal) * (T.n k - T.n (k - 1) : ℝ) ^ (1 / p.toReal) := by
        calc (j + 1 : ℝ) ^ (1 / p.toReal)
            ≤ (4 * (T.n k - T.n (k - 1) : ℝ)) ^ (1 / p.toReal) :=
              Real.rpow_le_rpow (by positivity) hj_le_len hp_inv_pos.le
          _ = (4 : ℝ) ^ (1 / p.toReal) * (T.n k - T.n (k - 1) : ℝ) ^ (1 / p.toReal) :=
              Real.mul_rpow (by positivity) hsub_pos.le
      have hb_entry_le :
          ∀ i, |filledBlock T k i| ≤ (T.n k - T.n (k - 1) : ℝ) ^ (-1 / p.toReal) := by
        intro i
        rw [abs_of_nonneg (filledBlock_nonneg T k i)]
        by_cases hi : i ∈ Set.Ico (T.n k) (T.n (k + 1))
        · dsimp only [filledBlock]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
          by_cases hvi : T.v k i = 0
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hvi).elim, hvi, abs_zero, zero_add]
            have hlen_le : (T.n k - T.n (k - 1) : ℝ) ≤ (T.n (k + 1) - T.n k : ℝ) := by
              have hsub := T.two_mul_sub_le_succ_sub (k - 1)
              have h1 : k - 1 + 1 = k := Nat.sub_add_cancel hk1
              have h2 : k - 1 + 2 = k + 1 := by omega
              rw [h1, h2] at hsub
              have hle1 : T.n (k - 1) ≤ T.n k := T.n_mono (Nat.sub_le k 1)
              have hle2 : T.n k ≤ T.n (k + 1) := (T.lt_succ k).le
              have hsub' : ((T.n k - T.n (k - 1) : ℕ) : ℝ) ≤
                  ((T.n (k + 1) - T.n k : ℕ) : ℝ) := by exact_mod_cast hsub
              rwa [Nat.cast_sub hle1, Nat.cast_sub hle2] at hsub'
            exact Real.rpow_le_rpow_of_nonpos hsub_pos hlen_le
              (by rw [neg_div]; exact neg_nonpos.mpr hp_inv_pos.le)
          · rw [ite_eq_right_iff.mpr fun h ↦ (hvi h).elim, add_zero]
            have h1 : k - 1 + 1 = k := Nat.sub_add_cancel hk1
            have h2 : k - 1 + 2 = k + 1 := by omega
            have hsuc' : |lpPrefixCLM p (T.n (k - 1 + 2)) (T.u (k - 1 + 1)) i| ≤
                min (blockMinNonzero (lpPrefixCLM p (T.n (k - 1 + 1)) (T.u (k - 1)))
                    (T.n (k - 1)) (T.n (k - 1 + 1)))
                  ((T.n (k - 1 + 1) - T.n (k - 1) : ℝ) ^ (-1 / p.toReal)) :=
              T.v_succ_le (k - 1) i
            have hsuc'' := hsuc'.trans (min_le_right _ _)
            rw [h1, h2] at hsuc''
            exact hsuc''
        · rw [filledBlock_eq_zero_of_notMem T hi]; exact Real.rpow_nonneg hsub_pos.le _
      have hrearr_le : seqRearrangement (filledBlock T k) (j - T.n k) ≤
          (T.n k - T.n (k - 1) : ℝ) ^ (-1 / p.toReal) := by
        rw [seqRearrangement_def]
        exact TauCeti.decreasingRearrangement_le_of_card_le (Real.rpow_nonneg hsub_pos.le _)
          (s := ∅) (by simp) fun i _ ↦ hb_entry_le i
      have hprod : (j + 1 : ℝ) ^ (1 / p.toReal) *
          seqRearrangement (filledBlock T k) (j - T.n k) ≤ (4 : ℝ) ^ (1 / p.toReal) := by
        calc (j + 1 : ℝ) ^ (1 / p.toReal) * seqRearrangement (filledBlock T k) (j - T.n k)
            ≤ ((4 : ℝ) ^ (1 / p.toReal) * (T.n k - T.n (k - 1) : ℝ) ^ (1 / p.toReal)) *
                (T.n k - T.n (k - 1) : ℝ) ^ (-1 / p.toReal) :=
              mul_le_mul hrpow_j hrearr_le (seqRearrangement_nonneg _ _) (by positivity)
          _ = (4 : ℝ) ^ (1 / p.toReal) *
                ((T.n k - T.n (k - 1) : ℝ) ^ (1 / p.toReal) *
                  (T.n k - T.n (k - 1) : ℝ) ^ (-1 / p.toReal)) := by ring
          _ = (4 : ℝ) ^ (1 / p.toReal) := by
              rw [← Real.rpow_add hsub_pos,
                show 1 / p.toReal + -1 / p.toReal = 0 by ring, Real.rpow_zero, mul_one]
      have h4_le : (4 : ℝ) ^ (1 / p.toReal) ≤ (2 : ℝ) ^ (1 + 1 / p.toReal) := by
        have h4eq : (4 : ℝ) = 2 * 2 := by norm_num
        rw [h4eq, Real.mul_rpow (by positivity) (by positivity), Real.rpow_add two_pos,
          Real.rpow_one]
        have h21 : (2 : ℝ) ^ (1 / p.toReal) ≤ 2 := by
          have : 1 / p.toReal ≤ 1 := by
            have h1p : 1 ≤ p.toReal :=
              ENNReal.toReal_one ▸ ENNReal.toReal_mono hp Fact.out
            exact div_le_one_of_le₀ h1p (by positivity)
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) this
        nlinarith [Real.rpow_pos_of_pos two_pos (1 / p.toReal)]
      exact hprod.trans h4_le
    · have h2nk : 2 * T.n k ≤ j := not_lt.mp hcase
      have hj_sub_pos : (0 : ℝ) < (j - T.n k : ℕ) + 1 := by positivity
      have hratio : (j + 1 : ℝ) ≤ 2 * (((j - T.n k : ℕ) : ℝ) + 1) := by
        have hsub : ((j - T.n k : ℕ) : ℝ) = (j : ℝ) - T.n k := Nat.cast_sub hj_Ico.1
        rw [hsub]
        have : (2 * T.n k : ℝ) ≤ j := by exact_mod_cast h2nk
        linarith
      have hrpow_ratio : (j + 1 : ℝ) ^ (1 / p.toReal) ≤
          (2 : ℝ) ^ (1 / p.toReal) * (((j - T.n k : ℕ) : ℝ) + 1) ^ (1 / p.toReal) := by
        calc (j + 1 : ℝ) ^ (1 / p.toReal)
            ≤ (2 * (((j - T.n k : ℕ) : ℝ) + 1)) ^ (1 / p.toReal) :=
              Real.rpow_le_rpow (by positivity) hratio hp_inv_pos.le
          _ = (2 : ℝ) ^ (1 / p.toReal) * (((j - T.n k : ℕ) : ℝ) + 1) ^ (1 / p.toReal) :=
              Real.mul_rpow (by positivity) hj_sub_pos.le
      calc (j + 1 : ℝ) ^ (1 / p.toReal) * seqRearrangement (filledBlock T k) (j - T.n k)
          ≤ ((2 : ℝ) ^ (1 / p.toReal) * (((j - T.n k : ℕ) : ℝ) + 1) ^ (1 / p.toReal)) *
              seqRearrangement (filledBlock T k) (j - T.n k) :=
            mul_le_mul_of_nonneg_right hrpow_ratio (seqRearrangement_nonneg _ _)
        _ = (2 : ℝ) ^ (1 / p.toReal) *
              ((((j - T.n k : ℕ) : ℝ) + 1) ^ (1 / p.toReal) *
                seqRearrangement (filledBlock T k) (j - T.n k)) := by ring
        _ ≤ (2 : ℝ) ^ (1 / p.toReal) * 2 :=
            mul_le_mul_of_nonneg_left hmul_b (by positivity)
        _ = (2 : ℝ) ^ (1 + 1 / p.toReal) := by
            rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]

/-! ### 3. Diverging `ℓ_p` Norm vs Uniform `ℓ_{p,∞}` Norm Bound on `∑_{k < N} u_k` -/

/-- Diverging lower bound on `‖∑_{k < N} T.u k‖_p`: for `0 < δ < 1`,
`(1 - δ) * N ^ (1 / p) - δ ≤ ‖∑ k ∈ Finset.range N, T.u k‖`. -/
theorem norm_lp_sum_u_ge {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (T : GlidingHumpTower X δ) (N : ℕ) :
    (1 - δ) * (N : ℝ) ^ (1 / p.toReal) - δ ≤ ‖∑ k ∈ Finset.range N, T.u k‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  let z : lp (fun _ : ℕ ↦ ℝ) p := ∑ k ∈ Finset.range N, T.u k
  let sv : lp (fun _ : ℕ ↦ ℝ) p := ∑ k ∈ Finset.range N, T.v k
  let sw : lp (fun _ : ℕ ↦ ℝ) p := ∑ k ∈ Finset.range N, T.w k
  have hz_split : z = sv + sw := by
    simp_rw [z, sv, sw, ← GlidingHumpTower.v_add_w T, Finset.sum_add_distrib]
  have hw_le : ‖sw‖ ≤ δ := by
    calc ‖sw‖ ≤ ∑ k ∈ Finset.range N, ‖T.w k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, δ / (2 : ℝ) ^ (k + 1) :=
          Finset.sum_le_sum fun k _ ↦ T.w_norm_le k
      _ ≤ δ := by
          have hsum_half : ∀ r : ℕ, ∑ k ∈ Finset.range r, δ / (2 : ℝ) ^ (k + 1) =
              δ * (1 - 1 / (2 : ℝ) ^ r) := fun r ↦ by
            induction r with
            | zero => simp
            | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
          rw [hsum_half N]
          have hpos : 0 ≤ δ * (1 / (2 : ℝ) ^ N) := by positivity
          linarith
  have hv_rpow : ((1 - δ) * (N : ℝ) ^ (1 / p.toReal)) ^ p.toReal ≤ ‖sv‖ ^ p.toReal := by
    rw [norm_sum_rpow_of_disjoint_support hp (T.v_pairwiseDisjoint N),
      Real.mul_rpow h1mδ.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg N),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, mul_comm]
    calc (N : ℝ) * (1 - δ) ^ p.toReal
        = ∑ _k ∈ Finset.range N, (1 - δ) ^ p.toReal := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, ‖T.v k‖ ^ p.toReal :=
          Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow h1mδ.le (T.v_norm_ge k) hp_pos.le
  have hv_le : (1 - δ) * (N : ℝ) ^ (1 / p.toReal) ≤ ‖sv‖ :=
    (Real.rpow_le_rpow_iff (by positivity) (lp.norm_nonneg' _) hp_pos).mp hv_rpow
  have hrev : ‖sv‖ - ‖sw‖ ≤ ‖z‖ := by
    have htri : ‖sv‖ = ‖z - sw‖ := by rw [hz_split, add_sub_cancel_right]
    linarith [norm_sub_le z sw]
  linarith

/-- Uniform upper bound on `‖lpToWeakLpCLM p hp (∑_{k < N} T.u k)‖` independent of `N`. -/
theorem norm_weakLp_sum_u_le {p : ℝ≥0∞} [Fact (1 < p)] (hp : p ≠ ∞)
    {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)} {δ : ℝ} (hδ0 : 0 < δ)
    (T : GlidingHumpTower X δ) (N : ℕ) :
    ‖lpToWeakLpCLM p hp (∑ k ∈ Finset.range N, T.u k)‖ ≤
      (p.toReal / (p.toReal - 1)) * ((2 : ℝ) ^ (1 + 1 / p.toReal) + δ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans Fact.out).ne'
  have hp_gt : 1 < p.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mpr Fact.out
  have hc_pos : 0 < p.toReal / (p.toReal - 1) := div_pos (zero_lt_one.trans hp_gt) (by linarith)
  let sv : lp (fun _ : ℕ ↦ ℝ) p := ∑ k ∈ Finset.range N, T.v k
  let sw : lp (fun _ : ℕ ↦ ℝ) p := ∑ k ∈ Finset.range N, T.w k
  have hz_split : (∑ k ∈ Finset.range N, T.u k) = sv + sw := by
    simp_rw [sv, sw, ← GlidingHumpTower.v_add_w T, Finset.sum_add_distrib]
  have hw_lp : ‖sw‖ ≤ δ := by
    calc ‖sw‖ ≤ ∑ k ∈ Finset.range N, ‖T.w k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, δ / (2 : ℝ) ^ (k + 1) :=
          Finset.sum_le_sum fun k _ ↦ T.w_norm_le k
      _ ≤ δ := by
          have hsum_half : ∀ r : ℕ, ∑ k ∈ Finset.range r, δ / (2 : ℝ) ^ (k + 1) =
              δ * (1 - 1 / (2 : ℝ) ^ r) := fun r ↦ by
            induction r with
            | zero => simp
            | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
          rw [hsum_half N]; nlinarith [(by positivity : 0 ≤ δ * (1 / (2 : ℝ) ^ N))]
  have hw_weak : ‖lpToWeakLpCLM p hp sw‖ ≤ (p.toReal / (p.toReal - 1)) * δ := by
    calc ‖lpToWeakLpCLM p hp sw‖
        ≤ (p.toReal / (p.toReal - 1)) * weakLpSeqQuasiNorm p sw :=
          norm_le_mul_weakLpSeqQuasiNorm hp _
      _ ≤ (p.toReal / (p.toReal - 1)) * ‖sw‖ :=
          mul_le_mul_of_nonneg_left (weakLpSeqQuasiNorm_lp_le hp sw) hc_pos.le
      _ ≤ (p.toReal / (p.toReal - 1)) * δ := mul_le_mul_of_nonneg_left hw_lp hc_pos.le
  have hfill_enorm_lt : weakLpSeqENorm p (filledSum T N) < ∞ := by
    rw [weakLpSeqENorm_eq_eLorentzNorm]
    exact (MeasureTheory.eLorentzNorm_top_right_le_same _ p Measure.count).trans_lt <| by
      rw [← lpSeqENorm_eq_eLorentzNorm]
      exact isSeqFunctionNorm_lpSeqENorm.lt_top_of_finite_support _ <| by
        rw [support_filledSum_eq T N]; exact Set.finite_Ico 0 (T.n N)
  let fillWeak : WeakLpSeq p := ⟨filledSum T N, hfill_enorm_lt⟩
  have hv_solid : |lpToWeakLpCLM p hp sv| ≤ |fillWeak| := fun j ↦ by
    rw [WeakLpSeq.abs_apply, WeakLpSeq.abs_apply, lpToWeakLpCLM_apply]
    exact (abs_sum_v_le_filledSum T N j).trans (le_abs_self _)
  have hv_weak_norm : ‖lpToWeakLpCLM p hp sv‖ ≤ ‖fillWeak‖ := HasSolidNorm.solid hv_solid
  have hfill_norm : ‖fillWeak‖ ≤ (p.toReal / (p.toReal - 1)) * (2 : ℝ) ^ (1 + 1 / p.toReal) :=
    (norm_le_mul_weakLpSeqQuasiNorm hp fillWeak).trans
      (mul_le_mul_of_nonneg_left (weakLpSeqQuasiNorm_filledSum_le hp T N) hc_pos.le)
  calc ‖lpToWeakLpCLM p hp (∑ k ∈ Finset.range N, T.u k)‖
      = ‖lpToWeakLpCLM p hp sv + lpToWeakLpCLM p hp sw‖ := by rw [hz_split, map_add]
    _ ≤ ‖lpToWeakLpCLM p hp sv‖ + ‖lpToWeakLpCLM p hp sw‖ := norm_add_le _ _
    _ ≤ (p.toReal / (p.toReal - 1)) * (2 : ℝ) ^ (1 + 1 / p.toReal) +
          (p.toReal / (p.toReal - 1)) * δ := add_le_add (hv_weak_norm.trans hfill_norm) hw_weak
    _ = (p.toReal / (p.toReal - 1)) * ((2 : ℝ) ^ (1 + 1 / p.toReal) + δ) := by ring

end
end Papers.arxiv_2203_07299

