module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Hooshmand, Farhad Naserizadeh, Jalil
   Mazloum, "Hardware Implementation of a Polar Code-based Public Key Cryptosystem",
   arXiv:2212.13421, https://arxiv.org/abs/2212.13421. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13421.Channels

import CslibFrontier.Probability.PMF
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Section 2.3: Successive-Cancellation Decoding, Block Error Bounds, and Rate Scaling

This module formalizes Section 2.3 (`paper.md`, lines 71–100) of Hooshmand, Naserizadeh, and
Mazloum (`arXiv:2212.13421`): synthetic polarized subchannels $W_{2^m}^{(i)}$, the
successive-cancellation (SC) hard-decision rule (Equation (7)), the sequential SC decoder
(Equation (6)), Arıkan's Bhattacharyya upper bound on SC block error probability (Equation (8)),
exact translation invariance of SC block error over $\mathrm{BSC}(p)$ for all-zero frozen bits,
exact noiseless SC decoding for all $m \in \mathbb{N}$ and $0 \le p < 1/2$, and the
scaling-exponent rate threshold (Equation (9)), all under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2212_13421.dmcExtend`: $N$-fold independent product channel via
  `Cslib.Probability.PMF.pi`.
* `Papers.arxiv_2212_13421.assemblePolarInput`,
  `Papers.arxiv_2212_13421.polarizedSubchannel`: synthetic polarized subchannel $W_{2^m}^{(i)}$.
* `Papers.arxiv_2212_13421.polarSCBitDecision`,
  `Papers.arxiv_2212_13421.polarSCDecodePrefix`,
  `Papers.arxiv_2212_13421.polarSCDecode`,
  `Papers.arxiv_2212_13421.polarMergeBits`,
  `Papers.arxiv_2212_13421.polarSCBlockError`: Equations (6)–(8) (`paper.md:75–90`).
* `Papers.arxiv_2212_13421.scalingRateThreshold`: finite-length rate threshold
  $I(W) - n^{-1/\mu}$ from Equation (9) (`paper.md:96`).

## Main results

* `Papers.arxiv_2212_13421.polarSCBitDecision_eq_zero_iff_ratio_ge_one`:
  likelihood-ratio characterization Equation (7) (`paper.md:81–85`).
* `Papers.arxiv_2212_13421.polarSCDecode_ne_imp_exists_genie_error`,
  `Papers.arxiv_2212_13421.genieSCError_prob_le_bhattacharyya`,
  `Papers.arxiv_2212_13421.sc_mean_blockError_le_sum_bhattacharyya`:
  Arıkan's genie-aided reduction and SC block error bound Equation (8) (`paper.md:90`).
* `Papers.arxiv_2212_13421.polarSCBlockError_eq_zero_of_add_invariant`,
  `Papers.arxiv_2212_13421.sc_zeroFrozen_bsc_blockError_le_sum_bhattacharyya`:
  frozen-bit invariance over $\mathrm{BSC}(p)$ and all-zero-frozen SC error bound.
* `Papers.arxiv_2212_13421.polarSCDecode_noiseless_bsc`:
  exact zero-error SC recovery over $\mathrm{BSC}(p)$ for every $m$ and $0 \le p < 1/2$.
* `Papers.arxiv_2212_13421.scalingRateThreshold_lt_capacity`,
  `Papers.arxiv_2212_13421.scalingRateThreshold_mono_length`:
  strict sub-capacity and monotonicity properties of Equation (9) (`paper.md:96`).
-/

public section

noncomputable section

open Cslib.Probability Finset Matrix
open scoped BigOperators ENNReal

namespace Papers.arxiv_2212_13421

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private lemma sum_zmod2_sc {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

/-! ### 1. Independent product channel and synthetic polarized subchannels -/

/-- $N$-fold independent product channel $W^N(y_1^N \mid x_1^N) = \prod_{j=1}^N W(y_j \mid x_j)$
via `Cslib.Probability.PMF.pi`. -/
def dmcExtend {Y : Type*} [Fintype Y] (N : ℕ) (W : BDMC Y) (x : Fin N → ZMod 2) :
    PMF (Fin N → Y) :=
  Cslib.Probability.PMF.pi fun j ↦ W (x j)

/-- Entrywise product formula for `dmcExtend`. -/
theorem toReal_dmcExtend_apply {Y : Type*} [Fintype Y] (N : ℕ) (W : BDMC Y)
    (x : Fin N → ZMod 2) (y : Fin N → Y) :
    (dmcExtend N W x y).toReal = ∏ j : Fin N, (W (x j) (y j)).toReal := by
  simp [dmcExtend, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]

/-- Assemble a length-$N$ binary input vector from prefix `uPre`, bit `ui`, and suffix `uSuf`. -/
def assemblePolarInput {N : ℕ} (i : Fin N) (uPre : Fin i.val → ZMod 2) (ui : ZMod 2)
    (uSuf : Fin (N - (i.val + 1)) → ZMod 2) : Fin N → ZMod 2 :=
  fun j ↦
    if h1 : j.val < i.val then uPre ⟨j.val, h1⟩
    else if h2 : j.val = i.val then ui
    else uSuf ⟨j.val - (i.val + 1), by omega⟩

private lemma assemblePolarInput_apply_lt {N : ℕ} (i : Fin N) (uPre : Fin i.val → ZMod 2)
    (ui : ZMod 2) (uSuf : Fin (N - (i.val + 1)) → ZMod 2) (j : Fin N) (hj : j.val < i.val) :
    assemblePolarInput i uPre ui uSuf j = uPre ⟨j.val, hj⟩ :=
  dite_eq_left hj

private lemma assemblePolarInput_apply_eq {N : ℕ} (i : Fin N) (uPre : Fin i.val → ZMod 2)
    (ui : ZMod 2) (uSuf : Fin (N - (i.val + 1)) → ZMod 2) (j : Fin N) (hj : j.val = i.val) :
    assemblePolarInput i uPre ui uSuf j = ui := by
  unfold assemblePolarInput
  rw [dite_eq_right (by omega : ¬ j.val < i.val), dite_eq_left hj]

private lemma assemblePolarInput_apply_gt {N : ℕ} (i : Fin N) (uPre : Fin i.val → ZMod 2)
    (ui : ZMod 2) (uSuf : Fin (N - (i.val + 1)) → ZMod 2) (j : Fin N) (hj : i.val < j.val) :
    assemblePolarInput i uPre ui uSuf j = uSuf ⟨j.val - (i.val + 1), by omega⟩ := by
  unfold assemblePolarInput
  rw [dite_eq_right (by omega : ¬ j.val < i.val), dite_eq_right (by omega : ¬ j.val = i.val)]

private def assemblePolarInputEquiv (N : ℕ) (i : Fin N) :
    ((Fin i.val → ZMod 2) × ZMod 2 × (Fin (N - (i.val + 1)) → ZMod 2)) ≃ (Fin N → ZMod 2) where
  toFun p := assemblePolarInput i p.1 p.2.1 p.2.2
  invFun u :=
    (fun k ↦ u ⟨k.val, lt_trans k.isLt i.isLt⟩,
     u i,
     fun k ↦ u ⟨i.val + 1 + k.val, by have := k.isLt; have := i.isLt; omega⟩)
  left_inv := fun ⟨uPre, ui, uSuf⟩ ↦ by
    refine Prod.ext (funext fun k ↦ ?_) (Prod.ext ?_ (funext fun k ↦ ?_))
    · exact assemblePolarInput_apply_lt i uPre ui uSuf ⟨k.val, lt_trans k.isLt i.isLt⟩ k.isLt
    · exact assemblePolarInput_apply_eq i uPre ui uSuf i rfl
    · have hgt : i.val < (⟨i.val + 1 + k.val, by have := k.isLt; have := i.isLt; omega⟩ :
          Fin N).val := by dsimp; omega
      dsimp only
      rw [assemblePolarInput_apply_gt i uPre ui uSuf _ hgt]
      congr 1; ext; dsimp; omega
  right_inv u := by
    funext j
    dsimp only
    rcases lt_trichotomy j.val i.val with hlt | heq | hgt
    · rw [assemblePolarInput_apply_lt i _ _ _ j hlt]
    · rw [assemblePolarInput_apply_eq i _ _ _ j heq]
      exact congrArg u (Fin.ext heq.symm)
    · rw [assemblePolarInput_apply_gt i _ _ _ j hgt]
      exact congrArg u (Fin.ext (by dsimp; omega))

/-- The $i$-th synthetic polarized subchannel $W_{2^m}^{(i)}$ (Section 2 & 2.3, `paper.md:35,83`),
with input $u_i \in \mathrm{ZMod}\,2$ and output $(y_1^{2^m}, u_1^{i-1})$. -/
def polarizedSubchannel {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ) (i : Fin (2 ^ m)) :
    BDMC ((Fin (2 ^ m) → Y) × (Fin i.val → ZMod 2)) :=
  fun ui ↦ (PMF.uniformOfFintype (Fin i.val → ZMod 2)).bind fun uPre ↦
    ((PMF.uniformOfFintype (Fin (2 ^ m - (i.val + 1)) → ZMod 2)).bind fun uSuf ↦
      dmcExtend (2 ^ m) W (polarEncodeEquiv m (assemblePolarInput i uPre ui uSuf))).map
      fun z ↦ (z, uPre)

/-- Exact real-valued transition probability formula for `polarizedSubchannel W m i`. -/
theorem toReal_polarizedSubchannel_apply {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ)
    (i : Fin (2 ^ m)) (ui : ZMod 2) (z : Fin (2 ^ m) → Y) (uPre : Fin i.val → ZMod 2) :
    (polarizedSubchannel W m i ui (z, uPre)).toReal =
      ∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2,
        (1 / (2 : ℝ) ^ (2 ^ m - 1)) *
          ∏ j : Fin (2 ^ m),
            (W (Matrix.vecMul (assemblePolarInput i uPre ui uSuf) (polarTransformMatrix m) j)
              (z j)).toReal := by
  classical
  have hpoint :
      polarizedSubchannel W m i ui (z, uPre) =
        ((2 : ℝ≥0∞) ^ i.val)⁻¹ *
          ∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2,
            ((2 : ℝ≥0∞) ^ (2 ^ m - (i.val + 1)))⁻¹ *
              dmcExtend (2 ^ m) W (polarEncodeEquiv m (assemblePolarInput i uPre ui uSuf)) z := by
    rw [polarizedSubchannel, PMF.bind_apply, tsum_eq_single uPre]
    · rw [PMF.uniformOfFintype_apply, Fintype.card_fun, ZMod.card 2, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, PMF.map_apply, tsum_eq_single z]
      · simp only [↓reduceIte, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply,
          Fintype.card_fun, ZMod.card 2, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      · intro z' hz'
        exact ite_eq_right (fun h ↦ hz' (congrArg Prod.fst h).symm)
    · intro uPre' huPre'
      have h0 :
          ((PMF.uniformOfFintype (Fin (2 ^ m - (i.val + 1)) → ZMod 2)).bind fun uSuf ↦
            dmcExtend (2 ^ m) W (polarEncodeEquiv m (assemblePolarInput i uPre' ui uSuf))).map
            (fun z ↦ (z, uPre')) (z, uPre) = 0 := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
        intro z' _
        exact ite_eq_right (fun h ↦ huPre' (congrArg Prod.snd h).symm)
      rw [h0, mul_zero]
  rw [hpoint, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (by positivity)) (PMF.apply_ne_top _ _)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun uSuf _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    toReal_dmcExtend_apply, polarEncodeEquiv_apply, ← mul_assoc]
  congr 1
  have hexp : i.val + (2 ^ m - (i.val + 1)) = 2 ^ m - 1 := by
    have := i.isLt; omega
  rw [← mul_inv, ← pow_add, hexp, one_div]

/-! ### 2. Successive-cancellation decoder (Equations (6)–(7)) and error bound (Equation (8)) -/

/-- Single-bit SC hard-decision function $h_i(y_1^n, \hat{u}_1^{i-1})$ (Section 2.3, Equation (7),
`paper.md:81–85`): outputs `0` if
$W_n^{(i)}(y_1^n, \hat{u}_1^{i-1} \mid 0) \ge W_n^{(i)}(y_1^n, \hat{u}_1^{i-1} \mid 1)$ and `1`
otherwise. -/
def polarSCBitDecision {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ) (i : Fin (2 ^ m))
    (z : Fin (2 ^ m) → Y) (uPre : Fin i.val → ZMod 2) : ZMod 2 :=
  if (polarizedSubchannel W m i 1 (z, uPre)).toReal ≤
      (polarizedSubchannel W m i 0 (z, uPre)).toReal then 0 else 1

/-- Likelihood-ratio characterization of `polarSCBitDecision` (Equation (7), `paper.md:81–85`):
when $W_n^{(i)}(y_1^n, \hat{u}_1^{i-1} \mid 1) > 0$, `polarSCBitDecision` outputs `0` iff
$W_n^{(i)}(y_1^n, \hat{u}_1^{i-1} \mid 0) / W_n^{(i)}(y_1^n, \hat{u}_1^{i-1} \mid 1) \ge 1$. -/
theorem polarSCBitDecision_eq_zero_iff_ratio_ge_one {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ)
    (i : Fin (2 ^ m)) (z : Fin (2 ^ m) → Y) (uPre : Fin i.val → ZMod 2)
    (hpos : 0 < (polarizedSubchannel W m i 1 (z, uPre)).toReal) :
    polarSCBitDecision W m i z uPre = 0 ↔
      1 ≤ (polarizedSubchannel W m i 0 (z, uPre)).toReal /
        (polarizedSubchannel W m i 1 (z, uPre)).toReal := by
  unfold polarSCBitDecision
  rw [one_le_div hpos]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne_zero h

/-- Prefix recursion for Arıkan's successive-cancellation polar decoder (Equation (6),
`paper.md:75–78`). -/
def polarSCDecodePrefix {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ)
    (A : Finset (Fin (2 ^ m))) (frozen : Fin (2 ^ m) → ZMod 2)
    (z : Fin (2 ^ m) → Y) : (k : ℕ) → (Fin k → ZMod 2)
  | 0 => fun j ↦ Fin.elim0 j
  | k + 1 => fun j ↦
      if hj : j.val < k then
        polarSCDecodePrefix W m A frozen z k ⟨j.val, hj⟩
      else if hk : k < 2 ^ m then
        if (⟨k, hk⟩ : Fin (2 ^ m)) ∈ A then
          polarSCBitDecision W m ⟨k, hk⟩ z (polarSCDecodePrefix W m A frozen z k)
        else
          frozen ⟨k, hk⟩
      else
        0

private lemma polarSCDecodePrefix_lt {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ)
    (A : Finset (Fin (2 ^ m))) (frozen : Fin (2 ^ m) → ZMod 2) (z : Fin (2 ^ m) → Y)
    {k r : ℕ} (hkr : k ≤ r) (j : Fin r) (hj : j.val < k) :
    polarSCDecodePrefix W m A frozen z r j =
      polarSCDecodePrefix W m A frozen z k ⟨j.val, hj⟩ := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le hkr with rfl | hlt
    · rfl
    · have hjr : j.val < r := by omega
      simp only [polarSCDecodePrefix, dite_eq_left hjr]
      exact ih (Nat.le_of_lt_succ hlt) ⟨j.val, hjr⟩ hj

/-- Full-block successive-cancellation polar decoder $\hat{u}_1^{2^m}$ (Section 2.3, Equation (6),
`paper.md:75–78`). -/
def polarSCDecode {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ)
    (A : Finset (Fin (2 ^ m))) (frozen : Fin (2 ^ m) → ZMod 2)
    (z : Fin (2 ^ m) → Y) : Fin (2 ^ m) → ZMod 2 :=
  fun i ↦ polarSCDecodePrefix W m A frozen z (2 ^ m) i

private lemma polarSCDecode_eq_step {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ)
    (A : Finset (Fin (2 ^ m))) (frozen : Fin (2 ^ m) → ZMod 2)
    (z : Fin (2 ^ m) → Y) (i : Fin (2 ^ m)) :
    polarSCDecode W m A frozen z i =
      if i ∈ A then
        polarSCBitDecision W m i z (polarSCDecodePrefix W m A frozen z i.val)
      else
        frozen i := by
  unfold polarSCDecode
  rw [polarSCDecodePrefix_lt W m A frozen z (Nat.succ_le_of_lt i.isLt) i (Nat.lt_succ_self i.val)]
  simp only [polarSCDecodePrefix, dite_eq_right (Nat.lt_irrefl i.val), dite_eq_left i.isLt, Fin.eta]

/-- On every frozen coordinate $i \notin \mathcal{A}$, `polarSCDecode` outputs `frozen i`
(Equation (6), `paper.md:76`). -/
theorem polarSCDecode_eq_frozen_of_notMem {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ)
    (A : Finset (Fin (2 ^ m))) (frozen : Fin (2 ^ m) → ZMod 2)
    (z : Fin (2 ^ m) → Y) {i : Fin (2 ^ m)} (hi : i ∉ A) :
    polarSCDecode W m A frozen z i = frozen i := by
  rw [polarSCDecode_eq_step]
  exact ite_eq_right hi

/-- On every information coordinate $i \in \mathcal{A}$, `polarSCDecode` outputs the SC decision
rule applied to its previously decoded prefix (Equation (6), `paper.md:77`). -/
theorem polarSCDecode_eq_decision_of_mem {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ)
    (A : Finset (Fin (2 ^ m))) (frozen : Fin (2 ^ m) → ZMod 2)
    (z : Fin (2 ^ m) → Y) {i : Fin (2 ^ m)} (hi : i ∈ A) :
    polarSCDecode W m A frozen z i =
      polarSCBitDecision W m i z
        (fun j : Fin i.val ↦ polarSCDecode W m A frozen z ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
  rw [polarSCDecode_eq_step, ite_eq_left hi]
  congr 1
  funext j
  exact (polarSCDecodePrefix_lt W m A frozen z (le_of_lt i.isLt)
    ⟨j.val, lt_trans j.isLt i.isLt⟩ j.isLt).symm

/-- First-error genie reduction: if `u` matches `frozen` off $\mathcal{A}$ and SC decoding errs,
then at the first coordinate where $\hat{u}_i \neq u_i$, we have $i \in \mathcal{A}$ and the
genie-aided single-bit decision given the true prefix $u_{<i}$ errs. -/
theorem polarSCDecode_ne_imp_exists_genie_error {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ)
    (A : Finset (Fin (2 ^ m))) (frozen : Fin (2 ^ m) → ZMod 2)
    (z : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    (hfrozen : ∀ i ∉ A, u i = frozen i) (hne : polarSCDecode W m A frozen z ≠ u) :
    ∃ i ∈ A, polarSCBitDecision W m i z
      (fun j : Fin i.val ↦ u ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ u i := by
  let S : Finset (Fin (2 ^ m)) :=
    Finset.univ.filter fun k ↦ polarSCDecode W m A frozen z k ≠ u k
  have hS : S.Nonempty := by
    rw [Function.ne_iff] at hne
    rcases hne with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let i : Fin (2 ^ m) := S.min' hS
  have hiNe : polarSCDecode W m A frozen z i ≠ u i :=
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hiA : i ∈ A := by
    by_contra hiNotA
    exact hiNe ((polarSCDecode_eq_frozen_of_notMem W m A frozen z hiNotA).trans
      (hfrozen i hiNotA).symm)
  refine ⟨i, hiA, ?_⟩
  have hpre :
      (fun j : Fin i.val ↦ polarSCDecode W m A frozen z ⟨j.val, lt_trans j.isLt i.isLt⟩) =
        (fun j : Fin i.val ↦ u ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
    funext j
    let j' : Fin (2 ^ m) := ⟨j.val, lt_trans j.isLt i.isLt⟩
    by_contra hjeq
    have hjS : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j', hjeq⟩
    exact Nat.not_lt_of_ge (Finset.min'_le S j' hjS) j.isLt
  rw [← hpre, ← polarSCDecode_eq_decision_of_mem W m A frozen z hiA]
  exact hiNe

/-- Genie-aided single-bit SC error probability is bounded above by
$\frac{1}{2} Z(W_{2^m}^{(i)})$. -/
theorem genieSCError_prob_le_bhattacharyya {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ)
    (i : Fin (2 ^ m)) :
    (1 / (2 : ℝ) ^ (2 ^ m)) *
        ∑ u : Fin (2 ^ m) → ZMod 2, ∑ z : Fin (2 ^ m) → Y,
          (dmcExtend (2 ^ m) W (polarEncodeEquiv m u) z).toReal *
            (if polarSCBitDecision W m i z
                (fun j : Fin i.val ↦ u ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ u i then 1 else 0) ≤
      (1 / 2 : ℝ) * channelBhattacharyya (polarizedSubchannel W m i) := by
  have hrew :
      (∑ u : Fin (2 ^ m) → ZMod 2, ∑ z : Fin (2 ^ m) → Y,
          (dmcExtend (2 ^ m) W (polarEncodeEquiv m u) z).toReal *
            (if polarSCBitDecision W m i z
                (fun j : Fin i.val ↦ u ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ u i then 1 else 0)) =
        (2 : ℝ) ^ (2 ^ m - 1) *
          ∑ z : Fin (2 ^ m) → Y, ∑ uPre : Fin i.val → ZMod 2, ∑ ui : ZMod 2,
            (polarizedSubchannel W m i ui (z, uPre)).toReal *
              (if polarSCBitDecision W m i z uPre ≠ ui then (1 : ℝ) else 0) := by
    calc
      (∑ u : Fin (2 ^ m) → ZMod 2, ∑ z : Fin (2 ^ m) → Y,
          (dmcExtend (2 ^ m) W (polarEncodeEquiv m u) z).toReal *
            (if polarSCBitDecision W m i z
                (fun j : Fin i.val ↦ u ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ u i then 1 else 0))
        = ∑ z : Fin (2 ^ m) → Y, ∑ u : Fin (2 ^ m) → ZMod 2,
            (dmcExtend (2 ^ m) W (polarEncodeEquiv m u) z).toReal *
              (if polarSCBitDecision W m i z
                  (fun j : Fin i.val ↦ u ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ u i
                then 1 else 0) := Finset.sum_comm
      _ = ∑ z : Fin (2 ^ m) → Y,
            ∑ uPre : Fin i.val → ZMod 2, ∑ ui : ZMod 2,
              ∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2,
                (dmcExtend (2 ^ m) W
                  (polarEncodeEquiv m (assemblePolarInput i uPre ui uSuf)) z).toReal *
                  (if polarSCBitDecision W m i z uPre ≠ ui then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [← (assemblePolarInputEquiv (2 ^ m) i).sum_comp]
            simp_rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun uPre _ ↦ Finset.sum_congr rfl fun ui _ ↦
              Finset.sum_congr rfl fun uSuf _ ↦ ?_
            have hpre_eq : (fun j : Fin i.val ↦
                assemblePolarInput i uPre ui uSuf ⟨j.val, lt_trans j.isLt i.isLt⟩) = uPre :=
              funext fun j ↦ assemblePolarInput_apply_lt i uPre ui uSuf _ j.isLt
            have hi_eq : assemblePolarInput i uPre ui uSuf i = ui :=
              assemblePolarInput_apply_eq i uPre ui uSuf i rfl
            simp only [assemblePolarInputEquiv, Equiv.coe_fn_mk, hpre_eq, hi_eq]
      _ = (2 : ℝ) ^ (2 ^ m - 1) *
            ∑ z : Fin (2 ^ m) → Y, ∑ uPre : Fin i.val → ZMod 2, ∑ ui : ZMod 2,
              (polarizedSubchannel W m i ui (z, uPre)).toReal *
                (if polarSCBitDecision W m i z uPre ≠ ui then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun uPre _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ui _ ↦ ?_
            rw [← Finset.sum_mul, ← mul_assoc]
            congr 1
            rw [toReal_polarizedSubchannel_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun uSuf _ ↦ ?_
            rw [toReal_dmcExtend_apply, polarEncodeEquiv_apply, ← mul_assoc, one_div,
              mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]
  rw [hrew, ← mul_assoc]
  have hpow : (1 / (2 : ℝ) ^ (2 ^ m)) * (2 : ℝ) ^ (2 ^ m - 1) = 1 / 2 := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hsplit : (2 : ℝ) ^ (2 ^ m) = (2 : ℝ) * (2 : ℝ) ^ (2 ^ m - 1) := by
      conv_lhs => rw [show 2 ^ m = 1 + (2 ^ m - 1) by omega, pow_add, pow_one]
    rw [hsplit]
    field_simp
  rw [hpow, channelBhattacharyya_eq_sum, Fintype.sum_prod_type]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun uPre _ ↦ ?_)
    (by norm_num)
  rw [sum_zmod2_sc]
  set p0 := (polarizedSubchannel W m i 0 (z, uPre)).toReal
  set p1 := (polarizedSubchannel W m i 1 (z, uPre)).toReal
  have hp0 : 0 ≤ p0 := ENNReal.toReal_nonneg
  have hp1 : 0 ≤ p1 := ENNReal.toReal_nonneg
  by_cases hle : p1 ≤ p0
  · have hdec : polarSCBitDecision W m i z uPre = 0 := ite_eq_left hle
    rw [hdec]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_ne_one, not_false_eq_true,
      mul_one, zero_add]
    calc
      p1 = Real.sqrt (p1 ^ 2) := (Real.sqrt_sq hp1).symm
      _ ≤ Real.sqrt (p0 * p1) := Real.sqrt_le_sqrt (by nlinarith)
  · have hdec : polarSCBitDecision W m i z uPre = 1 := ite_eq_right hle
    rw [hdec]
    simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, mul_one, not_true_eq_false,
      mul_zero, add_zero]
    have hlt : p0 < p1 := lt_of_not_ge hle
    calc
      p0 = Real.sqrt (p0 ^ 2) := (Real.sqrt_sq hp0).symm
      _ ≤ Real.sqrt (p0 * p1) := Real.sqrt_le_sqrt (by nlinarith)

/-- Merge an information bit-vector `msg : A → ZMod 2` and a frozen bit-vector
`frozen : {j // j ∉ A} → ZMod 2` into a full length-$N$ input vector. -/
def polarMergeBits {N : ℕ} (A : Finset (Fin N)) (msg : A → ZMod 2)
    (frozen : {j : Fin N // j ∉ A} → ZMod 2) : Fin N → ZMod 2 :=
  fun j ↦ if h : j ∈ A then msg ⟨j, h⟩ else frozen ⟨j, h⟩

/-- On information indices `j ∈ A`, `polarMergeBits` returns `msg ⟨j, hj⟩`. -/
theorem polarMergeBits_apply_mem {N : ℕ} (A : Finset (Fin N)) (msg : A → ZMod 2)
    (frozen : {j : Fin N // j ∉ A} → ZMod 2) {j : Fin N} (hj : j ∈ A) :
    polarMergeBits A msg frozen j = msg ⟨j, hj⟩ :=
  dite_eq_left hj

/-- On frozen indices `j ∉ A`, `polarMergeBits` returns `frozen ⟨j, hj⟩`. -/
theorem polarMergeBits_apply_notMem {N : ℕ} (A : Finset (Fin N)) (msg : A → ZMod 2)
    (frozen : {j : Fin N // j ∉ A} → ZMod 2) {j : Fin N} (hj : j ∉ A) :
    polarMergeBits A msg frozen j = frozen ⟨j, hj⟩ :=
  dite_eq_right hj

private def polarMergeBitsEquiv (N : ℕ) (A : Finset (Fin N)) :
    ((A → ZMod 2) × ({j : Fin N // j ∉ A} → ZMod 2)) ≃ (Fin N → ZMod 2) where
  toFun p := polarMergeBits A p.1 p.2
  invFun u := (fun j ↦ u j.1, fun j ↦ u j.1)
  left_inv := fun ⟨msg, frozen⟩ ↦
    Prod.ext (funext fun j ↦ dite_eq_left j.2) (funext fun j ↦ dite_eq_right j.2)
  right_inv u := funext fun j ↦ by
    by_cases hj : j ∈ A
    · exact dite_eq_left hj
    · exact dite_eq_right hj

/-- Average SC block decoding error probability $P_e = \mathbb{P}\{u \neq \hat{u}\}$ for a fixed
frozen-bit assignment `frozen` over uniform messages `msg : A → ZMod 2` (Equation (8),
`paper.md:90`). -/
def polarSCBlockError {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ)
    (A : Finset (Fin (2 ^ m))) (frozen : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2) : ℝ :=
  let extFrozen : Fin (2 ^ m) → ZMod 2 := fun j ↦ if h : j ∈ A then 0 else frozen ⟨j, h⟩
  (∑ msg : A → ZMod 2, ∑ z : Fin (2 ^ m) → Y,
      if polarSCDecode W m A extFrozen z ≠ polarMergeBits A msg frozen then
        (dmcExtend (2 ^ m) W (polarEncodeEquiv m (polarMergeBits A msg frozen)) z).toReal
      else 0) /
    (2 : ℝ) ^ A.card

/-- Simplified formula for the zero-frozen SC block error probability
`polarSCBlockError W m A 0`. -/
theorem polarSCBlockError_zero_eq {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ)
    (A : Finset (Fin (2 ^ m))) :
    polarSCBlockError W m A 0 =
      (∑ msg : A → ZMod 2, ∑ z : Fin (2 ^ m) → Y,
          if polarSCDecode W m A 0 z ≠ polarMergeBits A msg 0 then
            (dmcExtend (2 ^ m) W (polarEncodeEquiv m (polarMergeBits A msg 0)) z).toReal
          else 0) /
        (2 : ℝ) ^ A.card := by
  have hfr0 :
      (fun j : Fin (2 ^ m) ↦ if h : j ∈ A then (0 : ZMod 2) else
        (0 : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2) ⟨j, h⟩) = 0 := by
    ext j; simp
  simp only [polarSCBlockError, hfr0]

/-- **Arıkan's SC Block Error Bound (Equation (8), `paper.md:90`)**: averaged over all
$2^{2^m - |\mathcal{A}|}$ frozen-bit assignments, the average block decoding error probability is
bounded above by $\frac{1}{2} \sum_{i \in \mathcal{A}} Z(W_{2^m}^{(i)}) \le
\sum_{i \in \mathcal{A}} Z(W_{2^m}^{(i)})$. -/
theorem sc_mean_blockError_le_sum_bhattacharyya {Y : Type*} [Fintype Y] (W : BDMC Y) (m : ℕ)
    (A : Finset (Fin (2 ^ m))) :
    (1 / (2 : ℝ) ^ (2 ^ m - A.card)) *
        ∑ frozen : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2,
          polarSCBlockError W m A frozen ≤
      (1 / 2 : ℝ) * ∑ i ∈ A, channelBhattacharyya (polarizedSubchannel W m i) ∧
    (1 / (2 : ℝ) ^ (2 ^ m - A.card)) *
        ∑ frozen : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2,
          polarSCBlockError W m A frozen ≤
      ∑ i ∈ A, channelBhattacharyya (polarizedSubchannel W m i) := by
  have hcardA : A.card ≤ 2 ^ m := by simpa using Finset.card_le_univ A
  have hpow :
      (1 / (2 : ℝ) ^ (2 ^ m - A.card)) * ((2 : ℝ) ^ A.card)⁻¹ = 1 / (2 : ℝ) ^ (2 ^ m) := by
    have hsplit : (2 : ℝ) ^ (2 ^ m) = (2 : ℝ) ^ (2 ^ m - A.card) * (2 : ℝ) ^ A.card := by
      conv_lhs => rw [show 2 ^ m = (2 ^ m - A.card) + A.card by omega, pow_add]
    rw [hsplit]
    field_simp
  let term (u : Fin (2 ^ m) → ZMod 2) (z : Fin (2 ^ m) → Y) (i : Fin (2 ^ m)) : ℝ :=
    (dmcExtend (2 ^ m) W (polarEncodeEquiv m u) z).toReal *
      (if polarSCBitDecision W m i z
          (fun j : Fin i.val ↦ u ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ u i then 1 else 0)
  have hterm_nn : ∀ u z i, 0 ≤ term u z i := fun u z i ↦
    mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  have hhalf :
      (1 / (2 : ℝ) ^ (2 ^ m - A.card)) *
          ∑ frozen : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2, polarSCBlockError W m A frozen ≤
        (1 / 2 : ℝ) * ∑ i ∈ A, channelBhattacharyya (polarizedSubchannel W m i) := by
    have hrew :
        (1 / (2 : ℝ) ^ (2 ^ m - A.card)) *
            ∑ frozen : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2, polarSCBlockError W m A frozen =
          (1 / (2 : ℝ) ^ (2 ^ m)) *
            ∑ p : (A → ZMod 2) × ({j : Fin (2 ^ m) // j ∉ A} → ZMod 2), ∑ z : Fin (2 ^ m) → Y,
              if polarSCDecode W m A (fun j ↦ if h : j ∈ A then 0 else p.2 ⟨j, h⟩) z ≠
                  polarMergeBits A p.1 p.2 then
                (dmcExtend (2 ^ m) W (polarEncodeEquiv m (polarMergeBits A p.1 p.2)) z).toReal
              else 0 := by
      have hinner :
          (∑ frozen : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2, polarSCBlockError W m A frozen) =
            (∑ frozen : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2,
              ∑ msg : A → ZMod 2, ∑ z : Fin (2 ^ m) → Y,
                if polarSCDecode W m A (fun j ↦ if h : j ∈ A then 0 else frozen ⟨j, h⟩) z ≠
                    polarMergeBits A msg frozen then
                  (dmcExtend (2 ^ m) W (polarEncodeEquiv m (polarMergeBits A msg frozen)) z).toReal
                else 0) * ((2 : ℝ) ^ A.card)⁻¹ := by
        simp_rw [polarSCBlockError, div_eq_mul_inv, ← Finset.sum_mul]
      rw [hinner]
      calc
        (1 / (2 : ℝ) ^ (2 ^ m - A.card)) * ((∑ frozen : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2,
            ∑ msg : A → ZMod 2, ∑ z : Fin (2 ^ m) → Y,
              if polarSCDecode W m A (fun j ↦ if h : j ∈ A then 0 else frozen ⟨j, h⟩) z ≠
                  polarMergeBits A msg frozen then
                (dmcExtend (2 ^ m) W (polarEncodeEquiv m (polarMergeBits A msg frozen)) z).toReal
              else 0) * ((2 : ℝ) ^ A.card)⁻¹)
          = ((1 / (2 : ℝ) ^ (2 ^ m - A.card)) * ((2 : ℝ) ^ A.card)⁻¹) *
              (∑ frozen : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2,
                ∑ msg : A → ZMod 2, ∑ z : Fin (2 ^ m) → Y,
                  if polarSCDecode W m A (fun j ↦ if h : j ∈ A then 0 else frozen ⟨j, h⟩) z ≠
                      polarMergeBits A msg frozen then
                    (dmcExtend (2 ^ m) W
                      (polarEncodeEquiv m (polarMergeBits A msg frozen)) z).toReal
                  else 0) := by ring
        _ = (1 / (2 : ℝ) ^ (2 ^ m)) *
              ∑ p : (A → ZMod 2) × ({j : Fin (2 ^ m) // j ∉ A} → ZMod 2), ∑ z : Fin (2 ^ m) → Y,
                if polarSCDecode W m A (fun j ↦ if h : j ∈ A then 0 else p.2 ⟨j, h⟩) z ≠
                    polarMergeBits A p.1 p.2 then
                  (dmcExtend (2 ^ m) W (polarEncodeEquiv m (polarMergeBits A p.1 p.2)) z).toReal
                else 0 := by
              rw [hpow, Fintype.sum_prod_type]
              congr 1
              exact Finset.sum_comm
    rw [hrew]
    have hpt :
        ∀ p : (A → ZMod 2) × ({j : Fin (2 ^ m) // j ∉ A} → ZMod 2), ∀ z : Fin (2 ^ m) → Y,
          (if polarSCDecode W m A (fun j ↦ if h : j ∈ A then 0 else p.2 ⟨j, h⟩) z ≠
              polarMergeBits A p.1 p.2 then
            (dmcExtend (2 ^ m) W (polarEncodeEquiv m (polarMergeBits A p.1 p.2)) z).toReal
          else 0) ≤
            ∑ i ∈ A, term (polarMergeBits A p.1 p.2) z i := by
      intro p z
      by_cases hne :
          polarSCDecode W m A (fun j ↦ if h : j ∈ A then 0 else p.2 ⟨j, h⟩) z ≠
            polarMergeBits A p.1 p.2
      · rw [ite_eq_left hne]
        have hfr : ∀ i ∉ A, polarMergeBits A p.1 p.2 i =
            (fun j ↦ if h : j ∈ A then 0 else p.2 ⟨j, h⟩) i := fun i hi ↦ by
          change (if h : i ∈ A then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩) =
            if h : i ∈ A then 0 else p.2 ⟨i, h⟩
          rw [dite_eq_right hi, dite_eq_right hi]
        obtain ⟨i₀, hi₀A, hi₀_err⟩ :=
          polarSCDecode_ne_imp_exists_genie_error W m A _ z _ hfr hne
        have hsingle :
            (dmcExtend (2 ^ m) W (polarEncodeEquiv m (polarMergeBits A p.1 p.2)) z).toReal =
              term (polarMergeBits A p.1 p.2) z i₀ := by
          simp [term, hi₀_err]
        rw [hsingle]
        exact Finset.single_le_sum (f := fun i ↦ term (polarMergeBits A p.1 p.2) z i)
          (fun i _ ↦ hterm_nn _ _ i) hi₀A
      · rw [ite_eq_right hne]
        exact Finset.sum_nonneg fun i _ ↦ hterm_nn _ _ i
    have hsum_eq :
        (∑ u : Fin (2 ^ m) → ZMod 2, ∑ z : Fin (2 ^ m) → Y, ∑ i ∈ A, term u z i) =
          ∑ i ∈ A, ∑ u : Fin (2 ^ m) → ZMod 2, ∑ z : Fin (2 ^ m) → Y, term u z i := by
      calc
        ∑ u : Fin (2 ^ m) → ZMod 2, ∑ z : Fin (2 ^ m) → Y, ∑ i ∈ A, term u z i
          = ∑ u : Fin (2 ^ m) → ZMod 2, ∑ i ∈ A, ∑ z : Fin (2 ^ m) → Y, term u z i :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i ∈ A, ∑ u : Fin (2 ^ m) → ZMod 2, ∑ z : Fin (2 ^ m) → Y, term u z i :=
              Finset.sum_comm
    calc
      _ ≤ (1 / (2 : ℝ) ^ (2 ^ m)) *
            ∑ p : (A → ZMod 2) × ({j : Fin (2 ^ m) // j ∉ A} → ZMod 2), ∑ z : Fin (2 ^ m) → Y,
              ∑ i ∈ A, term (polarMergeBits A p.1 p.2) z i :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun z _ ↦ hpt p z) (by positivity)
      _ = (1 / (2 : ℝ) ^ (2 ^ m)) *
            ∑ u : Fin (2 ^ m) → ZMod 2, ∑ z : Fin (2 ^ m) → Y, ∑ i ∈ A, term u z i := by
          congr 1
          exact (polarMergeBitsEquiv (2 ^ m) A).sum_comp
            (fun u ↦ ∑ z : Fin (2 ^ m) → Y, ∑ i ∈ A, term u z i)
      _ = ∑ i ∈ A, (1 / (2 : ℝ) ^ (2 ^ m)) *
            ∑ u : Fin (2 ^ m) → ZMod 2, ∑ z : Fin (2 ^ m) → Y, term u z i := by
          rw [hsum_eq, Finset.mul_sum]
      _ ≤ ∑ i ∈ A, (1 / 2 : ℝ) * channelBhattacharyya (polarizedSubchannel W m i) :=
          Finset.sum_le_sum fun i _ ↦ genieSCError_prob_le_bhattacharyya W m i
      _ = (1 / 2 : ℝ) * ∑ i ∈ A, channelBhattacharyya (polarizedSubchannel W m i) :=
          (Finset.mul_sum _ _ _).symm
  have hsum_nn : 0 ≤ ∑ i ∈ A, channelBhattacharyya (polarizedSubchannel W m i) :=
    Finset.sum_nonneg fun i _ ↦ (channelBhattacharyya_mem_Icc (polarizedSubchannel W m i)).1
  exact ⟨hhalf, by linarith⟩

/-! ### 3. Translation-invariant channels, zero-frozen BSC bound, and noiseless SC exactness -/

/-- Additive-shift invariance of `dmcExtend` for any translation-invariant binary channel. -/
theorem toReal_dmcExtend_add_shift {m : ℕ} {V : BDMC (ZMod 2)}
    (hV : ∀ a x y, (V (x + a) (y + a)).toReal = (V x y).toReal)
    (x y a : Fin (2 ^ m) → ZMod 2) :
    (dmcExtend (2 ^ m) V (x + a) (y + a)).toReal = (dmcExtend (2 ^ m) V x y).toReal := by
  simp only [toReal_dmcExtend_apply, Pi.add_apply]
  exact Finset.prod_congr rfl fun j _ ↦ hV (a j) (x j) (y j)

private lemma toReal_polarizedSubchannel_add_shift {m : ℕ} {V : BDMC (ZMod 2)}
    (hV : ∀ a x y, (V (x + a) (y + a)).toReal = (V x y).toReal)
    (i : Fin (2 ^ m)) (ui : ZMod 2) (z : Fin (2 ^ m) → ZMod 2)
    (uPre : Fin i.val → ZMod 2) (v : Fin (2 ^ m) → ZMod 2) :
    (polarizedSubchannel V m i (ui + v i)
        (z + polarEncodeEquiv m v,
          fun j : Fin i.val ↦ uPre j + v ⟨j.val, lt_trans j.isLt i.isLt⟩)).toReal =
      (polarizedSubchannel V m i ui (z, uPre)).toReal := by
  rw [toReal_polarizedSubchannel_apply, toReal_polarizedSubchannel_apply]
  let vSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2 :=
    fun k ↦ v ⟨i.val + 1 + k.val, by have := k.isLt; have := i.isLt; omega⟩
  refine (Fintype.sum_equiv (Equiv.addRight vSuf) _ _ fun uSuf ↦ ?_).symm
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hass :
      assemblePolarInput i
          (fun k : Fin i.val ↦ uPre k + v ⟨k.val, lt_trans k.isLt i.isLt⟩)
          (ui + v i)
          ((Equiv.addRight vSuf) uSuf) =
        assemblePolarInput i uPre ui uSuf + v := by
    ext k
    simp only [Pi.add_apply, Equiv.coe_addRight]
    rcases lt_trichotomy k.val i.val with hlt | heq | hgt
    · rw [assemblePolarInput_apply_lt i _ _ _ k hlt, assemblePolarInput_apply_lt i _ _ _ k hlt]
    · rw [assemblePolarInput_apply_eq i _ _ _ k heq, assemblePolarInput_apply_eq i _ _ _ k heq,
        Fin.ext heq]
    · rw [assemblePolarInput_apply_gt i _ _ _ k hgt, assemblePolarInput_apply_gt i _ _ _ k hgt]
      have hsub : i.val + 1 + (k.val - (i.val + 1)) = k.val := by omega
      have hv : vSuf ⟨k.val - (i.val + 1), by have := k.isLt; omega⟩ = v k :=
        congrArg v (Fin.ext hsub)
      simp only [Pi.add_apply, hv]
  have hlin :
      Matrix.vecMul (assemblePolarInput i uPre ui uSuf + v) (polarTransformMatrix m) j =
        Matrix.vecMul (assemblePolarInput i uPre ui uSuf) (polarTransformMatrix m) j +
          polarEncodeEquiv m v j := by
    rw [Matrix.add_vecMul, Pi.add_apply, polarEncodeEquiv_apply]
  rw [hass, hlin, Pi.add_apply, hV]

private lemma polarSCDecodePrefix_add_frozen {m : ℕ} {V : BDMC (ZMod 2)}
    (hV : ∀ a x y, (V (x + a) (y + a)).toReal = (V x y).toReal)
    (A : Finset (Fin (2 ^ m))) (v : Fin (2 ^ m) → ZMod 2) (hv : ∀ i ∈ A, v i = 0)
    (z : Fin (2 ^ m) → ZMod 2) (k : ℕ) (j : Fin k) (hj : j.val < 2 ^ m) :
    polarSCDecodePrefix V m A v (z + polarEncodeEquiv m v) k j =
      polarSCDecodePrefix V m A 0 z k j + v ⟨j.val, hj⟩ := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    by_cases hjk : j.val < k
    · rw [polarSCDecodePrefix_lt V m A v (z + polarEncodeEquiv m v) (Nat.le_succ k) j hjk,
        polarSCDecodePrefix_lt V m A 0 z (Nat.le_succ k) j hjk]
      exact ih ⟨j.val, hjk⟩ hj
    · have hjeq : j.val = k := by omega
      have hk : k < 2 ^ m := by omega
      have hstep : ∀ (fr : Fin (2 ^ m) → ZMod 2) (w : Fin (2 ^ m) → ZMod 2),
          polarSCDecodePrefix V m A fr w (k + 1) j =
            if (⟨k, hk⟩ : Fin (2 ^ m)) ∈ A then
              polarSCBitDecision V m ⟨k, hk⟩ w (polarSCDecodePrefix V m A fr w k)
            else fr ⟨k, hk⟩ := fun fr w ↦ by
        simp only [polarSCDecodePrefix, dite_eq_right hjk, dite_eq_left hk]
      rw [hstep, hstep]
      have hidx : (⟨j.val, hj⟩ : Fin (2 ^ m)) = ⟨k, hk⟩ := Fin.ext hjeq
      rw [hidx]
      split_ifs with hmem
      · rw [hv ⟨k, hk⟩ hmem, add_zero]
        unfold polarSCBitDecision
        have hpre :
            polarSCDecodePrefix V m A v (z + polarEncodeEquiv m v) k =
              fun r : Fin k ↦
                polarSCDecodePrefix V m A 0 z k r + v ⟨r.val, lt_trans r.isLt hk⟩ := by
          ext r
          exact ih r (lt_trans r.isLt hk)
        rw [hpre]
        have h0 := toReal_polarizedSubchannel_add_shift hV ⟨k, hk⟩ 0 z
          (polarSCDecodePrefix V m A 0 z k) v
        have h1 := toReal_polarizedSubchannel_add_shift hV ⟨k, hk⟩ 1 z
          (polarSCDecodePrefix V m A 0 z k) v
        rw [hv ⟨k, hk⟩ hmem, add_zero] at h0 h1
        rw [h0, h1]
      · simp

/-- For any translation-invariant binary channel `V` (in particular `bscZMod2 p`), every frozen-bit
assignment achieves the exact same SC block error probability as the all-zero frozen vector `0`. -/
theorem polarSCBlockError_eq_zero_of_add_invariant {m : ℕ} {V : BDMC (ZMod 2)}
    (hV : ∀ a x y, (V (x + a) (y + a)).toReal = (V x y).toReal)
    (A : Finset (Fin (2 ^ m))) (frozen : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2) :
    polarSCBlockError V m A frozen = polarSCBlockError V m A 0 := by
  let v : Fin (2 ^ m) → ZMod 2 := polarMergeBits A 0 frozen
  have hvA : ∀ i ∈ A, v i = 0 := fun i hi ↦ dite_eq_left hi
  have hfr_eq : (fun j : Fin (2 ^ m) ↦ if h : j ∈ A then (0 : ZMod 2) else frozen ⟨j, h⟩) = v :=
    rfl
  have hfr0 :
      (fun j : Fin (2 ^ m) ↦ if h : j ∈ A then (0 : ZMod 2) else
        (0 : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2) ⟨j, h⟩) = 0 := by
    ext j; simp
  have hmerge : ∀ msg : A → ZMod 2,
      polarMergeBits A msg frozen = polarMergeBits A msg 0 + v := by
    intro msg
    ext j
    simp only [Pi.add_apply, polarMergeBits, v]
    split_ifs <;> simp
  simp only [polarSCBlockError, hfr_eq, hfr0]
  congr 1
  refine Finset.sum_congr rfl fun msg _ ↦ ?_
  refine (Fintype.sum_equiv (Equiv.addRight (polarEncodeEquiv m v)) _ _ fun z ↦ ?_).symm
  have hdec : polarSCDecode V m A v (z + polarEncodeEquiv m v) = polarSCDecode V m A 0 z + v := by
    ext j
    exact polarSCDecodePrefix_add_frozen hV A v hvA z (2 ^ m) j j.isLt
  have henc :
      polarEncodeEquiv m (polarMergeBits A msg frozen) =
        polarEncodeEquiv m (polarMergeBits A msg 0) + polarEncodeEquiv m v := by
    rw [hmerge msg, polarEncodeEquiv_apply, polarEncodeEquiv_apply, polarEncodeEquiv_apply,
      Matrix.add_vecMul]
  simp only [Equiv.coe_addRight, hdec]
  rw [henc, toReal_dmcExtend_add_shift hV]
  simp only [hmerge msg, ne_eq, add_left_inj]

/-- **Zero-Frozen BSC SC Error Bound (Equation (8) & Section 3.3, `paper.md:90,168`)**: for
$\mathrm{BSC}(p)$ and the all-zero frozen vector $u_{\mathcal{A}^c} = 0$, the SC block error
probability satisfies
$P_e \le \frac{1}{2} \sum_{i \in \mathcal{A}} Z(W_{2^m}^{(i)}) \le
\sum_{i \in \mathcal{A}} Z(W_{2^m}^{(i)})$. -/
theorem sc_zeroFrozen_bsc_blockError_le_sum_bhattacharyya (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) (A : Finset (Fin (2 ^ m))) :
    polarSCBlockError (bscZMod2 p hp0 hp1) m A 0 ≤
      (1 / 2 : ℝ) * ∑ i ∈ A, channelBhattacharyya (polarizedSubchannel (bscZMod2 p hp0 hp1) m i) ∧
    polarSCBlockError (bscZMod2 p hp0 hp1) m A 0 ≤
      ∑ i ∈ A, channelBhattacharyya (polarizedSubchannel (bscZMod2 p hp0 hp1) m i) := by
  obtain ⟨hmean, _⟩ := sc_mean_blockError_le_sum_bhattacharyya (bscZMod2 p hp0 hp1) m A
  have hcard : Fintype.card ({j : Fin (2 ^ m) // j ∉ A} → ZMod 2) = 2 ^ (2 ^ m - A.card) := by
    rw [Fintype.card_fun, ZMod.card 2, Fintype.card_subtype_compl]
    simp
  have hconst :
      (∑ frozen : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2,
          polarSCBlockError (bscZMod2 p hp0 hp1) m A frozen) =
        (2 : ℝ) ^ (2 ^ m - A.card) * polarSCBlockError (bscZMod2 p hp0 hp1) m A 0 := by
    calc
      ∑ frozen : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2,
          polarSCBlockError (bscZMod2 p hp0 hp1) m A frozen
        = ∑ _frozen : {j : Fin (2 ^ m) // j ∉ A} → ZMod 2,
            polarSCBlockError (bscZMod2 p hp0 hp1) m A 0 :=
            Finset.sum_congr rfl fun frozen _ ↦
              polarSCBlockError_eq_zero_of_add_invariant
                (toReal_bscZMod2_add p hp0 hp1) A frozen
      _ = (2 : ℝ) ^ (2 ^ m - A.card) * polarSCBlockError (bscZMod2 p hp0 hp1) m A 0 := by
            rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat]
  rw [hconst, ← mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul] at hmean
  have hsum_nn :
      0 ≤ ∑ i ∈ A, channelBhattacharyya (polarizedSubchannel (bscZMod2 p hp0 hp1) m i) :=
    Finset.sum_nonneg fun i _ ↦
      (channelBhattacharyya_mem_Icc (polarizedSubchannel (bscZMod2 p hp0 hp1) m i)).1
  exact ⟨hmean, by linarith⟩

private def zmod2Sign (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

private lemma zmod2Sign_add (a b : ZMod 2) :
    zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2Sign, h11]

private lemma prod_bscZMod2_zero_eq_fourier {N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin N → ZMod 2) :
    (∏ j : Fin N, (bscZMod2 p hp0 hp1 (x j) 0).toReal) =
      (1 / (2 : ℝ) ^ N) *
        ∑ s : Fin N → ZMod 2, (1 - 2 * p) ^ hammingNorm s * zmod2Sign (s ⬝ᵥ x) := by
  have hfactor : ∀ j : Fin N,
      (bscZMod2 p hp0 hp1 (x j) 0).toReal = (1 / 2 : ℝ) * (zmod2Sign (x j) * (1 - 2 * p) + 1) := by
    intro j
    rw [toReal_bscZMod2_apply]
    rcases zmod2_cases (x j) with h | h
    · rw [h]; simp [zmod2Sign]; ring
    · rw [h]; simp [zmod2Sign]
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [_root_.one_div_pow]
  congr 1
  rw [Finset.prod_add]
  let equivSet : Finset (Fin N) ≃ (Fin N → ZMod 2) :=
    { toFun := fun S j ↦ if j ∈ S then 1 else 0
      invFun := fun s ↦ Finset.univ.filter fun j ↦ s j ≠ 0
      left_inv := fun S ↦ by ext j; simp
      right_inv := fun s ↦ by
        ext j
        rcases zmod2_cases (s j) with h | h <;> simp [h] }
  rw [Finset.powerset_univ, ← equivSet.sum_comp]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hnorm : hammingNorm (equivSet S) = S.card := by
    simp only [hammingNorm, equivSet, Equiv.coe_fn_mk]
    congr 1; ext j; simp
  have hdot : equivSet S ⬝ᵥ x = ∑ j ∈ S, x j := by
    simp [dotProduct, equivSet, ite_mul]
  have hsign_sum : ∀ T : Finset (Fin N),
      (∏ j ∈ T, zmod2Sign (x j)) = zmod2Sign (∑ j ∈ T, x j) := by
    intro T
    induction T using Finset.induction with
    | empty => simp [zmod2Sign]
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, zmod2Sign_add, ih]
  rw [hnorm, hdot, ← hsign_sum S, Finset.prod_const_one, mul_one,
    Finset.prod_mul_distrib, Finset.prod_const, mul_comm]

private lemma sum_zmod2Sign_dotProduct_nonneg {k N : ℕ}
    (f : (Fin k → ZMod 2) →+ (Fin N → ZMod 2)) (s : Fin N → ZMod 2) :
    0 ≤ ∑ u : Fin k → ZMod 2, zmod2Sign (s ⬝ᵥ f u) := by
  by_cases hall : ∀ u : Fin k → ZMod 2, s ⬝ᵥ f u = 0
  · refine Finset.sum_nonneg fun u _ ↦ ?_
    rw [hall u]
    simp [zmod2Sign]
  · push Not at hall
    obtain ⟨u₀, hu₀⟩ := hall
    have h1 : s ⬝ᵥ f u₀ = 1 := by
      rcases zmod2_cases (s ⬝ᵥ f u₀) with h | h
      · exact (hu₀ h).elim
      · exact h
    have hneg :
        (∑ u : Fin k → ZMod 2, zmod2Sign (s ⬝ᵥ f u)) =
          -(∑ u : Fin k → ZMod 2, zmod2Sign (s ⬝ᵥ f u)) := by
      calc
        ∑ u : Fin k → ZMod 2, zmod2Sign (s ⬝ᵥ f u)
          = ∑ u : Fin k → ZMod 2, zmod2Sign (s ⬝ᵥ f (u + u₀)) :=
              (Fintype.sum_equiv (Equiv.addRight u₀) _ _ fun _ ↦ rfl).symm
        _ = ∑ u : Fin k → ZMod 2, -(zmod2Sign (s ⬝ᵥ f u)) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [map_add, dotProduct_add, zmod2Sign_add, h1]
              simp [zmod2Sign]
        _ = -(∑ u : Fin k → ZMod 2, zmod2Sign (s ⬝ᵥ f u)) := by rw [Finset.sum_neg_distrib]
    linarith

private lemma polarizedSubchannel_bscZMod2_one_lt_zero (p : ℝ) (hp0 : 0 ≤ p) (hp_half : p < 1 / 2)
    (m : ℕ) (i : Fin (2 ^ m)) :
    (polarizedSubchannel (bscZMod2 p hp0 (by linarith)) m i 1 (0, 0)).toReal <
      (polarizedSubchannel (bscZMod2 p hp0 (by linarith)) m i 0 (0, 0)).toReal := by
  have hp1 : p ≤ 1 := by linarith
  have hr_pos : 0 < 1 - 2 * p := by linarith
  rw [toReal_polarizedSubchannel_apply, toReal_polarizedSubchannel_apply,
    ← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  let f : (Fin (2 ^ m - (i.val + 1)) → ZMod 2) →+ (Fin (2 ^ m) → ZMod 2) :=
    { toFun := fun uSuf ↦ Matrix.vecMul (assemblePolarInput i 0 0 uSuf) (polarTransformMatrix m)
      map_zero' := by
        have h0 : assemblePolarInput i (0 : Fin i.val → ZMod 2) 0 0 = 0 := by
          ext j
          rcases lt_trichotomy j.val i.val with hlt | heq | hgt
          · rw [assemblePolarInput_apply_lt i _ _ _ j hlt]; rfl
          · rw [assemblePolarInput_apply_eq i _ _ _ j heq]; rfl
          · rw [assemblePolarInput_apply_gt i _ _ _ j hgt]; rfl
        rw [h0, Matrix.zero_vecMul]
      map_add' := fun a b ↦ by
        rw [← Matrix.add_vecMul]
        congr 1; ext j; simp only [Pi.add_apply]
        rcases lt_trichotomy j.val i.val with hlt | heq | hgt
        · rw [assemblePolarInput_apply_lt i _ _ _ j hlt,
            assemblePolarInput_apply_lt i _ _ _ j hlt,
            assemblePolarInput_apply_lt i _ _ _ j hlt]; simp
        · rw [assemblePolarInput_apply_eq i _ _ _ j heq,
            assemblePolarInput_apply_eq i _ _ _ j heq,
            assemblePolarInput_apply_eq i _ _ _ j heq]; simp
        · rw [assemblePolarInput_apply_gt i _ _ _ j hgt,
            assemblePolarInput_apply_gt i _ _ _ j hgt,
            assemblePolarInput_apply_gt i _ _ _ j hgt]; rfl }
  have h1_eq : ∀ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2,
      Matrix.vecMul (assemblePolarInput i 0 1 uSuf) (polarTransformMatrix m) =
        polarTransformRow m i + f uSuf := by
    intro uSuf
    have hass : assemblePolarInput i (0 : Fin i.val → ZMod 2) 1 uSuf =
        Pi.single i (1 : ZMod 2) + assemblePolarInput i 0 0 uSuf := by
      ext j; simp only [Pi.add_apply]
      rcases lt_trichotomy j.val i.val with hlt | heq | hgt
      · have hne : j ≠ i := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)
        rw [assemblePolarInput_apply_lt i _ _ _ j hlt,
          assemblePolarInput_apply_lt i _ _ _ j hlt, Pi.single_eq_of_ne hne, zero_add]
      · rw [assemblePolarInput_apply_eq i _ _ _ j heq,
          assemblePolarInput_apply_eq i _ _ _ j heq, Fin.ext heq, Pi.single_eq_same, add_zero]
      · have hne : j ≠ i := fun h ↦ Nat.ne_of_gt hgt (congrArg Fin.val h)
        rw [assemblePolarInput_apply_gt i _ _ _ j hgt,
          assemblePolarInput_apply_gt i _ _ _ j hgt, Pi.single_eq_of_ne hne, zero_add]
    rw [hass, Matrix.add_vecMul]
    congr 1; ext j
    simp [Matrix.vecMul, dotProduct, polarTransformRow_apply, Pi.single_apply]
  have hdiff :
      (∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2,
          ∏ j : Fin (2 ^ m), (bscZMod2 p hp0 hp1 (f uSuf j) 0).toReal) -
        (∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2,
          ∏ j : Fin (2 ^ m),
            (bscZMod2 p hp0 hp1
              (Matrix.vecMul (assemblePolarInput i 0 1 uSuf) (polarTransformMatrix m) j)
              0).toReal) =
        (1 / (2 : ℝ) ^ (2 ^ m)) *
          ∑ s : Fin (2 ^ m) → ZMod 2,
            (1 - 2 * p) ^ hammingNorm s *
              (1 - zmod2Sign (s ⬝ᵥ polarTransformRow m i)) *
              (∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2, zmod2Sign (s ⬝ᵥ f uSuf)) := by
    simp_rw [h1_eq, prod_bscZMod2_zero_eq_fourier p hp0 hp1, ← Finset.mul_sum, ← mul_sub]
    congr 1
    calc
      (∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2,
          ∑ s : Fin (2 ^ m) → ZMod 2, (1 - 2 * p) ^ hammingNorm s * zmod2Sign (s ⬝ᵥ f uSuf)) -
        (∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2,
          ∑ s : Fin (2 ^ m) → ZMod 2,
            (1 - 2 * p) ^ hammingNorm s * zmod2Sign (s ⬝ᵥ (polarTransformRow m i + f uSuf)))
        = ∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2,
            ∑ s : Fin (2 ^ m) → ZMod 2,
              ((1 - 2 * p) ^ hammingNorm s * zmod2Sign (s ⬝ᵥ f uSuf) -
                (1 - 2 * p) ^ hammingNorm s *
                  zmod2Sign (s ⬝ᵥ (polarTransformRow m i + f uSuf))) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_sub_distrib _ _).symm
      _ = ∑ s : Fin (2 ^ m) → ZMod 2,
            ∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2,
              ((1 - 2 * p) ^ hammingNorm s * zmod2Sign (s ⬝ᵥ f uSuf) -
                (1 - 2 * p) ^ hammingNorm s *
                  zmod2Sign (s ⬝ᵥ (polarTransformRow m i + f uSuf))) := Finset.sum_comm
      _ = ∑ s : Fin (2 ^ m) → ZMod 2,
            (1 - 2 * p) ^ hammingNorm s *
              (1 - zmod2Sign (s ⬝ᵥ polarTransformRow m i)) *
              (∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2, zmod2Sign (s ⬝ᵥ f uSuf)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun uSuf _ ↦ ?_
            rw [dotProduct_add, zmod2Sign_add]
            ring
  change
      (∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2,
        ∏ j : Fin (2 ^ m),
          (bscZMod2 p hp0 hp1
            (Matrix.vecMul (assemblePolarInput i 0 1 uSuf) (polarTransformMatrix m) j)
            0).toReal) <
      ∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2,
        ∏ j : Fin (2 ^ m), (bscZMod2 p hp0 hp1 (f uSuf j) 0).toReal
  suffices hpos : 0 <
      (∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2,
          ∏ j : Fin (2 ^ m), (bscZMod2 p hp0 hp1 (f uSuf j) 0).toReal) -
        (∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2,
          ∏ j : Fin (2 ^ m),
            (bscZMod2 p hp0 hp1
              (Matrix.vecMul (assemblePolarInput i 0 1 uSuf) (polarTransformMatrix m) j)
              0).toReal) by
    linarith
  rw [hdiff]
  refine mul_pos (by positivity) ?_
  let s₀ : Fin (2 ^ m) → ZMod 2 := (polarTransformMatrix m).col i
  have hs₀_dot : ∀ k : Fin (2 ^ m), s₀ ⬝ᵥ polarTransformRow m k = if k = i then 1 else 0 := by
    intro k
    have hsq := congrFun (congrFun (polarTransformMatrix_mul_self m) k) i
    simpa [s₀, dotProduct, Matrix.mul_apply, Matrix.one_apply, polarTransformRow_apply,
      Matrix.col_apply, mul_comm] using hsq
  have hs₀_f : ∀ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2, s₀ ⬝ᵥ f uSuf = 0 := by
    intro uSuf
    have hdot_vec :
        s₀ ⬝ᵥ f uSuf = (assemblePolarInput i 0 0 uSuf) ⬝ᵥ (polarTransformMatrix m *ᵥ s₀) := by
      simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dotProduct, Matrix.vecMul, Matrix.mulVec,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hGs₀ : polarTransformMatrix m *ᵥ s₀ = Pi.single i 1 := by
      ext k
      have h := hs₀_dot k
      simpa [Matrix.mulVec, dotProduct, s₀, polarTransformRow_apply, Matrix.col_apply,
        Pi.single_apply, mul_comm] using h
    rw [hdot_vec, hGs₀, dotProduct_single, mul_one, assemblePolarInput_apply_eq i _ _ _ i rfl]
  have hs₀_pos :
      0 < (1 - 2 * p) ^ hammingNorm s₀ * (1 - zmod2Sign (s₀ ⬝ᵥ polarTransformRow m i)) *
        (∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2, zmod2Sign (s₀ ⬝ᵥ f uSuf)) := by
    rw [hs₀_dot i, ite_eq_left rfl]
    have hsum_pos :
        (∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2, zmod2Sign (s₀ ⬝ᵥ f uSuf)) =
          (2 : ℝ) ^ (2 ^ m - (i.val + 1)) := by
      simp only [hs₀_f, zmod2Sign, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        ZMod.card 2, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [hsum_pos]
    have hsign1 : 1 - zmod2Sign 1 = 2 := by simp [zmod2Sign]; norm_num
    rw [hsign1]
    positivity
  refine Finset.sum_pos' (fun s _ ↦ ?_) ⟨s₀, Finset.mem_univ s₀, hs₀_pos⟩
  have h1 : 0 ≤ (1 - 2 * p) ^ hammingNorm s := pow_nonneg hr_pos.le _
  have h2 : 0 ≤ 1 - zmod2Sign (s ⬝ᵥ polarTransformRow m i) := by
    unfold zmod2Sign; split_ifs <;> norm_num
  have h3 : 0 ≤ ∑ uSuf : Fin (2 ^ m - (i.val + 1)) → ZMod 2, zmod2Sign (s ⬝ᵥ f uSuf) :=
    sum_zmod2Sign_dotProduct_nonneg f s
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-- Exact noiseless SC single-bit decision over $\mathrm{BSC}(p)$ for any $0 \le p < 1/2$:
given an unperturbed codeword $y = u G_{2^m}$ and true prefix $u_{<i}$, the SC decision rule
recovers $u_i$ with zero error. -/
theorem polarSCBitDecision_noiseless_bsc (p : ℝ) (hp0 : 0 ≤ p) (hp_half : p < 1 / 2)
    (m : ℕ) (i : Fin (2 ^ m)) (u : Fin (2 ^ m) → ZMod 2) :
    polarSCBitDecision (bscZMod2 p hp0 (by linarith)) m i (polarEncodeEquiv m u)
        (fun j : Fin i.val ↦ u ⟨j.val, lt_trans j.isLt i.isLt⟩) = u i := by
  have hp1 : p ≤ 1 := by linarith
  have hlt := polarizedSubchannel_bscZMod2_one_lt_zero p hp0 hp_half m i
  have hshift := fun ui : ZMod 2 ↦
    toReal_polarizedSubchannel_add_shift (toReal_bscZMod2_add p hp0 hp1) i ui 0 0 u
  simp only [Pi.zero_apply, zero_add] at hshift
  unfold polarSCBitDecision
  have h0 := hshift (u i)
  have h1 := hshift (u i + 1)
  have hu2 : u i + u i = 0 := CharTwo.add_self_eq_zero (u i)
  have hu1 : u i + 1 + u i = 1 := by
    calc u i + 1 + u i = (u i + u i) + 1 := by ring
      _ = 1 := by rw [hu2, zero_add]
  rw [hu2] at h0
  rw [hu1] at h1
  rcases zmod2_cases (u i) with hu | hu
  · rw [hu] at h0 h1 ⊢
    simp only [zero_add] at h1
    rw [h0, h1, ite_eq_left hlt.le]
  · rw [hu] at h0 h1 ⊢
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11] at h1
    rw [h0, h1, ite_eq_right (not_le_of_gt hlt)]

/-- Exact noiseless SC decoding over $\mathrm{BSC}(p)$ ($0 \le p < 1/2$): for every polarization
depth $m$, every information set $\mathcal{A}$, every frozen assignment, and every $u$ matching
`frozen` off $\mathcal{A}$, `polarSCDecode` recovers $u$ identically from $y = u G_{2^m}$. -/
theorem polarSCDecode_noiseless_bsc (p : ℝ) (hp0 : 0 ≤ p) (hp_half : p < 1 / 2)
    (m : ℕ) (A : Finset (Fin (2 ^ m))) (frozen : Fin (2 ^ m) → ZMod 2)
    (u : Fin (2 ^ m) → ZMod 2) (hfrozen : ∀ i ∉ A, u i = frozen i) :
    polarSCDecode (bscZMod2 p hp0 (by linarith)) m A frozen (polarEncodeEquiv m u) = u := by
  by_contra hne
  obtain ⟨i, _, hi_err⟩ := polarSCDecode_ne_imp_exists_genie_error
    (bscZMod2 p hp0 (by linarith)) m A frozen (polarEncodeEquiv m u) u hfrozen hne
  exact hi_err (polarSCBitDecision_noiseless_bsc p hp0 hp_half m i u)

/-! ### 4. Scaling-exponent rate threshold (Section 2.3, Equation (9)) -/

/-- The finite-length reliable communication rate threshold $I(W) - n^{-1/\mu}$ from
Equation (9) (`paper.md:96`). -/
def scalingRateThreshold (cap : ℝ) (n : ℕ) (μ : ℝ) : ℝ :=
  cap - (n : ℝ) ^ (-(1 / μ))

/-- For any positive blocklength $n \ge 1$, the scaling-exponent threshold is strictly below
channel capacity $I(W)$ (Equation (9), `paper.md:96`). -/
theorem scalingRateThreshold_lt_capacity (cap : ℝ) {n : ℕ} (hn : 0 < n) (μ : ℝ) :
    scalingRateThreshold cap n μ < cap := by
  unfold scalingRateThreshold
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow_pos : 0 < (n : ℝ) ^ (-(1 / μ)) := Real.rpow_pos_of_pos hn_pos _
  linarith

/-- Monotonicity of `scalingRateThreshold` in the blocklength $n$: for $\mu > 0$ and
$1 \le n_1 \le n_2$, larger blocklength increases the reliable rate threshold toward $I(W)$. -/
theorem scalingRateThreshold_mono_length (cap : ℝ) {n₁ n₂ : ℕ} (hn₁ : 0 < n₁)
    (hle : n₁ ≤ n₂) {μ : ℝ} (hμ : 0 < μ) :
    scalingRateThreshold cap n₁ μ ≤ scalingRateThreshold cap n₂ μ := by
  unfold scalingRateThreshold
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hle_r : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hle
  have hexp_pos : 0 < 1 / μ := one_div_pos.mpr hμ
  have hpow : (n₁ : ℝ) ^ (1 / μ) ≤ (n₂ : ℝ) ^ (1 / μ) :=
    Real.rpow_le_rpow hn₁_pos.le hle_r hexp_pos.le
  have hinv : ((n₂ : ℝ) ^ (1 / μ))⁻¹ ≤ ((n₁ : ℝ) ^ (1 / μ))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos hn₁_pos _) hpow
  rw [Real.rpow_neg hn₁_pos.le, Real.rpow_neg (hn₁_pos.le.trans hle_r)]
  linarith

end Papers.arxiv_2212_13421
