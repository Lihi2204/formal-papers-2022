module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Achilleas Anastasopoulos,
   S. Sandeep Pradhan, "Upper Bounds on the Feedback Error Exponent of Channels With States and
   Memory", arXiv:2202.09933 (v1), https://arxiv.org/abs/2202.09933. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2202_09933.CounterexampleChannel
public import Papers.arxiv_2202_09933.CounterexampleVLC
public import Papers.arxiv_2202_09933.DriftLemmas

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexample Construction for Log-Drift and KL-Radius Bounds (`arXiv:2202.09933v1`)

Constructs the 4-message variable-length code family `logDriftCounterexampleVLC m` ($m \ge 1$)
over the positive-everywhere 1-step input-delay channel `(delayChannel, delayStateKernel)` and
the conditional message channel `condMsgChannel`.

Establishes:
- `vlcConditionalPathPMF_logDriftCounterexampleVLC`: exact conditional path distribution,
- `logDriftCounterexampleVLC_errorProb_lt_half`: $P_e \le 2\delta < 1/2$,
- `logDriftCounterexample_yPrev_pos`, `logDriftCounterexample_wStar_zero`, and exact step weights on
  the positive-probability prefix $Y^{2m+1} = \mathrm{false}^{2m+1}$.

All results use only standard Lean axioms.

## Formalization notes

See `Papers/arxiv_2202_09933/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for full mathematical explanations of the refutations.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2202_09933

/-! ### 4-message counterexample VLC and exact path characterization -/

section CounterexampleVLCDef

/-- First message bit `b₁(w)` of `w : Fin 4` (`w ∈ {2, 3}`). -/
def msgBit1 (w : Fin 4) : Bool := decide (w.1 / 2 = 1)

/-- Second message bit `b₂(w)` of `w : Fin 4` (`w ∈ {1, 3}`). -/
def msgBit2 (w : Fin 4) : Bool := decide (w.1 % 2 = 1)

/-- Reconstructs a 4-ary message in `Fin 4` from two message bits `(b1, b2)`. -/
def bitsToFin4 (b1 b2 : Bool) : Fin 4 :=
  ⟨(if b1 then 2 else 0) + (if b2 then 1 else 0), by cases b1 <;> cases b2 <;> decide⟩

/-- First bit recovery on `bitsToFin4 b1 b2`. -/
@[simp]
lemma msgBit1_bitsToFin4 (b1 b2 : Bool) : msgBit1 (bitsToFin4 b1 b2) = b1 := by
  cases b1 <;> cases b2 <;> decide

/-- Second bit recovery on `bitsToFin4 b1 b2`. -/
@[simp]
lemma msgBit2_bitsToFin4 (b1 b2 : Bool) : msgBit2 (bitsToFin4 b1 b2) = b2 := by
  cases b1 <;> cases b2 <;> decide

/-- Round-trip recovery `bitsToFin4 (msgBit1 w) (msgBit2 w) = w`. -/
@[simp]
lemma bitsToFin4_msgBits (w : Fin 4) : bitsToFin4 (msgBit1 w) (msgBit2 w) = w := by
  fin_cases w <;> decide

private def msgEquiv : Fin 4 ≃ Bool × Bool where
  toFun w := (msgBit1 w, msgBit2 w)
  invFun p := bitsToFin4 p.1 p.2
  left_inv := bitsToFin4_msgBits
  right_inv p := Prod.ext (msgBit1_bitsToFin4 p.1 p.2) (msgBit2_bitsToFin4 p.1 p.2)

/-- Sums a function over `Fin 4` by splitting into the two message bits
`(msgBit1 w, msgBit2 w)`. -/
lemma sum_fin4_bits (f : Bool → Bool → ℝ) :
    (∑ w : Fin 4, f (msgBit1 w) (msgBit2 w)) =
      f false false + f false true + f true false + f true true := by
  rw [← Equiv.sum_comp msgEquiv.symm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, msgEquiv, Equiv.coe_fn_symm_mk,
    msgBit1_bitsToFin4, msgBit2_bitsToFin4]
  ring

/-- Open-loop input bit at step `t` for message `w : Fin 4` in `logDriftCounterexampleVLC m`. -/
def ceInput (m : ℕ) (w : Fin 4) (t : ℕ) : Bool :=
  if t < m then msgBit1 w else if t ≤ 2 * m then msgBit2 w else msgBit1 w

/-- Definitional unfolding of `ceInput`. -/
lemma ceInput_def (m : ℕ) (w : Fin 4) (t : ℕ) :
    ceInput m w t =
      if t < m then msgBit1 w else if t ≤ 2 * m then msgBit2 w else msgBit1 w := by rfl

/-- Deterministic state at step `t` produced by `delayStateKernel` on `ceInput m w`. -/
def ceState (m : ℕ) (w : Fin 4) : ℕ → Bool
  | 0 => false
  | t + 1 => ceInput m w t

/-- Base case `t = 0` for `ceState`. -/
@[simp]
lemma ceState_zero (m : ℕ) (w : Fin 4) : ceState m w 0 = false := by rfl

/-- Step case `t + 1` for `ceState`. -/
@[simp]
lemma ceState_succ (m : ℕ) (w : Fin 4) (t : ℕ) : ceState m w (t + 1) = ceInput m w t := by rfl

/-- 4-message open-loop VLC of length `2 * m + 2` refuting `lem:Kl Q_w and Q bar` and
`lem: log drift` on `(delayChannel, delayStateKernel)`. -/
def logDriftCounterexampleVLC (m : ℕ) : VLC Bool Bool 4 (2 * m + 2) where
  encoder t w _ := ceInput m w t.1
  decoder t yPref :=
    if h : m + 1 < t.1 + 1 then
      bitsToFin4 (yPref ⟨1, by omega⟩) (yPref ⟨m + 1, h⟩)
    else 0
  stopTime _ := 2 * m + 2
  stopTime_pos _ := by omega
  stopTime_le _ := le_rfl
  stopTime_causal _ _ _ _ _ := Iff.rfl

/-- Encoder evaluation of `logDriftCounterexampleVLC`. -/
@[simp]
lemma logDriftCounterexampleVLC_encoder (m : ℕ) (t : Fin (2 * m + 2)) (w : Fin 4)
    (yPref : Fin t.1 → Bool) :
    (logDriftCounterexampleVLC m).encoder t w yPref = ceInput m w t.1 := by rfl

/-- Conditional message channel $Q_w(y_r) = \mathbb{P}(Y_r = y_r \mid W = w, Y^{r-1} = y^{r-1})$
(`eq:Q_w`, `proof_lem_logdrift.tex:8`). -/
def condMsgChannel {X Y S : Type*} [Fintype Y] [Nonempty Y] {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (r : Fin N) (yPrev : Fin r.1 → Y) (w : Fin M) : PMF Y :=
  condPMF (vlcJointPMF Q stateKernel vlc) (fun ω ↦ (ω.2 r).2.2)
    (fun ω ↦ (ω.1, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))) (w, yPrev)

/-- Definitional unfolding of `condMsgChannel`. -/
lemma condMsgChannel_def {X Y S : Type*} [Fintype Y] [Nonempty Y] {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (r : Fin N) (yPrev : Fin r.1 → Y) (w : Fin M) :
    condMsgChannel Q stateKernel vlc r yPrev w =
      condPMF (vlcJointPMF Q stateKernel vlc) (fun ω ↦ (ω.2 r).2.2)
        (fun ω ↦ (ω.1, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))) (w, yPrev) := by rfl

/-- Deterministic `(X, S, Y)` trajectory generated by `logDriftCounterexampleVLC m` on message `w`
and output sequence `y`. -/
def cePathDet (m : ℕ) (w : Fin 4) (k : ℕ) (y : Fin k → Bool) :
    Fin k → Bool × Bool × Bool :=
  fun i ↦ (ceInput m w i.1, ceState m w i.1, y i)

/-- Definitional unfolding of `cePathDet`. -/
lemma cePathDet_def (m : ℕ) (w : Fin 4) (k : ℕ) (y : Fin k → Bool) :
    cePathDet m w k y = fun i ↦ (ceInput m w i.1, ceState m w i.1, y i) := by rfl

/-- Pointwise evaluation of `cePathDet`. -/
@[simp]
lemma cePathDet_apply (m : ℕ) (w : Fin 4) (k : ℕ) (y : Fin k → Bool) (i : Fin k) :
    cePathDet m w k y i = (ceInput m w i.1, ceState m w i.1, y i) := by rfl

private lemma pmf_pi_snoc {α : Type*} (k : ℕ) (p : Fin (k + 1) → PMF α) :
    PMF.pi p = (PMF.pi (fun i : Fin k ↦ p i.castSucc)).bind fun f ↦
      (p (Fin.last k)).map fun a ↦ Fin.snoc f a := by
  classical
  ext g
  conv_lhs => rw [(Fin.snoc_init_self g).symm, PMF.pi_apply, Fin.prod_univ_castSucc]
  rw [PMF.bind_apply, tsum_eq_single (Fin.init g)]
  · rw [PMF.map_apply, tsum_eq_single (g (Fin.last k))]
    · rw [PMF.pi_apply]
      split_ifs with h
      · simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.init_def]
      · exact absurd (Fin.snoc_init_self g).symm h
    · intro a ha
      have hne : g ≠ Fin.snoc (Fin.init g) a := fun h ↦ ha <| by
        simpa [Fin.snoc_last] using (congrArg (fun f : Fin (k + 1) → α ↦ f (Fin.last k)) h).symm
      simp [hne]
  · intro f hf
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]; intro a
    have hne : g ≠ Fin.snoc f a := fun h ↦ hf <| funext fun i ↦ by
      simpa [Fin.snoc_castSucc, Fin.init_def] using
        (congrArg (fun q : Fin (k + 1) → α ↦ q i.castSucc) h).symm
    simp [hne]

private lemma pmf_pi_map_takePrefix_aux {α : Type*} :
    ∀ (d N k : ℕ), k + d = N → ∀ (hk : k ≤ N) (p : Fin N → PMF α),
      (PMF.pi p).map (takePrefix k hk) =
        PMF.pi fun i : Fin k ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
  | 0, N, k, hdk, hk, p => by
    have hkN : k = N := by omega
    subst hkN
    rw [show (takePrefix k hk : (Fin k → α) → Fin k → α) = id from funext takePrefix_self,
      PMF.map_id]
  | d + 1, N, k, hdk, hk, p => by
    cases N with
    | zero => omega
    | succ n =>
      have hk_n : k ≤ n := by omega
      have hinit : (PMF.pi p).map Fin.init = PMF.pi fun i : Fin n ↦ p i.castSucc := by
        rw [pmf_pi_snoc, PMF.map_bind]
        conv_rhs => rw [← PMF.bind_pure (PMF.pi fun i : Fin n ↦ p i.castSucc)]
        congr 1; funext f
        have hconst : (Fin.init ∘ fun a : α ↦ (Fin.snoc f a : Fin (n + 1) → α)) =
            Function.const α f :=
          funext fun a ↦ funext fun i ↦ by simp [Fin.init_def]
        rw [PMF.map_comp, hconst, PMF.map_const]
      have hcomp : (takePrefix k hk : (Fin (n + 1) → α) → Fin k → α) =
          takePrefix k hk_n ∘ Fin.init := funext fun f ↦ funext fun i ↦ by
        simp [takePrefix_apply, Fin.init_def]
      rw [hcomp, ← PMF.map_comp, hinit,
        pmf_pi_map_takePrefix_aux d n k (by omega) hk_n (fun i : Fin n ↦ p i.castSucc)]
      rfl

/-- Exact path distribution of `logDriftCounterexampleVLC m` conditioned on message `w`. -/
theorem vlcConditionalPathPMF_logDriftCounterexampleVLC (m : ℕ) (w : Fin 4) :
    ∀ (k : ℕ) (hk : k ≤ 2 * m + 2),
      vlcConditionalPathPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m) w k hk =
        (PMF.pi fun i : Fin k ↦ delayBSC (ceState m w i.1)).map (cePathDet m w k)
  | 0, hk => by
    rw [vlcConditionalPathPMF_zero]; ext z
    rw [Subsingleton.elim z Fin.elim0, PMF.pure_apply_self, PMF.map_apply,
      tsum_eq_single Fin.elim0]
    · simp [PMF.pi_apply, Subsingleton.elim (cePathDet m w 0 Fin.elim0) Fin.elim0]
    · intro y hy; exact absurd (Subsingleton.elim y Fin.elim0) hy
  | k + 1, hk => by
    rw [vlcConditionalPathPMF_succ,
      vlcConditionalPathPMF_logDriftCounterexampleVLC m w k (Nat.le_of_succ_le hk), PMF.bind_map]
    have hbody : (fun yPref : Fin k → Bool ↦
        let z := cePathDet m w k yPref
        let x := (logDriftCounterexampleVLC m).encoder ⟨k, hk⟩ w fun i ↦ (z i).2.2
        (delayStateKernel k (fun i ↦ (z i).2.1) (fun i ↦ (z i).1)).bind fun s ↦
          (delayChannel s x).map fun y ↦ Fin.snoc z (x, s, y)) =
        fun yPref : Fin k → Bool ↦
          (delayBSC (ceState m w k)).map fun yk ↦ cePathDet m w (k + 1) (Fin.snoc yPref yk) := by
      funext yPref
      have hx_eq : (logDriftCounterexampleVLC m).encoder ⟨k, hk⟩ w
          (fun i ↦ (cePathDet m w k yPref i).2.2) = ceInput m w k := rfl
      have hs_eq : delayStateKernel k (fun i ↦ (cePathDet m w k yPref i).2.1)
          (fun i ↦ (cePathDet m w k yPref i).1) = PMF.pure (ceState m w k) := by
        cases k with
        | zero => rw [delayStateKernel_zero, ceState_zero]
        | succ t => rw [delayStateKernel_succ, ceState_succ]; rfl
      dsimp only; rw [hx_eq, hs_eq, PMF.pure_bind, delayChannel_def, ← delayBSC_def]
      refine congrArg ((delayBSC (ceState m w k)).map) (funext fun yk ↦ funext fun i ↦ ?_)
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [cePathDet]
    dsimp only [Function.comp_def]
    rw [hbody, pmf_pi_snoc k (fun i : Fin (k + 1) ↦ delayBSC (ceState m w i.1)), PMF.map_bind]
    congr 1; funext yPref; rw [PMF.map_comp]; rfl

private lemma sum_pi_bool_coord_ne {N : ℕ} (p : Fin N → PMF Bool) (j : Fin N) (b₀ : Bool) :
    (∑ y : Fin N → Bool, (if y j ≠ b₀ then (PMF.pi p y).toReal else 0)) =
      (p j (!b₀)).toReal := by
  classical
  let g : Fin N → Bool → ℝ := fun i b ↦
    if i = j then (if b ≠ b₀ then (p i b).toReal else 0) else (p i b).toReal
  have hprod : ∀ y : Fin N → Bool,
      (if y j ≠ b₀ then (PMF.pi p y).toReal else 0) = ∏ i : Fin N, g i (y i) := fun y ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
    by_cases hy : y j ≠ b₀
    · simp only [hy, ne_eq, not_false_eq_true, ↓reduceIte]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [g]; split_ifs with hij hb
      · rfl
      · subst hij; exact absurd hy hb
      · rfl
    · simp only [hy, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, hy])).symm
  simp_rw [hprod]
  rw [(Fintype.prod_sum fun i b ↦ g i b).symm, Finset.prod_eq_single j]
  · simp only [g, ↓reduceIte, Fintype.sum_bool]; cases b₀ <;> simp
  · intro i _ hij; simp only [g, hij, ↓reduceIte]; exact (p i).sum_toReal_eq_one
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Decoding error probability of `logDriftCounterexampleVLC m` is at most `2 * delayDelta < 1 / 2`
for all `m ≥ 1`. -/
theorem logDriftCounterexampleVLC_errorProb_lt_half {m : ℕ} (hm : 1 ≤ m) :
    (logDriftCounterexampleVLC m).errorProb delayChannel delayStateKernel ≤ 2 * delayDelta ∧
      (logDriftCounterexampleVLC m).errorProb delayChannel delayStateKernel < 1 / 2 := by
  let vlc := logDriftCounterexampleVLC m
  have hdec : ∀ y : Fin (2 * m + 2) → Bool,
      vlc.decode y = bitsToFin4 (y ⟨1, by omega⟩) (y ⟨m + 1, by omega⟩) := fun y ↦ by
    rw [VLC.decode_def]
    change (if h : m + 1 < 2 * m + 2 - 1 + 1 then
      bitsToFin4 (y ⟨1, by omega⟩) (y ⟨m + 1, by omega⟩) else 0) = _
    split_ifs with h
    · rfl
    · omega
  have hw_err : ∀ w : Fin 4,
      (∑ z : Fin (2 * m + 2) → Bool × Bool × Bool,
        if vlc.decode (fun i ↦ (z i).2.2) ≠ w then
          (vlcConditionalPathPMF delayChannel delayStateKernel vlc w
            (2 * m + 2) le_rfl z).toReal else 0) ≤ 2 * delayDelta := fun w ↦ by
    have hrew : (∑ z : Fin (2 * m + 2) → Bool × Bool × Bool,
        if vlc.decode (fun i ↦ (z i).2.2) ≠ w then
          (vlcConditionalPathPMF delayChannel delayStateKernel vlc w
            (2 * m + 2) le_rfl z).toReal else 0) =
        ∑ z : Fin (2 * m + 2) → Bool × Bool × Bool,
          (vlcConditionalPathPMF delayChannel delayStateKernel vlc w
            (2 * m + 2) le_rfl z).toReal *
            (if vlc.decode (fun i ↦ (z i).2.2) ≠ w then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> ring
    rw [hrew, vlcConditionalPathPMF_logDriftCounterexampleVLC m w (2 * m + 2) le_rfl,
      ← sum_mul_toReal_eq_sum_map _ (cePathDet m w (2 * m + 2))]
    let p : Fin (2 * m + 2) → PMF Bool := fun i ↦ delayBSC (ceState m w i.1)
    have hle_sum : (∑ y : Fin (2 * m + 2) → Bool,
          (PMF.pi p y).toReal * (if vlc.decode y ≠ w then (1 : ℝ) else 0)) ≤
        (∑ y : Fin (2 * m + 2) → Bool,
          if y ⟨1, by omega⟩ ≠ msgBit1 w then (PMF.pi p y).toReal else 0) +
        (∑ y : Fin (2 * m + 2) → Bool,
          if y ⟨m + 1, by omega⟩ ≠ msgBit2 w then (PMF.pi p y).toReal else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hd : vlc.decode y ≠ w
      · have hor : y ⟨1, by omega⟩ ≠ msgBit1 w ∨ y ⟨m + 1, by omega⟩ ≠ msgBit2 w := by
          by_contra hboth; push Not at hboth; apply hd
          rw [hdec y, hboth.1, hboth.2, bitsToFin4_msgBits]
        rcases hor with h1 | h2
        · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hd hc), mul_one,
            ite_eq_left_iff.mpr (fun hc ↦ absurd h1 hc)]
          have hnn : 0 ≤ if y ⟨m + 1, by omega⟩ ≠ msgBit2 w then (PMF.pi p y).toReal else 0 :=
            by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          linarith
        · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hd hc), mul_one,
            ite_eq_left_iff.mpr (fun hc ↦ absurd h2 hc)]
          have hnn : 0 ≤ if y ⟨1, by omega⟩ ≠ msgBit1 w then (PMF.pi p y).toReal else 0 :=
            by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          linarith
      · simp only [hd, ↓reduceIte, mul_zero]
        split_ifs <;> linarith [ENNReal.toReal_nonneg (a := PMF.pi p y)]
    refine hle_sum.trans_eq ?_
    rw [sum_pi_bool_coord_ne p ⟨1, by omega⟩ (msgBit1 w),
      sum_pi_bool_coord_ne p ⟨m + 1, by omega⟩ (msgBit2 w)]
    have hs1 : ceState m w 1 = msgBit1 w := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, ceState_succ, ceInput_def,
        ite_eq_left_iff.mpr (fun h ↦ by omega)]
    have hs2 : ceState m w (m + 1) = msgBit2 w := by
      rw [ceState_succ, ceInput_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ by omega)]
    dsimp [p]
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 2),
      hs1, hs2, toReal_delayBSC_apply, toReal_delayBSC_apply]
    cases msgBit1 w <;> cases msgBit2 w <;> simp <;> ring
  have hbound : vlc.errorProb delayChannel delayStateKernel ≤ 2 * delayDelta := by
    rw [VLC.errorProb_def, Fintype.sum_prod_type]
    have hrow : ∀ w : Fin 4,
        (∑ z : Fin (2 * m + 2) → Bool × Bool × Bool,
          if vlc.decode (fun i ↦ (z i).2.2) ≠ w then
            (vlcJointPMF delayChannel delayStateKernel vlc (w, z)).toReal else 0) ≤
          (1 / 4 : ℝ) * (2 * delayDelta) := fun w ↦ by
      have hfac : ∀ z : Fin (2 * m + 2) → Bool × Bool × Bool,
          (if vlc.decode (fun i ↦ (z i).2.2) ≠ w then
            (vlcJointPMF delayChannel delayStateKernel vlc (w, z)).toReal else 0) =
            (1 / 4 : ℝ) * (if vlc.decode (fun i ↦ (z i).2.2) ≠ w then
              (vlcConditionalPathPMF delayChannel delayStateKernel vlc w
                (2 * m + 2) le_rfl z).toReal else 0) := fun z ↦ by
        rw [vlcJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Nat.cast_ofNat, one_div]
        split_ifs <;> ring
      simp_rw [hfac, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hw_err w) (by norm_num)
    refine (Finset.sum_le_sum fun w _ ↦ hrow w).trans_eq ?_
    simp [Finset.sum_const]
  exact ⟨hbound, hbound.trans_lt (by rw [delayDelta_def]; norm_num)⟩

end CounterexampleVLCDef

/-! ### Exact product posterior and KL / entropy consequences on `yPrev₀ = false^{2m+1}` -/

section PosteriorAnalysis

/-- Likelihood ratio `delayDelta / (1 - delayDelta) = 1 / 10000` for `delayChannel`. -/
def ceRatio : ℝ := delayDelta / (1 - delayDelta)

/-- Definitional unfolding of `ceRatio`. -/
lemma ceRatio_def : ceRatio = delayDelta / (1 - delayDelta) := by rfl

/-- Exact rational value `ceRatio = 1 / 10000`. -/
lemma ceRatio_eq : ceRatio = 1 / 10000 := by rw [ceRatio_def, delayDelta_def]; norm_num

/-- `0 < ceRatio`. -/
lemma ceRatio_pos : 0 < ceRatio := by rw [ceRatio_eq]; norm_num

private lemma ceStep_mul_sub (m : ℕ) (w : Fin 4) (_hm : 1 ≤ m) :
    (∏ i : Fin (2 * m + 1), (delayBSC (ceState m w i.1) false).toReal) =
      (1 - delayDelta) ^ (2 * m + 1) *
        (if msgBit1 w then ceRatio ^ m else 1) *
        (if msgBit2 w then ceRatio ^ m else 1) := by
  have h1d : 1 - delayDelta ≠ 0 := by linarith [delayDelta_lt_half]
  have hfac : ∀ b : Bool, (delayBSC b false).toReal =
      (1 - delayDelta) * (if b then ceRatio else 1) := fun b ↦ by
    rw [toReal_delayBSC_apply, ceRatio]; cases b <;> simp [mul_div_cancel₀ _ h1d]
  rw [Fin.prod_univ_succ, Fin.val_zero, ceState_zero, toReal_delayBSC_apply]
  simp only [↓reduceIte, Fin.val_succ, ceState_succ]
  have h2m : (∏ i : Fin (2 * m), (delayBSC (ceInput m w i.1) false).toReal) =
      (∏ _ : Fin m, (delayBSC (msgBit1 w) false).toReal) *
      (∏ _ : Fin m, (delayBSC (msgBit2 w) false).toReal) := by
    let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m).symm)
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show (e (Sum.inl j)).1 = j.1 from rfl, ceInput_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd j.2 h)]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show (e (Sum.inr j)).1 = m + j.1 from rfl, ceInput_def,
        ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ by omega)]
  rw [h2m, Finset.prod_const, Finset.prod_const, Finset.card_fin,
    hfac (msgBit1 w), hfac (msgBit2 w), mul_pow, mul_pow]
  have hp1 : (if msgBit1 w then ceRatio else 1) ^ m = if msgBit1 w then ceRatio ^ m else 1 := by
    cases msgBit1 w <;> simp
  have hp2 : (if msgBit2 w then ceRatio else 1) ^ m = if msgBit2 w then ceRatio ^ m else 1 := by
    cases msgBit2 w <;> simp
  rw [hp1, hp2]; ring

private lemma vlcJointPMF_logDrift_map_takePrefix {m k : ℕ} (hk : k ≤ 2 * m + 2)
    (w : Fin 4) (yPref : Fin k → Bool) :
    ((vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)).map
      (fun ω ↦ (ω.1, takePrefix k hk (fun i ↦ (ω.2 i).2.2)))) (w, yPref) =
      (4 : ℝ≥0∞)⁻¹ * ∏ i : Fin k, delayBSC (ceState m w i.1) (yPref i) := by
  classical
  rw [vlcJointPMF_def, PMF.map_bind, PMF.bind_apply, tsum_eq_single w]
  · rw [PMF.uniformFintype_apply, Fintype.card_fin,
      vlcConditionalPathPMF_logDriftCounterexampleVLC m w (2 * m + 2) le_rfl, PMF.map_comp]
    have hcomp : (((fun ω : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) ↦
          (ω.1, takePrefix k hk (fun i ↦ (ω.2 i).2.2))) ∘
        Prod.mk w) ∘ cePathDet m w (2 * m + 2)) =
        Prod.mk w ∘ takePrefix k hk := funext fun _ ↦ rfl
    rw [PMF.map_comp, hcomp, ← PMF.map_comp,
      pmf_pi_map_takePrefix_aux (2 * m + 2 - k) (2 * m + 2) k (by omega) hk,
      PMF.map_apply, tsum_eq_single yPref]
    · simp [PMF.pi_apply]
    · intro y' hy'; simp [Ne.symm hy']
  · intro w' hw'
    rw [PMF.map_comp, PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]; intro z; simp [Ne.symm hw']

/-- Exact joint weight of `(w, yPrev₀)` under `logDriftCounterexampleVLC m` for `m ≥ 1`. -/
lemma vlcJointPMF_logDrift_prev_zero_toReal {m : ℕ} (hm : 1 ≤ m) (w : Fin 4) :
    let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
    let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
    let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    ((P.map fun ω ↦ (ω.1, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))) (w, yPrev₀)).toReal =
      ((1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1)) *
        (if msgBit1 w then ceRatio ^ m else 1) * (if msgBit2 w then ceRatio ^ m else 1) := by
  dsimp only
  rw [vlcJointPMF_logDrift_map_takePrefix (Nat.le_succ _), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div, ENNReal.toReal_prod, ceStep_mul_sub m w hm]
  ring

/-- Nonvanishing of the joint weight `(w, yPrev₀)` under `logDriftCounterexampleVLC m`. -/
lemma vlcJointPMF_logDrift_prev_zero_ne_zero {m : ℕ} (hm : 1 ≤ m) (w : Fin 4) :
    let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
    let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
    let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    P.map (fun ω ↦ (ω.1, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))) (w, yPrev₀) ≠ 0 := by
  dsimp only; intro h0
  have hreal := congrArg ENNReal.toReal h0
  rw [vlcJointPMF_logDrift_prev_zero_toReal hm w, ENNReal.toReal_zero] at hreal
  have h1d : 0 < 1 - delayDelta := by linarith [delayDelta_lt_half]
  have hpos2 : 0 < if msgBit1 w then ceRatio ^ m else (1 : ℝ) := by
    cases msgBit1 w <;> [norm_num; exact pow_pos ceRatio_pos m]
  have hpos3 : 0 < if msgBit2 w then ceRatio ^ m else (1 : ℝ) := by
    cases msgBit2 w <;> [norm_num; exact pow_pos ceRatio_pos m]
  exact (mul_pos (mul_pos (by positivity) hpos2) hpos3).ne' hreal

/-- On `logDriftCounterexampleVLC m` (`m ≥ 1`), the output prefix `yPrev₀ = false^{2m+1}` has
strictly positive marginal probability. -/
theorem logDriftCounterexample_yPrev_pos {m : ℕ} (hm : 1 ≤ m) :
    let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
    let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
    let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    0 < (P.map (fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)) yPrev₀).toReal ∧
      P.map (fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)) yPrev₀ ≠ 0 := by
  dsimp only
  let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
  let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
  let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
  have hne : P.map (fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)) yPrev₀ ≠ 0 := by
    rw [pmf_map_snd_eq_sum P Prod.fst
      (fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)) yPrev₀]
    intro h0
    exact vlcJointPMF_logDrift_prev_zero_ne_zero hm 0
      (Finset.sum_eq_zero_iff.mp h0 (0 : Fin 4) (Finset.mem_univ _))
  exact ⟨ENNReal.toReal_pos hne ((P.map _).apply_ne_top _), hne⟩

/-- On `logDriftCounterexampleVLC m` (`m ≥ 1`) at `yPrev₀`, `w = 0` maximizes the posterior joint
weight over `Fin 4`. -/
theorem logDriftCounterexample_wStar_zero {m : ℕ} (hm : 1 ≤ m) (w : Fin 4) :
    let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
    let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
    let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    (P.map (fun ω ↦ (ω.1, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))) (w, yPrev₀)).toReal ≤
      (P.map (fun ω ↦ (ω.1, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)))
        (0, yPrev₀)).toReal := by
  dsimp only
  rw [vlcJointPMF_logDrift_prev_zero_toReal hm w, vlcJointPMF_logDrift_prev_zero_toReal hm 0]
  have hm10 : msgBit1 (0 : Fin 4) = false := by decide
  have hm20 : msgBit2 (0 : Fin 4) = false := by decide
  rw [hm10, hm20]
  have hc₀ : 0 ≤ (1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1) := by
    have h1d : 0 ≤ 1 - delayDelta := by linarith [delayDelta_lt_half]
    positivity
  have hq_le : ceRatio ^ m ≤ 1 := pow_le_one₀ ceRatio_pos.le (by rw [ceRatio_eq]; norm_num)
  have hb1 : (if msgBit1 w then ceRatio ^ m else 1) ≤ (1 : ℝ) := by
    cases msgBit1 w <;> simp [hq_le]
  have hb2 : (if msgBit2 w then ceRatio ^ m else 1) ≤ (1 : ℝ) := by
    cases msgBit2 w <;> simp [hq_le]
  calc
    1 / 4 * (1 - delayDelta) ^ (2 * m + 1) * (if msgBit1 w then ceRatio ^ m else 1) *
        (if msgBit2 w then ceRatio ^ m else 1)
        ≤ 1 / 4 * (1 - delayDelta) ^ (2 * m + 1) * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb1 hc₀) hb2
        (by cases msgBit2 w <;> [norm_num; exact (pow_pos ceRatio_pos m).le])
        (mul_nonneg hc₀ zero_le_one)
    _ = _ := by simp

/-- Exact joint weight of `(Y_r, (W, Y^{r-1}))` at `(y, (w, yPrev₀))` for `m ≥ 1`. -/
lemma vlcJointPMF_logDrift_step_snoc_toReal {m : ℕ} (hm : 1 ≤ m) (w : Fin 4) (y : Bool) :
    let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
    let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
    let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    ((P.map fun ω ↦ ((ω.2 r).2.2, (ω.1, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))))
      (y, (w, yPrev₀))).toReal =
      ((1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1)) *
        (if msgBit1 w then ceRatio ^ m else 1) * (if msgBit2 w then ceRatio ^ m else 1) *
        (delayBSC (msgBit2 w) y).toReal := by
  classical
  dsimp only
  let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
  let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
  let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
  have hmap_eq :
      P.map (fun ω ↦ ((ω.2 r).2.2, (ω.1, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))))
        (y, (w, yPrev₀)) =
      P.map (fun ω ↦ (ω.1, takePrefix (2 * m + 2) le_rfl (fun i ↦ (ω.2 i).2.2)))
        (w, Fin.snoc yPrev₀ y) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    have hiff : (y, (w, yPrev₀)) =
        ((ω.2 r).2.2, (ω.1, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))) ↔
        (w, Fin.snoc yPrev₀ y) =
        (ω.1, takePrefix (2 * m + 2) le_rfl (fun i ↦ (ω.2 i).2.2)) := by
      rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨hy, hw, hpre⟩
        refine ⟨hw, funext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
        · simpa [Fin.snoc_last, takePrefix_apply, r] using hy
        · simpa [Fin.snoc_castSucc, takePrefix_apply] using congr_fun hpre j
      · rintro ⟨hw, hfull⟩
        refine ⟨?_, hw, funext fun j ↦ ?_⟩
        · simpa [Fin.snoc_last, takePrefix_apply, r] using congr_fun hfull (Fin.last (2 * m + 1))
        · simpa [Fin.snoc_castSucc, takePrefix_apply] using congr_fun hfull j.castSucc
    convert if_congr hiff rfl rfl
  rw [hmap_eq, vlcJointPMF_logDrift_map_takePrefix le_rfl, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, one_div, ENNReal.toReal_prod, Fin.prod_univ_castSucc, Fin.snoc_last]
  have hinit : (∏ i : Fin (2 * m + 1), (delayBSC (ceState m w i.castSucc.1)
      ((Fin.snoc yPrev₀ y : Fin (2 * m + 2) → Bool) i.castSucc)).toReal) =
      (1 - delayDelta) ^ (2 * m + 1) *
        (if msgBit1 w then ceRatio ^ m else 1) * (if msgBit2 w then ceRatio ^ m else 1) := by
    rw [← ceStep_mul_sub m w hm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Fin.snoc_castSucc, yPrev₀]
  have hlast : ceState m w (Fin.last (2 * m + 1)).1 = msgBit2 w := by
    rw [Fin.val_last, ceState_succ, ceInput_def]; simp [show ¬ 2 * m < m by omega]
  rw [hinit, hlast]; ring

end PosteriorAnalysis

end Papers.arxiv_2202_09933

end
