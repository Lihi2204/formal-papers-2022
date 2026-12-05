module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11152.Defs
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decomposition of Generalized Protocols (`decompose.tex`)

This module formalizes Section 5 (`decompose.tex`) of Huacheng Yu, *Strong XOR Lemma for
Communication with Bounded Rounds* (`arXiv:2208.11152`):

* Message-space families `MsgLt` and `MsgLast`, transcript embeddings `msgToLt` and `msgToLast`,
  and ambient `ProtocolView`s `piLtView` ($\pi_{<k}$) and `piLastView` ($\pi_k$) sharing the
  exact sample space of a $(k+1)$-copy protocol `π`.
* Proposition `prop_pi<k_pk_rect`: `HasPartialRectPropOn π μ W` implies `HasRectPropOn` for both
  `piLtView π` (with respect to $\mu^k$) and `piLastView π` (with respect to $\mu$).
* Proposition `prop_pi<k_pik_S_rect`: `IsRectEvent (piLtView π) S → IsPartialRectEvent S` and
  `IsRectEvent (piLastView π) S → IsPartialRectEvent S`.
* Lemma `lem_sum_thetacost`: pointwise product identity
  `θ(π_{<k} @ X,Y,M) * θ(π_k @ X,Y,M) = θ(π @ X,Y,M)` on `π.support`.
* Lemma `lem_sum_chicost`: pointwise product identities for Alice's and Bob's $\chi^2$-costs.
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib.Probability
open scoped BigOperators ENNReal

section DecomposeDefs

universe u v w

variable {X : Type u} {Y : Type v} {r k : ℕ} {Msg : Fin (r + 1) → Type w}

/-- Message type family of `π_{<k}`: appends `X_k` to round `0`. -/
@[expose] def MsgLt (X : Type u) (r : ℕ) (Msg : Fin (r + 1) → Type w) :
    Fin (r + 1) → Type (max u w)
  | ⟨0, h⟩ => Msg ⟨0, h⟩ × X
  | ⟨n + 1, h⟩ => ULift.{u} (Msg ⟨n + 1, h⟩)

/-- Finiteness of each message space of `π_{<k}`. -/
instance instFintypeMsgLt [Fintype X] [∀ i, Fintype (Msg i)] (i : Fin (r + 1)) :
    Fintype (MsgLt X r Msg i) := by
  cases i with
  | mk t ht =>
    cases t with
    | zero => exact show Fintype (Msg ⟨0, ht⟩ × X) by infer_instance
    | succ n => exact show Fintype (ULift.{u} (Msg ⟨n + 1, ht⟩)) by infer_instance

/-- Message type family of `π_k`: prepends `Y_{<k}` to round `1`. -/
@[expose] def MsgLast (Y : Type v) (k r : ℕ) (Msg : Fin (r + 1) → Type w) :
    Fin (r + 1) → Type (max v w)
  | ⟨0, h⟩ => ULift.{v} (Msg ⟨0, h⟩)
  | ⟨1, h⟩ => (Fin k → Y) × Msg ⟨1, h⟩
  | ⟨n + 2, h⟩ => ULift.{v} (Msg ⟨n + 2, h⟩)

/-- Finiteness of each message space of `π_k`. -/
instance instFintypeMsgLast [Fintype Y] [∀ i, Fintype (Msg i)] (i : Fin (r + 1)) :
    Fintype (MsgLast Y k r Msg i) := by
  cases i with
  | mk t ht =>
    cases t with
    | zero => exact show Fintype (ULift.{v} (Msg ⟨0, ht⟩)) by infer_instance
    | succ n =>
      cases n with
      | zero => exact show Fintype ((Fin k → Y) × Msg ⟨1, ht⟩) by infer_instance
      | succ m => exact show Fintype (ULift.{v} (Msg ⟨m + 2, ht⟩)) by infer_instance

/-- Transcript embedding `(X_k, M) ↦ M^{(π_{<k})}`. -/
@[expose] def msgToLt (xk : X) (m : Transcript r Msg) : Transcript r (MsgLt X r Msg)
  | ⟨0, h⟩ => (m ⟨0, h⟩, xk)
  | ⟨n + 1, h⟩ => ULift.up (m ⟨n + 1, h⟩)

/-- Inverse extraction `M^{(π_{<k})} ↦ (X_k, M)`. -/
@[expose] def msgFromLt (m : Transcript r (MsgLt X r Msg)) : X × Transcript r Msg :=
  ((m 0).2, fun i =>
    match i with
    | ⟨0, h⟩ => (m ⟨0, h⟩).1
    | ⟨n + 1, h⟩ => (m ⟨n + 1, h⟩).down)

/-- Equivalence between `X × Transcript r Msg` and `Transcript r (MsgLt X r Msg)`. -/
def msgLtEquiv (X : Type u) (r : ℕ) (Msg : Fin (r + 1) → Type w) :
    (X × Transcript r Msg) ≃ Transcript r (MsgLt X r Msg) where
  toFun p := msgToLt p.1 p.2
  invFun := msgFromLt
  left_inv p := by
    rcases p with ⟨xk, m⟩
    refine Prod.ext rfl ?_
    funext i
    cases i with | mk t ht => cases t <;> rfl
  right_inv m := by
    funext i
    cases i with | mk t ht => cases t <;> rfl

/-- Transcript embedding `(Y_{<k}, M) ↦ M^{(π_k)}` (for `1 ≤ r`). -/
@[expose] def msgToLast (ylt : Fin k → Y) (m : Transcript r Msg) :
    Transcript r (MsgLast Y k r Msg)
  | ⟨0, h⟩ => ULift.up (m ⟨0, h⟩)
  | ⟨1, h⟩ => (ylt, m ⟨1, h⟩)
  | ⟨n + 2, h⟩ => ULift.up (m ⟨n + 2, h⟩)

/-- Inverse extraction `M^{(π_k)} ↦ (Y_{<k}, M)` (for `1 ≤ r`). -/
@[expose] def msgFromLast (hr : 1 ≤ r) (m : Transcript r (MsgLast Y k r Msg)) :
    (Fin k → Y) × Transcript r Msg :=
  ((m ⟨1, Nat.succ_lt_succ hr⟩).1, fun i =>
    match i with
    | ⟨0, h⟩ => (m ⟨0, h⟩).down
    | ⟨1, h⟩ => (m ⟨1, h⟩).2
    | ⟨n + 2, h⟩ => (m ⟨n + 2, h⟩).down)

/-- Equivalence between `(Fin k → Y) × Transcript r Msg` and `Transcript r (MsgLast Y k r Msg)`
for `1 ≤ r`. -/
def msgLastEquiv (Y : Type v) (k : ℕ) {r : ℕ} (hr : 1 ≤ r) (Msg : Fin (r + 1) → Type w) :
    ((Fin k → Y) × Transcript r Msg) ≃ Transcript r (MsgLast Y k r Msg) where
  toFun p := msgToLast p.1 p.2
  invFun := msgFromLast hr
  left_inv p := by
    rcases p with ⟨ylt, m⟩
    refine Prod.ext rfl ?_
    funext i
    cases i with | mk t ht => cases t with | zero => rfl | succ n => cases n <;> rfl
  right_inv m := by
    funext i
    cases i with | mk t ht => cases t with | zero => rfl | succ n => cases n <;> rfl

/-- The last message type of `MsgLt` is equivalent to `Msg (Fin.last r)` whenever `1 ≤ r`. -/
def msgLtLastEquiv (hr : 1 ≤ r) : MsgLt X r Msg (Fin.last r) ≃ Msg (Fin.last r) := by
  cases r with
  | zero => omega
  | succ r' => exact Equiv.ulift

/-- The last message type of `MsgLast` is equivalent to `Msg (Fin.last r)` whenever `2 ≤ r`. -/
def msgLastLastEquiv (hr : 2 ≤ r) : MsgLast Y k r Msg (Fin.last r) ≃ Msg (Fin.last r) := by
  cases r with
  | zero => omega
  | succ r' =>
    cases r' with
    | zero => omega
    | succ r'' => exact Equiv.ulift

/-- View of a `(k + 1)`-copy protocol `π` as the `k`-copy protocol `π_{<k}` (`decompose.tex:13`). -/
@[expose] def piLtView (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) :
    ProtocolView ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)
      (Fin k → X) (Fin k → Y) r (MsgLt X r Msg) where
  law := π
  xOf p := initVec p.1
  yOf p := initVec p.2.1
  mOf p := msgToLt (lastCoord p.1) p.2.2

/-- Ambient distribution of `piLtView π` is `π`. -/
theorem piLtView_law (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) :
    (piLtView π).law = π := by rfl

/-- Alice's input projection of `piLtView π` is `initVec p.1`. -/
theorem piLtView_xOf (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    (p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :
    (piLtView π).xOf p = initVec p.1 := by rfl

/-- Bob's input projection of `piLtView π` is `initVec p.2.1`. -/
theorem piLtView_yOf (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    (p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :
    (piLtView π).yOf p = initVec p.2.1 := by rfl

/-- Transcript projection of `piLtView π` is `msgToLt (lastCoord p.1) p.2.2`. -/
theorem piLtView_mOf (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    (p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :
    (piLtView π).mOf p = msgToLt (lastCoord p.1) p.2.2 := by rfl

/-- View of a `(k + 1)`-copy protocol `π` as the 1-copy protocol `π_k` (`decompose.tex:18`). -/
@[expose] def piLastView (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) :
    ProtocolView ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)
      X Y r (MsgLast Y k r Msg) where
  law := π
  xOf p := lastCoord p.1
  yOf p := lastCoord p.2.1
  mOf p := msgToLast (initVec p.2.1) p.2.2

end DecomposeDefs

/-! ### Propositions `prop_pi<k_pk_rect` and `prop_pi<k_pik_S_rect` -/

section DecomposeRect

variable {X Y : Type*} {r k : ℕ} {Msg : Fin (r + 1) → Type*}

/-- Proposition `prop_pi<k_pk_rect` for `π_{<k}` (`decompose.tex:49-65`): if `π | W` has the
partial rectangle property w.r.t. `μ^{k+1}`, then `π_{<k} | W` has the rectangle property
w.r.t. `μ^k`. -/
theorem prop_pi_lt_rect [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (W : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg))
    (hrect : HasPartialRectPropOn π μ W) :
    HasRectPropOn (piLtView π) (prodDist μ k) W := by
  classical
  rcases hrect with ⟨g₁, g₂, g₃, hg₁, hg₂, hg₃, hfac⟩
  refine ⟨fun xlt mlt => g₁ ((splitLastEquiv X k).symm (xlt, (msgFromLt mlt).1)) (msgFromLt mlt).2,
    fun ylt mlt => ∑ yk : Y, (μ ((msgFromLt mlt).1, yk)).toReal *
      g₂ ((splitLastEquiv Y k).symm (ylt, yk)) (msgFromLt mlt).2 *
      g₃ (msgFromLt mlt).1 ylt (msgFromLt mlt).2,
    fun xlt mlt => hg₁ _ _,
    fun ylt mlt => Finset.sum_nonneg fun yk _ =>
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hg₂ _ _)) (hg₃ _ _ _),
    fun xlt ylt mlt => ?_⟩
  set xk : X := (msgFromLt mlt).1
  set m : Transcript r Msg := (msgFromLt mlt).2
  have hmlt : msgToLt xk m = mlt := (msgLtEquiv X r Msg).right_inv mlt
  let xFull : Fin (k + 1) → X := (splitLastEquiv X k).symm (xlt, xk)
  let yFull : Y → (Fin (k + 1) → Y) := fun yk => (splitLastEquiv Y k).symm (ylt, yk)
  rw [probEqOn_eq_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single xFull]
  · rw [Finset.sum_comm]
    rw [Finset.sum_eq_single m]
    · have hsum_y : (∑ y : Fin (k + 1) → Y,
          if (xFull, y, m) ∈ W ∧ ((piLtView π).xOf (xFull, y, m), (piLtView π).yOf (xFull, y, m),
            (piLtView π).mOf (xFull, y, m)) = (xlt, ylt, mlt) then
            (π (xFull, y, m)).toReal else 0) =
          ∑ yk : Y, if (xFull, yFull yk, m) ∈ W then (π (xFull, yFull yk, m)).toReal else 0 := by
        rw [Fintype.sum_equiv (splitLastEquiv Y k) _
          (fun q : (Fin k → Y) × Y => if q.1 = ylt then
            (if (xFull, yFull q.2, m) ∈ W then (π (xFull, yFull q.2, m)).toReal else 0) else 0)]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single ylt]
          · simp
          · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
          · simp
        · intro y
          have hy_eq : (splitLastEquiv Y k).symm (initVec y, lastCoord y) = y :=
            (splitLastEquiv Y k).left_inv y
          have hinit_x : initVec xFull = xlt := initVec_splitLastEquiv_symm xlt xk
          have hlast_x : lastCoord xFull = xk := lastCoord_splitLastEquiv_symm xlt xk
          change (if (xFull, y, m) ∈ W ∧
              (initVec xFull, initVec y, msgToLt (lastCoord xFull) m) = (xlt, ylt, mlt)
              then (π (xFull, y, m)).toReal else 0) =
            if initVec y = ylt then
              (if (xFull, yFull (lastCoord y), m) ∈ W then
                (π (xFull, yFull (lastCoord y), m)).toReal else 0) else 0
          rw [hinit_x, hlast_x, hmlt]
          by_cases hylt : initVec y = ylt
          · have hyf : yFull (lastCoord y) = y := by simp only [yFull, ← hylt, hy_eq]
            simp [hylt, hyf]
          · simp [hylt]
      dsimp only [piLtView] at hsum_y ⊢
      rw [hsum_y, Finset.sum_div]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun yk _ => ?_
      have hf := hfac xFull (yFull yk) m
      rw [prodDist_succ_toReal, initVec_splitLastEquiv_symm, lastCoord_splitLastEquiv_symm,
        initVec_splitLastEquiv_symm, lastCoord_splitLastEquiv_symm] at hf
      rw [hf]
      ring
    · intro m' _ hm'
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [ite_eq_right]
      rintro ⟨-, heq⟩
      simp only [piLtView, Prod.mk.injEq] at heq
      have hpair : (lastCoord xFull, m') = (xk, m) :=
        (msgLtEquiv X r Msg).injective (heq.2.2.trans hmlt.symm)
      exact hm' (congrArg Prod.snd hpair)
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m' _ => ?_
    rw [ite_eq_right]
    rintro ⟨-, heq⟩
    simp only [piLtView, Prod.mk.injEq] at heq
    have hpair : (lastCoord x, m') = (xk, m) :=
      (msgLtEquiv X r Msg).injective (heq.2.2.trans hmlt.symm)
    have hxk' : lastCoord x = xk := congrArg Prod.fst hpair
    apply hx
    exact (splitLastEquiv X k).injective (by
      rw [Equiv.apply_symm_apply]
      exact Prod.ext heq.1 hxk')
  · simp

/-- Proposition `prop_pi<k_pk_rect` for `π_k` (`decompose.tex:66-75`): if `π | W` has the
partial rectangle property w.r.t. `μ^{k+1}`, then `π_k | W` has the rectangle property
w.r.t. `μ` (for `1 ≤ r`). -/
theorem prop_pi_last_rect [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)] (hr : 1 ≤ r)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (W : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg))
    (hrect : HasPartialRectPropOn π μ W) :
    HasRectPropOn (piLastView π) μ W := by
  classical
  rcases hrect with ⟨g₁, g₂, g₃, hg₁, hg₂, hg₃, hfac⟩
  refine ⟨fun xk mlast => ∑ xlt : Fin k → X,
      (prodDist μ k (xlt, (msgFromLast hr mlast).1)).toReal *
      g₁ ((splitLastEquiv X k).symm (xlt, xk)) (msgFromLast hr mlast).2 *
      g₃ xk (msgFromLast hr mlast).1 (msgFromLast hr mlast).2,
    fun yk mlast => g₂ ((splitLastEquiv Y k).symm ((msgFromLast hr mlast).1, yk))
      (msgFromLast hr mlast).2,
    fun xk mlast => Finset.sum_nonneg fun xlt _ =>
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hg₁ _ _)) (hg₃ _ _ _),
    fun yk mlast => hg₂ _ _,
    fun xk yk mlast => ?_⟩
  set ylt : Fin k → Y := (msgFromLast hr mlast).1
  set m : Transcript r Msg := (msgFromLast hr mlast).2
  have hmlast : msgToLast ylt m = mlast := (msgLastEquiv Y k hr Msg).right_inv mlast
  let xFull : (Fin k → X) → (Fin (k + 1) → X) := fun xlt => (splitLastEquiv X k).symm (xlt, xk)
  let yFull : Fin (k + 1) → Y := (splitLastEquiv Y k).symm (ylt, yk)
  rw [probEqOn_eq_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single yFull]
  · rw [Finset.sum_comm, Finset.sum_eq_single m]
    · have hsum_x : (∑ x : Fin (k + 1) → X,
          if (x, yFull, m) ∈ W ∧ ((piLastView π).xOf (x, yFull, m),
            (piLastView π).yOf (x, yFull, m), (piLastView π).mOf (x, yFull, m)) = (xk, yk, mlast)
          then (π (x, yFull, m)).toReal else 0) =
          ∑ xlt : Fin k → X, if (xFull xlt, yFull, m) ∈ W then
            (π (xFull xlt, yFull, m)).toReal else 0 := by
        rw [Fintype.sum_equiv (splitLastEquiv X k) _
          (fun q : (Fin k → X) × X => if q.2 = xk then
            (if (xFull q.1, yFull, m) ∈ W then (π (xFull q.1, yFull, m)).toReal else 0) else 0)]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun xlt _ => ?_
          rw [Finset.sum_eq_single xk]
          · simp
          · intro a _ ha; simp [ha]
          · simp
        · intro x
          have hx_eq : (splitLastEquiv X k).symm (initVec x, lastCoord x) = x :=
            (splitLastEquiv X k).left_inv x
          have hinit_y : initVec yFull = ylt := initVec_splitLastEquiv_symm ylt yk
          have hlast_y : lastCoord yFull = yk := lastCoord_splitLastEquiv_symm ylt yk
          change (if (x, yFull, m) ∈ W ∧
              (lastCoord x, lastCoord yFull, msgToLast (initVec yFull) m) = (xk, yk, mlast)
              then (π (x, yFull, m)).toReal else 0) =
            if lastCoord x = xk then
              (if (xFull (initVec x), yFull, m) ∈ W then
                (π (xFull (initVec x), yFull, m)).toReal else 0) else 0
          rw [hinit_y, hlast_y, hmlast]
          by_cases hxk : lastCoord x = xk
          · have hxf : xFull (initVec x) = x := by simp only [xFull, ← hxk, hx_eq]
            simp [hxk, hxf]
          · simp [hxk]
      dsimp only [piLastView] at hsum_x ⊢
      rw [hsum_x, Finset.sum_div]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xlt _ => ?_
      have hf := hfac (xFull xlt) yFull m
      rw [prodDist_succ_toReal, initVec_splitLastEquiv_symm, lastCoord_splitLastEquiv_symm,
        initVec_splitLastEquiv_symm, lastCoord_splitLastEquiv_symm] at hf
      rw [hf]
      ring
    · intro m' _ hm'
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [ite_eq_right]
      rintro ⟨-, heq⟩
      simp only [piLastView, Prod.mk.injEq] at heq
      have hpair : (initVec yFull, m') = (ylt, m) :=
        (msgLastEquiv Y k hr Msg).injective (heq.2.2.trans hmlast.symm)
      exact hm' (congrArg Prod.snd hpair)
    · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m' _ => ?_
    rw [ite_eq_right]
    rintro ⟨-, heq⟩
    simp only [piLastView, Prod.mk.injEq] at heq
    have hpair : (initVec y, m') = (ylt, m) :=
      (msgLastEquiv Y k hr Msg).injective (heq.2.2.trans hmlast.symm)
    have hylt' : initVec y = ylt := congrArg Prod.fst hpair
    apply hy
    exact (splitLastEquiv Y k).injective (by
      rw [Equiv.apply_symm_apply]
      exact Prod.ext hylt' heq.2.1)
  · simp

/-- Proposition `prop_pi<k_pik_S_rect` for `π_{<k}` (`decompose.tex:78-92`):
`S_rec(π_{<k}) ⊆ S_pt(π)`. -/
theorem prop_pi_lt_S_rect
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    {S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hS : IsRectEvent (piLtView π) S) : IsPartialRectEvent S := by
  rcases hS with ⟨SXM, SYM, rfl⟩
  refine ⟨{xm | (initVec xm.1, msgToLt (lastCoord xm.1) xm.2) ∈ SXM},
    Set.univ,
    {t | (t.2.1, msgToLt t.1 t.2.2) ∈ SYM}, ?_⟩
  ext p
  simp [piLtView]

/-- Proposition `prop_pi<k_pik_S_rect` for `π_k` (`decompose.tex:78-94`):
`S_rec(π_k) ⊆ S_pt(π)`. -/
theorem prop_pi_last_S_rect
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    {S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hS : IsRectEvent (piLastView π) S) : IsPartialRectEvent S := by
  rcases hS with ⟨SXM, SYM, rfl⟩
  refine ⟨Set.univ,
    {ym | (lastCoord ym.1, msgToLast (initVec ym.1) ym.2) ∈ SYM},
    {t | (t.1, msgToLast t.2.1 t.2.2) ∈ SXM}, ?_⟩
  ext p
  simp [piLastView, and_comm]

end DecomposeRect

/-! ### Lemmas `lem_sum_thetacost` and `lem_sum_chicost` -/

section CostDecomposition

variable {X Y : Type*} [Fintype X] [Fintype Y] {r k : ℕ} {Msg : Fin (r + 1) → Type*}
  [∀ i, Fintype (Msg i)]

/-- Positive mass on a support element implies positive probability of any observable's value. -/
private theorem probEq_pos_of_mem_support {Ω α : Type*} [Fintype Ω] {p : PMF Ω} {ω : Ω}
    (hω : ω ∈ p.support) (φ : Ω → α) : 0 < probEq p φ (φ ω) := by
  rw [probEq_eq_evProb, evProb_pos_iff]
  exact ⟨ω, rfl, hω⟩

/-- Telescoping chain rule over rounds `1 .. t` conditioned on `(X_k, Y_{<k}, M_0)`. -/
private theorem prod_cond_mid_eq (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    {x : Fin (k + 1) → X} {y : Fin (k + 1) → Y} {m : Transcript r Msg} :
    ∀ t : ℕ, (ht : t ≤ r) →
      probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2 0)) (lastCoord x, initVec y, m 0) *
        (∏ i : {j : Fin (r + 1) // 0 < j.val ∧ j.val ≤ t},
          condProbEq π (fun q => q.2.2 i.1)
            (fun q => (lastCoord q.1, initVec q.2.1, msgLt q.2.2 i.1))
            (m i.1) (lastCoord x, initVec y, msgLt m i.1)) =
      probEq π (fun q => (lastCoord q.1, initVec q.2.1,
          fun j : {s : Fin (r + 1) // s.val ≤ t} => q.2.2 j.1))
        (lastCoord x, initVec y, fun j : {s : Fin (r + 1) // s.val ≤ t} => m j.1) := by
  intro t
  induction t with
  | zero =>
    intro _
    have hempty : Finset.univ (α := {j : Fin (r + 1) // 0 < j.val ∧ j.val ≤ 0}) = ∅ := by
      ext j; simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.prod_empty, mul_one]
    refine probEq_congr π fun q => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h0⟩
      refine ⟨h1, h2, funext fun j => ?_⟩
      cases j with
      | mk s hs =>
        have hs0 : s = 0 := Fin.ext (Nat.eq_zero_of_le_zero hs)
        subst hs0; exact h0
    · rintro ⟨h1, h2, hall⟩
      exact ⟨h1, h2, congrFun hall ⟨0, le_rfl⟩⟩
  | succ t ih =>
    intro ht
    let top : Fin (r + 1) := ⟨t + 1, Nat.lt_succ_of_le ht⟩
    let topSub : {j : Fin (r + 1) // 0 < j.val ∧ j.val ≤ t + 1} := ⟨top, ⟨Nat.succ_pos t, le_rfl⟩⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ topSub), ← mul_assoc]
    have hprod_eq : ∏ i ∈ Finset.univ.erase topSub,
        condProbEq π (fun q => q.2.2 i.1)
          (fun q => (lastCoord q.1, initVec q.2.1, msgLt q.2.2 i.1))
          (m i.1) (lastCoord x, initVec y, msgLt m i.1) =
        ∏ i : {j : Fin (r + 1) // 0 < j.val ∧ j.val ≤ t},
          condProbEq π (fun q => q.2.2 i.1)
            (fun q => (lastCoord q.1, initVec q.2.1, msgLt q.2.2 i.1))
            (m i.1) (lastCoord x, initVec y, msgLt m i.1) := by
      refine (Finset.prod_nbij
        (fun i : {j : Fin (r + 1) // 0 < j.val ∧ j.val ≤ t} =>
          (⟨i.1, ⟨i.2.1, Nat.le_succ_of_le i.2.2⟩⟩ :
            {j : Fin (r + 1) // 0 < j.val ∧ j.val ≤ t + 1}))
        (fun i _ => Finset.mem_erase.mpr ⟨fun h => by
          have := congrArg (fun z => z.1.val) h; dsimp [topSub, top] at this; omega,
          Finset.mem_univ _⟩)
        (fun i₁ _ i₂ _ h => Subtype.ext (by simpa using h))
        (fun i hi => by
          have hne : i.1.val ≠ t + 1 := fun h =>
            (Finset.mem_erase.mp hi).1 (Subtype.ext (Fin.ext h))
          have hle : i.1.val ≤ t := by have := i.2.2; omega
          exact ⟨⟨i.1, ⟨i.2.1, hle⟩⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hprod_eq, ih (Nat.le_of_succ_le ht)]
    have hprefix_eq :
        probEq π (fun q => (lastCoord q.1, initVec q.2.1,
            fun j : {s : Fin (r + 1) // s.val ≤ t} => q.2.2 j.1))
          (lastCoord x, initVec y, fun j : {s : Fin (r + 1) // s.val ≤ t} => m j.1) =
        probEq π (fun q => (lastCoord q.1, initVec q.2.1, msgLt q.2.2 top))
          (lastCoord x, initVec y, msgLt m top) := by
      refine probEq_congr π fun q => ?_
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, hall⟩
        refine ⟨h1, h2, funext fun j => ?_⟩
        exact congrFun hall ⟨j.1, Nat.le_of_lt_succ j.2⟩
      · rintro ⟨h1, h2, hall⟩
        refine ⟨h1, h2, funext fun j => ?_⟩
        exact congrFun hall ⟨j.1, Nat.lt_succ_of_le j.2⟩
    rw [hprefix_eq, probEq_mul_condProbEq]
    refine probEq_congr π fun q => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨htop, h1, h2, hlt⟩
      refine ⟨h1, h2, funext fun j => ?_⟩
      cases j with
      | mk s hs =>
        by_cases hle : s.val ≤ t
        · exact congrFun hlt ⟨s, Nat.lt_succ_of_le hle⟩
        · have hstop : s = top := Fin.ext (by change s.val = t + 1; omega)
          subst hstop; exact htop
    · rintro ⟨h1, h2, hall⟩
      refine ⟨congrFun hall ⟨top, le_rfl⟩, h1, h2, funext fun j => ?_⟩
      exact congrFun hall ⟨j.1, Nat.le_of_lt (show j.1.val < t + 1 from j.2)⟩

/-- Helper: `probEq` of equivalent observables is equal. -/
private theorem probEq_congr_iff {Ω α β : Type*} [Fintype Ω] (p : PMF Ω)
    (φ : Ω → α) (ψ : Ω → β) (a : α) (b : β) (h : ∀ ω, φ ω = a ↔ ψ ω = b) :
    probEq p φ a = probEq p ψ b :=
  probEq_congr p h

/-- Conditional independence of `X_{<k}` and `Y_k` given `(X_k, Y_{<k}, M)` on `Set.univ`. -/
private theorem hasPartialRectProp_indep_univ
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (hrect : HasPartialRectProp π μ)
    (xlt : Fin k → X) (yk : Y) (xk : X) (ylt : Fin k → Y) (m : Transcript r Msg) :
    condProbEqOn π Set.univ (fun q => (initVec q.1, lastCoord q.2.1))
      (fun q => (lastCoord q.1, initVec q.2.1, q.2.2)) (xlt, yk) (xk, ylt, m) =
    condProbEqOn π Set.univ (fun q => initVec q.1)
      (fun q => (lastCoord q.1, initVec q.2.1, q.2.2)) xlt (xk, ylt, m) *
    condProbEqOn π Set.univ (fun q => lastCoord q.2.1)
      (fun q => (lastCoord q.1, initVec q.2.1, q.2.2)) yk (xk, ylt, m) := by
  have hrect_univ : HasPartialRectPropOn π μ Set.univ := by
    rcases hrect with ⟨g₁, g₂, g₃, h₁, h₂, h₃, hfac⟩
    exact ⟨g₁, g₂, g₃, h₁, h₂, h₃, fun a b c => by simp [evProb_univ, hfac]⟩
  exact prop_independent_x_lt_k_y_k π μ Set.univ hrect_univ
    (by rw [evProb_univ]; exact zero_lt_one) xlt yk xk ylt m

/-- Lemma `lem_sum_thetacost` (`decompose.tex:98-140`): for any `(k + 1)`-copy protocol `π`
with the partial rectangle property and `1 ≤ r`,
`θ_{μ^k}(π_{<k} @ x, y, m) * θ_μ(π_k @ x, y, m) = θ_{μ^{k+1}}(π @ x, y, m)`
at every `(x, y, m) ∈ π.support`. -/
theorem lem_sum_thetacost (hr : 1 ≤ r)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (hrect : HasPartialRectProp π μ)
    {x : Fin (k + 1) → X} {y : Fin (k + 1) → Y} {m : Transcript r Msg}
    (hp : (x, y, m) ∈ π.support) :
    thetaCostAt (piLtView π).toGenProtocol (prodDist μ k)
        (initVec x) (initVec y) (msgToLt (lastCoord x) m) *
      thetaCostAt (piLastView π).toGenProtocol μ
        (lastCoord x) (lastCoord y) (msgToLast (initVec y) m) =
      thetaCostAt π (prodDist μ (k + 1)) x y m := by
  classical
  set πlt := (piLtView π).toGenProtocol
  set πlast := (piLastView π).toGenProtocol
  set xlt := initVec x
  set xk := lastCoord x
  set ylt := initVec y
  set yk := lastCoord y
  -- 1. Identify point masses of `πlt` and `πlast`.
  have hpiLt_mass : (πlt (xlt, ylt, msgToLt xk m)).toReal =
      probEq π (fun q => (q.1, initVec q.2.1, q.2.2)) (x, ylt, m) := by
    rw [← probEq_id πlt]
    dsimp only [πlt]
    rw [ProtocolView.toGenProtocol_eq_map, probEq_map]
    refine probEq_congr_iff π _ _ _ _ fun q => ?_
    simp only [Function.comp_apply, id_eq, piLtView, Prod.mk.injEq]
    constructor
    · rintro ⟨hx1, hy1, hm1⟩
      have hm' : (lastCoord q.1, q.2.2) = (xk, m) := (msgLtEquiv X r Msg).injective hm1
      rw [Prod.mk.injEq] at hm'
      refine ⟨(splitLastEquiv X k).injective (Prod.ext hx1 hm'.1), hy1, hm'.2⟩
    · rintro ⟨rfl, hy1, rfl⟩
      exact ⟨rfl, hy1, rfl⟩
  have hpiLast_mass : (πlast (xk, yk, msgToLast ylt m)).toReal =
      probEq π (fun q => (lastCoord q.1, q.2.1, q.2.2)) (xk, y, m) := by
    rw [← probEq_id πlast]
    dsimp only [πlast]
    rw [ProtocolView.toGenProtocol_eq_map, probEq_map]
    refine probEq_congr_iff π _ _ _ _ fun q => ?_
    simp only [Function.comp_apply, id_eq, piLastView, Prod.mk.injEq]
    constructor
    · rintro ⟨hx1, hy1, hm1⟩
      have hm' : (initVec q.2.1, q.2.2) = (ylt, m) := (msgLastEquiv Y k hr Msg).injective hm1
      rw [Prod.mk.injEq] at hm'
      refine ⟨hx1, (splitLastEquiv Y k).injective (Prod.ext hm'.1 hy1), hm'.2⟩
    · rintro ⟨hx1, rfl, rfl⟩
      exact ⟨hx1, rfl, rfl⟩
  -- 2. Rewrite each factor of `standardizeWeight πlt` and `standardizeWeight πlast`
  -- in terms of `π`.
  have hlt_m0 : probEq πlt (fun q => q.2.2 0) (msgToLt xk m 0) =
      probEq π (fun q => (lastCoord q.1, q.2.2 0)) (xk, m 0) := by
    dsimp only [πlt]
    rw [ProtocolView.toGenProtocol_eq_map, probEq_map]
    refine probEq_congr_iff π _ _ _ _ fun q => ?_
    change (q.2.2 0, lastCoord q.1) = (m 0, xk) ↔ (lastCoord q.1, q.2.2 0) = (xk, m 0)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    tauto
  have hlast_m0 : probEq πlast (fun q => q.2.2 0) (msgToLast ylt m 0) =
      probEq π (fun q => q.2.2 0) (m 0) := by
    dsimp only [πlast]
    rw [ProtocolView.toGenProtocol_eq_map, probEq_map]
    refine probEq_congr_iff π _ _ _ _ fun q => ?_
    change ULift.up (q.2.2 0) = ULift.up (m 0) ↔ q.2.2 0 = m 0
    simp only [ULift.up.injEq]
  have hlt_odd : ∀ i : Fin (r + 1), isOddRound i = true →
      condProbEq πlt (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
        (msgToLt xk m i) (xlt, msgLt (msgToLt xk m) i) =
      condProbEq π (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i) := by
    intro i hi
    have hi0 : 0 < i.val := by simp [isOddRound_eq_decide] at hi; omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
    have heq_cond : ∀ q, ((piLtView π).xOf q, msgLt ((piLtView π).mOf q) i) =
        (xlt, msgLt (msgToLt xk m) i) ↔ (q.1, msgLt q.2.2 i) = (x, msgLt m i) := by
      intro q
      simp only [piLtView, Prod.mk.injEq]
      constructor
      · rintro ⟨hxlt, hall⟩
        have h0 := congrFun hall ⟨0, Fin.mk_lt_mk.mpr hi0⟩
        change (q.2.2 0, lastCoord q.1) = (m 0, xk) at h0
        rw [Prod.mk.injEq] at h0
        refine ⟨(splitLastEquiv X k).injective (Prod.ext hxlt h0.2), funext fun j => ?_⟩
        rcases j with ⟨⟨t, ht⟩, hlt⟩
        cases t with
        | zero => exact h0.1
        | succ s =>
          have hs := congrFun hall ⟨⟨s + 1, ht⟩, hlt⟩
          change ULift.up (q.2.2 ⟨s + 1, ht⟩) = ULift.up (m ⟨s + 1, ht⟩) at hs
          exact ULift.up.inj hs
      · rintro ⟨rfl, hall⟩
        refine ⟨rfl, funext fun j => ?_⟩
        rcases j with ⟨⟨t, ht⟩, hlt⟩
        have hj := congrFun hall ⟨⟨t, ht⟩, hlt⟩
        cases t with
        | zero => exact Prod.ext hj rfl
        | succ s => exact congrArg ULift.up hj
    rw [condProbEq_eq_div, condProbEq_eq_div]
    dsimp only [πlt]
    rw [ProtocolView.toGenProtocol_eq_map, probEq_map, probEq_map]
    congr 1
    · refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Function.comp_apply, Prod.mk.injEq, heq_cond]
      rcases i with ⟨t, ht⟩
      dsimp only at hn; subst hn
      change (ULift.up (q.2.2 ⟨n + 1, ht⟩) = ULift.up (m ⟨n + 1, ht⟩) ∧ _) ↔ _
      simp only [ULift.up.injEq]
    · exact probEq_congr_iff π _ _ _ _ heq_cond
  have hlt_even : ∀ i : Fin (r + 1), isEvenRound i = true →
      condProbEq πlt (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
        (msgToLt xk m i) (ylt, msgLt (msgToLt xk m) i) =
      condProbEq π (fun q => q.2.2 i) (fun q => (lastCoord q.1, initVec q.2.1, msgLt q.2.2 i))
        (m i) (xk, ylt, msgLt m i) := by
    intro i hi
    have hi0 : 0 < i.val := by
      simp only [isEvenRound_eq_decide, decide_eq_true_eq] at hi; exact hi.1
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
    have heq_cond : ∀ q, ((piLtView π).yOf q, msgLt ((piLtView π).mOf q) i) =
        (ylt, msgLt (msgToLt xk m) i) ↔
        (lastCoord q.1, initVec q.2.1, msgLt q.2.2 i) = (xk, ylt, msgLt m i) := by
      intro q
      simp only [piLtView, Prod.mk.injEq]
      constructor
      · rintro ⟨hylt, hall⟩
        have h0 := congrFun hall ⟨0, Fin.mk_lt_mk.mpr hi0⟩
        change (q.2.2 0, lastCoord q.1) = (m 0, xk) at h0
        rw [Prod.mk.injEq] at h0
        refine ⟨h0.2, hylt, funext fun j => ?_⟩
        rcases j with ⟨⟨t, ht⟩, hlt⟩
        cases t with
        | zero => exact h0.1
        | succ s =>
          have hs := congrFun hall ⟨⟨s + 1, ht⟩, hlt⟩
          change ULift.up (q.2.2 ⟨s + 1, ht⟩) = ULift.up (m ⟨s + 1, ht⟩) at hs
          exact ULift.up.inj hs
      · rintro ⟨hxk', hylt', hall⟩
        refine ⟨hylt', funext fun j => ?_⟩
        rcases j with ⟨⟨t, ht⟩, hlt⟩
        have hj := congrFun hall ⟨⟨t, ht⟩, hlt⟩
        cases t with
        | zero => exact Prod.ext hj hxk'
        | succ s => exact congrArg ULift.up hj
    rw [condProbEq_eq_div, condProbEq_eq_div]
    dsimp only [πlt]
    rw [ProtocolView.toGenProtocol_eq_map, probEq_map, probEq_map]
    congr 1
    · refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Function.comp_apply, Prod.mk.injEq, heq_cond]
      rcases i with ⟨t, ht⟩
      dsimp only at hn; subst hn
      change (ULift.up (q.2.2 ⟨n + 1, ht⟩) = ULift.up (m ⟨n + 1, ht⟩) ∧ _) ↔ _
      simp only [ULift.up.injEq]
    · exact probEq_congr_iff π _ _ _ _ heq_cond
  have hlast_one :
      condProbEq πlast (fun q => q.2.2 ⟨1, Nat.succ_lt_succ hr⟩)
        (fun q => (q.1, msgLt q.2.2 ⟨1, Nat.succ_lt_succ hr⟩))
        (msgToLast ylt m ⟨1, Nat.succ_lt_succ hr⟩)
        (xk, msgLt (msgToLast ylt m) ⟨1, Nat.succ_lt_succ hr⟩) =
      condProbEq π (fun q => initVec q.2.1) (fun q => (lastCoord q.1, q.2.2 0)) ylt (xk, m 0) *
      condProbEq π (fun q => q.2.2 ⟨1, Nat.succ_lt_succ hr⟩)
        (fun q => (lastCoord q.1, initVec q.2.1, msgLt q.2.2 ⟨1, Nat.succ_lt_succ hr⟩))
        (m ⟨1, Nat.succ_lt_succ hr⟩) (xk, ylt, msgLt m ⟨1, Nat.succ_lt_succ hr⟩) := by
    have hcond0 : ∀ q,
        ((piLastView π).xOf q, msgLt ((piLastView π).mOf q) ⟨1, Nat.succ_lt_succ hr⟩) =
        (xk, msgLt (msgToLast ylt m) ⟨1, Nat.succ_lt_succ hr⟩) ↔
        (lastCoord q.1, q.2.2 0) = (xk, m 0) := by
      intro q
      simp only [piLastView, Prod.mk.injEq]
      constructor
      · rintro ⟨hxk', hall⟩
        refine ⟨hxk', ?_⟩
        have h0 := congrFun hall ⟨0, Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩
        change ULift.up (q.2.2 0) = ULift.up (m 0) at h0
        exact ULift.up.inj h0
      · rintro ⟨hxk', h0⟩
        refine ⟨hxk', funext fun j => ?_⟩
        rcases j with ⟨⟨t, ht⟩, hlt⟩
        have ht0 : t = 0 := Nat.lt_one_iff.mp hlt
        subst ht0
        exact congrArg ULift.up h0
    have hnum_eq : probEq πlast
        (fun q => (q.2.2 ⟨1, Nat.succ_lt_succ hr⟩, (q.1, msgLt q.2.2 ⟨1, Nat.succ_lt_succ hr⟩)))
        (msgToLast ylt m ⟨1, Nat.succ_lt_succ hr⟩,
          (xk, msgLt (msgToLast ylt m) ⟨1, Nat.succ_lt_succ hr⟩)) =
        probEq π (fun q => (q.2.2 ⟨1, Nat.succ_lt_succ hr⟩,
          (lastCoord q.1, initVec q.2.1, msgLt q.2.2 ⟨1, Nat.succ_lt_succ hr⟩)))
        (m ⟨1, Nat.succ_lt_succ hr⟩, (xk, ylt, msgLt m ⟨1, Nat.succ_lt_succ hr⟩)) := by
      dsimp only [πlast]
      rw [ProtocolView.toGenProtocol_eq_map, probEq_map]
      refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Function.comp_apply, Prod.mk.injEq, hcond0]
      change ((initVec q.2.1, q.2.2 ⟨1, Nat.succ_lt_succ hr⟩) =
          (ylt, m ⟨1, Nat.succ_lt_succ hr⟩) ∧ lastCoord q.1 = xk ∧ q.2.2 0 = m 0) ↔ _
      rw [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hylt', hm1⟩, hxk', h0⟩
        refine ⟨hm1, hxk', hylt', funext fun j => ?_⟩
        rcases j with ⟨⟨t, ht⟩, hlt⟩
        have ht0 : t = 0 := Nat.lt_one_iff.mp hlt
        subst ht0; exact h0
      · rintro ⟨hm1, hxk', hylt', hall⟩
        exact ⟨⟨hylt', hm1⟩, hxk', congrFun hall ⟨0, Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩⟩
    have hden_eq : probEq πlast (fun q => (q.1, msgLt q.2.2 ⟨1, Nat.succ_lt_succ hr⟩))
        (xk, msgLt (msgToLast ylt m) ⟨1, Nat.succ_lt_succ hr⟩) =
        probEq π (fun q => (lastCoord q.1, q.2.2 0)) (xk, m 0) := by
      dsimp only [πlast]
      rw [ProtocolView.toGenProtocol_eq_map, probEq_map]
      exact probEq_congr_iff π _ _ _ _ hcond0
    have hmid_eq : probEq π (fun q => (initVec q.2.1, (lastCoord q.1, q.2.2 0))) (ylt, (xk, m 0)) =
        probEq π (fun q => (lastCoord q.1, initVec q.2.1, msgLt q.2.2 ⟨1, Nat.succ_lt_succ hr⟩))
          (xk, ylt, msgLt m ⟨1, Nat.succ_lt_succ hr⟩) := by
      refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨hylt', hxk', h0⟩
        refine ⟨hxk', hylt', funext fun j => ?_⟩
        rcases j with ⟨⟨t, ht⟩, hlt⟩
        have ht0 : t = 0 := Nat.lt_one_iff.mp hlt
        subst ht0; exact h0
      · rintro ⟨hxk', hylt', hall⟩
        exact ⟨hylt', hxk', congrFun hall ⟨0, Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩⟩
    have hmid_pos : 0 < probEq π (fun q => (lastCoord q.1, initVec q.2.1,
        msgLt q.2.2 ⟨1, Nat.succ_lt_succ hr⟩)) (xk, ylt, msgLt m ⟨1, Nat.succ_lt_succ hr⟩) :=
      probEq_pos_of_mem_support hp _
    rw [condProbEq_eq_div, condProbEq_eq_div, condProbEq_eq_div, hnum_eq, hden_eq, hmid_eq]
    field_simp [hmid_pos.ne']
  have hlast_odd_ge3 : ∀ i : Fin (r + 1), isOddRound i = true → 1 < i.val →
      condProbEq πlast (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
        (msgToLast ylt m i) (xk, msgLt (msgToLast ylt m) i) =
      condProbEq π (fun q => q.2.2 i) (fun q => (lastCoord q.1, initVec q.2.1, msgLt q.2.2 i))
        (m i) (xk, ylt, msgLt m i) := by
    intro i hi h1lt
    obtain ⟨n, hn⟩ : ∃ n, i.val = n + 2 := ⟨i.val - 2, by omega⟩
    have heq_cond : ∀ q, ((piLastView π).xOf q, msgLt ((piLastView π).mOf q) i) =
        (xk, msgLt (msgToLast ylt m) i) ↔
        (lastCoord q.1, initVec q.2.1, msgLt q.2.2 i) = (xk, ylt, msgLt m i) := by
      intro q
      simp only [piLastView, Prod.mk.injEq]
      constructor
      · rintro ⟨hxk', hall⟩
        have h1 := congrFun hall ⟨⟨1, Nat.succ_lt_succ hr⟩, Fin.mk_lt_mk.mpr h1lt⟩
        change (initVec q.2.1, q.2.2 ⟨1, Nat.succ_lt_succ hr⟩) =
          (ylt, m ⟨1, Nat.succ_lt_succ hr⟩) at h1
        rw [Prod.mk.injEq] at h1
        refine ⟨hxk', h1.1, funext fun j => ?_⟩
        rcases j with ⟨⟨t, ht⟩, hlt⟩
        cases t with
        | zero =>
          have h0 := congrFun hall ⟨⟨0, ht⟩, hlt⟩
          change ULift.up (q.2.2 0) = ULift.up (m 0) at h0
          exact ULift.up.inj h0
        | succ s =>
          cases s with
          | zero => exact h1.2
          | succ u =>
            have hu := congrFun hall ⟨⟨u + 2, ht⟩, hlt⟩
            change ULift.up (q.2.2 ⟨u + 2, ht⟩) = ULift.up (m ⟨u + 2, ht⟩) at hu
            exact ULift.up.inj hu
      · rintro ⟨hxk', hylt', hall⟩
        refine ⟨hxk', funext fun j => ?_⟩
        rcases j with ⟨⟨t, ht⟩, hlt⟩
        have hj := congrFun hall ⟨⟨t, ht⟩, hlt⟩
        cases t with
        | zero => exact congrArg ULift.up hj
        | succ s =>
          cases s with
          | zero => exact Prod.ext hylt' hj
          | succ u => exact congrArg ULift.up hj
    rw [condProbEq_eq_div, condProbEq_eq_div]
    dsimp only [πlast]
    rw [ProtocolView.toGenProtocol_eq_map, probEq_map, probEq_map]
    congr 1
    · refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Function.comp_apply, Prod.mk.injEq, heq_cond]
      rcases i with ⟨t, ht⟩
      dsimp only at hn; subst hn
      change (ULift.up (q.2.2 ⟨n + 2, ht⟩) = ULift.up (m ⟨n + 2, ht⟩) ∧ _) ↔ _
      simp only [ULift.up.injEq]
    · exact probEq_congr_iff π _ _ _ _ heq_cond
  have hlast_even : ∀ i : Fin (r + 1), isEvenRound i = true →
      condProbEq πlast (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
        (msgToLast ylt m i) (yk, msgLt (msgToLast ylt m) i) =
      condProbEq π (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i) := by
    intro i hi
    have h1lt : 1 < i.val := by simp [isEvenRound_eq_decide] at hi; omega
    obtain ⟨n, hn⟩ : ∃ n, i.val = n + 2 := ⟨i.val - 2, by omega⟩
    have heq_cond : ∀ q, ((piLastView π).yOf q, msgLt ((piLastView π).mOf q) i) =
        (yk, msgLt (msgToLast ylt m) i) ↔ (q.2.1, msgLt q.2.2 i) = (y, msgLt m i) := by
      intro q
      simp only [piLastView, Prod.mk.injEq]
      constructor
      · rintro ⟨hyk', hall⟩
        have h1 := congrFun hall ⟨⟨1, Nat.succ_lt_succ hr⟩, Fin.mk_lt_mk.mpr h1lt⟩
        change (initVec q.2.1, q.2.2 ⟨1, Nat.succ_lt_succ hr⟩) =
          (ylt, m ⟨1, Nat.succ_lt_succ hr⟩) at h1
        rw [Prod.mk.injEq] at h1
        refine ⟨(splitLastEquiv Y k).injective (Prod.ext h1.1 hyk'), funext fun j => ?_⟩
        rcases j with ⟨⟨t, ht⟩, hlt⟩
        cases t with
        | zero =>
          have h0 := congrFun hall ⟨⟨0, ht⟩, hlt⟩
          change ULift.up (q.2.2 0) = ULift.up (m 0) at h0
          exact ULift.up.inj h0
        | succ s =>
          cases s with
          | zero => exact h1.2
          | succ u =>
            have hu := congrFun hall ⟨⟨u + 2, ht⟩, hlt⟩
            change ULift.up (q.2.2 ⟨u + 2, ht⟩) = ULift.up (m ⟨u + 2, ht⟩) at hu
            exact ULift.up.inj hu
      · rintro ⟨rfl, hall⟩
        refine ⟨rfl, funext fun j => ?_⟩
        rcases j with ⟨⟨t, ht⟩, hlt⟩
        have hj := congrFun hall ⟨⟨t, ht⟩, hlt⟩
        cases t with
        | zero => exact congrArg ULift.up hj
        | succ s =>
          cases s with
          | zero => exact Prod.ext rfl hj
          | succ u => exact congrArg ULift.up hj
    rw [condProbEq_eq_div, condProbEq_eq_div]
    dsimp only [πlast]
    rw [ProtocolView.toGenProtocol_eq_map, probEq_map, probEq_map]
    congr 1
    · refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Function.comp_apply, Prod.mk.injEq, heq_cond]
      rcases i with ⟨t, ht⟩
      dsimp only at hn; subst hn
      change (ULift.up (q.2.2 ⟨n + 2, ht⟩) = ULift.up (m ⟨n + 2, ht⟩) ∧ _) ↔ _
      simp only [ULift.up.injEq]
    · exact probEq_congr_iff π _ _ _ _ heq_cond
  -- 3. Multiply the two `standardizeWeight` denominators and collapse via `prod_cond_mid_eq`.
  have hsw_prod :
      standardizeWeight πlt (prodDist μ k) xlt ylt (msgToLt xk m) *
      standardizeWeight πlast μ xk yk (msgToLast ylt m) =
      probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2)) (xk, ylt, m) *
        standardizeWeight π (prodDist μ (k + 1)) x y m := by
    have hprod_comb :
        (∏ i : Fin (r + 1),
          (if isOddRound i then
            condProbEq πlt (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
              (msgToLt xk m i) (xlt, msgLt (msgToLt xk m) i)
          else if isEvenRound i then
            condProbEq πlt (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
              (msgToLt xk m i) (ylt, msgLt (msgToLt xk m) i)
          else 1) *
          (if isOddRound i then
            condProbEq πlast (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
              (msgToLast ylt m i) (xk, msgLt (msgToLast ylt m) i)
          else if isEvenRound i then
            condProbEq πlast (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
              (msgToLast ylt m i) (yk, msgLt (msgToLast ylt m) i)
          else 1)) =
        condProbEq π (fun q => initVec q.2.1) (fun q => (lastCoord q.1, q.2.2 0)) ylt (xk, m 0) *
        (∏ i : {j : Fin (r + 1) // 0 < j.val ∧ j.val ≤ r},
          condProbEq π (fun q => q.2.2 i.1)
            (fun q => (lastCoord q.1, initVec q.2.1, msgLt q.2.2 i.1))
            (m i.1) (xk, ylt, msgLt m i.1)) *
        (∏ i : Fin (r + 1),
          if isOddRound i then
            condProbEq π (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i)
          else if isEvenRound i then
            condProbEq π (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i)
          else 1) := by
      let oneIdx : Fin (r + 1) := ⟨1, Nat.succ_lt_succ hr⟩
      have hsub_prod :
          (∏ i : {j : Fin (r + 1) // 0 < j.val ∧ j.val ≤ r},
            condProbEq π (fun q => q.2.2 i.1)
              (fun q => (lastCoord q.1, initVec q.2.1, msgLt q.2.2 i.1))
              (m i.1) (xk, ylt, msgLt m i.1)) =
          ∏ i : Fin (r + 1),
            if 0 < i.val then
              condProbEq π (fun q => q.2.2 i)
                (fun q => (lastCoord q.1, initVec q.2.1, msgLt q.2.2 i)) (m i) (xk, ylt, msgLt m i)
            else 1 := by
        rw [← Finset.prod_filter]
        refine Finset.prod_nbij (fun i : {j : Fin (r + 1) // 0 < j.val ∧ j.val ≤ r} => i.1)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2.1⟩)
          (fun i₁ _ i₂ _ h => Subtype.ext h)
          (fun i hi => ⟨⟨i, ⟨(Finset.mem_filter.mp hi).2, Nat.le_of_lt_succ i.isLt⟩⟩,
            Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsub_prod, mul_assoc, ← Finset.prod_mul_distrib,
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ oneIdx)]
      conv_rhs => rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ oneIdx)]
      have hone_odd : isOddRound oneIdx = true := by simp [isOddRound_eq_decide, oneIdx]
      have hmatch_one :
          (if isOddRound oneIdx then
            condProbEq πlt (fun q => q.2.2 oneIdx) (fun q => (q.1, msgLt q.2.2 oneIdx))
              (msgToLt xk m oneIdx) (xlt, msgLt (msgToLt xk m) oneIdx)
          else if isEvenRound oneIdx then
            condProbEq πlt (fun q => q.2.2 oneIdx) (fun q => (q.2.1, msgLt q.2.2 oneIdx))
              (msgToLt xk m oneIdx) (ylt, msgLt (msgToLt xk m) oneIdx)
          else 1) *
          (if isOddRound oneIdx then
            condProbEq πlast (fun q => q.2.2 oneIdx) (fun q => (q.1, msgLt q.2.2 oneIdx))
              (msgToLast ylt m oneIdx) (xk, msgLt (msgToLast ylt m) oneIdx)
          else if isEvenRound oneIdx then
            condProbEq πlast (fun q => q.2.2 oneIdx) (fun q => (q.2.1, msgLt q.2.2 oneIdx))
              (msgToLast ylt m oneIdx) (yk, msgLt (msgToLast ylt m) oneIdx)
          else 1) =
          condProbEq π (fun q => initVec q.2.1) (fun q => (lastCoord q.1, q.2.2 0)) ylt (xk, m 0) *
          ((if 0 < oneIdx.val then
            condProbEq π (fun q => q.2.2 oneIdx)
              (fun q => (lastCoord q.1, initVec q.2.1, msgLt q.2.2 oneIdx))
              (m oneIdx) (xk, ylt, msgLt m oneIdx)
          else 1) *
          (if isOddRound oneIdx then
            condProbEq π (fun q => q.2.2 oneIdx) (fun q => (q.1, msgLt q.2.2 oneIdx))
              (m oneIdx) (x, msgLt m oneIdx)
          else if isEvenRound oneIdx then
            condProbEq π (fun q => q.2.2 oneIdx) (fun q => (q.2.1, msgLt q.2.2 oneIdx))
              (m oneIdx) (y, msgLt m oneIdx)
          else 1)) := by
        simp only [hone_odd, ↓reduceIte, oneIdx, Nat.zero_lt_one]
        rw [hlt_odd oneIdx hone_odd, hlast_one]
        ring
      have hmatch_rest : ∀ i ∈ Finset.univ.erase oneIdx,
          (if isOddRound i then
            condProbEq πlt (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
              (msgToLt xk m i) (xlt, msgLt (msgToLt xk m) i)
          else if isEvenRound i then
            condProbEq πlt (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
              (msgToLt xk m i) (ylt, msgLt (msgToLt xk m) i)
          else 1) *
          (if isOddRound i then
            condProbEq πlast (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
              (msgToLast ylt m i) (xk, msgLt (msgToLast ylt m) i)
          else if isEvenRound i then
            condProbEq πlast (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
              (msgToLast ylt m i) (yk, msgLt (msgToLast ylt m) i)
          else 1) =
          (if 0 < i.val then
            condProbEq π (fun q => q.2.2 i)
              (fun q => (lastCoord q.1, initVec q.2.1, msgLt q.2.2 i)) (m i) (xk, ylt, msgLt m i)
          else 1) *
          (if isOddRound i then
            condProbEq π (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i)
          else if isEvenRound i then
            condProbEq π (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i)
          else 1) := by
        intro i hi
        have hne1 : i ≠ oneIdx := (Finset.mem_erase.mp hi).1
        by_cases hodd : isOddRound i
        · have hi0 : 0 < i.val := by simp [isOddRound_eq_decide] at hodd; omega
          have hi1 : 1 < i.val := by
            have : i.val ≠ 1 := fun h => hne1 (Fin.ext h)
            omega
          simp only [hodd, ↓reduceIte, hi0]
          rw [hlt_odd i hodd, hlast_odd_ge3 i hodd hi1, mul_comm]
        · by_cases heven : isEvenRound i
          · have hi0 : 0 < i.val := by
              simp only [isEvenRound_eq_decide, decide_eq_true_eq] at heven; exact heven.1
            simp only [hodd, Bool.false_eq_true, ↓reduceIte, heven, hi0]
            rw [hlt_even i heven, hlast_even i heven]
          · have hi0 : ¬ (0 < i.val) := by
              simp only [isOddRound_eq_decide, decide_eq_true_eq] at hodd
              simp only [isEvenRound_eq_decide, decide_eq_true_eq] at heven
              omega
            simp [hodd, heven, hi0]
      rw [hmatch_one, Finset.prod_congr rfl hmatch_rest]
      ring
    have htele := prod_cond_mid_eq π (x := x) (y := y) (m := m) r le_rfl
    have hfull_mid : probEq π (fun q => (lastCoord q.1, initVec q.2.1,
        fun j : {s : Fin (r + 1) // s.val ≤ r} => q.2.2 j.1))
        (xk, ylt, fun j : {s : Fin (r + 1) // s.val ≤ r} => m j.1) =
        probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2)) (xk, ylt, m) := by
      refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Prod.mk.injEq, funext_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i => h3 ⟨i, Nat.le_of_lt_succ i.isLt⟩⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j => h3 j.1⟩⟩
    have hchain0 : probEq π (fun q => (lastCoord q.1, q.2.2 0)) (xk, m 0) *
        condProbEq π (fun q => initVec q.2.1) (fun q => (lastCoord q.1, q.2.2 0)) ylt (xk, m 0) =
        probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2 0)) (xk, ylt, m 0) := by
      rw [probEq_mul_condProbEq]
      refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Prod.mk.injEq]; tauto
    rw [standardizeWeight_eq, standardizeWeight_eq, standardizeWeight_eq, hlt_m0, hlast_m0,
      prodDist_succ_toReal]
    let fLt : Fin (r + 1) → ℝ := fun i =>
      if isOddRound i then
        condProbEq πlt (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
          (msgToLt xk m i) (xlt, msgLt (msgToLt xk m) i)
      else if isEvenRound i then
        condProbEq πlt (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
          (msgToLt xk m i) (ylt, msgLt (msgToLt xk m) i)
      else 1
    let fLast : Fin (r + 1) → ℝ := fun i =>
      if isOddRound i then
        condProbEq πlast (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
          (msgToLast ylt m i) (xk, msgLt (msgToLast ylt m) i)
      else if isEvenRound i then
        condProbEq πlast (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
          (msgToLast ylt m i) (yk, msgLt (msgToLast ylt m) i)
      else 1
    let fFull : Fin (r + 1) → ℝ := fun i =>
      if isOddRound i then
        condProbEq π (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i)
      else if isEvenRound i then
        condProbEq π (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i)
      else 1
    change probEq π (fun q => (lastCoord q.1, q.2.2 0)) (xk, m 0) *
        (prodDist μ k (xlt, ylt)).toReal * (∏ i, fLt i) *
      (probEq π (fun q => q.2.2 0) (m 0) * (μ (xk, yk)).toReal * (∏ i, fLast i)) =
      probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2)) (xk, ylt, m) *
        (probEq π (fun q => q.2.2 0) (m 0) *
          ((prodDist μ k (xlt, ylt)).toReal * (μ (xk, yk)).toReal) * (∏ i, fFull i))
    calc
      probEq π (fun q => (lastCoord q.1, q.2.2 0)) (xk, m 0) *
          (prodDist μ k (xlt, ylt)).toReal * (∏ i, fLt i) *
        (probEq π (fun q => q.2.2 0) (m 0) * (μ (xk, yk)).toReal * (∏ i, fLast i))
        = probEq π (fun q => (lastCoord q.1, q.2.2 0)) (xk, m 0) *
          (probEq π (fun q => q.2.2 0) (m 0) *
            ((prodDist μ k (xlt, ylt)).toReal * (μ (xk, yk)).toReal)) *
          (∏ i, fLt i * fLast i) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = (probEq π (fun q => (lastCoord q.1, q.2.2 0)) (xk, m 0) *
            condProbEq π (fun q => initVec q.2.1) (fun q => (lastCoord q.1, q.2.2 0))
              ylt (xk, m 0) *
            ∏ i : {j : Fin (r + 1) // 0 < j.val ∧ j.val ≤ r},
              condProbEq π (fun q => q.2.2 i.1)
                (fun q => (lastCoord q.1, initVec q.2.1, msgLt q.2.2 i.1))
                (m i.1) (xk, ylt, msgLt m i.1)) *
          (probEq π (fun q => q.2.2 0) (m 0) *
            ((prodDist μ k (xlt, ylt)).toReal * (μ (xk, yk)).toReal) * (∏ i, fFull i)) := by
          rw [hprod_comb]; ring
      _ = probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2)) (xk, ylt, m) *
          (probEq π (fun q => q.2.2 0) (m 0) *
            ((prodDist μ k (xlt, ylt)).toReal * (μ (xk, yk)).toReal) * (∏ i, fFull i)) := by
          rw [hchain0, htele, hfull_mid]
  -- 4. Use partial rectangle property (`prop_independent_x_lt_k_y_k`) to equate numerators!
  have hindep := hasPartialRectProp_indep_univ π μ hrect xlt yk xk ylt m
  have hmid_pos : 0 < probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2)) (xk, ylt, m) :=
    probEq_pos_of_mem_support hp _
  have hnum_eq : probEq π (fun q => (q.1, initVec q.2.1, q.2.2)) (x, ylt, m) *
      probEq π (fun q => (lastCoord q.1, q.2.1, q.2.2)) (xk, y, m) =
      (π (x, y, m)).toReal *
        probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2)) (xk, ylt, m) := by
    rw [condProbEqOn_eq_div, condProbEqOn_eq_div, condProbEqOn_eq_div] at hindep
    simp only [probEqOn_univ] at hindep
    have hj : probEq π (fun q => ((initVec q.1, lastCoord q.2.1),
        (lastCoord q.1, initVec q.2.1, q.2.2))) ((xlt, yk), (xk, ylt, m)) =
        (π (x, y, m)).toReal := by
      rw [← probEq_id π (x, y, m)]
      refine probEq_congr_iff π _ _ _ _ fun ⟨qx, qy, qm⟩ => ?_
      simp only [Prod.mk.injEq, id_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4, rfl⟩
        exact ⟨(splitLastEquiv X k).injective (Prod.ext h1 h3),
          (splitLastEquiv Y k).injective (Prod.ext h4 h2), rfl⟩
      · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    have hx_eq : probEq π (fun q => (initVec q.1, (lastCoord q.1, initVec q.2.1, q.2.2)))
        (xlt, (xk, ylt, m)) = probEq π (fun q => (q.1, initVec q.2.1, q.2.2)) (x, ylt, m) := by
      refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3, rfl⟩
        exact ⟨(splitLastEquiv X k).injective (Prod.ext h1 h2), h3, rfl⟩
      · rintro ⟨rfl, h3, rfl⟩; exact ⟨rfl, rfl, h3, rfl⟩
    have hy_eq : probEq π (fun q => (lastCoord q.2.1, (lastCoord q.1, initVec q.2.1, q.2.2)))
        (yk, (xk, ylt, m)) = probEq π (fun q => (lastCoord q.1, q.2.1, q.2.2)) (xk, y, m) := by
      refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3, rfl⟩
        exact ⟨h2, (splitLastEquiv Y k).injective (Prod.ext h3 h1), rfl⟩
      · rintro ⟨h2, rfl, rfl⟩; exact ⟨rfl, h2, rfl, rfl⟩
    rw [hj, hx_eq, hy_eq] at hindep
    have hmul := congrArg (· * (probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2))
      (xk, ylt, m) ^ 2)) hindep
    field_simp [hmid_pos.ne'] at hmul
    linarith
  rw [thetaCostAt_eq, thetaCostAt_eq, thetaCostAt_eq, div_mul_div_comm, hpiLt_mass, hpiLast_mass,
    hnum_eq, hsw_prod,
    mul_comm (probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2)) (xk, ylt, m)),
    mul_div_mul_right _ _ hmid_pos.ne']

/-- Conditional probability under `prodDist μ (k + 1)` factors across the prefix and last coordinate
for Alice's side (`X | Y`). -/
private theorem condProbEq_prodDist_fst (μ : PMF (X × Y)) (x : Fin (k + 1) → X)
    (y : Fin (k + 1) → Y) :
    condProbEq (prodDist μ (k + 1)) Prod.fst Prod.snd x y =
      condProbEq (prodDist μ k) Prod.fst Prod.snd (initVec x) (initVec y) *
        condProbEq μ Prod.fst Prod.snd (lastCoord x) (lastCoord y) := by
  classical
  have hnum : ∀ (m : ℕ) (a : Fin m → X) (b : Fin m → Y),
      probEq (prodDist μ m) (fun q => (q.1, q.2)) (a, b) = (prodDist μ m (a, b)).toReal :=
    fun m a b => by
      rw [← probEq_id (prodDist μ m) (a, b)]
      exact probEq_congr (prodDist μ m) fun ⟨u, v⟩ => by simp
  have hμnum : probEq μ (fun q => (q.1, q.2)) (lastCoord x, lastCoord y) =
      (μ (lastCoord x, lastCoord y)).toReal := by
    rw [← probEq_id μ (lastCoord x, lastCoord y)]
    exact probEq_congr μ fun ⟨u, v⟩ => by simp
  have hden : probEq (prodDist μ (k + 1)) Prod.snd y =
      probEq (prodDist μ k) Prod.snd (initVec y) * probEq μ Prod.snd (lastCoord y) := by
    rw [probEq_eq_sum, probEq_eq_sum, probEq_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    have h1 : ∀ (m : ℕ) (b : Fin m → Y),
        (∑ a : Fin m → X, ∑ b' : Fin m → Y, if b' = b then (prodDist μ m (a, b')).toReal else 0) =
        ∑ a : Fin m → X, (prodDist μ m (a, b)).toReal := fun m b =>
      Finset.sum_congr rfl fun a _ => by simp
    have h2 : (∑ a : X, ∑ b' : Y, if b' = lastCoord y then (μ (a, b')).toReal else 0) =
        ∑ a : X, (μ (a, lastCoord y)).toReal := Finset.sum_congr rfl fun a _ => by simp
    rw [h1 (k + 1) y, h1 k (initVec y), h2, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Fintype.sum_equiv (splitLastEquiv X k) _
      (fun p : (Fin k → X) × X =>
        (prodDist μ k (p.1, initVec y)).toReal * (μ (p.2, lastCoord y)).toReal)]
    · rw [Fintype.sum_prod_type]
    · intro a
      rw [prodDist_succ_toReal]; rfl
  rw [condProbEq_eq_div, condProbEq_eq_div, condProbEq_eq_div, hnum (k + 1) x y,
    hnum k (initVec x) (initVec y), hμnum, hden, prodDist_succ_toReal, div_mul_div_comm]

/-- Conditional probability under `prodDist μ (k + 1)` factors across the prefix and last coordinate
for Bob's side (`Y | X`). -/
private theorem condProbEq_prodDist_snd (μ : PMF (X × Y)) (x : Fin (k + 1) → X)
    (y : Fin (k + 1) → Y) :
    condProbEq (prodDist μ (k + 1)) Prod.snd Prod.fst y x =
      condProbEq (prodDist μ k) Prod.snd Prod.fst (initVec y) (initVec x) *
        condProbEq μ Prod.snd Prod.fst (lastCoord y) (lastCoord x) := by
  classical
  have hnum : ∀ (m : ℕ) (a : Fin m → X) (b : Fin m → Y),
      probEq (prodDist μ m) (fun q => (q.2, q.1)) (b, a) = (prodDist μ m (a, b)).toReal := by
    intro m a b
    rw [← probEq_id (prodDist μ m) (a, b)]
    exact probEq_congr (prodDist μ m) fun ⟨u, v⟩ => by simp only [Prod.mk.injEq, id_eq]; tauto
  have hμnum : probEq μ (fun q => (q.2, q.1)) (lastCoord y, lastCoord x) =
      (μ (lastCoord x, lastCoord y)).toReal := by
    rw [← probEq_id μ (lastCoord x, lastCoord y)]
    exact probEq_congr μ fun ⟨u, v⟩ => by simp only [Prod.mk.injEq, id_eq]; tauto
  have hden : probEq (prodDist μ (k + 1)) Prod.fst x =
      probEq (prodDist μ k) Prod.fst (initVec x) * probEq μ Prod.fst (lastCoord x) := by
    rw [probEq_eq_sum, probEq_eq_sum, probEq_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    have h1 : ∀ (m : ℕ) (a : Fin m → X),
        (∑ a' : Fin m → X, ∑ b : Fin m → Y, if a' = a then (prodDist μ m (a', b)).toReal else 0) =
        ∑ b : Fin m → Y, (prodDist μ m (a, b)).toReal := fun m a => by
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
      · simp
    have h2 : (∑ a' : X, ∑ b : Y, if a' = lastCoord x then (μ (a', b)).toReal else 0) =
        ∑ b : Y, (μ (lastCoord x, b)).toReal := by
      rw [Finset.sum_eq_single (lastCoord x)]
      · simp
      · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
      · simp
    rw [h1 (k + 1) x, h1 k (initVec x), h2, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Fintype.sum_equiv (splitLastEquiv Y k) _
      (fun p : (Fin k → Y) × Y =>
        (prodDist μ k (initVec x, p.1)).toReal * (μ (lastCoord x, p.2)).toReal)]
    · rw [Fintype.sum_prod_type]
    · intro b
      rw [prodDist_succ_toReal]; rfl
  rw [condProbEq_eq_div, condProbEq_eq_div, condProbEq_eq_div, hnum (k + 1) x y,
    hnum k (initVec x) (initVec y), hμnum, hden, prodDist_succ_toReal, div_mul_div_comm]

/-- Lemma `lem_sum_chicost` for Alice (`decompose.tex:143-168`): pointwise product identity for
Alice's $\chi^2$-cost on `π.support`. -/
theorem lem_sum_chicost_A (hr : 1 ≤ r)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (hrect : HasPartialRectProp π μ)
    {x : Fin (k + 1) → X} {y : Fin (k + 1) → Y} {m : Transcript r Msg}
    (hp : (x, y, m) ∈ π.support) :
    chiSqCostAAt (piLtView π).toGenProtocol (prodDist μ k)
        (initVec x) (initVec y) (msgToLt (lastCoord x) m) *
      chiSqCostAAt (piLastView π).toGenProtocol μ
        (lastCoord x) (lastCoord y) (msgToLast (initVec y) m) =
      chiSqCostAAt π (prodDist μ (k + 1)) x y m := by
  set xlt := initVec x
  set xk := lastCoord x
  set ylt := initVec y
  set yk := lastCoord y
  have h1 : condProbEq (piLtView π).toGenProtocol Prod.fst (fun q => (q.2.1, q.2.2))
      xlt (ylt, msgToLt xk m) =
      condProbEq π (fun q => initVec q.1) (fun q => (lastCoord q.1, initVec q.2.1, q.2.2))
        xlt (xk, ylt, m) := by
    rw [condProbEq_eq_div, condProbEq_eq_div, ProtocolView.toGenProtocol_eq_map, probEq_map,
      probEq_map]
    congr 1
    · refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Function.comp_apply, piLtView, Prod.mk.injEq]
      constructor
      · rintro ⟨hx1, hy1, hm1⟩
        have hm' : (lastCoord q.1, q.2.2) = (xk, m) := (msgLtEquiv X r Msg).injective hm1
        rw [Prod.mk.injEq] at hm'
        exact ⟨hx1, hm'.1, hy1, hm'.2⟩
      · rintro ⟨hx1, hxk', hy1, rfl⟩; exact ⟨hx1, hy1, by simp [hxk']⟩
    · refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Function.comp_apply, piLtView, Prod.mk.injEq]
      constructor
      · rintro ⟨hy1, hm1⟩
        have hm' : (lastCoord q.1, q.2.2) = (xk, m) := (msgLtEquiv X r Msg).injective hm1
        rw [Prod.mk.injEq] at hm'
        exact ⟨hm'.1, hy1, hm'.2⟩
      · rintro ⟨hxk', hy1, rfl⟩; exact ⟨hy1, by simp [hxk']⟩
  have h2 : condProbEq (piLastView π).toGenProtocol Prod.fst (fun q => (q.2.1, q.2.2))
      xk (yk, msgToLast ylt m) =
      condProbEq π (fun q => lastCoord q.1) (fun q => (q.2.1, q.2.2)) xk (y, m) := by
    rw [condProbEq_eq_div, condProbEq_eq_div, ProtocolView.toGenProtocol_eq_map, probEq_map,
      probEq_map]
    congr 1
    · refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Function.comp_apply, piLastView, Prod.mk.injEq]
      constructor
      · rintro ⟨hx1, hy1, hm1⟩
        have hm' : (initVec q.2.1, q.2.2) = (ylt, m) := (msgLastEquiv Y k hr Msg).injective hm1
        rw [Prod.mk.injEq] at hm'
        exact ⟨hx1, (splitLastEquiv Y k).injective (Prod.ext hm'.1 hy1), hm'.2⟩
      · rintro ⟨hx1, rfl, rfl⟩; exact ⟨hx1, rfl, rfl⟩
    · refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Function.comp_apply, piLastView, Prod.mk.injEq]
      constructor
      · rintro ⟨hy1, hm1⟩
        have hm' : (initVec q.2.1, q.2.2) = (ylt, m) := (msgLastEquiv Y k hr Msg).injective hm1
        rw [Prod.mk.injEq] at hm'
        exact ⟨(splitLastEquiv Y k).injective (Prod.ext hm'.1 hy1), hm'.2⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  have hindep := hasPartialRectProp_indep_univ π μ hrect xlt yk xk ylt m
  have hmid_pos : 0 < probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2)) (xk, ylt, m) :=
    probEq_pos_of_mem_support hp _
  have hnum_prod :
      condProbEq π (fun q => initVec q.1) (fun q => (lastCoord q.1, initVec q.2.1, q.2.2))
        xlt (xk, ylt, m) *
      condProbEq π (fun q => lastCoord q.1) (fun q => (q.2.1, q.2.2)) xk (y, m) =
      condProbEq π Prod.fst (fun q => (q.2.1, q.2.2)) x (y, m) := by
    rw [condProbEqOn_eq_div, condProbEqOn_eq_div, condProbEqOn_eq_div] at hindep
    simp only [probEqOn_univ] at hindep
    have hj : probEq π (fun q => ((initVec q.1, lastCoord q.2.1),
        (lastCoord q.1, initVec q.2.1, q.2.2))) ((xlt, yk), (xk, ylt, m)) =
        probEq π (fun q => (q.1, (q.2.1, q.2.2))) (x, (y, m)) := by
      refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hc, hd, rfl⟩
        exact ⟨(splitLastEquiv X k).injective (Prod.ext ha hc),
          (splitLastEquiv Y k).injective (Prod.ext hd hb), rfl⟩
      · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    have hy_eq : probEq π (fun q => (lastCoord q.2.1, (lastCoord q.1, initVec q.2.1, q.2.2)))
        (yk, (xk, ylt, m)) = probEq π (fun q => (lastCoord q.1, (q.2.1, q.2.2))) (xk, (y, m)) := by
      refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨ha, hb, hc, rfl⟩
        exact ⟨hb, (splitLastEquiv Y k).injective (Prod.ext hc ha), rfl⟩
      · rintro ⟨hb, rfl, rfl⟩; exact ⟨rfl, hb, rfl, rfl⟩
    rw [hj, hy_eq] at hindep
    rw [condProbEq_eq_div, condProbEq_eq_div, condProbEq_eq_div]
    have hmul := congrArg (· * (probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2))
      (xk, ylt, m))) hindep
    field_simp [hmid_pos.ne'] at hmul
    rw [div_mul_div_comm, ← hmul,
      mul_comm (probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2)) (xk, ylt, m)),
      mul_div_mul_right _ _ hmid_pos.ne']
  rw [chiSqCostAAt_eq, chiSqCostAAt_eq, chiSqCostAAt_eq, h1, h2, condProbEq_prodDist_fst,
    div_mul_div_comm, hnum_prod]

/-- Lemma `lem_sum_chicost` for Bob (`decompose.tex:170-177`): pointwise product identity for
Bob's $\chi^2$-cost on `π.support`. -/
theorem lem_sum_chicost_B (hr : 1 ≤ r)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (hrect : HasPartialRectProp π μ)
    {x : Fin (k + 1) → X} {y : Fin (k + 1) → Y} {m : Transcript r Msg}
    (hp : (x, y, m) ∈ π.support) :
    chiSqCostBAt (piLtView π).toGenProtocol (prodDist μ k)
        (initVec x) (initVec y) (msgToLt (lastCoord x) m) *
      chiSqCostBAt (piLastView π).toGenProtocol μ
        (lastCoord x) (lastCoord y) (msgToLast (initVec y) m) =
      chiSqCostBAt π (prodDist μ (k + 1)) x y m := by
  set xlt := initVec x
  set xk := lastCoord x
  set ylt := initVec y
  set yk := lastCoord y
  have h1 : condProbEq (piLtView π).toGenProtocol (fun q => q.2.1) (fun q => (q.1, q.2.2))
      ylt (xlt, msgToLt xk m) =
      condProbEq π (fun q => initVec q.2.1) (fun q => (q.1, q.2.2)) ylt (x, m) := by
    rw [condProbEq_eq_div, condProbEq_eq_div, ProtocolView.toGenProtocol_eq_map, probEq_map,
      probEq_map]
    congr 1
    · refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Function.comp_apply, piLtView, Prod.mk.injEq]
      constructor
      · rintro ⟨hy1, hx1, hm1⟩
        have hm' : (lastCoord q.1, q.2.2) = (xk, m) := (msgLtEquiv X r Msg).injective hm1
        rw [Prod.mk.injEq] at hm'
        exact ⟨hy1, (splitLastEquiv X k).injective (Prod.ext hx1 hm'.1), hm'.2⟩
      · rintro ⟨hy1, rfl, rfl⟩; exact ⟨hy1, rfl, rfl⟩
    · refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Function.comp_apply, piLtView, Prod.mk.injEq]
      constructor
      · rintro ⟨hx1, hm1⟩
        have hm' : (lastCoord q.1, q.2.2) = (xk, m) := (msgLtEquiv X r Msg).injective hm1
        rw [Prod.mk.injEq] at hm'
        exact ⟨(splitLastEquiv X k).injective (Prod.ext hx1 hm'.1), hm'.2⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  have h2 : condProbEq (piLastView π).toGenProtocol (fun q => q.2.1) (fun q => (q.1, q.2.2))
      yk (xk, msgToLast ylt m) =
      condProbEq π (fun q => lastCoord q.2.1) (fun q => (lastCoord q.1, initVec q.2.1, q.2.2))
        yk (xk, ylt, m) := by
    rw [condProbEq_eq_div, condProbEq_eq_div, ProtocolView.toGenProtocol_eq_map, probEq_map,
      probEq_map]
    congr 1
    · refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Function.comp_apply, piLastView, Prod.mk.injEq]
      constructor
      · rintro ⟨hy1, hx1, hm1⟩
        have hm' : (initVec q.2.1, q.2.2) = (ylt, m) := (msgLastEquiv Y k hr Msg).injective hm1
        rw [Prod.mk.injEq] at hm'
        exact ⟨hy1, hx1, hm'.1, hm'.2⟩
      · rintro ⟨hy1, hx1, hylt', rfl⟩; exact ⟨hy1, hx1, by simp [hylt']⟩
    · refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Function.comp_apply, piLastView, Prod.mk.injEq]
      constructor
      · rintro ⟨hx1, hm1⟩
        have hm' : (initVec q.2.1, q.2.2) = (ylt, m) := (msgLastEquiv Y k hr Msg).injective hm1
        rw [Prod.mk.injEq] at hm'
        exact ⟨hx1, hm'.1, hm'.2⟩
      · rintro ⟨hx1, hylt', rfl⟩; exact ⟨hx1, by simp [hylt']⟩
  have hindep := hasPartialRectProp_indep_univ π μ hrect xlt yk xk ylt m
  have hmid_pos : 0 < probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2)) (xk, ylt, m) :=
    probEq_pos_of_mem_support hp _
  have hnum_prod :
      condProbEq π (fun q => initVec q.2.1) (fun q => (q.1, q.2.2)) ylt (x, m) *
      condProbEq π (fun q => lastCoord q.2.1) (fun q => (lastCoord q.1, initVec q.2.1, q.2.2))
        yk (xk, ylt, m) =
      condProbEq π (fun q => q.2.1) (fun q => (q.1, q.2.2)) y (x, m) := by
    rw [condProbEqOn_eq_div, condProbEqOn_eq_div, condProbEqOn_eq_div] at hindep
    simp only [probEqOn_univ] at hindep
    have hj : probEq π (fun q => ((initVec q.1, lastCoord q.2.1),
        (lastCoord q.1, initVec q.2.1, q.2.2))) ((xlt, yk), (xk, ylt, m)) =
        probEq π (fun q => (q.2.1, (q.1, q.2.2))) (y, (x, m)) := by
      refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hc, hd, rfl⟩
        exact ⟨(splitLastEquiv Y k).injective (Prod.ext hd hb),
          (splitLastEquiv X k).injective (Prod.ext ha hc), rfl⟩
      · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    have hx_eq : probEq π (fun q => (initVec q.1, (lastCoord q.1, initVec q.2.1, q.2.2)))
        (xlt, (xk, ylt, m)) = probEq π (fun q => (initVec q.2.1, (q.1, q.2.2))) (ylt, (x, m)) := by
      refine probEq_congr_iff π _ _ _ _ fun q => ?_
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨ha, hb, hc, rfl⟩
        exact ⟨hc, (splitLastEquiv X k).injective (Prod.ext ha hb), rfl⟩
      · rintro ⟨hc, rfl, rfl⟩; exact ⟨rfl, rfl, hc, rfl⟩
    rw [hj, hx_eq] at hindep
    have hmul := congrArg (· * (probEq π (fun q => (lastCoord q.1, initVec q.2.1, q.2.2))
      (xk, ylt, m))) hindep
    field_simp [hmid_pos.ne'] at hmul
    rw [condProbEq_eq_div, condProbEq_eq_div, condProbEq_eq_div, div_mul_div_comm, ← hmul,
      mul_div_mul_right _ _ hmid_pos.ne']
  rw [chiSqCostBAt_eq, chiSqCostBAt_eq, chiSqCostBAt_eq, h1, h2, condProbEq_prodDist_snd,
    div_mul_div_comm, hnum_prod]

end CostDecomposition

end Papers.arxiv_2208_11152
