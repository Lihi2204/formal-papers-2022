module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.XSLPMachineDyck
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Space Certificates for Dyck Tree-Navigation Primitives

This module proves polymorphic `ComputableInSpace` certificates in space `O(S x + log |enc x|)`
for random bit access (`computableInSpace_bitsGetElem?_eq_of`) and all Dyck-encoded tree queries
(`dyckIsNode`, `dyckIsLeaf`, `dyckMatchClose`, `dyckParent`, `dyckDegree`, `dyckChildIdx`,
`dyckIsProperAnc`) defined in `XSLPMachineDyck.lean`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

private theorem bitsGetElem?_eq_true_logSpace :
    ComputableInLogSpace (fun p : List Bool × ℕ => p.1[p.2]? == some true)
      (encPair encBits encNat) encBool :=
  (ComputableInLogSpace.of_finite (encIn := encOption encBool) (encMid := encBool)
    (fun o => o == some true)).comp computableInLogSpace_bitsGetElem?

private theorem bitsGetElem?_eq_false_logSpace :
    ComputableInLogSpace (fun p : List Bool × ℕ => p.1[p.2]? == some false)
      (encPair encBits encNat) encBool :=
  (ComputableInLogSpace.of_finite (encIn := encOption encBool) (encMid := encBool)
    (fun o => o == some false)).comp computableInLogSpace_bitsGetElem?

private theorem logSpace_to_inSpace_nat {α : Type} {encA : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInLogSpace f encA encNat)
    (hlen : ∃ c, ∀ a, (encNat (f a)).length ≤ c * (Nat.log2 (encA a).length + 1)) :
    ComputableInSpace f encA encNat (fun a => Nat.log2 (encA a).length) := by
  obtain ⟨t, c1, htm⟩ := hf
  obtain ⟨c2, hl⟩ := hlen
  refine ⟨t, max c1 c2,
    htm.mono (fun _ => le_rfl) fun a => Nat.mul_le_mul_right _ (le_max_left _ _),
    fun a => (hl a).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

private theorem encNat_len_le_log2 (x : ℕ) : (encNat x).length ≤ Nat.log2 x + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_log2_self

private theorem log2_le_of_le {x y : ℕ} (h : x ≤ y) : Nat.log2 x ≤ Nat.log2 y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact Nat.le_of_lt_succ ((Nat.log2_lt hx.ne').mpr (lt_of_le_of_lt h Nat.lt_log2_self))

private theorem encBool_len_eq_one (b : Bool) : (encBool b).length = 1 := by
  cases b <;> rfl

private theorem dyck_log2_pair_len_le (rLen inLen : ℕ) :
    Nat.log2 (2 * rLen + 1 + inLen) ≤ rLen + Nat.log2 inLen + 3 := by
  rcases Nat.eq_zero_or_pos (2 * rLen + 1 + inLen) with h0 | hpos
  · omega
  · refine Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').mpr ?_)
    have hr : rLen < 2 ^ rLen := Nat.lt_two_pow_self
    have hi : inLen < 2 ^ (Nat.log2 inLen + 1) := Nat.lt_log2_self
    have hA : 2 * rLen + 1 ≤ 2 ^ (rLen + 2) := by rw [pow_succ, pow_succ]; omega
    have hB := Nat.pow_le_pow_right (n := 2) (by norm_num)
      (show rLen + 2 ≤ rLen + Nat.log2 inLen + 3 by omega)
    have hC := Nat.pow_le_pow_right (n := 2) (by norm_num)
      (show Nat.log2 inLen + 1 ≤ rLen + Nat.log2 inLen + 3 by omega)
    have hD : 2 ^ (rLen + Nat.log2 inLen + 4) = 2 * 2 ^ (rLen + Nat.log2 inLen + 3) := by
      rw [pow_succ, mul_comm]
    omega

private theorem dyck_log_in_step {R I β : Type} {encR : R ↪ List Bool} {encI : I ↪ List Bool}
    {encB : β ↪ List Bool} {g : R × I → β}
    (hg : ComputableInLogSpace g (encPair encR encI) encB)
    (hlen : ∃ c, ∀ s, (encB (g s)).length ≤
      c * ((encR s.1).length + Nat.log2 (encI s.2).length + 1)) :
    ComputableInSpace g (encPair encR encI) encB
      (fun s => (encR s.1).length + Nat.log2 (encI s.2).length) := by
  obtain ⟨cl, hcl⟩ := hlen
  obtain ⟨t, ct, htm⟩ := hg
  refine ⟨t, max (4 * ct) cl, htm.mono (fun _ => le_rfl) fun s => ?_,
    fun s => (hcl s).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
  have hlen_p : (encPair encR encI s).length = 2 * (encR s.1).length + 1 + (encI s.2).length := by
    simp
  have hlog_p : Nat.log2 (encPair encR encI s).length + 1 ≤
      4 * ((encR s.1).length + Nat.log2 (encI s.2).length + 1) := by
    rw [hlen_p]; have := dyck_log2_pair_len_le (encR s.1).length (encI s.2).length; omega
  have hle : ct * (Nat.log2 (encPair encR encI s).length + 1) ≤
      (4 * ct) * ((encR s.1).length + Nat.log2 (encI s.2).length + 1) := by
    calc ct * (Nat.log2 (encPair encR encI s).length + 1)
        ≤ ct * (4 * ((encR s.1).length + Nat.log2 (encI s.2).length + 1)) :=
          Nat.mul_le_mul_left ct hlog_p
      _ = (4 * ct) * ((encR s.1).length + Nat.log2 (encI s.2).length + 1) := by ring
  exact hle.trans (Nat.mul_le_mul_right _ (le_max_left _ _))

private theorem dyck_bits_len_logSpace {β : Type} {encB : β ↪ List Bool} :
    ComputableInLogSpace (fun x : List Bool × β => x.1.length) (encPair encBits encB) encNat :=
  ComputableInLogSpace.unaryToBinary
    (ComputableInLogSpace.bitsLength.comp (ComputableInLogSpace.fst encBits encB))

private theorem dyck_bits_len_inSpace_gen {β : Type} {encB : β ↪ List Bool} :
    ComputableInSpace (fun x : List Bool × β => x.1.length) (encPair encBits encB) encNat
      (fun x => Nat.log2 (encPair encBits encB x).length) :=
  logSpace_to_inSpace_nat dyck_bits_len_logSpace ⟨2, fun x => by
    have h1 := encNat_len_le_log2 x.1.length
    have h2 : x.1.length ≤ (encPair encBits encB x).length := by simp; omega
    have h3 := log2_le_of_le h2; omega⟩

private theorem encNat_len_add_le (a b : ℕ) :
    (encNat (a + 1 + b)).length ≤ Nat.log2 b + (encNat a).length + 3 := by
  have hp2 : a < 2 ^ (encNat a).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self a
  have hp1 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
  have hA := Nat.pow_le_pow_right (n := 2) (by norm_num)
    (show (encNat a).length ≤ Nat.log2 b + (encNat a).length + 2 by omega)
  have hB := Nat.pow_le_pow_right (n := 2) (by norm_num)
    (show Nat.log2 b + 1 ≤ Nat.log2 b + (encNat a).length + 2 by omega)
  have hC : 2 ^ (Nat.log2 b + (encNat a).length + 3) =
      2 * 2 ^ (Nat.log2 b + (encNat a).length + 2) := by rw [pow_succ, mul_comm]
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; omega

private theorem encNat_len_mono {x y : ℕ} (h : x ≤ y) : (encNat x).length ≤ (encNat y).length := by
  have hlt := Nat.lt_size_self y
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  rw [encNat_apply, Nat.size_eq_bits_len]; omega

private theorem dyck_boolNot_inSpace :
    ComputableInSpace (fun b : Bool => !b) encBool encBool (fun b => (encBool b).length) :=
  (ComputableInSpace.of_finite (encIn := encBool) (encB := encBool) (fun b : Bool => !b)).weaken
    (.of_le_linear 1 0 fun _ => by omega)

private theorem dyck_boolOr_inSpace :
    ComputableInSpace (fun q : Bool × Bool => q.1 || q.2) (encPair encBool encBool) encBool
      (fun q => (encPair encBool encBool q).length) :=
  (ComputableInSpace.of_finite (encIn := encPair encBool encBool) (encB := encBool)
    (fun q : Bool × Bool => q.1 || q.2)).weaken (.of_le_linear 1 0 fun _ => by omega)

private theorem dyck_boolAnd_inSpace :
    ComputableInSpace (fun q : Bool × Bool => q.1 && q.2) (encPair encBool encBool) encBool
      (fun q => (encPair encBool encBool q).length) :=
  (ComputableInSpace.of_finite (encIn := encPair encBool encBool) (encB := encBool)
    (fun q : Bool × Bool => q.1 && q.2)).weaken (.of_le_linear 1 0 fun _ => by omega)

private theorem dyck_natLe {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => decide (a x ≤ b x)) encIn encBool Bs :=
  (budget_comp_linear dyck_boolNot_inSpace (budget_natLt hb ha)).of_enc_eq fun x =>
    congrArg encBool (by
      by_cases h : a x ≤ b x
      · simp [h, show ¬ b x < a x by omega]
      · simp [h, show b x < a x by omega])

private theorem dyck_boolOr {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x || b x) encIn encBool Bs :=
  budget_comp_linear dyck_boolOr_inSpace (budget_prod ha hb)

private theorem dyck_boolAnd {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  budget_comp_linear dyck_boolAnd_inSpace (budget_prod ha hb)

private def dyckMatchCloseEndGo (w : List Bool) : ℕ → ℕ → ℕ → ℕ × (ℕ × ℕ)
  | 0, j, d => (0, (j, d))
  | fuel + 1, j, d =>
    if d = 0 ∨ w.length ≤ j then (fuel + 1, (j, d))
    else dyckMatchCloseEndGo w fuel (j + 1) (if w[j]? == some true then d + 1 else d - 1)

private theorem dyckMatchCloseEndGo_eq (w : List Bool) (fuel : ℕ) :
    ∀ j d, (dyckMatchCloseEndGo w fuel j d).2.1 = dyckMatchCloseAux w fuel j d := by
  induction fuel with
  | zero => intro j d; rfl
  | succ fuel ih =>
    intro j d
    simp only [dyckMatchCloseEndGo, dyckMatchCloseAux_succ]
    by_cases h : d = 0 ∨ w.length ≤ j
    · simp [h]
    · simp only [h, ↓reduceIte]; exact ih _ _

private def dyckParentEndGo (w : List Bool) : Bool → ℕ → ℕ → Bool × (ℕ × ℕ)
  | true, j, d => (true, (j, d))
  | false, j, d =>
    if w[j]? == some true then
      if d = 0 then (true, (j, 0))
      else if j = 0 then (true, (0, d - 1))
      else dyckParentEndGo w false (j - 1) (d - 1)
    else
      if j = 0 then (true, (0, d + 1))
      else dyckParentEndGo w false (j - 1) (d + 1)

private theorem dyckParentEndGo_eq (w : List Bool) (j : ℕ) :
    ∀ d, (dyckParentEndGo w false j d).2.1 = dyckParentAux w (j + 1) d := by
  induction j with
  | zero =>
    intro d
    rw [dyckParentEndGo]
    simp only [dyckParentAux_zero, dyckParentAux_succ, ↓reduceIte]
    split_ifs <;> rfl
  | succ j ih =>
    intro d
    rw [dyckParentEndGo]
    simp only [dyckParentAux_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte,
      Nat.add_sub_cancel]
    by_cases hb : (w[j + 1]? == some true) = true
    · simp only [hb, ↓reduceIte]
      by_cases hd0 : d = 0
      · simp [hd0]
      · simp only [hd0, ↓reduceIte]; exact ih (d - 1)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact ih (d + 1)

private def dyckCountChildrenEndGo (w : List Bool) (lim : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ × (ℕ × (ℕ × (ℕ × ℕ)))
  | 0, j, d, cnt => (lim, (0, (j, (d, cnt))))
  | fuel + 1, j, d, cnt =>
    if d = 0 ∨ lim ≤ j ∨ w.length ≤ j then (lim, (fuel + 1, (j, (d, cnt))))
    else if w[j]? == some true then
      dyckCountChildrenEndGo w lim fuel (j + 1) (d + 1) (if d = 1 then cnt + 1 else cnt)
    else dyckCountChildrenEndGo w lim fuel (j + 1) (d - 1) cnt

private theorem dyckCountChildrenEndGo_eq (w : List Bool) (lim fuel : ℕ) :
    ∀ j d cnt, (dyckCountChildrenEndGo w lim fuel j d cnt).2.2.2.2 =
      dyckCountChildrenAux w lim fuel j d cnt := by
  induction fuel with
  | zero => intro j d cnt; rfl
  | succ fuel ih =>
    intro j d cnt
    simp only [dyckCountChildrenEndGo, dyckCountChildrenAux_succ]
    by_cases h : d = 0 ∨ lim ≤ j ∨ w.length ≤ j
    · simp [h]
    · simp only [h, ↓reduceIte]
      by_cases hb : (w[j]? == some true) = true
      · simp only [hb, ↓reduceIte]; exact ih _ _ _
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact ih _ _ _

public section

/-- `dyckIsNode` is computable in logarithmic space. -/
public theorem computableInLogSpace_dyckIsNode :
    ComputableInLogSpace (fun p : List Bool × ℕ => dyckIsNode p.1 p.2)
      (encPair encBits encNat) encBool :=
  bitsGetElem?_eq_true_logSpace

/-- Testing `x.1[p x]? == some b` on a read-only bitstring `x.1` at any space-computable index
`p x` runs in space `O(S x + log |enc x|)`. -/
public theorem computableInSpace_bitsGetElem?_eq_of {β : Type} {encB : β ↪ List Bool}
    {p : List Bool × β → ℕ} {S : List Bool × β → ℕ} (b : Bool)
    (hp : ComputableInSpace p (encPair encBits encB) encNat S) :
    ComputableInSpace (fun x : List Bool × β => x.1[p x]? == some b)
      (encPair encBits encB) encBool
      (fun x => S x + Nat.log2 (encPair encBits encB x).length) := by
  let encIn := encPair encBits encB
  let encR := encPair encBool (encPair encNat encBool)
  let encP := encPair encR encIn
  have ⟨_, c_p, _, hlen_p⟩ := hp
  let init : List Bool × β → Bool × (ℕ × Bool) := fun x => (false, (p x, false))
  let step : (Bool × (ℕ × Bool)) × (List Bool × β) → Option (Bool × (ℕ × Bool)) := fun s =>
    if s.1.1 then none else some (true, (s.1.2.1, s.2.1[s.1.2.1]? == some b))
  have hinit : ComputableInSpace init encIn encR
      (fun x => S x + Nat.log2 (encIn x).length) :=
    budget_prod (budget_const false)
      (budget_prod (hp.weaken (.of_le_linear 1 0 fun _ => by omega)) (budget_const false))
  have hstep : ComputableInSpace step encP (encOption encR)
      (fun s => (encR s.1).length + Nat.log2 (encIn s.2).length) := by
    let Bs (s : (Bool × (ℕ × Bool)) × (List Bool × β)) : ℕ :=
      (encR s.1).length + Nat.log2 (encIn s.2).length
    have hr : ComputableInSpace (fun s : (Bool × (ℕ × Bool)) × (List Bool × β) => s.1)
        encP encR Bs :=
      dyck_log_in_step (ComputableInLogSpace.fst encR encIn) ⟨1, fun s => by omega⟩
    have hbit_log : ComputableInLogSpace (fun q : List Bool × ℕ => q.1[q.2]? == some b)
        (encPair encBits encNat) encBool := by
      cases b
      · exact bitsGetElem?_eq_false_logSpace
      · exact bitsGetElem?_eq_true_logSpace
    have hbit : ComputableInSpace (fun s : (Bool × (ℕ × Bool)) × (List Bool × β) =>
        s.2.1[s.1.2.1]? == some b) encP encBool Bs :=
      dyck_log_in_step (hbit_log.comp (ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst encBits encB).comp (ComputableInLogSpace.snd encR encIn))
        ((ComputableInLogSpace.fst encNat encBool).comp
          ((ComputableInLogSpace.snd encBool (encPair encNat encBool)).comp
            (ComputableInLogSpace.fst encR encIn)))))
        ⟨1, fun s => by rw [encBool_len_eq_one]; omega⟩
    have hnext := budget_optionSome (budget_prod (budget_const (encB := encBool) true)
      (budget_prod (fst' (snd' hr)) hbit))
    exact (budget_ite (fst' hr) (budget_const none) hnext).of_enc_eq fun _ => rfl
  let fEnd (x : List Bool × β) : Bool × (ℕ × Bool) := (true, (p x, x.1[p x]? == some b))
  let Inv (x : List Bool × β) (m : ℕ) (r : Bool × (ℕ × Bool)) : Prop :=
    (m = 1 ∧ r = (false, (p x, false))) ∨ (m = 0 ∧ r = fEnd x)
  let Bound (x : List Bool × β) : ℕ := (4 * c_p + 16) * (S x + Nat.log2 (encIn x).length + 1)
  have hloop := ComputableInSpace.loopWith_of_invariant (f := fEnd) Inv hinit hstep
    (fun x => ⟨1, Or.inl ⟨rfl, rfl⟩⟩)
    (fun x m r r' hinv hst => by
      rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [step, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst
        subst hst; exact ⟨0, by omega, Or.inr ⟨rfl, rfl⟩⟩
      · simp [step, fEnd] at hst)
    (fun x m r hinv hst => by
      rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [step] at hst
      · rfl)
    (B := Bound)
    (fun x m r hinv => by
      have hp_le := hlen_p x
      have hr_le : (encR r).length ≤ 4 * c_p * (S x + 1) + 10 := by
        rcases hinv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          simp only [encR, fEnd, length_encPair, encBool_len_eq_one] <;> nlinarith
      dsimp only [Bound]; nlinarith)
  exact (snd' (snd' hloop)).weaken (.of_le_linear (4 * c_p + 20) (4 * c_p + 20) fun x => by
    dsimp only [Bound]; nlinarith)

/-- `dyckIsNode` at any space-computable index `p x` runs in space `O(S x + log |enc x|)`. -/
public theorem computableInSpace_dyckIsNode_of {β : Type} {encB : β ↪ List Bool}
    {p : List Bool × β → ℕ} {S : List Bool × β → ℕ}
    (hp : ComputableInSpace p (encPair encBits encB) encNat S) :
    ComputableInSpace (fun x : List Bool × β => dyckIsNode x.1 (p x))
      (encPair encBits encB) encBool
      (fun x => S x + Nat.log2 (encPair encBits encB x).length) :=
  computableInSpace_bitsGetElem?_eq_of true hp

/-- `dyckIsLeaf` at any space-computable index `p x` runs in space `O(S x + log |enc x|)`. -/
public theorem computableInSpace_dyckIsLeaf_of {β : Type} {encB : β ↪ List Bool}
    {p : List Bool × β → ℕ} {S : List Bool × β → ℕ}
    (hp : ComputableInSpace p (encPair encBits encB) encNat S) :
    ComputableInSpace (fun x : List Bool × β => dyckIsLeaf x.1 (p x))
      (encPair encBits encB) encBool
      (fun x => S x + Nat.log2 (encPair encBits encB x).length) := by
  have h1 := computableInSpace_bitsGetElem?_eq_of true hp
  have h2 := computableInSpace_bitsGetElem?_eq_of false (budget_natSucc hp)
  exact (dyck_boolAnd h1 h2).of_enc_eq fun _ => rfl

/-- `dyckMatchClose` at any space-computable index `p x` runs in space `O(S x + log |enc x|)`. -/
public theorem computableInSpace_dyckMatchClose_of {β : Type} {encB : β ↪ List Bool}
    {p : List Bool × β → ℕ} {S : List Bool × β → ℕ}
    (hp : ComputableInSpace p (encPair encBits encB) encNat S) :
    ComputableInSpace (fun x : List Bool × β => dyckMatchClose x.1 (p x))
      (encPair encBits encB) encNat
      (fun x => S x + Nat.log2 (encPair encBits encB x).length) := by
  let encIn := encPair encBits encB
  let encR := encPair encNat (encPair encNat encNat)
  let encP := encPair encR encIn
  have ⟨_, c_p, _, hlen_p⟩ := hp
  let init : List Bool × β → ℕ × (ℕ × ℕ) := fun x => (x.1.length, (p x + 1, 1))
  let step : (ℕ × (ℕ × ℕ)) × (List Bool × β) → Option (ℕ × (ℕ × ℕ)) := fun s =>
    if s.1.1 = 0 ∨ s.1.2.2 = 0 ∨ s.2.1.length ≤ s.1.2.1 then none
    else some (s.1.1 - 1, (s.1.2.1 + 1,
      if s.2.1[s.1.2.1]? == some true then s.1.2.2 + 1 else s.1.2.2 - 1))
  have hinit : ComputableInSpace init encIn encR (fun x => S x + Nat.log2 (encIn x).length) :=
    budget_prod
      (dyck_bits_len_inSpace_gen.weaken (.of_le_linear 1 0 fun _ => by dsimp only [encIn]; omega))
      (budget_prod (budget_natSucc (hp.weaken (.of_le_linear 1 0 fun _ => by omega)))
        (budget_const 1))
  have hstep : ComputableInSpace step encP (encOption encR)
      (fun s => (encR s.1).length + Nat.log2 (encIn s.2).length) := by
    let Bs (s : (ℕ × (ℕ × ℕ)) × (List Bool × β)) : ℕ :=
      (encR s.1).length + Nat.log2 (encIn s.2).length
    have hr : ComputableInSpace (fun s : (ℕ × (ℕ × ℕ)) × (List Bool × β) => s.1) encP encR Bs :=
      dyck_log_in_step (ComputableInLogSpace.fst encR encIn) ⟨1, fun s => by omega⟩
    have hfuel := fst' hr; have hj := fst' (snd' hr); have hd := snd' (snd' hr)
    have hwlen : ComputableInSpace (fun s : (ℕ × (ℕ × ℕ)) × (List Bool × β) => s.2.1.length)
        encP encNat Bs :=
      dyck_log_in_step (dyck_bits_len_logSpace.comp (ComputableInLogSpace.snd encR encIn))
        ⟨2, fun s => by
          have h1 := encNat_len_le_log2 s.2.1.length
          have h2 : s.2.1.length ≤ (encIn s.2).length := by simp [encIn]; omega
          have h3 := log2_le_of_le h2; omega⟩
    have hbit : ComputableInSpace (fun s : (ℕ × (ℕ × ℕ)) × (List Bool × β) =>
        s.2.1[s.1.2.1]? == some true) encP encBool Bs :=
      dyck_log_in_step (bitsGetElem?_eq_true_logSpace.comp (ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst encBits encB).comp (ComputableInLogSpace.snd encR encIn))
        ((ComputableInLogSpace.fst encNat encNat).comp
          ((ComputableInLogSpace.snd encNat (encPair encNat encNat)).comp
            (ComputableInLogSpace.fst encR encIn)))))
        ⟨1, fun s => by rw [encBool_len_eq_one]; omega⟩
    have hstop : ComputableInSpace (fun s : (ℕ × (ℕ × ℕ)) × (List Bool × β) =>
        decide (s.1.1 = 0 ∨ s.1.2.2 = 0 ∨ s.2.1.length ≤ s.1.2.1)) encP encBool Bs :=
      (dyck_boolOr (budget_natIsZero hfuel)
        (dyck_boolOr (budget_natIsZero hd) (dyck_natLe hwlen hj))).of_enc_eq
        fun s => congrArg encBool (by simp)
    have hnext := budget_optionSome (budget_prod (budget_natPred hfuel)
      (budget_prod (budget_natSucc hj) (budget_ite hbit (budget_natSucc hd) (budget_natPred hd))))
    exact (budget_ite hstop (budget_const none) hnext).of_enc_eq fun s =>
      congrArg (encOption encR) (by
        dsimp only [step]
        by_cases h : s.1.1 = 0 ∨ s.1.2.2 = 0 ∨ s.2.1.length ≤ s.1.2.1
        · simp [h]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte])
  let fEnd (x : List Bool × β) : ℕ × (ℕ × ℕ) := dyckMatchCloseEndGo x.1 x.1.length (p x + 1) 1
  let Inv (x : List Bool × β) (m : ℕ) (r : ℕ × (ℕ × ℕ)) : Prop :=
    m = r.1 ∧ r.1 ≤ x.1.length ∧ r.2.1 + r.1 ≤ p x + 1 + x.1.length ∧
    r.2.2 + r.1 ≤ 1 + x.1.length ∧ dyckMatchCloseEndGo x.1 r.1 r.2.1 r.2.2 = fEnd x
  let Bound (x : List Bool × β) : ℕ := (16 * c_p + 32) * (S x + Nat.log2 (encIn x).length + 1)
  have hloop := ComputableInSpace.loopWith_of_invariant (f := fEnd) Inv hinit hstep
    (fun x => ⟨x.1.length, rfl, le_rfl, by dsimp only [init]; omega, by dsimp only [init]; omega,
      rfl⟩)
    (fun x m r r' ⟨hm, h1, h2, h3, h4⟩ hst => by
      dsimp only [step] at hst
      by_cases hstop : r.1 = 0 ∨ r.2.2 = 0 ∨ x.1.length ≤ r.2.1
      · simp [hstop] at hst
      · simp only [hstop, ↓reduceIte, Option.some.injEq] at hst; subst hst
        obtain ⟨f1, hf1⟩ : ∃ f1, r.1 = f1 + 1 := ⟨r.1 - 1, by omega⟩
        refine ⟨f1, by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; split_ifs <;> omega, ?_⟩
        dsimp only; rw [← h4, hf1]
        simp only [dyckMatchCloseEndGo, Nat.add_sub_cancel,
          show ¬ (r.2.2 = 0 ∨ x.1.length ≤ r.2.1) by omega, ↓reduceIte])
    (fun x m r ⟨_, _, _, _, h4⟩ hst => by
      dsimp only [step] at hst
      by_cases hstop : r.1 = 0 ∨ r.2.2 = 0 ∨ x.1.length ≤ r.2.1
      · rcases r with ⟨rf, rj, rd⟩
        dsimp only at h4 hstop ⊢
        rw [← h4]
        cases rf with
        | zero => rfl
        | succ f1 =>
          simp only [dyckMatchCloseEndGo, show rd = 0 ∨ x.1.length ≤ rj by omega, ↓reduceIte]
      · simp [hstop] at hst)
    (B := Bound)
    (fun x m r ⟨_, h1, h2, h3, _⟩ => by
      have hw_le : Nat.log2 x.1.length ≤ Nat.log2 (encIn x).length :=
        log2_le_of_le (by simp [encIn]; omega)
      have hL1 : (encNat r.1).length ≤ Nat.log2 (encIn x).length + 1 :=
        (encNat_len_le_log2 r.1).trans (by have := log2_le_of_le h1; omega)
      have hL3 : (encNat r.2.2).length ≤ Nat.log2 (encIn x).length + 2 := by
        have hlt : 1 + x.1.length < 2 ^ (Nat.log2 x.1.length + 2) := by
          have := Nat.lt_log2_self (n := x.1.length); rw [pow_succ, mul_two]; omega
        have : (encNat r.2.2).length ≤ Nat.log2 x.1.length + 2 := by
          rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; omega
        omega
      have hL2 : (encNat r.2.1).length ≤ Nat.log2 (encIn x).length + c_p * (S x + 1) + 3 :=
        (encNat_len_mono (by omega)).trans ((encNat_len_add_le (p x) x.1.length).trans
          (by have := hlen_p x; omega))
      dsimp only [encR, Bound]; simp only [length_encPair]; nlinarith)
  refine ((budget_natPred (fst' (snd' hloop))).of_enc_eq fun x => congrArg encNat ?_).weaken
    (.of_le_linear (16 * c_p + 40) (16 * c_p + 40) fun x => by dsimp only [Bound]; nlinarith)
  dsimp only [dyckMatchClose_eq, fEnd]
  exact congrArg (· - 1) (dyckMatchCloseEndGo_eq x.1 x.1.length (p x + 1) 1).symm

/-- `dyckParent` at any space-computable index `p x` runs in space `O(S x + log |enc x|)`. -/
public theorem computableInSpace_dyckParent_of {β : Type} {encB : β ↪ List Bool}
    {p : List Bool × β → ℕ} {S : List Bool × β → ℕ}
    (hp : ComputableInSpace p (encPair encBits encB) encNat S) :
    ComputableInSpace (fun x : List Bool × β => dyckParent x.1 (p x))
      (encPair encBits encB) encNat
      (fun x => S x + Nat.log2 (encPair encBits encB x).length) := by
  let encIn := encPair encBits encB
  let encR := encPair encBool (encPair encNat encNat)
  let encP := encPair encR encIn
  have ⟨_, c_p, _, hlen_p⟩ := hp
  let init : List Bool × β → Bool × (ℕ × ℕ) := fun x => (decide (p x = 0), (p x - 1, 0))
  let step : (Bool × (ℕ × ℕ)) × (List Bool × β) → Option (Bool × (ℕ × ℕ)) := fun s =>
    if s.1.1 then none
    else if s.2.1[s.1.2.1]? == some true then
      if s.1.2.2 = 0 then some (true, (s.1.2.1, 0))
      else if s.1.2.1 = 0 then some (true, (0, s.1.2.2 - 1))
      else some (false, (s.1.2.1 - 1, s.1.2.2 - 1))
    else
      if s.1.2.1 = 0 then some (true, (0, s.1.2.2 + 1))
      else some (false, (s.1.2.1 - 1, s.1.2.2 + 1))
  have hpW : ComputableInSpace p encIn encNat (fun x => S x + Nat.log2 (encIn x).length) :=
    hp.weaken (.of_le_linear 1 0 fun _ => by omega)
  have hinit : ComputableInSpace init encIn encR (fun x => S x + Nat.log2 (encIn x).length) :=
    budget_prod (budget_natIsZero hpW) (budget_prod (budget_natPred hpW) (budget_const 0))
  have hstep : ComputableInSpace step encP (encOption encR)
      (fun s => (encR s.1).length + Nat.log2 (encIn s.2).length) := by
    let Bs (s : (Bool × (ℕ × ℕ)) × (List Bool × β)) : ℕ :=
      (encR s.1).length + Nat.log2 (encIn s.2).length
    have hr : ComputableInSpace (fun s : (Bool × (ℕ × ℕ)) × (List Bool × β) => s.1) encP encR Bs :=
      dyck_log_in_step (ComputableInLogSpace.fst encR encIn) ⟨1, fun s => by omega⟩
    have hdone := fst' hr; have hj := fst' (snd' hr); have hd := snd' (snd' hr)
    have hj' := budget_natPred hj
    have hbit : ComputableInSpace (fun s : (Bool × (ℕ × ℕ)) × (List Bool × β) =>
        s.2.1[s.1.2.1]? == some true) encP encBool Bs :=
      dyck_log_in_step (bitsGetElem?_eq_true_logSpace.comp (ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst encBits encB).comp (ComputableInLogSpace.snd encR encIn))
        ((ComputableInLogSpace.fst encNat encNat).comp
          ((ComputableInLogSpace.snd encBool (encPair encNat encNat)).comp
            (ComputableInLogSpace.fst encR encIn)))))
        ⟨1, fun s => by rw [encBool_len_eq_one]; omega⟩
    have htrue := budget_ite (budget_natIsZero hd)
      (budget_optionSome (budget_prod (budget_const (encB := encBool) true)
        (budget_prod hj (budget_const 0))))
      (budget_ite (budget_natIsZero hj)
        (budget_optionSome (budget_prod (budget_const (encB := encBool) true)
          (budget_prod (budget_const 0) (budget_natPred hd))))
        (budget_optionSome (budget_prod (budget_const (encB := encBool) false)
          (budget_prod hj' (budget_natPred hd)))))
    have hfalse := budget_ite (budget_natIsZero hj)
      (budget_optionSome (budget_prod (budget_const (encB := encBool) true)
        (budget_prod (budget_const 0) (budget_natSucc hd))))
      (budget_optionSome (budget_prod (budget_const (encB := encBool) false)
        (budget_prod hj' (budget_natSucc hd))))
    exact (budget_ite hdone (budget_const none) (budget_ite hbit htrue hfalse)).of_enc_eq fun s =>
      congrArg (encOption encR) (by
        dsimp only [step]
        cases h1 : s.1.1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hb : (s.2.1[s.1.2.1]? == some true) = true
          · simp only [hb, ↓reduceIte]
            by_cases hd0 : s.1.2.2 = 0
            · simp [hd0]
            · simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases hj0 : s.1.2.1 = 0 <;> simp [hj0]
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            by_cases hj0 : s.1.2.1 = 0 <;> simp [hj0]
        · rfl)
  let fEnd (x : List Bool × β) : Bool × (ℕ × ℕ) :=
    dyckParentEndGo x.1 (decide (p x = 0)) (p x - 1) 0
  let Inv (x : List Bool × β) (m : ℕ) (r : Bool × (ℕ × ℕ)) : Prop :=
    m = 2 * r.2.1 + (if r.1 then 0 else 1) ∧ r.2.1 ≤ p x ∧ r.2.2 ≤ p x + 1 ∧
    (r.1 = false → r.2.2 + r.2.1 ≤ p x) ∧
    dyckParentEndGo x.1 r.1 r.2.1 r.2.2 = fEnd x
  let Bound (x : List Bool × β) : ℕ := (16 * c_p + 32) * (S x + Nat.log2 (encIn x).length + 1)
  have hloop := ComputableInSpace.loopWith_of_invariant (f := fEnd) Inv hinit hstep
    (fun x => by
      refine ⟨2 * (p x - 1) + (if decide (p x = 0) then 0 else 1), rfl, ?_, ?_, ?_, rfl⟩
      · dsimp only [init]; omega
      · dsimp only [init]; omega
      · intro _; dsimp only [init]; omega)
    (fun x m r r' ⟨hm, h1, h2, hinvF, h4⟩ hst => by
      dsimp only [step] at hst
      cases hr1 : r.1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte] at hst
        have hsum : r.2.2 + r.2.1 ≤ p x := hinvF hr1
        by_cases hb : (x.1[r.2.1]? == some true) = true
        · simp only [hb, ↓reduceIte] at hst
          by_cases hd0 : r.2.2 = 0
          · simp only [hd0, ↓reduceIte, Option.some.injEq] at hst; subst hst
            refine ⟨2 * r.2.1, by simp [hm, hr1], rfl, h1, by dsimp only; omega, by simp, ?_⟩
            dsimp only; rw [← h4, hr1]; rw [dyckParentEndGo]
            conv_rhs => rw [dyckParentEndGo]
            simp only [hb, hd0, ↓reduceIte]
          · by_cases hj0 : r.2.1 = 0
            · simp only [hd0, hj0, ↓reduceIte, Option.some.injEq] at hst; subst hst
              refine ⟨0, by simp [hm, hr1, hj0], rfl, by dsimp only; omega,
                by dsimp only; omega, by simp, ?_⟩
              dsimp only; rw [← h4, hr1]; rw [dyckParentEndGo]
              conv_rhs => rw [dyckParentEndGo]
              simp only [hb, ↓reduceIte]; simp only [hd0, hj0, ↓reduceIte]
            · simp only [hd0, hj0, ↓reduceIte, Option.some.injEq] at hst; subst hst
              refine ⟨2 * (r.2.1 - 1) + 1, by simp [hm, hr1]; omega, rfl,
                by dsimp only; omega, by dsimp only; omega, fun _ => by dsimp only; omega, ?_⟩
              dsimp only; rw [← h4, hr1]
              conv_rhs => rw [dyckParentEndGo]
              simp only [hb, ↓reduceIte]; simp only [hd0, hj0, ↓reduceIte]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hst
          by_cases hj0 : r.2.1 = 0
          · simp only [hj0, ↓reduceIte, Option.some.injEq] at hst; subst hst
            refine ⟨0, by simp [hm, hr1, hj0], rfl, by dsimp only; omega,
              by dsimp only; omega, by simp, ?_⟩
            dsimp only; rw [← h4, hr1]; rw [dyckParentEndGo]
            conv_rhs => rw [dyckParentEndGo]
            simp only [hb, Bool.false_eq_true, ↓reduceIte]; simp only [hj0, ↓reduceIte]
          · simp only [hj0, ↓reduceIte, Option.some.injEq] at hst; subst hst
            refine ⟨2 * (r.2.1 - 1) + 1, by simp [hm, hr1]; omega, rfl,
              by dsimp only; omega, by dsimp only; omega, fun _ => by dsimp only; omega, ?_⟩
            dsimp only; rw [← h4, hr1]
            conv_rhs => rw [dyckParentEndGo]
            simp only [hb, Bool.false_eq_true, ↓reduceIte]; simp only [hj0, ↓reduceIte]
      · simp [hr1] at hst)
    (fun x m r ⟨_, _, _, _, h4⟩ hst => by
      dsimp only [step] at hst
      rcases r with ⟨rb, rj, rd⟩
      dsimp only at h4 hst ⊢
      cases rb
      · simp only [Bool.false_eq_true, ↓reduceIte] at hst
        split_ifs at hst
      · rw [← h4, dyckParentEndGo])
    (B := Bound)
    (fun x m r ⟨_, h1, h2, _, _⟩ => by
      have hp_le := hlen_p x
      have hL1 : (encNat r.2.1).length ≤ c_p * (S x + 1) := (encNat_len_mono h1).trans hp_le
      have hL2 : (encNat r.2.2).length ≤ c_p * (S x + 1) + 3 := by
        have ha : (encNat (p x + 1 + 0)).length ≤ Nat.log2 0 + (encNat (p x)).length + 3 :=
          encNat_len_add_le (p x) 0
        have hm : (encNat r.2.2).length ≤ (encNat (p x + 1 + 0)).length :=
          encNat_len_mono (by omega)
        simp only [Nat.log2_zero] at ha; omega
      dsimp only [encR, Bound]; simp only [length_encPair, encBool_len_eq_one]; nlinarith)
  refine ((fst' (snd' hloop)).of_enc_eq fun x => congrArg encNat ?_).weaken
    (.of_le_linear (16 * c_p + 40) (16 * c_p + 40) fun x => by dsimp only [Bound]; nlinarith)
  dsimp only [dyckParent_eq, fEnd]
  cases hpv : p x with
  | zero =>
    simp only [↓reduceIte, decide_true]
    rw [dyckParentEndGo]
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, ↓reduceIte,
      Nat.add_sub_cancel]
    exact (dyckParentEndGo_eq x.1 j 0).symm

/-- Child-counting scan `dyckCountChildrenAux x.1 (lim x) x.1.length (u x + 1) 1 0` for any
space-computable `lim, u` runs in space `O(S x + log |enc x|)`. -/
public theorem computableInSpace_dyckCountChildren_of {β : Type} {encB : β ↪ List Bool}
    {lim u : List Bool × β → ℕ} {S : List Bool × β → ℕ}
    (hlim : ComputableInSpace lim (encPair encBits encB) encNat S)
    (hu : ComputableInSpace u (encPair encBits encB) encNat S) :
    ComputableInSpace
      (fun x : List Bool × β => dyckCountChildrenAux x.1 (lim x) x.1.length (u x + 1) 1 0)
      (encPair encBits encB) encNat
      (fun x => S x + Nat.log2 (encPair encBits encB x).length) := by
  let encIn := encPair encBits encB
  let encR := encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))
  let encP := encPair encR encIn
  have ⟨_, c_l, _, hlen_l⟩ := hlim
  have ⟨_, c_u, _, hlen_u⟩ := hu
  let init : List Bool × β → ℕ × (ℕ × (ℕ × (ℕ × ℕ))) :=
    fun x => (lim x, (x.1.length, (u x + 1, (1, 0))))
  let step : (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) × (List Bool × β) →
      Option (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) := fun s =>
    let limv := s.1.1; let fuel := s.1.2.1; let j := s.1.2.2.1
    let d := s.1.2.2.2.1; let cnt := s.1.2.2.2.2; let w := s.2.1
    if fuel = 0 ∨ d = 0 ∨ limv ≤ j ∨ w.length ≤ j then none
    else if w[j]? == some true then
      some (limv, (fuel - 1, (j + 1, (d + 1, if d = 1 then cnt + 1 else cnt))))
    else some (limv, (fuel - 1, (j + 1, (d - 1, cnt))))
  have hinit : ComputableInSpace init encIn encR (fun x => S x + Nat.log2 (encIn x).length) :=
    budget_prod (hlim.weaken (.of_le_linear 1 0 fun _ => by omega))
      (budget_prod
        (dyck_bits_len_inSpace_gen.weaken (.of_le_linear 1 0 fun _ => by dsimp only [encIn]; omega))
        (budget_prod (budget_natSucc (hu.weaken (.of_le_linear 1 0 fun _ => by omega)))
          (budget_prod (budget_const 1) (budget_const 0))))
  have hstep : ComputableInSpace step encP (encOption encR)
      (fun s => (encR s.1).length + Nat.log2 (encIn s.2).length) := by
    let Bs (s : (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) × (List Bool × β)) : ℕ :=
      (encR s.1).length + Nat.log2 (encIn s.2).length
    have hr : ComputableInSpace (fun s : (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) × (List Bool × β) => s.1)
        encP encR Bs :=
      dyck_log_in_step (ComputableInLogSpace.fst encR encIn) ⟨1, fun s => by omega⟩
    have hlimv := fst' hr; have hfuel := fst' (snd' hr); have hj := fst' (snd' (snd' hr))
    have hd := fst' (snd' (snd' (snd' hr))); have hcnt := snd' (snd' (snd' (snd' hr)))
    have hwlen : ComputableInSpace (fun s : (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) × (List Bool × β) =>
        s.2.1.length) encP encNat Bs :=
      dyck_log_in_step (dyck_bits_len_logSpace.comp (ComputableInLogSpace.snd encR encIn))
        ⟨2, fun s => by
          have h1 := encNat_len_le_log2 s.2.1.length
          have h2 : s.2.1.length ≤ (encIn s.2).length := by simp [encIn]; omega
          have h3 := log2_le_of_le h2; omega⟩
    have hbit : ComputableInSpace (fun s : (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) × (List Bool × β) =>
        s.2.1[s.1.2.2.1]? == some true) encP encBool Bs :=
      dyck_log_in_step (bitsGetElem?_eq_true_logSpace.comp (ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst encBits encB).comp (ComputableInLogSpace.snd encR encIn))
        ((ComputableInLogSpace.fst encNat (encPair encNat encNat)).comp
          ((ComputableInLogSpace.snd encNat _).comp
            ((ComputableInLogSpace.snd encNat _).comp (ComputableInLogSpace.fst encR encIn))))))
        ⟨1, fun s => by rw [encBool_len_eq_one]; omega⟩
    have hstop : ComputableInSpace (fun s : (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) × (List Bool × β) =>
        decide (s.1.2.1 = 0 ∨ s.1.2.2.2.1 = 0 ∨ s.1.1 ≤ s.1.2.2.1 ∨ s.2.1.length ≤ s.1.2.2.1))
        encP encBool Bs :=
      (dyck_boolOr (budget_natIsZero hfuel) (dyck_boolOr (budget_natIsZero hd)
        (dyck_boolOr (dyck_natLe hlimv hj) (dyck_natLe hwlen hj)))).of_enc_eq
        fun s => congrArg encBool (by simp)
    have hcnt' := budget_ite (budget_natEq hd (budget_const 1)) (budget_natSucc hcnt) hcnt
    have htr := budget_optionSome (budget_prod hlimv (budget_prod (budget_natPred hfuel)
      (budget_prod (budget_natSucc hj) (budget_prod (budget_natSucc hd) hcnt'))))
    have hfa := budget_optionSome (budget_prod hlimv (budget_prod (budget_natPred hfuel)
      (budget_prod (budget_natSucc hj) (budget_prod (budget_natPred hd) hcnt))))
    exact (budget_ite hstop (budget_const none) (budget_ite hbit htr hfa)).of_enc_eq fun s =>
      congrArg (encOption encR) (by
        dsimp only [step]
        by_cases h : s.1.2.1 = 0 ∨ s.1.2.2.2.1 = 0 ∨ s.1.1 ≤ s.1.2.2.1 ∨ s.2.1.length ≤ s.1.2.2.1
        · simp [h]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hb : (s.2.1[s.1.2.2.1]? == some true) = true
          · simp only [hb, ↓reduceIte]; by_cases hd1 : s.1.2.2.2.1 = 1 <;> simp [hd1]
          · simp [hb])
  let fEnd (x : List Bool × β) : ℕ × (ℕ × (ℕ × (ℕ × ℕ))) :=
    dyckCountChildrenEndGo x.1 (lim x) x.1.length (u x + 1) 1 0
  let Inv (x : List Bool × β) (m : ℕ) (r : ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) : Prop :=
    m = r.2.1 ∧ r.1 = lim x ∧ r.2.1 ≤ x.1.length ∧
    r.2.2.1 + r.2.1 ≤ u x + 1 + x.1.length ∧
    r.2.2.2.1 + r.2.1 ≤ 1 + x.1.length ∧
    r.2.2.2.2 + r.2.1 ≤ x.1.length ∧
    dyckCountChildrenEndGo x.1 (lim x) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 = fEnd x
  let C := 32 * (c_l + c_u + 2)
  let Bound (x : List Bool × β) : ℕ := C * (S x + Nat.log2 (encIn x).length + 1)
  have hloop := ComputableInSpace.loopWith_of_invariant (f := fEnd) Inv hinit hstep
    (fun x => ⟨x.1.length, rfl, rfl, le_rfl, by dsimp only [init]; omega,
      by dsimp only [init]; omega, by dsimp only [init]; omega, rfl⟩)
    (fun x m r r' ⟨hm, hlimv, h1, h2, h3, h3c, h4⟩ hst => by
      dsimp only [step] at hst; rw [hlimv] at hst
      by_cases hstop : r.2.1 = 0 ∨ r.2.2.2.1 = 0 ∨ lim x ≤ r.2.2.1 ∨ x.1.length ≤ r.2.2.1
      · simp [hstop] at hst
      · simp only [hstop, ↓reduceIte] at hst
        obtain ⟨f1, hf1⟩ : ∃ f1, r.2.1 = f1 + 1 := ⟨r.2.1 - 1, by omega⟩
        by_cases hb : (x.1[r.2.2.1]? == some true) = true
        · simp only [hb, ↓reduceIte, Option.some.injEq] at hst; subst hst
          refine ⟨f1, by omega, by dsimp only; omega, rfl, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega,
            by dsimp only; split_ifs <;> omega, ?_⟩
          dsimp only; rw [← h4, hf1]
          simp only [dyckCountChildrenEndGo, Nat.add_sub_cancel,
            show ¬ (r.2.2.2.1 = 0 ∨ lim x ≤ r.2.2.1 ∨
              x.1.length ≤ r.2.2.1) by omega, hb, ↓reduceIte]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst; subst hst
          refine ⟨f1, by omega, by dsimp only; omega, rfl, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩
          dsimp only; rw [← h4, hf1]
          simp only [dyckCountChildrenEndGo, Nat.add_sub_cancel,
            show ¬ (r.2.2.2.1 = 0 ∨ lim x ≤ r.2.2.1 ∨ x.1.length ≤ r.2.2.1) by omega, hb,
            Bool.false_eq_true, ↓reduceIte])
    (fun x m r ⟨_, hlimv, _, _, _, _, h4⟩ hst => by
      dsimp only [step] at hst; rw [hlimv] at hst
      by_cases hstop : r.2.1 = 0 ∨ r.2.2.2.1 = 0 ∨ lim x ≤ r.2.2.1 ∨ x.1.length ≤ r.2.2.1
      · rcases r with ⟨rl, rf, rj, rd, rc⟩
        dsimp only at hlimv h4 hstop ⊢
        subst hlimv
        rw [← h4]
        cases rf with
        | zero => rfl
        | succ f1 =>
          simp only [dyckCountChildrenEndGo,
            show rd = 0 ∨ lim x ≤ rj ∨ x.1.length ≤ rj by omega, ↓reduceIte]
      · simp only [hstop, ↓reduceIte] at hst
        split_ifs at hst)
    (B := Bound)
    (fun x m r ⟨_, hlimv, h1, h2, h3, h3c, _⟩ => by
      have hw_le : Nat.log2 x.1.length ≤ Nat.log2 (encIn x).length :=
        log2_le_of_le (by simp [encIn]; omega)
      have hL0 : (encNat r.1).length ≤ c_l * (S x + 1) := by rw [hlimv]; exact hlen_l x
      have hL1 : (encNat r.2.1).length ≤ Nat.log2 (encIn x).length + 1 :=
        (encNat_len_le_log2 r.2.1).trans (by have := log2_le_of_le h1; omega)
      have hL4 : (encNat r.2.2.2.2).length ≤ Nat.log2 (encIn x).length + 1 :=
        (encNat_len_le_log2 r.2.2.2.2).trans
          (by have := log2_le_of_le (by omega : r.2.2.2.2 ≤ x.1.length); omega)
      have hL3 : (encNat r.2.2.2.1).length ≤ Nat.log2 (encIn x).length + 2 := by
        have hlt : 1 + x.1.length < 2 ^ (Nat.log2 x.1.length + 2) := by
          have := Nat.lt_log2_self (n := x.1.length); rw [pow_succ, mul_two]; omega
        have : (encNat r.2.2.2.1).length ≤ Nat.log2 x.1.length + 2 := by
          rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; omega
        omega
      have hL2 : (encNat r.2.2.1).length ≤ Nat.log2 (encIn x).length + c_u * (S x + 1) + 3 :=
        (encNat_len_mono (by omega)).trans ((encNat_len_add_le (u x) x.1.length).trans
          (by have := hlen_u x; omega))
      dsimp only [encR, Bound, C]; simp only [length_encPair]; nlinarith)
  refine ((snd' (snd' (snd' (snd' hloop)))).of_enc_eq fun x => congrArg encNat ?_).weaken
    (.of_le_linear (C + 10) (C + 10) fun x => by dsimp only [Bound, C]; nlinarith)
  exact (dyckCountChildrenEndGo_eq x.1 (lim x) x.1.length (u x + 1) 1 0).symm

/-- `dyckDegree` at any space-computable index `u x` runs in space `O(S x + log |enc x|)`. -/
public theorem computableInSpace_dyckDegree_of {β : Type} {encB : β ↪ List Bool}
    {u : List Bool × β → ℕ} {S : List Bool × β → ℕ}
    (hu : ComputableInSpace u (encPair encBits encB) encNat S) :
    ComputableInSpace (fun x : List Bool × β => dyckDegree x.1 (u x))
      (encPair encBits encB) encNat
      (fun x => S x + Nat.log2 (encPair encBits encB x).length) := by
  let S' (x : List Bool × β) : ℕ := S x + Nat.log2 (encPair encBits encB x).length
  have h1 : ComputableInSpace (fun x : List Bool × β => x.1.length) (encPair encBits encB) encNat
      S' := dyck_bits_len_inSpace_gen.weaken (.of_le_linear 1 0 fun _ => by dsimp only [S']; omega)
  have h2 : ComputableInSpace u (encPair encBits encB) encNat S' :=
    hu.weaken (.of_le_linear 1 0 fun _ => by dsimp only [S']; omega)
  exact (computableInSpace_dyckCountChildren_of h1 h2).weaken
    (.of_le_linear 2 0 fun _ => by dsimp only [S']; omega)

/-- `dyckChildIdx` at any space-computable index `v x` runs in space `O(S x + log |enc x|)`. -/
public theorem computableInSpace_dyckChildIdx_of {β : Type} {encB : β ↪ List Bool}
    {v : List Bool × β → ℕ} {S : List Bool × β → ℕ}
    (hv : ComputableInSpace v (encPair encBits encB) encNat S) :
    ComputableInSpace (fun x : List Bool × β => dyckChildIdx x.1 (v x))
      (encPair encBits encB) encNat
      (fun x => S x + Nat.log2 (encPair encBits encB x).length) :=
  (computableInSpace_dyckCountChildren_of
    (hv.weaken (.of_le_linear 1 0 fun _ => by omega))
    (computableInSpace_dyckParent_of hv)).weaken (.of_le_linear 2 0 fun _ => by omega)

/-- `dyckIsProperAnc` at any space-computable indices `u x, v x` runs in space
`O(S x + log |enc x|)`. -/
public theorem computableInSpace_dyckIsProperAnc_of {β : Type} {encB : β ↪ List Bool}
    {u v : List Bool × β → ℕ} {S : List Bool × β → ℕ}
    (hu : ComputableInSpace u (encPair encBits encB) encNat S)
    (hv : ComputableInSpace v (encPair encBits encB) encNat S) :
    ComputableInSpace (fun x : List Bool × β => dyckIsProperAnc x.1 (u x) (v x))
      (encPair encBits encB) encBool
      (fun x => S x + Nat.log2 (encPair encBits encB x).length) := by
  let S' (x : List Bool × β) : ℕ := S x + Nat.log2 (encPair encBits encB x).length
  have hu' : ComputableInSpace u (encPair encBits encB) encNat S' :=
    hu.weaken (.of_le_linear 1 0 fun _ => by dsimp only [S']; omega)
  have hv' : ComputableInSpace v (encPair encBits encB) encNat S' :=
    hv.weaken (.of_le_linear 1 0 fun _ => by dsimp only [S']; omega)
  have hm : ComputableInSpace (fun x : List Bool × β => dyckMatchClose x.1 (u x))
      (encPair encBits encB) encNat S' := computableInSpace_dyckMatchClose_of hu
  have h1 := budget_natLt hu' hv'
  have h2 := budget_natLt hv' hm
  exact (dyck_boolAnd h1 h2).of_enc_eq fun x => congrArg encBool (by
    by_cases ha : u x < v x <;> by_cases hb : v x < dyckMatchClose x.1 (u x) <;>
      simp [dyckIsProperAnc_eq, ha, hb])

end

end Papers.arxiv_2208_12543
