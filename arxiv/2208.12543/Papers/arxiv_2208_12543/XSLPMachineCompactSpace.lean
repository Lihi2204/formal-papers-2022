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

public import Papers.arxiv_2208_12543.XSLPMachineCompact
public import Papers.arxiv_2208_12543.XSLPMachineDyckSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# `ComputableInSpace` Certificates for Compact `AROSM` Primitives

This module provides polymorphic `ComputableInSpace` certificates in space `O(S + log |encIn|)`
for all compact configuration primitives defined in `XSLPMachineCompact`:
* `computableInSpace_cfgTBase`
* `computableInSpace_cfgCount`
* `computableInSpace_compactInitCfg`
* `computableInSpace_compactStateKind`
* `computableInSpace_compactStep`
* `computableInSpace_compactFinalIndex`
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

private theorem compact_encNat_len_le_log2 (x : ℕ) : (encNat x).length ≤ Nat.log2 x + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_log2_self

private theorem compact_log2_le_of_le {x y : ℕ} (h : x ≤ y) : Nat.log2 x ≤ Nat.log2 y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact Nat.le_of_lt_succ ((Nat.log2_lt hx.ne').mpr (lt_of_le_of_lt h Nat.lt_log2_self))

private theorem compact_encNat_len_le_self (x : ℕ) : (encNat x).length ≤ x := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self

private theorem compact_encNat_len_mono {x y : ℕ} (h : x ≤ y) :
    (encNat x).length ≤ (encNat y).length := by
  have hlt := Nat.lt_size_self y
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  rw [encNat_apply, Nat.size_eq_bits_len]; omega

private theorem compact_three_pow_size_le (m : ℕ) : (encNat (3 ^ m)).length ≤ 2 * m + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  have h1 : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
  have h2 : 4 ^ m = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h3 : 2 ^ (2 * m) < 2 ^ (2 * m + 1) := by
    rw [pow_succ]; have := Nat.two_pow_pos (2 * m); omega
  omega

private theorem compact_natPow3_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs e : α → ℕ}
    (he : ComputableInSpace e encIn encNat Bs) (hle : ∃ c, ∀ x, e x ≤ c * (Bs x + 1)) :
    ComputableInSpace (fun x => 3 ^ e x) encIn encNat Bs := by
  obtain ⟨c, hc⟩ := hle
  refine budget_natPow_variable (budget_const 3) he
    (.of_le_linear (3 * c + 4) (3 * c + 4) fun x => ?_)
  have h1 : (encNat 3).length = 2 := by decide
  have h2 : (encNat (e x)).length ≤ e x := compact_encNat_len_le_self (e x)
  have h3 := hc x
  rw [h1]; nlinarith

private theorem compact_of_finite_nat {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (N : ℕ) (g : Fin N → ℕ) {f : α → ℕ}
    (hf : ComputableInSpace f encIn encNat Bs) :
    ComputableInSpace (fun x => if h : f x < N then g ⟨f x, h⟩ else 0) encIn encNat Bs := by
  let gFin : Fin (N + 1) → ℕ := fun i => if h : i.1 < N then g ⟨i.1, h⟩ else 0
  let encF : Fin (N + 1) ↪ List Bool :=
    ⟨fun i => encNat i.1, fun i j h => Fin.ext (encNat.injective h)⟩
  have hfin : ComputableInSpace gFin encF encNat (fun i => (encF i).length) :=
    (ComputableInSpace.of_finite (encIn := encF) (encB := encNat) gFin).weaken
      (.of_le_linear 1 0 fun _ => by omega)
  have hclamp : ComputableInSpace (fun x => (⟨min (f x) N, by omega⟩ : Fin (N + 1)))
      encIn encF Bs := by
    have hlt := budget_natLt hf (budget_const N)
    exact (budget_ite hlt hf (budget_const N)).of_enc_eq fun x => congrArg encNat (by
      by_cases h : f x < N <;> simp [h, le_of_lt, le_of_not_gt])
  exact (budget_comp_linear hfin hclamp).of_enc_eq fun x => congrArg encNat (by
    dsimp only [gFin]
    by_cases h : f x < N
    · simp [h, Nat.min_eq_left (le_of_lt h)]
    · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)])

private theorem compact_boolAnd {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  budget_comp_linear
    ((ComputableInSpace.of_finite (encIn := encPair encBool encBool) (encB := encBool)
      (fun q : Bool × Bool => q.1 && q.2)).weaken (.of_le_linear 1 0 fun _ => by omega))
    (budget_prod ha hb)

private theorem compact_boolOr {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x || b x) encIn encBool Bs :=
  budget_comp_linear
    ((ComputableInSpace.of_finite (encIn := encPair encBool encBool) (encB := encBool)
      (fun q : Bool × Bool => q.1 || q.2)).weaken (.of_le_linear 1 0 fun _ => by omega))
    (budget_prod ha hb)

private theorem compact_log2_pair_len_le (rLen inLen : ℕ) :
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

private theorem compact_log_in_step {R I β : Type} {encR : R ↪ List Bool} {encI : I ↪ List Bool}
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
    rw [hlen_p]; have := compact_log2_pair_len_le (encR s.1).length (encI s.2).length; omega
  have hle : ct * (Nat.log2 (encPair encR encI s).length + 1) ≤
      (4 * ct) * ((encR s.1).length + Nat.log2 (encI s.2).length + 1) := by
    calc ct * (Nat.log2 (encPair encR encI s).length + 1)
        ≤ ct * (4 * ((encR s.1).length + Nat.log2 (encI s.2).length + 1)) :=
          Nat.mul_le_mul_left ct hlog_p
      _ = (4 * ct) * ((encR s.1).length + Nat.log2 (encI s.2).length + 1) := by ring
  exact hle.trans (Nat.mul_le_mul_right _ (le_max_left _ _))

public section

/-- Length of a log-space bitstring projection `inp x` is computable in space `Bs` whenever
`(inp x).length ≤ (encIn x).length` and `Nat.log2 (encIn x).length ≤ Bs x`. -/
public theorem computableInSpace_bitsLen_of_logSpace {α : Type} {encIn : α ↪ List Bool}
    {inp : α → List Bool} {Bs : α → ℕ}
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun x => (inp x).length) encIn encNat Bs := by
  have hlog_ls : ComputableInLogSpace (fun x => (inp x).length) encIn encNat :=
    ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.bitsLength.comp hinp)
  obtain ⟨t, c, htm⟩ := hlog_ls
  refine ⟨t, max c 2, htm.mono (fun _ => le_rfl) fun x => ?_, fun x => ?_⟩
  · have h1 := hlog x; have h2 : c ≤ max c 2 := le_max_left _ _; nlinarith
  · have h1 := compact_encNat_len_le_log2 (inp x).length
    have h2 := compact_log2_le_of_le (hinp_len x)
    have h3 := hlog x; have h4 : 2 ≤ max c 2 := le_max_right _ _; nlinarith

/-- Random bit access `(inp x)[p x]? == some b` on any `ComputableInLogSpace` bitstring projection
`inp` at any space-computable index `p x` runs in space `O(Bs x + log |encIn x|)`. -/
public theorem computableInSpace_bitsGetElem?_eq_of_logSpace {α : Type} {encIn : α ↪ List Bool}
    {inp : α → List Bool} {p Bs : α → ℕ} (b : Bool)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hp : ComputableInSpace p encIn encNat Bs) :
    ComputableInSpace (fun x : α => (inp x)[p x]? == some b) encIn encBool
      (fun x => Bs x + Nat.log2 (encIn x).length) := by
  let encR := encPair encBool (encPair encNat encBool)
  let encP := encPair encR encIn
  have ⟨_, c_p, _, hlen_p⟩ := hp
  have hbl : ∀ x : Bool, (encBool x).length = 1 := fun x => by cases x <;> rfl
  let init : α → Bool × (ℕ × Bool) := fun x => (false, (p x, false))
  let step : (Bool × (ℕ × Bool)) × α → Option (Bool × (ℕ × Bool)) := fun s =>
    if s.1.1 then none else some (true, (s.1.2.1, (inp s.2)[s.1.2.1]? == some b))
  have hinit : ComputableInSpace init encIn encR
      (fun x => Bs x + Nat.log2 (encIn x).length) :=
    budget_prod (budget_const false)
      (budget_prod (hp.weaken (.of_le_linear 1 0 fun _ => by omega)) (budget_const false))
  have hstep : ComputableInSpace step encP (encOption encR)
      (fun s => (encR s.1).length + Nat.log2 (encIn s.2).length) := by
    let Bstep (s : (Bool × (ℕ × Bool)) × α) : ℕ :=
      (encR s.1).length + Nat.log2 (encIn s.2).length
    have hr : ComputableInSpace (fun s : (Bool × (ℕ × Bool)) × α => s.1) encP encR Bstep :=
      compact_log_in_step (ComputableInLogSpace.fst encR encIn) ⟨1, fun _ => by omega⟩
    have hbit_log : ComputableInLogSpace (fun q : List Bool × ℕ => q.1[q.2]? == some b)
        (encPair encBits encNat) encBool :=
      (ComputableInLogSpace.of_finite (encIn := encOption encBool) (encMid := encBool)
        (fun o => o == some b)).comp computableInLogSpace_bitsGetElem?
    have hbit : ComputableInSpace (fun s : (Bool × (ℕ × Bool)) × α =>
        (inp s.2)[s.1.2.1]? == some b) encP encBool Bstep :=
      compact_log_in_step (hbit_log.comp (ComputableInLogSpace.pair
        (hinp.comp (ComputableInLogSpace.snd encR encIn))
        ((ComputableInLogSpace.fst encNat encBool).comp
          ((ComputableInLogSpace.snd encBool (encPair encNat encBool)).comp
            (ComputableInLogSpace.fst encR encIn)))))
        ⟨1, fun s => by rw [hbl]; omega⟩
    have hnext := budget_optionSome (budget_prod (budget_const (encB := encBool) true)
      (budget_prod (fst' (snd' hr)) hbit))
    exact (budget_ite (fst' hr) (budget_const none) hnext).of_enc_eq fun _ => rfl
  let fEnd (x : α) : Bool × (ℕ × Bool) := (true, (p x, (inp x)[p x]? == some b))
  let Inv (x : α) (m : ℕ) (r : Bool × (ℕ × Bool)) : Prop :=
    (m = 1 ∧ r = (false, (p x, false))) ∨ (m = 0 ∧ r = fEnd x)
  let Bound (x : α) : ℕ := (4 * c_p + 16) * (Bs x + Nat.log2 (encIn x).length + 1)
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
      have hr_le : (encR r).length ≤ 4 * c_p * (Bs x + 1) + 10 := by
        rcases hinv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          simp only [encR, fEnd, length_encPair, hbl] <;> nlinarith
      dsimp only [Bound]; nlinarith)
  exact (snd' (snd' hloop)).weaken (.of_le_linear (4 * c_p + 20) (4 * c_p + 20) fun x => by
    dsimp only [Bound]; nlinarith)

/-- `cfgTBase (S x)` is computable in space `Bs` whenever `S x ≤ c * (Bs x + 1)`. -/
public theorem computableInSpace_cfgTBase {α : Type} {encIn : α ↪ List Bool} {Bs S : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hSle : ∃ c, ∀ x, S x ≤ c * (Bs x + 1)) :
    ComputableInSpace (fun x => cfgTBase (S x)) encIn encNat Bs := by
  obtain ⟨c, hc⟩ := hSle
  have hW : ComputableInSpace (fun x => cfgW (S x)) encIn encNat Bs :=
    budget_natAdd (budget_natMul (budget_const 2) hS) (budget_const 1)
  have hP3 : ComputableInSpace (fun x => cfgP3 (S x)) encIn encNat Bs :=
    compact_natPow3_inSpace hW ⟨2 * c + 1, fun x => by have := hc x; nlinarith⟩
  exact budget_natMul hW hP3

/-- `cfgCount Q k (inp x).length (S x)` is computable in space `Bs`. -/
public theorem computableInSpace_cfgCount {α : Type} {encIn : α ↪ List Bool} {inp : α → List Bool}
    {Bs S : α → ℕ} (Q k : ℕ)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hSle : ∃ c, ∀ x, S x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun x => cfgCount Q k (inp x).length (S x)) encIn encNat Bs := by
  have hlen := computableInSpace_bitsLen_of_logSpace hinp hinp_len hlog
  have hB := computableInSpace_cfgTBase hS hSle
  exact budget_natMul
    (budget_natMul (budget_const (Q + 1)) (budget_natAdd hlen (budget_const 2)))
    (budget_natPow hB k)

/-- `compactInitCfg M (inp x).length (S x)` is computable in space `Bs`. -/
public theorem computableInSpace_compactInitCfg {k : ℕ} {State α : Type} [Fintype State]
    {encIn : α ↪ List Bool} {inp : α → List Bool} {Bs S : α → ℕ}
    (M : AROSM k State)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hSle : ∃ c, ∀ x, S x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun x => compactInitCfg M (inp x).length (S x)) encIn encNat Bs := by
  have hlen := computableInSpace_bitsLen_of_logSpace hinp hinp_len hlog
  have hB := computableInSpace_cfgTBase hS hSle
  have hpack : ∀ m : ℕ, ComputableInSpace (fun x =>
      packTapesAux (cfgTBase (S x)) m (fun _ => S x)) encIn encNat Bs := by
    intro m; induction m with
    | zero => exact budget_const 0
    | succ m ih => exact budget_natAdd ih (budget_natMul hS (budget_natPow hB m))
  exact budget_natAdd (budget_const ((Fintype.equivFin State M.q₀).1 + 1))
    (budget_natMul (budget_const (Fintype.card State + 1))
      (budget_natAdd (budget_const 1)
        (budget_natMul (budget_natAdd hlen (budget_const 2)) (hpack k))))

/-- `compactStateKind M (c x)` is computable in space `Bs`. -/
public theorem computableInSpace_compactStateKind {k : ℕ} {State α : Type} [Fintype State]
    {encIn : α ↪ List Bool} {Bs c : α → ℕ} (M : AROSM k State)
    (hc : ComputableInSpace c encIn encNat Bs) :
    ComputableInSpace (fun x => compactStateKind M (c x)) encIn encNat Bs := by
  let g : Fin (Fintype.card State + 1) → ℕ := fun i =>
    if h : 0 < i.1 ∧ i.1 ≤ Fintype.card State then
      match M.kind ((Fintype.equivFin State).symm ⟨i.1 - 1, by omega⟩) with
      | .det => 1 | .exist => 2 | .univ => 3
    else 0
  have hst := budget_natMod hc (budget_const (Fintype.card State + 1))
  exact (compact_of_finite_nat (Fintype.card State + 1) g hst).of_enc_eq fun x =>
    congrArg encNat (by
      have hlt : c x % (Fintype.card State + 1) < Fintype.card State + 1 :=
        Nat.mod_lt _ (Nat.succ_pos _)
      simp only [compactStateKind_eq]
      simp only [hlt, ↓reduceDIte, g]
      rfl)

/-- `compactStep M (inp x) (S x) (c x) (b x)` is computable in space `Bs` whenever
`S x ≤ c_s * (Bs x + 1)` and `Nat.log2 |encIn x| ≤ Bs x`. -/
public theorem computableInSpace_compactStep {k : ℕ} {State α : Type} [Fintype State]
    {encIn : α ↪ List Bool} {inp : α → List Bool} {Bs S c : α → ℕ} {b : α → Bool}
    (M : AROSM k State)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hc : ComputableInSpace c encIn encNat Bs)
    (hb : ComputableInSpace b encIn encBool Bs)
    (hSle : ∃ c_s, ∀ x, S x ≤ c_s * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun x => compactStep M (inp x) (S x) (c x) (b x))
      encIn (encOption (encPair encNat encNat)) Bs := by
  let Q := Fintype.card State
  let eS := Fintype.equivFin State
  obtain ⟨c_s, hc_s⟩ := hSle
  have hlen := computableInSpace_bitsLen_of_logSpace hinp hinp_len hlog
  have hW : ComputableInSpace (fun x => cfgW (S x)) encIn encNat Bs :=
    budget_natAdd (budget_natMul (budget_const 2) hS) (budget_const 1)
  have hB := computableInSpace_cfgTBase hS ⟨c_s, hc_s⟩
  have hst := budget_natMod hc (budget_const (Q + 1))
  have hr1 := budget_natDiv hc (budget_const (Q + 1))
  have hnp2 := budget_natAdd hlen (budget_const 2)
  have hip := budget_natMod hr1 hnp2
  have htp := budget_natDiv hr1 hnp2
  have hinSym : ComputableInSpace (fun x =>
      let ip := (c x / (Q + 1)) % ((inp x).length + 2)
      if ip = 0 ∨ ip = (inp x).length + 1 then 0
      else if (inp x)[ip - 1]? == some false then 1
      else if (inp x)[ip - 1]? == some true then 2 else 0) encIn encNat Bs := by
    have hidx := budget_natPred hip
    have hf0 : ComputableInSpace
        (fun x => (inp x)[(c x / (Q + 1)) % ((inp x).length + 2) - 1]? == some false)
        encIn encBool Bs :=
      (computableInSpace_bitsGetElem?_eq_of_logSpace false hinp hidx).weaken
        (.of_le_linear 2 0 fun x => by have := hlog x; omega)
    have ht0 : ComputableInSpace
        (fun x => (inp x)[(c x / (Q + 1)) % ((inp x).length + 2) - 1]? == some true)
        encIn encBool Bs :=
      (computableInSpace_bitsGetElem?_eq_of_logSpace true hinp hidx).weaken
        (.of_le_linear 2 0 fun x => by have := hlog x; omega)
    have hbd := compact_boolOr (budget_natIsZero hip)
      (budget_natEq hip (budget_natSucc hlen))
    exact (budget_ite hbd (budget_const 0)
      (budget_ite hf0 (budget_const 1)
        (budget_ite ht0 (budget_const 2) (budget_const 0)))).of_enc_eq fun x => congrArg encNat (by
      simp only [Bool.or_eq_true, decide_eq_true_eq])
  have htc_of (i : ℕ) : ComputableInSpace (fun x =>
      ((c x / (Q + 1)) / ((inp x).length + 2) / (cfgTBase (S x)) ^ i) % cfgTBase (S x))
      encIn encNat Bs :=
    budget_natMod (budget_natDiv htp (budget_natPow hB i)) hB
  have hhp_of (i : ℕ) := budget_natMod (htc_of i) hW
  have hcont_of (i : ℕ) := budget_natDiv (htc_of i) hW
  have h3hp_of (i : ℕ) : ComputableInSpace (fun x =>
      3 ^ (((c x / (Q + 1)) / ((inp x).length + 2) / (cfgTBase (S x)) ^ i) % cfgTBase (S x) %
        cfgW (S x))) encIn encNat Bs :=
    compact_natPow3_inSpace (hhp_of i) ⟨2 * c_s + 1, fun x => by
      simp only [cfgW_eq]
      have h1 := Nat.mod_lt (((c x / (Q + 1)) / ((inp x).length + 2) / (cfgTBase (S x)) ^ i) %
        cfgTBase (S x)) (show 0 < 2 * S x + 1 by omega)
      have h2 := hc_s x; nlinarith⟩
  have hws : ∀ m : ℕ, ComputableInSpace (fun x =>
      encodeCells m (fun i =>
        let tc := ((c x / (Q + 1)) / ((inp x).length + 2) / (cfgTBase (S x)) ^ i) % cfgTBase (S x)
        symDecode (base3Get (tc / cfgW (S x)) (tc % cfgW (S x))))) encIn encNat Bs := by
    intro m; induction m with
    | zero => exact budget_const 0
    | succ m ih =>
      have hdig := budget_natMod (budget_natDiv (hcont_of m) (h3hp_of m)) (budget_const 3)
      have hsym : ComputableInSpace (fun x =>
          symCode (symDecode (base3Get
            (((c x / (Q + 1)) / ((inp x).length + 2) / (cfgTBase (S x)) ^ m) % cfgTBase (S x) /
              cfgW (S x))
            (((c x / (Q + 1)) / ((inp x).length + 2) / (cfgTBase (S x)) ^ m) % cfgTBase (S x) %
              cfgW (S x))))) encIn encNat Bs :=
        hdig.of_enc_eq fun x => congrArg encNat (by
          rw [symCode_symDecode (by simp only [base3Get_eq]; exact Nat.mod_lt _ (by norm_num))];
            rfl)
      exact budget_natAdd ih (budget_natMul hsym (budget_const (3 ^ m)))
  have hbNat : ComputableInSpace (fun x => if b x then 1 else 0) encIn encNat Bs :=
    budget_ite hb (budget_const 1) (budget_const 0)
  let keyOf : α → ℕ := fun x =>
    let st := c x % (Q + 1)
    let ip := (c x / (Q + 1)) % ((inp x).length + 2)
    let inS := if ip = 0 ∨ ip = (inp x).length + 1 then 0
      else if (inp x)[ip - 1]? == some false then 1
      else if (inp x)[ip - 1]? == some true then 2 else 0
    let ws := encodeCells k (fun i =>
      let tc := ((c x / (Q + 1)) / ((inp x).length + 2) / (cfgTBase (S x)) ^ i) % cfgTBase (S x)
      symDecode (base3Get (tc / cfgW (S x)) (tc % cfgW (S x))))
    mkTrKey Q st (b x) inS ws
  have hkey : ComputableInSpace keyOf encIn encNat Bs :=
    budget_natAdd hst (budget_natMul (budget_const (Q + 1))
      (budget_natAdd hbNat (budget_natMul (budget_const 2)
        (budget_natAdd hinSym (budget_natMul (budget_const 3) (hws k))))))
  let NKey := trKeyCount Q k
  have hhasAct : ComputableInSpace (fun x =>
      decide (keyOf x < NKey ∧
        (if h : keyOf x < NKey then (actionOfKey M ⟨keyOf x, h⟩).isSome else false)))
      encIn encBool Bs := by
    let g : Fin NKey → ℕ := fun r => if (actionOfKey M r).isSome then 1 else 0
    exact (budget_natEq (compact_of_finite_nat NKey g hkey) (budget_const 1)).of_enc_eq fun x =>
      congrArg encBool (by
        by_cases h : keyOf x < NKey
        · simp only [h, ↓reduceDIte, g, true_and]
          cases (actionOfKey M ⟨keyOf x, h⟩).isSome <;> simp
        · simp [h])
  have hst' := compact_of_finite_nat NKey (fun r =>
    match actionOfKey M r with
    | none => 0
    | some act => match act.state with | none => 0 | some q => (eS q).1 + 1) hkey
  have hpush := compact_of_finite_nat NKey (fun r =>
    match actionOfKey M r with | none => 0 | some act => symCode act.output) hkey
  have hinMv := compact_of_finite_nat NKey (fun r =>
    match actionOfKey M r with | none => 1 | some act => signCode act.inputTape) hkey
  have hip' := budget_ite (budget_natIsZero hinMv) (budget_natPred hip)
    (budget_ite (budget_natEq hinMv (budget_const 1)) hip
      (budget_ite (budget_natLt hip (budget_natSucc hlen)) (budget_natSucc hip)
        (budget_natSucc hlen)))
  have hwrite (i : Fin k) := compact_of_finite_nat NKey (fun r =>
    match actionOfKey M r with | none => 0 | some act => writeCode (act.workTapes i).1) hkey
  have hmove (i : Fin k) := compact_of_finite_nat NKey (fun r =>
    match actionOfKey M r with | none => 1 | some act => signCode (act.workTapes i).2) hkey
  have hok_i (i : Fin k) := budget_ite (budget_natIsZero (hmove i))
    (budget_natLt (budget_const 0) (hhp_of i.1))
    (budget_ite (budget_natEq (hmove i) (budget_const 1)) (budget_const (encB := encBool) true)
      (budget_natLt (hhp_of i.1) (budget_natMul (budget_const 2) hS)))
  have hinB_aux : ∀ (l : List (Fin k)), ComputableInSpace (fun x => l.all fun i =>
        let tc := ((c x / (Q + 1)) / ((inp x).length + 2) / (cfgTBase (S x)) ^ i.1) % cfgTBase (S x)
        let hp := tc % cfgW (S x)
        let mv : ℕ := if h : keyOf x < NKey then
          match actionOfKey M ⟨keyOf x,
            h⟩ with | none => 1 | some act => signCode (act.workTapes i).2
          else 0
        if mv = 0 then decide (0 < hp)
        else if mv = 1 then true
        else decide (hp < 2 * S x)) encIn encBool Bs := by
    intro l; induction l with
    | nil => exact budget_const (encB := encBool) true
    | cons a as ih =>
      exact (compact_boolAnd (hok_i a) ih).of_enc_eq fun x => congrArg encBool (by
        simp only [List.all_cons, decide_eq_true_eq])
  have hinB := hinB_aux (List.finRange k)
  have htc'_i (i : Fin k) : ComputableInSpace (fun x =>
      let tc := ((c x / (Q + 1)) / ((inp x).length + 2) / (cfgTBase (S x)) ^ i.1) % cfgTBase (S x)
      let hp := tc % cfgW (S x)
      let cont := tc / cfgW (S x)
      let wc : ℕ := if h : keyOf x < NKey then
        match actionOfKey M ⟨keyOf x,
          h⟩ with | none => 0 | some act => writeCode (act.workTapes i).1
        else 0
      let mv : ℕ := if h : keyOf x < NKey then
        match actionOfKey M ⟨keyOf x, h⟩ with | none => 1 | some act => signCode (act.workTapes i).2
        else 0
      let cont' := if wc = 0 then cont else base3Update cont hp (wc - 1)
      let hp' := if mv = 0 then hp - 1 else if mv = 1 then hp else hp + 1
      hp' + cfgW (S x) * cont') encIn encNat Bs := by
    have h3p := h3hp_of i.1
    have h3p3 := budget_natMul (budget_const 3) h3p
    have hupd := budget_natAdd
      (budget_natAdd
        (budget_natMul (budget_natDiv (hcont_of i.1) h3p3) h3p3)
        (budget_natMul (budget_natPred (hwrite i)) h3p))
      (budget_natMod (hcont_of i.1) h3p)
    have hcont' := budget_ite (budget_natIsZero (hwrite i)) (hcont_of i.1) hupd
    have hhp' := budget_ite (budget_natIsZero (hmove i)) (budget_natPred (hhp_of i.1))
      (budget_ite (budget_natEq (hmove i) (budget_const 1)) (hhp_of i.1)
        (budget_natSucc (hhp_of i.1)))
    exact (budget_natAdd hhp' (budget_natMul hW hcont')).of_enc_eq fun x => congrArg encNat (by
      simp only [decide_eq_true_eq]; rfl)
  have hpack' : ∀ (m : ℕ) (hm : m ≤ k), ComputableInSpace (fun x =>
      packTapesAux (cfgTBase (S x)) m fun j : Fin m =>
        let i : Fin k := ⟨j.1, by omega⟩
        let tc := ((c x / (Q + 1)) / ((inp x).length + 2) / (cfgTBase (S x)) ^ i.1) % cfgTBase (S x)
        let hp := tc % cfgW (S x)
        let cont := tc / cfgW (S x)
        let wc : ℕ := if h : keyOf x < NKey then
          match actionOfKey M ⟨keyOf x,
            h⟩ with | none => 0 | some act => writeCode (act.workTapes i).1
          else 0
        let mv : ℕ := if h : keyOf x < NKey then
          match actionOfKey M ⟨keyOf x,
            h⟩ with | none => 1 | some act => signCode (act.workTapes i).2
          else 0
        let cont' := if wc = 0 then cont else base3Update cont hp (wc - 1)
        let hp' := if mv = 0 then hp - 1 else if mv = 1 then hp else hp + 1
        hp' + cfgW (S x) * cont') encIn encNat Bs := by
    intro m; induction m with
    | zero => intro _; exact budget_const 0
    | succ m ih =>
      intro hm
      exact budget_natAdd (ih (by omega)) (budget_natMul (htc'_i ⟨m,
        by omega⟩) (budget_natPow hB m))
  have hc' := budget_natAdd hst' (budget_natMul (budget_const (Q + 1))
    (budget_natAdd hip' (budget_natMul hnp2 (hpack' k le_rfl))))
  have hres := budget_ite (compact_boolAnd hhasAct hinB)
    (budget_optionSome (budget_prod hc' hpush))
    (budget_const (encB := encOption (encPair encNat encNat)) none)
  exact hres.of_enc_eq fun x => congrArg (encOption (encPair encNat encNat)) (by
    have hrhs : compactStep M (inp x) (S x) (c x) (b x) =
        if hkey : keyOf x < NKey then
          match actionOfKey M ⟨keyOf x, hkey⟩ with
          | none => none
          | some act =>
            let st' : ℕ := match act.state with | none => 0 | some q => (eS q).1 + 1
            let ip := (c x / (Q + 1)) % ((inp x).length + 2)
            let ip' : ℕ :=
              match signCode act.inputTape with
              | 0 => ip - 1
              | 1 => ip
              | _ => if ip < (inp x).length + 1 then ip + 1 else (inp x).length + 1
            let inBounds : Bool :=
              (List.finRange k).all fun i =>
                let tc := ((c x / (Q + 1)) / ((inp x).length + 2) / cfgTBase (S x) ^ i.1) %
                  cfgTBase (S x)
                let hp := tc % cfgW (S x)
                match signCode (act.workTapes i).2 with
                | 0 => decide (0 < hp)
                | 1 => true
                | _ => decide (hp < 2 * S x)
            if inBounds then
              let tp' := packTapesAux (cfgTBase (S x)) k fun j : Fin k =>
                let tc := ((c x / (Q + 1)) / ((inp x).length + 2) / cfgTBase (S x) ^ j.1) %
                  cfgTBase (S x)
                let hp := tc % cfgW (S x)
                let cont := tc / cfgW (S x)
                let wc := writeCode (act.workTapes j).1
                let cont' := if wc = 0 then cont else base3Update cont hp (wc - 1)
                let hp' :=
                  match signCode (act.workTapes j).2 with
                  | 0 => hp - 1
                  | 1 => hp
                  | _ => hp + 1
                hp' + cfgW (S x) * cont'
              some (st' + (Q + 1) * (ip' + ((inp x).length + 2) * tp'), symCode act.output)
            else none
        else none := rfl
    rw [hrhs]
    by_cases hlt : keyOf x < NKey
    · simp only [hlt, ↓reduceDIte, true_and]
      cases hact : actionOfKey M ⟨keyOf x, hlt⟩ with
      | none => simp only [Option.isSome_none, Bool.false_eq_true, decide_false, Bool.false_and,
          ↓reduceIte]
      | some act =>
        simp only [Option.isSome_some, decide_true, Bool.true_and]
        have hinB_eq : ((List.finRange k).all fun i =>
            let tc := ((c x / (Q + 1)) / ((inp x).length + 2) / cfgTBase (S x) ^ i.1) %
              cfgTBase (S x)
            let hp := tc % cfgW (S x)
            if signCode (act.workTapes i).2 = 0 then decide (0 < hp)
            else if signCode (act.workTapes i).2 = 1 then true
            else decide (hp < 2 * S x)) =
            ((List.finRange k).all fun i =>
              let tc := ((c x / (Q + 1)) / ((inp x).length + 2) / cfgTBase (S x) ^ i.1) %
                cfgTBase (S x)
              let hp := tc % cfgW (S x)
              match signCode (act.workTapes i).2 with
              | 0 => decide (0 < hp) | 1 => true | _ => decide (hp < 2 * S x)) := by
          congr 1; funext i; cases (act.workTapes i).2 <;> rfl
        rw [hinB_eq]
        cases hin : ((List.finRange k).all fun i =>
            let tc := ((c x / (Q + 1)) / ((inp x).length + 2) / cfgTBase (S x) ^ i.1) %
              cfgTBase (S x)
            let hp := tc % cfgW (S x)
            match signCode (act.workTapes i).2 with
            | 0 => decide (0 < hp) | 1 => true | _ => decide (hp < 2 * S x))
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
          refine congrArg some (Prod.ext ?_ rfl)
          refine congrArg (fun z => _ + (Q + 1) * z) (congrArg₂ (· + ·) ?_ ?_)
          · exact ((fun (d : SignType) (ip n : ℕ) =>
              show (if decide (signCode d = 0) = true then ip - 1
                else if decide (signCode d = 1) = true then ip
                else if decide (ip < n + 1) = true then ip + 1 else n + 1) =
                (match signCode d with
                | 0 => ip - 1
                | 1 => ip
                | _ => if ip < n + 1 then ip + 1 else n + 1)
              by cases d with
                 | zero => rw [signCode_zero]; simp
                 | neg => rw [signCode_neg]; simp
                 | pos => rw [signCode_pos]; simp) act.inputTape _ _).symm
          · refine congrArg (((inp x).length + 2) * ·)
              (congrArg (packTapesAux (cfgTBase (S x)) k) (funext fun j => ?_))
            refine congrArg (· + _) (((fun (d : SignType) (hp : ℕ) =>
              show (if signCode d = 0 then hp - 1 else if signCode d = 1 then hp else hp + 1) =
                (match signCode d with
                | 0 => hp - 1
                | 1 => hp
                | _ => hp + 1)
              by cases d with
                 | zero => rw [signCode_zero]; simp
                 | neg => rw [signCode_neg]; simp
                 | pos => rw [signCode_pos]; simp) (act.workTapes j).2 _).symm)
    · simp only [hlt, ↓reduceDIte, false_and, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte])

/-- `compactFinalIndex Q (inp x).length (S x) (c x)` is computable in space `Bs`. -/
public theorem computableInSpace_compactFinalIndex {α : Type} {encIn : α ↪ List Bool}
    {inp : α → List Bool} {Bs S c : α → ℕ} (Q : ℕ)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hc : ComputableInSpace c encIn encNat Bs)
    (hSle : ∃ c_s, ∀ x, S x ≤ c_s * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun x => compactFinalIndex Q (inp x).length (S x) (c x))
      encIn encNat Bs := by
  let encR := encPair encNat (encPair encNat (encPair encNat encBool))
  obtain ⟨c_s, hc_s⟩ := hSle
  have hlen := computableInSpace_bitsLen_of_logSpace hinp hinp_len hlog
  have hW : ComputableInSpace (fun x => cfgW (S x)) encIn encNat Bs :=
    budget_natAdd (budget_natMul (budget_const 2) hS) (budget_const 1)
  have hB := computableInSpace_cfgTBase hS ⟨c_s, hc_s⟩
  have htp := budget_natDiv (budget_natDiv hc (budget_const (Q + 1)))
    (budget_natAdd hlen (budget_const 2))
  have hcont0 := budget_natDiv (budget_natMod htp hB) hW
  have h3S := compact_natPow3_inSpace hS ⟨c_s, hc_s⟩
  have hinit : ComputableInSpace (fun x =>
      (let tp := (c x / (Q + 1)) / ((inp x).length + 2)
       ((tp % cfgTBase (S x)) / cfgW (S x)) / 3 ^ S x, (1, (0, false)))) encIn encR Bs :=
    budget_prod (budget_natDiv hcont0 h3S)
      (budget_prod (budget_const 1) (budget_prod (budget_const 0)
        (budget_const (encB := encBool) false)))
  have hstep : ComputableInSpace finalIdxStep encR encR (fun r => (encR r).length) := by
    have hr := budget_id (enc := encR) (.refl _)
    have hrem := fst' hr; have hpow := fst' (snd' hr)
    have hidx := fst' (snd' (snd' hr)); have hdone := snd' (snd' (snd' hr))
    have hmod3 := budget_natMod hrem (budget_const 3)
    have hstop := compact_boolOr hdone (budget_natIsZero hmod3)
    have hidx' := budget_ite (budget_natEq hmod3 (budget_const 2))
      (budget_natAdd hidx hpow) hidx
    exact (budget_ite hstop
      (budget_prod hrem (budget_prod hpow (budget_prod hidx (budget_const (encB := encBool) true))))
      (budget_prod (budget_natDiv hrem (budget_const 3))
        (budget_prod (budget_natMul (budget_const 2) hpow)
          (budget_prod hidx' (budget_const (encB := encBool) false))))).of_enc_eq fun s =>
      congrArg encR (by
        dsimp only [finalIdxStep_eq]
        cases h1 : s.2.2.2 <;> by_cases h2 : s.1 % 3 = 0 <;> simp [h2])
  have hinv : ∀ (x : α) (m : ℕ),
      let r := finalIdxStep^[m] ((((c x / (Q + 1)) / ((inp x).length + 2)) % cfgTBase (S x) /
        cfgW (S x)) / 3 ^ S x, (1, (0, false)))
      r.1 < cfgP3 (S x) ∧ r.2.1 ≤ 2 ^ m ∧ r.2.2.1 < 2 ^ m := by
    intro x m
    induction m with
    | zero =>
      simp only [Function.iterate_zero_apply]
      have h1 : ((c x / (Q + 1)) / ((inp x).length + 2)) % cfgTBase (S x) < cfgTBase (S x) :=
        Nat.mod_lt _ (cfgTBase_pos (S x))
      have h2 : ((c x / (Q + 1)) / ((inp x).length + 2)) % cfgTBase (S x) / cfgW (S x) <
          cfgP3 (S x) := by
        rw [Nat.div_lt_iff_lt_mul (by simp only [cfgW_eq]; omega)]
        simpa [cfgTBase_eq, mul_comm] using h1
      exact ⟨(Nat.div_le_self _ _).trans_lt h2, le_rfl, Nat.one_pos⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2, h3⟩ := ih
      set r := finalIdxStep^[m] _
      dsimp only [finalIdxStep_eq]
      by_cases hst : (r.2.2.2 || (r.1 % 3 == 0)) = true
      · simp only [hst, ↓reduceIte]
        have hp : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact ⟨h1, h2.trans hp, h3.trans_le hp⟩
      · simp only [hst, Bool.false_eq_true, ↓reduceIte]
        have hpow_eq : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
        refine ⟨(Nat.div_le_self _ _).trans_lt h1, by rw [hpow_eq]; omega, ?_⟩
        split_ifs <;> (rw [hpow_eq]; omega)
  have hiter := budget_iterate (budget_natSucc hS) hinit hstep
    (B := fun x => (32 * c_s + 40) * (Bs x + 1))
    (fun x m hm => by
      obtain ⟨h1, h2, h3⟩ := hinv x m
      set r := finalIdxStep^[m] ((((c x / (Q + 1)) / ((inp x).length + 2)) % cfgTBase (S x) /
        cfgW (S x)) / 3 ^ S x, (1, (0, false)))
      have hP3 : (encNat (cfgP3 (S x))).length ≤ 4 * S x + 3 := by
        simp only [cfgP3_eq]; exact (compact_three_pow_size_le (2 * S x + 1)).trans (by omega)
      have hL1 : (encNat r.1).length ≤ 4 * S x + 3 :=
        (compact_encNat_len_mono (le_of_lt h1)).trans hP3
      have hL2 : (encNat r.2.1).length ≤ S x + 2 := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
        have hpow : 2 ^ m ≤ 2 ^ (S x + 1) := Nat.pow_le_pow_right (by norm_num) hm
        have hlt : 2 ^ (S x + 1) < 2 ^ (S x + 2) :=
          Nat.pow_lt_pow_right (by norm_num) (by omega)
        exact lt_of_le_of_lt (h2.trans hpow) hlt
      have hL3 : (encNat r.2.2.1).length ≤ S x + 2 := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
        have hpow : 2 ^ m ≤ 2 ^ (S x + 1) := Nat.pow_le_pow_right (by norm_num) hm
        have hlt : 2 ^ (S x + 1) < 2 ^ (S x + 2) :=
          Nat.pow_lt_pow_right (by norm_num) (by omega)
        exact lt_of_lt_of_le h3 (hpow.trans (le_of_lt hlt))
      have hbl : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
      have hS_bd := hc_s x
      change (encR r).length ≤ _
      dsimp only [encR]; simp only [length_encPair, hbl]; nlinarith)
    (.of_le_linear (32 * c_s + 40) (32 * c_s + 40) fun x => by nlinarith)
  exact fst' (snd' (snd' hiter))

end

end Papers.arxiv_2208_12543
