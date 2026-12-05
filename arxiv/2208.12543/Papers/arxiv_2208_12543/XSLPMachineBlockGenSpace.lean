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

public import Papers.arxiv_2208_12543.XSLPMachineBlockGen
public import Papers.arxiv_2208_12543.XSLPMachineCompactSpace
public import Papers.arxiv_2208_12543.XSLPMachineBlock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `ComputableInSpace` Certificates for Universal/Existential Block Primitives

This module provides polymorphic `ComputableInSpace` certificates in space
`O(S + B + L + log |encIn|)` for block-generation primitives defined in `XSLPMachineBlockGen.lean`:
* `encDomTuple` and its constructors/projections
* `computableInSpace_pushLen`, `computableInSpace_pushAppend`, `computableInSpace_pushBit`
* `computableInSpace_domCount`, `computableInSpace_packDom`, `computableInSpace_unpackDom`
* `computableInSpace_univBranchLeaf`, `computableInSpace_univScanRun`,
  `computableInSpace_univBlockLeafCount`, `computableInSpace_univBlockIthBranch`
* `computableInSpace_guidedEntry`, `computableInSpace_existBranchCheck`,
  `computableInSpace_relE`, `computableInSpace_relF`
* Claim `cl:generate-block` (`cl_generate_block`, `arXiv:2208.12543` lines 598–604), together with
  shared `encNat` length bounds (`bg_encNat_len_mono`, `bg_encNat_len_le_of_lt_two_pow`,
  `bg_encNat_len_le_self`).
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-! ### Part 1: Auxiliary Encoding-Length and Iteration Combinators -/

public theorem bg_encBool_len (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl

public theorem bg_encNat_len_mono {x y : ℕ} (h : x ≤ y) :
    (encNat x).length ≤ (encNat y).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size h

public theorem bg_encNat_len_le_of_lt_two_pow {x m : ℕ} (h : x < 2 ^ m) :
    (encNat x).length ≤ m := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact h

private theorem bg_encNat_len_le_log2 (x : ℕ) : (encNat x).length ≤ Nat.log2 x + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_log2_self

public theorem bg_encNat_len_le_self (x : ℕ) : (encNat x).length ≤ x := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self

public theorem bg_log2_le_encNat_len (x : ℕ) : Nat.log2 x ≤ (encNat x).length := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have hlt : x < 2 ^ (encNat x).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self x
    have hlog : Nat.log2 x < (encNat x).length := (Nat.log2_lt hx.ne').mpr hlt
    omega

public theorem bg_encNat_add_len_le (x y : ℕ) :
    (encNat (x + y)).length ≤ (encNat x).length + (encNat y).length + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  have hx : x < 2 ^ (encNat x).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self x
  have hy : y < 2 ^ (encNat y).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self y
  have h1 : 2 ^ (encNat x).length ≤ 2 ^ ((encNat x).length + (encNat y).length) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  have h2 : 2 ^ (encNat y).length ≤ 2 ^ ((encNat x).length + (encNat y).length) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
  rw [pow_succ]; omega

public theorem bg_encNat_mul_len_le (x y : ℕ) :
    (encNat (x * y)).length ≤ (encNat x).length + (encNat y).length := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le, pow_add]
  have hx : x < 2 ^ (encNat x).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self x
  have hy : y < 2 ^ (encNat y).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self y
  exact Nat.mul_lt_mul_of_lt_of_lt hx hy

public theorem bg_log2_pair_len_le (rLen inLen : ℕ) :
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

public theorem bg_boolAnd {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  budget_comp_linear
    ((ComputableInSpace.of_finite (encIn := encPair encBool encBool) (encB := encBool)
      (fun q : Bool × Bool => q.1 && q.2)).weaken (.of_le_linear 1 0 fun _ => by omega))
    (budget_prod ha hb)

public theorem bg_boolOr {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x || b x) encIn encBool Bs :=
  budget_comp_linear
    ((ComputableInSpace.of_finite (encIn := encPair encBool encBool) (encB := encBool)
      (fun q : Bool × Bool => q.1 || q.2)).weaken (.of_le_linear 1 0 fun _ => by omega))
    (budget_prod ha hb)

public theorem bg_boolNot {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) :
    ComputableInSpace (fun x => !a x) encIn encBool Bs :=
  budget_comp_linear
    ((ComputableInSpace.of_finite (encIn := encBool) (encB := encBool)
      (fun b : Bool => !b)).weaken (.of_le_linear 1 0 fun _ => by omega)) ha

public theorem bg_natLe {α : Type} {encIn : α ↪ List Bool} {Bs a b : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => decide (a x ≤ b x)) encIn encBool Bs :=
  (bg_boolNot (budget_natLt hb ha)).of_enc_eq fun x => congrArg encBool (by
    by_cases h : a x ≤ b x <;> simp [h, not_lt.mpr, Nat.lt_of_not_ge])

public theorem bg_natNe {α : Type} {encIn : α ↪ List Bool} {Bs a b : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => decide (a x ≠ b x)) encIn encBool Bs :=
  (bg_boolNot (budget_natEq ha hb)).of_enc_eq fun x => congrArg encBool (by
    by_cases h : a x = b x <;> simp [h])

public theorem bg_optionMatch {α β γ : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {Bs : α → ℕ} {o : α → Option β} {fNone gSome : α → γ} (_dβ : β)
    (ho : ComputableInSpace o encIn (encOption encB) Bs)
    (hNone : ComputableInSpace fNone encIn encC Bs)
    (hSome : ComputableInSpace gSome encIn encC Bs) :
    ComputableInSpace (fun x => if (o x).isSome then gSome x else fNone x)
      encIn encC Bs :=
  budget_ite (budget_optionIsSome ho) hSome hNone

public theorem bg_optionGetD {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {Bs : α → ℕ} {o : α → Option β} (dβ : β)
    (ho : ComputableInSpace o encIn (encOption encB) Bs) :
    ComputableInSpace (fun x => (o x).getD dβ) encIn encB Bs :=
  budget_optionGetD dβ ho

private theorem bg_base3Update_lt {cont hp d W : ℕ} (hc : cont < 3 ^ W) (hhp : hp < W)
    (hd : d < 3) : base3Update cont hp d < 3 ^ W := by
  simp only [base3Update_eq]
  have hpow_pos : 0 < 3 ^ hp := Nat.pow_pos (by norm_num)
  have h3_pos : 0 < 3 * 3 ^ hp := by positivity
  have hdiv_pow : 3 ^ W = (3 ^ (W - 1 - hp)) * (3 * 3 ^ hp) := by
    have hsum : W = (W - 1 - hp) + (hp + 1) := by omega
    conv_lhs => rw [hsum, pow_add, pow_succ, mul_comm (3 ^ hp) 3]
  have hq_lt : cont / (3 * 3 ^ hp) < 3 ^ (W - 1 - hp) := by
    rw [Nat.div_lt_iff_lt_mul h3_pos]; rwa [← hdiv_pow]
  have hmod_lt : cont % 3 ^ hp < 3 ^ hp := Nat.mod_lt _ hpow_pos
  have hle : (cont / (3 * 3 ^ hp) + 1) * (3 * 3 ^ hp) ≤ 3 ^ W := by
    rw [hdiv_pow]; exact Nat.mul_le_mul_right _ hq_lt
  nlinarith

private theorem dite_eq_some_iff {P : Prop} [Decidable P] {β : Type} {f : P → Option β} {y : β}
    (h : (if hp : P then f hp else none) = some y) : ∃ hp : P, f hp = some y := by
  by_cases hp : P
  · simp only [hp, ↓reduceDIte] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceDIte] at h; cases h

private theorem ite_eq_some_iff {P : Prop} [Decidable P] {β : Type} {a y : β}
    (h : (if P then some a else none) = some y) : P ∧ a = y := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte, Option.some.injEq] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; cases h

public theorem compactStep_fst_lt {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S c : ℕ) (b : Bool) {c' pc : ℕ}
    (h : compactStep M input S c b = some (c', pc)) :
    c' < cfgCount (Fintype.card State) k input.length S ∧ pc < 3 := by
  simp only [compactStep_eq] at h
  obtain ⟨hlt, h⟩ := dite_eq_some_iff h
  cases hact : actionOfKey M ⟨_, hlt⟩ with
  | none => rw [hact] at h; cases h
  | some act =>
    rw [hact] at h
    dsimp only at h
    obtain ⟨hinB, hpair⟩ := ite_eq_some_iff h
    injection hpair with hc' hpc
    subst hc' hpc
    refine ⟨?_, ?_⟩
    · have hst' : (match act.state with | none => 0 | some q => (Fintype.equivFin State q).1 + 1) <
          Fintype.card State + 1 := by
        cases act.state with
        | none => exact Nat.succ_pos _
        | some q => exact Nat.succ_lt_succ (Fintype.equivFin State q).isLt
      have hip' : (match signCode act.inputTape with
          | 0 => (c / (Fintype.card State + 1)) % (input.length + 2) - 1
          | 1 => (c / (Fintype.card State + 1)) % (input.length + 2)
          | _ => if (c / (Fintype.card State + 1)) % (input.length + 2) < input.length + 1 then
              (c / (Fintype.card State + 1)) % (input.length + 2) + 1
            else input.length + 1) < input.length + 2 := by
        set ip := (c / (Fintype.card State + 1)) % (input.length + 2)
        have hip_lt : ip < input.length + 2 := Nat.mod_lt _ (by omega)
        cases act.inputTape with
        | neg => change ip - 1 < input.length + 2; omega
        | zero => exact hip_lt
        | pos =>
          change (if ip < input.length + 1 then ip + 1 else input.length + 1) < input.length + 2
          split_ifs <;> omega
      have hinB_all : ∀ i : Fin k,
          let tc := ((c / (Fintype.card State + 1)) / (input.length + 2) / (cfgTBase S) ^ i.1) %
            cfgTBase S
          let hp := tc % cfgW S
          (match signCode (act.workTapes i).2 with
            | 0 => decide (0 < hp) | 1 => true | _ => decide (hp < 2 * S)) = true := by
        intro i
        have := List.all_eq_true.mp hinB i (List.mem_finRange i)
        exact this
      have htp' : packTapesAux (cfgTBase S) k (fun i =>
          let tc := ((c / (Fintype.card State + 1)) / (input.length + 2) / (cfgTBase S) ^ i.1) %
            cfgTBase S
          let hp := tc % cfgW S
          let cont := tc / cfgW S
          let wc := writeCode (act.workTapes i).1
          let cont' := if wc = 0 then cont else base3Update cont hp (wc - 1)
          let hp' := match signCode (act.workTapes i).2 with | 0 => hp - 1 | 1 => hp | _ => hp + 1
          hp' + cfgW S * cont') < (cfgTBase S) ^ k := by
        refine packTapesAux_lt (cfgTBase_pos S) k _ fun i => ?_
        dsimp only
        set tc := ((c / (Fintype.card State + 1)) / (input.length + 2) / (cfgTBase S) ^ i.1) %
            cfgTBase S
        set hp := tc % cfgW S
        have htc_lt : tc < cfgTBase S := Nat.mod_lt _ (cfgTBase_pos S)
        have hW_pos : 0 < cfgW S := by simp only [cfgW_eq]; omega
        have hhp_lt : hp < cfgW S := Nat.mod_lt _ hW_pos
        have hcont_lt : tc / cfgW S < cfgP3 S := by
          rw [Nat.div_lt_iff_lt_mul hW_pos]
          simpa [cfgTBase_eq, mul_comm] using htc_lt
        set hp' := match signCode (act.workTapes i).2 with
          | 0 => hp - 1
          | 1 => hp
          | _ => hp + 1
        set cont' := if writeCode (act.workTapes i).1 = 0 then tc / cfgW S
          else base3Update (tc / cfgW S) hp (writeCode (act.workTapes i).1 - 1)
        have hhp'_lt : hp' < cfgW S := by
          have hi : (match signCode (act.workTapes i).2 with
            | 0 => decide (0 < hp) | 1 => true | _ => decide (hp < 2 * S)) = true := hinB_all i
          dsimp only [hp']
          cases hmv : (act.workTapes i).2 with
          | neg =>
            change hp - 1 < cfgW S; omega
          | zero => exact hhp_lt
          | pos =>
            rw [hmv] at hi
            change decide (hp < 2 * S) = true at hi
            rw [decide_eq_true_eq] at hi
            change hp + 1 < cfgW S
            simp only [cfgW_eq]; omega
        have hcont'_lt : cont' < cfgP3 S := by
          dsimp only [cont']
          split_ifs with hwc
          · exact hcont_lt
          · have hwc_lt : writeCode (act.workTapes i).1 - 1 < 3 := by
              cases hw : (act.workTapes i).1 with
              | none => simp [hw, writeCode_none] at hwc
              | some o => cases o with
                | none => decide
                | some b => cases b <;> decide
            exact bg_base3Update_lt hcont_lt hhp_lt hwc_lt
        have hmul := Nat.mul_le_mul_left (cfgW S) hcont'_lt
        rw [Nat.mul_succ] at hmul
        simp only [cfgTBase_eq]
        omega
      simp only [cfgCount_eq]
      set st' := match act.state with | none => 0 | some q => (Fintype.equivFin State q).1 + 1
      set ip' := match signCode act.inputTape with
        | 0 => (c / (Fintype.card State + 1)) % (input.length + 2) - 1
        | 1 => (c / (Fintype.card State + 1)) % (input.length + 2)
        | _ => if (c / (Fintype.card State + 1)) % (input.length + 2) < input.length + 1 then
            (c / (Fintype.card State + 1)) % (input.length + 2) + 1 else input.length + 1
      have h1 : ∀ tp' : ℕ, tp' < (cfgTBase S) ^ k →
          st' + (Fintype.card State + 1) * (ip' + (input.length + 2) * tp') <
            (Fintype.card State + 1) * (input.length + 2) * (cfgTBase S) ^ k := fun tp' htp => by
        have ha : ip' + (input.length + 2) * tp' < (input.length + 2) * (cfgTBase S) ^ k := by
          nlinarith
        have hb : st' + (Fintype.card State + 1) * (ip' + (input.length + 2) * tp') <
            (Fintype.card State + 1) * ((input.length + 2) * (cfgTBase S) ^ k) := by nlinarith
        simpa [mul_assoc] using hb
      exact h1 _ htp'
    · cases act.output with | none => decide | some b => cases b <;> decide

private theorem natLog2_inSpace :
    ComputableInSpace Nat.log2 encNat encNat (fun p => (encNat p).length) := by
  let encR := encPair encNat encNat
  let encP := encPair encR encNat
  let init : ℕ → ℕ × ℕ := fun p => (p, 0)
  let step : (ℕ × ℕ) × ℕ → Option (ℕ × ℕ) := fun s =>
    if s.1.1 ≤ 1 then none else some (s.1.1 / 2, s.1.2 + 1)
  have hinit : ComputableInSpace init encNat encR (fun p => (encNat p).length) :=
    budget_prod (budget_id (.refl _)) (budget_const 0)
  have hstep : ComputableInSpace step encP (encOption encR) (fun s => (encP s).length) := by
    have hr := fst encR encNat
    have hx := fst' hr; have hc := snd' hr
    have hle := bg_natLe hx (budget_const 1)
    have hnext := budget_optionSome
      (budget_prod (budget_natDiv hx (budget_const 2)) (budget_natSucc hc))
    exact (budget_ite hle (budget_const none) hnext).of_enc_eq fun s => by
      dsimp only [step, encR]; by_cases h : s.1.1 ≤ 1 <;> simp [h]
  let Inv (p m : ℕ) (r : ℕ × ℕ) : Prop :=
    m = r.1 ∧ r.1 ≤ p ∧ (0 < p → 0 < r.1) ∧ r.2 + Nat.log2 r.1 = Nat.log2 p
  let Bound (p : ℕ) : ℕ := 8 * (encNat p).length + 10
  have hloop := ComputableInSpace.loopWith_of_invariant
    (f := fun p => (if p = 0 then 0 else 1, Nat.log2 p)) Inv hinit hstep
    (fun p => ⟨p, rfl, le_rfl, id, by simp [init]⟩)
    (fun p m r r' ⟨hm, hle, _, hsum⟩ hst => by
      dsimp only [step] at hst
      by_cases h1 : r.1 ≤ 1
      · simp [h1] at hst
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hst
        subst hst
        have hlog : Nat.log2 r.1 = Nat.log2 (r.1 / 2) + 1 := by
          rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base]
          have : 1 ≤ Nat.log 2 r.1 := Nat.le_log_of_pow_le (by norm_num) (by omega)
          omega
        exact ⟨r.1 / 2, by omega, rfl, by omega, fun _ => by omega, by dsimp only; omega⟩)
    (fun p m r ⟨_, hle, hpos, hsum⟩ hst => by
      dsimp only [step] at hst
      by_cases h1 : r.1 ≤ 1
      · have hlog0 : Nat.log2 r.1 = 0 := by
          interval_cases r.1 <;> simp
        have hrc : r.2 = Nat.log2 p := by omega
        ext
        · by_cases hp0 : p = 0
          · simp [hp0]; omega
          · simp only [hp0, ↓reduceIte]
            have : 0 < r.1 := hpos (by omega)
            omega
        · exact hrc
      · simp [h1] at hst)
    (B := Bound)
    (fun p m r ⟨_, hle, _, _⟩ => by
      dsimp only [encP, encR, Bound]
      simp only [length_encPair]
      have h1 : (encNat r.1).length ≤ (encNat p).length := bg_encNat_len_mono hle
      have h2 : (encNat r.2).length ≤ (encNat p).length := by
        have hlogp : r.2 ≤ p := by
          have := Nat.log2_le_self p; omega
        exact bg_encNat_len_mono hlogp
      omega)
  exact (snd' hloop).weaken (.of_le_linear 12 12 fun p => by
    have := Nat.log2_le_self (encNat p).length
    dsimp only [Bound]; omega)

/-- First-component projection `(r, x) ↦ r` in budget `|encR r| + Bs x`. -/
public theorem computableInSpace_lift_fst {R α : Type} {encR : R ↪ List Bool}
    {encIn : α ↪ List Bool}
    {Bs : α → ℕ} (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun p : R × α => p.1) (encPair encR encIn) encR
      (fun p => (encR p.1).length + Bs p.2) := by
  obtain ⟨t, c, htm⟩ := ComputableInLogSpace.fst encR encIn
  refine ⟨t, max (4 * c) 2, htm.mono (fun _ => le_rfl) fun p => ?_, fun p => ?_⟩
  · have hlen : (encPair encR encIn p).length = 2 * (encR p.1).length + 1 + (encIn p.2).length := by
      simp
    have hlp := bg_log2_pair_len_le (encR p.1).length (encIn p.2).length
    have hl2 := hlog p.2
    have hmc : 4 * c ≤ max (4 * c) 2 := le_max_left _ _
    rw [hlen]; nlinarith
  · have hmc : 2 ≤ max (4 * c) 2 := le_max_right _ _; nlinarith

/-- Second-component lift `(r, x) ↦ f x` in budget `|encR r| + Bs x`. -/
public theorem computableInSpace_lift_snd {R α β : Type} {encR : R ↪ List Bool}
    {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} {Bs : α → ℕ}
    (hf : ComputableInSpace f encIn encB Bs)
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun p : R × α => f p.2) (encPair encR encIn) encB
      (fun p => (encR p.1).length + Bs p.2) := by
  have hcomp := hf.comp_logSpace (ComputableInLogSpace.snd encR encIn)
  exact hcomp.weaken (.of_le_linear 4 4 fun p => by
    have hlen : (encPair encR encIn p).length = 2 * (encR p.1).length + 1 + (encIn p.2).length := by
      simp
    have hlp := bg_log2_pair_len_le (encR p.1).length (encIn p.2).length
    have hl2 := hlog p.2
    rw [hlen]; omega)

/-- Generic parameterized iteration combinator: computes `(fun r => step (r, x))^[steps x] (init x)`
in space `Bs x` whenever `steps`, `init`, and `step` respect `Bs` and all intermediate register
states along `m ≤ steps x` have encoding length `O(Bs x + 1)`. -/
public theorem computableInSpace_iterate_with {α R : Type} {encIn : α ↪ List Bool}
    {encR : R ↪ List Bool}
    {Bs steps : α → ℕ} {init : α → R} {step : R × α → R}
    (hsteps : ComputableInSpace steps encIn encNat Bs)
    (hinit : ComputableInSpace init encIn encR Bs)
    (hstep : ComputableInSpace step (encPair encR encIn) encR
      (fun p => (encR p.1).length + Bs p.2))
    (hB : ∃ c, ∀ x m, m ≤ steps x →
      (encR ((fun r => step (r, x))^[m] (init x))).length ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun x => (fun r => step (r, x))^[steps x] (init x)) encIn encR Bs := by
  have ⟨_, c_st, _, hlen_st⟩ := hsteps
  obtain ⟨c_B, hB⟩ := hB
  let encS := encPair encNat encR
  let encP := encPair encS encIn
  let initL : α → ℕ × R := fun x => (steps x, init x)
  let stepL : (ℕ × R) × α → Option (ℕ × R) := fun p =>
    if p.1.1 = 0 then none else some (p.1.1 - 1, step (p.1.2, p.2))
  let T (p : (ℕ × R) × α) : ℕ := (encS p.1).length + Bs p.2
  have hinitL : ComputableInSpace initL encIn encS Bs := budget_prod hsteps hinit
  have hstepL : ComputableInSpace stepL encP (encOption encS) T := by
    have hs : ComputableInSpace (fun p : (ℕ × R) × α => p.1) encP encS T :=
      computableInSpace_lift_fst hlog
    have hm := fst' hs
    have hproj : ComputableInLogSpace (fun p : (ℕ × R) × α => (p.1.2, p.2))
        encP (encPair encR encIn) :=
      ComputableInLogSpace.pair
        ((ComputableInLogSpace.snd encNat encR).comp (ComputableInLogSpace.fst encS encIn))
        (ComputableInLogSpace.snd encS encIn)
    have hnxt_r : ComputableInSpace (fun p : (ℕ × R) × α => step (p.1.2, p.2)) encP encR T :=
      (hstep.comp_logSpace hproj).weaken (.of_le_linear 4 4 fun p => by
        have hlen1 : (encP p).length = 2 * (encS p.1).length + 1 + (encIn p.2).length := by
          simp [encP]
        have hlp := bg_log2_pair_len_le (encS p.1).length (encIn p.2).length
        have hr_le : (encR p.1.2).length ≤ (encS p.1).length := by
          dsimp only [encS]; simp only [length_encPair]; omega
        have hl2 := hlog p.2
        dsimp only [T]; rw [hlen1]; omega)
    have hnext := budget_optionSome (budget_prod (budget_natPred hm) hnxt_r)
    exact (budget_ite (budget_natIsZero hm) (budget_const none) hnext).of_enc_eq fun p => by
      dsimp only [stepL, encS]; by_cases h : p.1.1 = 0 <;> simp [h]
  let Inv (x : α) (m : ℕ) (s : ℕ × R) : Prop :=
    m = s.1 ∧ s.1 ≤ steps x ∧ s.2 = (fun r => step (r, x))^[steps x - s.1] (init x)
  let Bound (x : α) : ℕ := (2 * c_st + c_B + 4) * (Bs x + 1)
  have hloop := ComputableInSpace.loopWith_of_invariant
    (f := fun x => (0, (fun r => step (r, x))^[steps x] (init x))) Inv hinitL hstepL
    (fun x => ⟨steps x, rfl, le_rfl, by simp [initL]⟩)
    (fun x m s s' ⟨hm, hle, hval⟩ hst => by
      dsimp only [stepL] at hst
      by_cases h0 : s.1 = 0
      · simp [h0] at hst
      · simp only [h0, ↓reduceIte, Option.some.injEq] at hst
        subst hst
        refine ⟨s.1 - 1, by omega, rfl, by omega, ?_⟩
        dsimp only
        rw [show steps x - (s.1 - 1) = (steps x - s.1) + 1 by omega,
          Function.iterate_succ_apply', ← hval])
    (fun x m s ⟨_, hle, hval⟩ hst => by
      dsimp only [stepL] at hst
      by_cases h0 : s.1 = 0
      · ext
        · exact h0
        · simp only [h0, Nat.sub_zero] at hval; exact hval
      · simp [h0] at hst)
    (B := Bound)
    (fun x m s ⟨_, hle, hval⟩ => by
      dsimp only [T, encS, Bound]
      simp only [length_encPair]
      have h1 : (encNat s.1).length ≤ c_st * (Bs x + 1) :=
        (bg_encNat_len_mono hle).trans (hlen_st x)
      have h2 : (encR s.2).length ≤ c_B * (Bs x + 1) := by
        rw [hval]; exact hB x (steps x - s.1) (by omega)
      nlinarith)
  exact (snd' hloop).weaken (.of_le_linear (2 * c_st + c_B + 7) (2 * c_st + c_B + 7) fun x => by
    have := hlog x; dsimp only [Bound]; nlinarith)

/-- `2 ^ (m x)` is computable in space `Bs` whenever `m x ≤ c * (Bs x + 1)` and
`Nat.log2 |encIn x| ≤ Bs x`. -/
public theorem computableInSpace_two_pow_of_le {α : Type} {encIn : α ↪ List Bool} {Bs m : α → ℕ}
    (hm : ComputableInSpace m encIn encNat Bs)
    (hle : ∃ c, ∀ x, m x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun x => 2 ^ m x) encIn encNat Bs := by
  obtain ⟨c, hc⟩ := hle
  have hm' : ComputableInSpace m encIn encNat (fun x => (c + 1) * (Bs x + 1)) :=
    hm.weaken (.of_le_linear 1 0 fun x => by nlinarith)
  exact (computableInSpace_two_pow hm' fun x => by have := hc x; nlinarith).weaken
    (.of_le_linear (c + 3) (c + 3) fun x => by have := hlog x; nlinarith)

/-! ### Part 2: `encDomTuple`, `pushLen`, `pushAppend`, `pushBit`, `domCount`, `packDom`,
  `unpackDom` -/

/-- Binary encoding of `DomTuple` as a nested 7-tuple of `ℕ`. -/
@[expose] public def encDomTuple : DomTuple ↪ List Bool :=
  ⟨fun q =>
      encPair encNat (encPair encNat (encPair encNat (encPair encNat
        (encPair encNat (encPair encNat encNat)))))
        (q.cfg, (q.push, (q.nE, (q.nU, (q.stackLen, (q.alt, q.pol)))))), fun q₁ q₂ h => by
      have h' := (encPair encNat (encPair encNat (encPair encNat (encPair encNat
        (encPair encNat (encPair encNat encNat)))))).injective h
      cases q₁; cases q₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'
      rfl⟩

public theorem budget_mkDomTuple {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {cfg push nE nU stackLen alt pol : α → ℕ}
    (h1 : ComputableInSpace cfg encIn encNat Bs)
    (h2 : ComputableInSpace push encIn encNat Bs)
    (h3 : ComputableInSpace nE encIn encNat Bs)
    (h4 : ComputableInSpace nU encIn encNat Bs)
    (h5 : ComputableInSpace stackLen encIn encNat Bs)
    (h6 : ComputableInSpace alt encIn encNat Bs)
    (h7 : ComputableInSpace pol encIn encNat Bs) :
    ComputableInSpace (fun x => ({
      cfg := cfg x, push := push x, nE := nE x, nU := nU x,
      stackLen := stackLen x, alt := alt x, pol := pol x } : DomTuple))
      encIn encDomTuple Bs :=
  (budget_prod h1 (budget_prod h2 (budget_prod h3 (budget_prod h4
    (budget_prod h5 (budget_prod h6 h7)))))).of_enc_eq fun _ => rfl

private theorem domTuple_toTuple {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {q : α → DomTuple} (hq : ComputableInSpace q encIn encDomTuple Bs) :
    ComputableInSpace (fun x => ((q x).cfg, ((q x).push, ((q x).nE,
      ((q x).nU, ((q x).stackLen, ((q x).alt, (q x).pol)))))))
      encIn (encPair encNat (encPair encNat (encPair encNat (encPair encNat
        (encPair encNat (encPair encNat encNat)))))) Bs :=
  hq.of_enc_eq fun _ => rfl

public theorem budget_domCfg {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {q : α → DomTuple}
    (hq : ComputableInSpace q encIn encDomTuple Bs) :
    ComputableInSpace (fun x => (q x).cfg) encIn encNat Bs := fst' (domTuple_toTuple hq)

public theorem budget_domPush {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {q : α → DomTuple}
    (hq : ComputableInSpace q encIn encDomTuple Bs) :
    ComputableInSpace (fun x => (q x).push) encIn encNat Bs := fst' (snd' (domTuple_toTuple hq))

public theorem budget_domNE {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {q : α → DomTuple}
    (hq : ComputableInSpace q encIn encDomTuple Bs) :
    ComputableInSpace (fun x => (q x).nE) encIn encNat Bs :=
  fst' (snd' (snd' (domTuple_toTuple hq)))

public theorem budget_domNU {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {q : α → DomTuple}
    (hq : ComputableInSpace q encIn encDomTuple Bs) :
    ComputableInSpace (fun x => (q x).nU) encIn encNat Bs :=
  fst' (snd' (snd' (snd' (domTuple_toTuple hq))))

public theorem budget_domStackLen {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {q : α → DomTuple}
    (hq : ComputableInSpace q encIn encDomTuple Bs) :
    ComputableInSpace (fun x => (q x).stackLen) encIn encNat Bs :=
  fst' (snd' (snd' (snd' (snd' (domTuple_toTuple hq)))))

public theorem budget_domAlt {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {q : α → DomTuple}
    (hq : ComputableInSpace q encIn encDomTuple Bs) :
    ComputableInSpace (fun x => (q x).alt) encIn encNat Bs :=
  fst' (snd' (snd' (snd' (snd' (snd' (domTuple_toTuple hq))))))

public theorem budget_domPol {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {q : α → DomTuple}
    (hq : ComputableInSpace q encIn encDomTuple Bs) :
    ComputableInSpace (fun x => (q x).pol) encIn encNat Bs :=
  snd' (snd' (snd' (snd' (snd' (snd' (domTuple_toTuple hq))))))

/-- `pushLen (p x) = Nat.log2 (p x)` is computable in space `Bs`. -/
public theorem computableInSpace_pushLen {α : Type} {encIn : α ↪ List Bool} {Bs p : α → ℕ}
    (hp : ComputableInSpace p encIn encNat Bs) :
    ComputableInSpace (fun x => pushLen (p x)) encIn encNat Bs :=
  budget_comp_linear natLog2_inSpace hp

/-- `pushAppend (p x) (pc x)` is computable in space `Bs`. -/
public theorem computableInSpace_pushAppend {α : Type} {encIn : α ↪ List Bool} {Bs p pc : α → ℕ}
    (hp : ComputableInSpace p encIn encNat Bs) (hpc : ComputableInSpace pc encIn encNat Bs) :
    ComputableInSpace (fun x => pushAppend (p x) (pc x)) encIn encNat Bs :=
  (budget_ite (budget_natIsZero hpc) hp
    (budget_ite (budget_natEq hpc (budget_const 1))
      (budget_natMul (budget_const 2) hp)
      (budget_natSucc (budget_natMul (budget_const 2) hp)))).of_enc_eq fun x => congrArg encNat (by
    simp only [pushAppend_eq]; simp only [decide_eq_true_eq])

/-- `pushBit (p x) (j x)` is computable in space `Bs` whenever `Nat.log2 |encIn x| ≤ Bs x`. -/
public theorem computableInSpace_pushBit {α : Type} {encIn : α ↪ List Bool} {Bs p j : α → ℕ}
    (hp : ComputableInSpace p encIn encNat Bs) (hj : ComputableInSpace j encIn encNat Bs)
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun x => pushBit (p x) (j x)) encIn encBool Bs := by
  have ⟨_, c_p, _, hlen_p⟩ := hp
  have hlen := computableInSpace_pushLen hp
  have hexp := budget_natSub (budget_natPred hlen) hj
  have hpow := computableInSpace_two_pow_of_le hexp
    ⟨c_p, fun x => by
      have h1 : Nat.log2 (p x) - 1 - j x ≤ Nat.log2 (p x) := by omega
      exact h1.trans ((bg_log2_le_encNat_len (p x)).trans (hlen_p x))⟩ hlog
  exact (budget_natEq (budget_natMod (budget_natDiv hp hpow) (budget_const 2))
    (budget_const 1)).of_enc_eq fun x => congrArg encBool (by
      simp only [pushBit_eq, pushLen_eq]; rfl)

/-- `domCount` is computable in space `Bs`. -/
public theorem computableInSpace_domCount {α : Type} {encIn : α ↪ List Bool}
    {Bs Ncfg L A B Alt : α → ℕ}
    (hN : ComputableInSpace Ncfg encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs)
    (hA : ComputableInSpace A encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs)
    (hAlt : ComputableInSpace Alt encIn encNat Bs)
    (hLle : ∃ c, ∀ x, L x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun x => domCount (Ncfg x) (L x) (A x) (B x) (Alt x))
      encIn encNat Bs := by
  obtain ⟨cL, hcL⟩ := hLle
  have hP := computableInSpace_two_pow_of_le (budget_natSucc hL)
    ⟨cL + 1, fun x => by have := hcL x; nlinarith⟩ hlog
  have hA1 := budget_natSucc hA; have hB1 := budget_natSucc hB
  have hAlt1 := budget_natSucc hAlt
  exact budget_natMul (budget_natMul (budget_natMul (budget_natMul (budget_natMul
    (budget_natMul hN hP) hA1) hB1) hA1) hAlt1) (budget_const 3)

/-- `packDom` is computable in space `Bs`. -/
public theorem computableInSpace_packDom {α : Type} {encIn : α ↪ List Bool}
    {Bs Ncfg L A B Alt : α → ℕ} {q : α → DomTuple}
    (hN : ComputableInSpace Ncfg encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs)
    (hA : ComputableInSpace A encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs)
    (hAlt : ComputableInSpace Alt encIn encNat Bs)
    (hq : ComputableInSpace q encIn encDomTuple Bs)
    (hLle : ∃ c, ∀ x, L x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun x => packDom (Ncfg x) (L x) (A x) (B x) (Alt x) (q x))
      encIn encNat Bs := by
  obtain ⟨cL, hcL⟩ := hLle
  have hP := computableInSpace_two_pow_of_le (budget_natSucc hL)
    ⟨cL + 1, fun x => by have := hcL x; nlinarith⟩ hlog
  have hA1 := budget_natSucc hA; have hB1 := budget_natSucc hB; have hAlt1 := budget_natSucc hAlt
  exact budget_natAdd (budget_domCfg hq) (budget_natMul hN
    (budget_natAdd (budget_domPush hq) (budget_natMul hP
      (budget_natAdd (budget_domNE hq) (budget_natMul hA1
        (budget_natAdd (budget_domNU hq) (budget_natMul hB1
          (budget_natAdd (budget_domStackLen hq) (budget_natMul hA1
            (budget_natAdd (budget_domAlt hq) (budget_natMul hAlt1 (budget_domPol hq))))))))))))

/-- `unpackDom` is computable in space `Bs`. -/
public theorem computableInSpace_unpackDom {α : Type} {encIn : α ↪ List Bool}
    {Bs Ncfg L A B Alt code : α → ℕ}
    (hN : ComputableInSpace Ncfg encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs)
    (hA : ComputableInSpace A encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs)
    (hAlt : ComputableInSpace Alt encIn encNat Bs)
    (hcode : ComputableInSpace code encIn encNat Bs)
    (hLle : ∃ c, ∀ x, L x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun x => unpackDom (Ncfg x) (L x) (A x) (B x) (Alt x) (code x))
      encIn encDomTuple Bs := by
  obtain ⟨cL, hcL⟩ := hLle
  have hP := computableInSpace_two_pow_of_le (budget_natSucc hL)
    ⟨cL + 1, fun x => by have := hcL x; nlinarith⟩ hlog
  have hA1 := budget_natSucc hA; have hB1 := budget_natSucc hB; have hAlt1 := budget_natSucc hAlt
  have hcfg := budget_natMod hcode hN; have hr1 := budget_natDiv hcode hN
  have hpush := budget_natMod hr1 hP; have hr2 := budget_natDiv hr1 hP
  have hnE := budget_natMod hr2 hA1; have hr3 := budget_natDiv hr2 hA1
  have hnU := budget_natMod hr3 hB1; have hr4 := budget_natDiv hr3 hB1
  have hstk := budget_natMod hr4 hA1; have hr5 := budget_natDiv hr4 hA1
  have halt := budget_natMod hr5 hAlt1; have hpol := budget_natDiv hr5 hAlt1
  exact budget_mkDomTuple hcfg hpush hnE hnU hstk halt hpol

/-! ### Part 3: Universal Block Scanner, Guided Sequence, `relE`, and `relF` in Space `Bs` -/

/-- `univBranchLeaf M (inp x) (S x) (B x) (Ncfg x) (c₀ x) (r x)` is computable in space `Bs`. -/
public theorem computableInSpace_univBranchLeaf {k : ℕ} {State α : Type} [Fintype State]
    {encIn : α ↪ List Bool} {inp : α → List Bool} {Bs S B Ncfg c₀ r : α → ℕ}
    (M : AROSM k State)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs)
    (hN : ComputableInSpace Ncfg encIn encNat Bs)
    (hc0 : ComputableInSpace c₀ encIn encNat Bs)
    (hr : ComputableInSpace r encIn encNat Bs)
    (hSle : ∃ c, ∀ x, S x ≤ c * (Bs x + 1))
    (hBle : ∃ c, ∀ x, B x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace
      (fun x => univBranchLeaf M (inp x) (S x) (B x) (Ncfg x) (c₀ x) (r x))
      encIn (encOption (encPair encNat encNat)) Bs := by
  obtain ⟨c_s, hc_s⟩ := hSle
  obtain ⟨c_b, hc_b⟩ := hBle
  have ⟨_, c_N, _, hlen_N⟩ := hN
  have ⟨_, c_0, _, hlen_0⟩ := hc0
  have ⟨_, c_B, _, hlen_B⟩ := hB
  let encR := encPair encNat (encPair encNat (encPair encNat (encPair encBool encBool)))
  let init : α → ℕ × (ℕ × (ℕ × (Bool × Bool))) := fun x => (c₀ x, (0, (0, (false, true))))
  let step : (ℕ × (ℕ × (ℕ × (Bool × Bool)))) × α → ℕ × (ℕ × (ℕ × (Bool × Bool))) :=
    fun p => univLeafStep M (inp p.2) (S p.2) (B p.2) (Ncfg p.2) (r p.2) p.1
  have hinit : ComputableInSpace init encIn encR Bs :=
    budget_prod hc0 (budget_prod (budget_const 0) (budget_prod (budget_const 0)
      (budget_prod (budget_const false) (budget_const true))))
  have hsteps : ComputableInSpace (fun x => (B x + 1) * Ncfg x) encIn encNat Bs :=
    budget_natMul (budget_natSucc hB) hN
  have hstep : ComputableInSpace step (encPair encR encIn) encR
      (fun p => (encR p.1).length + Bs p.2) := by
    let T (p : (ℕ × (ℕ × (ℕ × (Bool × Bool)))) × α) : ℕ := (encR p.1).length + Bs p.2
    have hlogT : ∀ p, Nat.log2 (encPair encR encIn p).length ≤ 4 * (T p + 1) := fun p => by
      have h1 : (encPair encR encIn p).length = 2 * (encR p.1).length + 1 + (encIn p.2).length := by
        simp
      have h2 := bg_log2_pair_len_le (encR p.1).length (encIn p.2).length
      have h3 := hlog p.2; dsimp only [T]; rw [h1]; omega
    let T4 (p : (ℕ × (ℕ × (ℕ × (Bool × Bool)))) × α) : ℕ := 4 * (T p + 1)
    have hs : ComputableInSpace _ _ _ T4 :=
      (computableInSpace_lift_fst (encR := encR) hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hS' : ComputableInSpace _ _ _ T4 :=
      (computableInSpace_lift_snd (encR := encR) hS hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hB' : ComputableInSpace _ _ _ T4 :=
      (computableInSpace_lift_snd (encR := encR) hB hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hN' : ComputableInSpace _ _ _ T4 :=
      (computableInSpace_lift_snd (encR := encR) hN hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hr' : ComputableInSpace _ _ _ T4 :=
      (computableInSpace_lift_snd (encR := encR) hr hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hcfg := fst' hs; have hdet := fst' (snd' hs); have hu := fst' (snd' (snd' hs))
    have hdone := fst' (snd' (snd' (snd' hs))); have hok := snd' (snd' (snd' (snd' hs)))
    have hstop := bg_boolOr (bg_boolNot hok) hdone
    have hkd := computableInSpace_compactStateKind M hcfg
    have hkd02 := bg_boolOr (budget_natIsZero hkd) (budget_natEq hkd (budget_const 2))
    have hkd1 := budget_natEq hkd (budget_const 1)
    have hinp' : ComputableInLogSpace (fun p : (ℕ × (ℕ × (ℕ × (Bool × Bool)))) × α => inp p.2)
        (encPair encR encIn) encBits :=
      hinp.comp (ComputableInLogSpace.snd encR encIn)
    have hinp_len' : ∀ p, (inp p.2).length ≤ (encPair encR encIn p).length := fun p => by
      have := hinp_len p.2; simp only [length_encPair]; omega
    have hcs_det := computableInSpace_compactStep M hinp' hinp_len' hS' hcfg
      (budget_const (encB := encBool) false)
      ⟨c_s, fun p => by have := hc_s p.2; dsimp only [T4, T]; nlinarith⟩ hlogT
    have hdet_lt := budget_natLt (budget_natSucc hdet) hN'
    have hfail := budget_prod hcfg (budget_prod hdet (budget_prod hu
      (budget_prod (budget_const (encB := encBool) false) (budget_const (encB := encBool) false))))
    have hdet_res := budget_ite hdet_lt
      (bg_optionMatch (0, 0) hcs_det hfail
        (budget_prod (fst' (bg_optionGetD (0, 0) hcs_det))
          (budget_prod (budget_natSucc hdet) (budget_prod hu
            (budget_prod (budget_const (encB := encBool) false)
              (budget_const (encB := encBool) true))))))
      hfail
    have hu_lt := budget_natLt hu hB'
    have hexp := budget_natSub (budget_natPred hB') hu
    have hpow := computableInSpace_two_pow_of_le hexp
      ⟨c_b, fun p => by
        have := hc_b p.2; have h1 : B p.2 - 1 - p.1.2.2.1 ≤ B p.2 := by omega
        dsimp only [T4, T]; nlinarith⟩ hlogT
    have hbit : ComputableInSpace
        (fun p : (ℕ × (ℕ × (ℕ × (Bool × Bool)))) × α =>
          ((r p.2 / 2 ^ (B p.2 - 1 - p.1.2.2.1)) % 2) == 1)
        (encPair encR encIn) encBool T4 :=
      (budget_natEq (budget_natMod (budget_natDiv hr' hpow) (budget_const 2))
        (budget_const 1)).of_enc_eq fun _ => rfl
    have hcs_u := computableInSpace_compactStep M hinp' hinp_len' hS' hcfg hbit
      ⟨c_s, fun p => by have := hc_s p.2; dsimp only [T4, T]; nlinarith⟩ hlogT
    have huniv_res := budget_ite hu_lt
      (bg_optionMatch (0, 0) hcs_u hfail
        (budget_prod (fst' (bg_optionGetD (0, 0) hcs_u))
          (budget_prod (budget_const 0) (budget_prod (budget_natSucc hu)
            (budget_prod (budget_const (encB := encBool) false)
              (budget_const (encB := encBool) true))))))
      hfail
    have hdone_res := budget_prod hcfg (budget_prod hdet (budget_prod hu
      (budget_prod (budget_const (encB := encBool) true) (budget_const (encB := encBool) true))))
    have hall := budget_ite hstop hs
      (budget_ite hkd02 hdone_res (budget_ite hkd1 hdet_res huniv_res))
    exact (hall.of_enc_eq fun p => congrArg encR (by
      dsimp only [step, univLeafStep_eq]
      by_cases h1 : (!p.1.2.2.2.2 || p.1.2.2.2.1) = true
      · simp only [h1, ↓reduceIte]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        by_cases h2 : compactStateKind M p.1.1 = 0 ∨ compactStateKind M p.1.1 = 2
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : compactStateKind M p.1.1 = 1
          · simp only [h3, ↓reduceIte]
            by_cases h4 : p.1.2.1 + 1 < Ncfg p.2
            · simp only [h4, ↓reduceIte]
              cases compactStep M (inp p.2) (S p.2) p.1.1 false <;> rfl
            · simp [h4]
          · simp only [h3, ↓reduceIte]
            by_cases h4 : p.1.2.2.1 < B p.2
            · simp only [h4, ↓reduceIte]
              cases compactStep M (inp p.2) (S p.2) p.1.1
                ((r p.2 / 2 ^ (B p.2 - 1 - p.1.2.2.1) % 2) == 1) <;> rfl
            · simp [h4])).weaken (.of_le_linear 4 4 fun p => by dsimp only [T4, T]; omega)
  have hcfg_len : ∃ c_cfg, ∀ x,
      (encNat (cfgCount (Fintype.card State) k (inp x).length (S x))).length ≤
        c_cfg * (Bs x + 1) := by
    have hcc := computableInSpace_cfgCount (Fintype.card State) k hinp hinp_len hS ⟨c_s, hc_s⟩ hlog
    obtain ⟨_, c_cfg, _, hlen_cfg⟩ := hcc
    exact ⟨c_cfg, hlen_cfg⟩
  obtain ⟨c_cfg, hlen_cfg⟩ := hcfg_len
  have hinv : ∀ x m, let s := (fun r' => step (r', x))^[m] (init x)
      s.1 ≤ max (c₀ x) (cfgCount (Fintype.card State) k (inp x).length (S x)) ∧
      s.2.1 ≤ Ncfg x ∧ s.2.2.1 ≤ B x := by
    intro x m; induction m with
    | zero => exact ⟨le_max_left _ _, Nat.zero_le _, Nat.zero_le _⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2, h3⟩ := ih
      set s := (fun r' => step (r', x))^[m] (init x)
      dsimp only [step, univLeafStep_eq]
      split_ifs with hs1 hs2 hs3 hs4 hs5
      · exact ⟨h1, h2, h3⟩
      · exact ⟨h1, h2, h3⟩
      · cases hcs : compactStep M (inp x) (S x) s.1 false with
        | none => exact ⟨h1, h2, h3⟩
        | some p =>
          rcases p with ⟨cfg', snd⟩
          have hlt := (compactStep_fst_lt M (inp x) (S x) s.1 false hcs).1
          dsimp only
          exact ⟨(le_of_lt hlt).trans (le_max_right _ _), by omega, h3⟩
      · exact ⟨h1, h2, h3⟩
      · cases hcs : compactStep M (inp x) (S x) s.1
            ((r x / 2 ^ (B x - 1 - s.2.2.1) % 2) == 1) with
        | none => exact ⟨h1, h2, h3⟩
        | some p =>
          rcases p with ⟨cfg', snd⟩
          have hlt := (compactStep_fst_lt M (inp x) (S x) s.1 _ hcs).1
          dsimp only
          exact ⟨(le_of_lt hlt).trans (le_max_right _ _), Nat.zero_le _, by omega⟩
      · exact ⟨h1, h2, h3⟩
  have hiter := computableInSpace_iterate_with hsteps hinit hstep
    ⟨16 * (c_0 + c_cfg + c_N + c_B + 4), fun x m _ => by
      obtain ⟨h1, h2, h3⟩ := hinv x m
      set s := (fun r' => step (r', x))^[m] (init x)
      have hl1 : (encNat s.1).length ≤ (c_0 + c_cfg) * (Bs x + 1) := by
        have hm1 : (encNat (max (c₀ x)
            (cfgCount (Fintype.card State) k (inp x).length (S x)))).length ≤
            (c_0 + c_cfg) * (Bs x + 1) := by
          rcases le_total (c₀ x)
            (cfgCount (Fintype.card State) k (inp x).length (S x)) with hle | hle
          · rw [max_eq_right hle]; have := hlen_cfg x; nlinarith
          · rw [max_eq_left hle]; have := hlen_0 x; nlinarith
        exact (bg_encNat_len_mono h1).trans hm1
      have hl2 : (encNat s.2.1).length ≤ c_N * (Bs x + 1) :=
        (bg_encNat_len_mono h2).trans (hlen_N x)
      have hl3 : (encNat s.2.2.1).length ≤ c_B * (Bs x + 1) :=
        (bg_encNat_len_mono h3).trans (hlen_B x)
      dsimp only [encR]; simp only [length_encPair, bg_encBool_len]; nlinarith⟩ hlog
  have hok_done := bg_boolAnd (fst' (snd' (snd' (snd' hiter)))) (snd' (snd' (snd' (snd' hiter))))
  exact (budget_ite hok_done
    (budget_optionSome (budget_prod (fst' hiter) (fst' (snd' (snd' hiter)))))
    (budget_const none)).of_enc_eq fun x => congrArg (encOption (encPair encNat encNat)) (by
      simp only [univBranchLeaf_eq]; rfl)

/-- `univScanRun M (inp x) (S x) (B x) (Ncfg x) (c₀ x) (steps x) (0, (0, true))` is computable
in space `Bs` whenever `steps x` is computable in space `Bs`. -/
public theorem computableInSpace_univScanRun {k : ℕ} {State α : Type} [Fintype State]
    {encIn : α ↪ List Bool} {inp : α → List Bool} {Bs S B Ncfg c₀ steps : α → ℕ}
    (M : AROSM k State)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs)
    (hN : ComputableInSpace Ncfg encIn encNat Bs)
    (hc0 : ComputableInSpace c₀ encIn encNat Bs)
    (hsteps : ComputableInSpace steps encIn encNat Bs)
    (hSle : ∃ c, ∀ x, S x ≤ c * (Bs x + 1))
    (hBle : ∃ c, ∀ x, B x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace
      (fun x => univScanRun M (inp x) (S x) (B x) (Ncfg x) (c₀ x) (steps x) (0, (0, true)))
      encIn (encPair encNat (encPair encNat encBool)) Bs := by
  obtain ⟨c_s, hc_s⟩ := hSle
  obtain ⟨c_b, hc_b⟩ := hBle
  have ⟨_, c_st, _, hlen_st⟩ := hsteps
  let encR := encPair encNat (encPair encNat encBool)
  let step : (ℕ × (ℕ × Bool)) × α → ℕ × (ℕ × Bool) := fun p =>
    match univScanStep M (inp p.2) (S p.2) (B p.2) (Ncfg p.2) (c₀ p.2) p.1 with
    | none => p.1
    | some s' => s'
  have heq_run : ∀ (x : α) (m : ℕ) (s : ℕ × (ℕ × Bool)), (fun r' => step (r', x))^[m] s =
        univScanRun M (inp x) (S x) (B x) (Ncfg x) (c₀ x) m s := by
    intro x m; induction m with
    | zero => intro s; rfl
    | succ m ih =>
      intro s
      rw [Function.iterate_succ_apply, univScanRun_succ]
      dsimp only [step]
      cases hst : univScanStep M (inp x) (S x) (B x) (Ncfg x) (c₀ x) s with
      | none =>
        rw [ih s]
        cases m with
        | zero => rfl
        | succ m => simp [univScanRun_succ, hst]
      | some s' => exact ih s'
  have hstep : ComputableInSpace step (encPair encR encIn) encR
      (fun p => (encR p.1).length + Bs p.2) := by
    let T (p : (ℕ × (ℕ × Bool)) × α) : ℕ := (encR p.1).length + Bs p.2
    let T4 (p : (ℕ × (ℕ × Bool)) × α) : ℕ := 4 * (T p + 1)
    have hlogT : ∀ p, Nat.log2 (encPair encR encIn p).length ≤ T4 p := fun p => by
      have h1 : (encPair encR encIn p).length = 2 * (encR p.1).length + 1 + (encIn p.2).length := by
        simp
      have h2 := bg_log2_pair_len_le (encR p.1).length (encIn p.2).length
      have h3 := hlog p.2; dsimp only [T4, T]; rw [h1]; omega
    have hs : ComputableInSpace _ _ _ T4 :=
      (computableInSpace_lift_fst (encR := encR) hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hS' : ComputableInSpace _ _ _ T4 :=
      (computableInSpace_lift_snd (encR := encR) hS hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hB' : ComputableInSpace _ _ _ T4 :=
      (computableInSpace_lift_snd (encR := encR) hB hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hN' : ComputableInSpace _ _ _ T4 :=
      (computableInSpace_lift_snd (encR := encR) hN hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hc0' : ComputableInSpace _ _ _ T4 :=
      (computableInSpace_lift_snd (encR := encR) hc0 hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hr := fst' hs; have hcnt := fst' (snd' hs); have hok := snd' (snd' hs)
    have h2B := computableInSpace_two_pow_of_le hB'
      ⟨c_b, fun p => by have := hc_b p.2; dsimp only [T4, T]; nlinarith⟩ hlogT
    have hstop := bg_boolOr (bg_boolNot hok) (bg_natLe h2B hr)
    have hinp' : ComputableInLogSpace (fun p : (ℕ × (ℕ × Bool)) × α => inp p.2)
        (encPair encR encIn) encBits :=
      hinp.comp (ComputableInLogSpace.snd encR encIn)
    have hinp_len' : ∀ p, (inp p.2).length ≤ (encPair encR encIn p).length := fun p => by
      have := hinp_len p.2; simp only [length_encPair]; omega
    have hbl := computableInSpace_univBranchLeaf M hinp' hinp_len' hS' hB' hN' hc0' hr
      ⟨c_s, fun p => by have := hc_s p.2; dsimp only [T4, T]; nlinarith⟩
      ⟨c_b, fun p => by have := hc_b p.2; dsimp only [T4, T]; nlinarith⟩ hlogT
    have huCnt := snd' (bg_optionGetD (0, 0) hbl)
    have hstepPow := computableInSpace_two_pow_of_le (budget_natSub hB' huCnt)
      ⟨c_b, fun p => by
        have := hc_b p.2; have h1 := Nat.sub_le (B p.2)
          ((univBranchLeaf M (inp p.2) (S p.2) (B p.2) (Ncfg p.2) (c₀ p.2) p.1.1).getD (0, 0)).2
        dsimp only [T4, T]; nlinarith⟩ hlogT
    have hsome_res := budget_prod (budget_natAdd hr hstepPow)
      (budget_prod (budget_natSucc hcnt) (budget_const (encB := encBool) true))
    have hnone_res := budget_prod hr (budget_prod hcnt (budget_const (encB := encBool) false))
    have hbody := bg_optionMatch (0, 0) hbl hnone_res hsome_res
    exact ((budget_ite hstop hs hbody).of_enc_eq fun p => congrArg encR (by
      dsimp only [step, univScanStep_eq]
      by_cases h1 : (!p.1.2.2 || decide (2 ^ B p.2 ≤ p.1.1)) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        cases univBranchLeaf M (inp p.2) (S p.2) (B p.2) (Ncfg p.2) (c₀ p.2) p.1.1 <;> rfl)).weaken
      (.of_le_linear 4 4 fun p => by dsimp only [T4, T]; omega)
  have hinv : ∀ x m, let s := (fun r' => step (r', x))^[m] (0, (0, true))
      s.1 ≤ 2 ^ (B x + 1) ∧ s.2.1 ≤ m := by
    intro x m; induction m with
    | zero => exact ⟨Nat.zero_le _, le_rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := ih
      set s := (fun r' => step (r', x))^[m] (0, (0, true))
      dsimp only [step, univScanStep_eq]
      by_cases hst : (!s.2.2 || decide (2 ^ B x ≤ s.1)) = true
      · simp only [hst, ↓reduceIte]; exact ⟨h1, by omega⟩
      · simp only [hst, Bool.false_eq_true, ↓reduceIte]
        have hlt : s.1 < 2 ^ B x := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hst; omega
        cases univBranchLeaf M (inp x) (S x) (B x) (Ncfg x) (c₀ x) s.1 with
        | none => dsimp only; exact ⟨h1, by omega⟩
        | some p =>
          rcases p with ⟨cfg', uCnt⟩
          dsimp only
          have hpow : 2 ^ (B x - uCnt) ≤ 2 ^ B x := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2p : 2 ^ (B x + 1) = 2 ^ B x + 2 ^ B x := by rw [pow_succ, mul_two]
          exact ⟨by omega, by omega⟩
  have hiter := computableInSpace_iterate_with hsteps (budget_const (0, (0, true))) hstep
    ⟨8 * (c_b + c_st + 4), fun x m hm => by
      obtain ⟨h1, h2⟩ := hinv x m
      set s := (fun r' => step (r', x))^[m] (0, (0, true))
      have hl1 : (encNat s.1).length ≤ B x + 2 := by
        refine bg_encNat_len_le_of_lt_two_pow ?_
        have : 2 ^ (B x + 1) < 2 ^ (B x + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have hl2 : (encNat s.2.1).length ≤ c_st * (Bs x + 1) :=
        (bg_encNat_len_mono (h2.trans hm)).trans (hlen_st x)
      have hb := hc_b x
      dsimp only [encR]; simp only [length_encPair, bg_encBool_len]; nlinarith⟩ hlog
  exact hiter.of_enc_eq fun x => congrArg encR (heq_run x (steps x) (0, (0, true))).symm

/-- `univBlockLeafCount` is computable in space `Bs`. -/
public theorem computableInSpace_univBlockLeafCount {k : ℕ} {State α : Type} [Fintype State]
    {encIn : α ↪ List Bool} {inp : α → List Bool} {Bs S B Ncfg c₀ : α → ℕ}
    (M : AROSM k State)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs)
    (hN : ComputableInSpace Ncfg encIn encNat Bs)
    (hc0 : ComputableInSpace c₀ encIn encNat Bs)
    (hSle : ∃ c, ∀ x, S x ≤ c * (Bs x + 1))
    (hBle : ∃ c, ∀ x, B x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun x => univBlockLeafCount M (inp x) (S x) (B x) (Ncfg x) (c₀ x))
      encIn (encOption encNat) Bs := by
  have h2B := computableInSpace_two_pow_of_le hB hBle hlog
  have hrun := computableInSpace_univScanRun M hinp hinp_len hS hB hN hc0 (budget_natSucc h2B)
    hSle hBle hlog
  have hcond := bg_boolAnd (snd' (snd' hrun)) (budget_natEq (fst' hrun) h2B)
  exact (budget_ite hcond (budget_optionSome (fst' (snd' hrun))) (budget_const none)).of_enc_eq
    fun x => congrArg (encOption encNat) (by simp only [univBlockLeafCount_eq])

/-- `univBlockIthBranch` is computable in space `Bs`. -/
public theorem computableInSpace_univBlockIthBranch {k : ℕ} {State α : Type} [Fintype State]
    {encIn : α ↪ List Bool} {inp : α → List Bool} {Bs S B Ncfg c₀ idx : α → ℕ}
    (M : AROSM k State)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs)
    (hN : ComputableInSpace Ncfg encIn encNat Bs)
    (hc0 : ComputableInSpace c₀ encIn encNat Bs)
    (hidx : ComputableInSpace idx encIn encNat Bs)
    (hSle : ∃ c, ∀ x, S x ≤ c * (Bs x + 1))
    (hBle : ∃ c, ∀ x, B x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace
      (fun x => univBlockIthBranch M (inp x) (S x) (B x) (Ncfg x) (c₀ x) (idx x))
      encIn (encOption encNat) Bs := by
  have h2B := computableInSpace_two_pow_of_le hB hBle hlog
  have hrun := computableInSpace_univScanRun M hinp hinp_len hS hB hN hc0 hidx hSle hBle hlog
  have hcond := bg_boolAnd (bg_boolAnd (snd' (snd' hrun)) (budget_natLt (fst' hrun) h2B))
    (budget_natEq (fst' (snd' hrun)) hidx)
  exact (budget_ite hcond (budget_optionSome (fst' hrun)) (budget_const none)).of_enc_eq
    fun x => congrArg (encOption encNat) (by simp only [univBlockIthBranch_eq])

end Papers.arxiv_2208_12543
