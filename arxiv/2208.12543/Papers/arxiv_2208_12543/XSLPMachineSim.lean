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

public import Papers.arxiv_2208_12543.XSLPMachineSimCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `PL`-Pullback of Unconditionally Sound XSLP-AROSMs

Simulates any finite-state `AROSM` on a `PL`-computed target instance using `XSLPMachineSimCore`
and `exists_compiled_AROSM_typed`, proving `decidedByXSLPAROSM_of_plReducible_sound`.
-/

namespace Papers.arxiv_2208_12543

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Turing.MultiTapeTM.ComputableInSpace

public section

/-! ### `arosmSimStep` and `PL`-pullback of unconditionally sound XSLP-AROSMs -/

/-- One macro-step of simulating a finite-state `AROSM` `M` on `encB b` via `Universal.SCfg`. -/
@[expose] noncomputable def arosmSimStep {k : ℕ} {State β : Type} [Fintype State]
    (M : AROSM k State) (encB : β ↪ List Bool) :
    Option SCfg × β → AROSMCmd (Option SCfg)
  | (none, _) => .det none (some (Universal.init (M.desc0 (canonicalStateEmb State))))
  | (some s, b) =>
    match s.state with
    | none => .halt (scfgFinalIndex s)
    | some st =>
      let sym := VirtualWord.Native.input s ((encB b)[s.inputPos - 1]?)
      let r0 := stepWith (M.desc0 (canonicalStateEmb State)) s sym
      let r1 := stepWith (M.desc1 (canonicalStateEmb State)) s sym
      let p0 := r0.2.map VirtualWord.Native.outputBit
      let p1 := r1.2.map VirtualWord.Native.outputBit
      match M.kindOfNat (canonicalStateEmb State) st with
      | .det => .det p0 (some r0.1)
      | .exist => .exist p0 (some r0.1) p1 (some r1.1)
      | .univ => .univ p0 (some r0.1) p1 (some r1.1)

private theorem log2_two_mul_add_le (a b : ℕ) :
    Nat.log2 (2 * a + 1 + b) ≤ 2 * a + Nat.log2 b + 3 := by
  rcases Nat.eq_zero_or_pos (2 * a + 1 + b) with h0 | hpos
  · omega
  · refine Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').2 ?_)
    have h1 : 2 * a + 1 < 2 ^ (2 * a + 2) := by
      have := Nat.lt_two_pow_self (n := 2 * a + 1)
      have : 2 ^ (2 * a + 1) ≤ 2 ^ (2 * a + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
    have hp1 : 2 ^ (2 * a + 2) ≤ 2 ^ (2 * a + Nat.log2 b + 3) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp2 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ (2 * a + Nat.log2 b + 3) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsum : 2 ^ (2 * a + Nat.log2 b + 3) + 2 ^ (2 * a + Nat.log2 b + 3) =
        2 ^ (2 * a + Nat.log2 b + 3 + 1) := by rw [pow_succ]; ring
    omega

private theorem encNat_succ_len_le (n : ℕ) : (encNat (n + 1)).length ≤ Nat.log2 n + 2 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (Nat.log2 n + 1) + 1 ≤ 2 ^ (Nat.log2 n + 2) := by
    rw [show Nat.log2 n + 2 = (Nat.log2 n + 1) + 1 by omega, pow_succ]
    have := Nat.two_pow_pos (Nat.log2 n + 1); omega
  omega

private theorem arosmSimStep_inTimeAndSpace {k : ℕ} {State β : Type} [Fintype State]
    (M : AROSM k State) (encB : β ↪ List Bool) :
    ∃ t c, ComputableInTimeAndSpace (arosmSimStep M encB)
      (encPair (encOption eCfg) encB) (encAROSMCmd (encOption eCfg)) t
      (fun p => c * ((encOption eCfg p.1).length + Nat.log2 (encB p.2).length + 1)) := by
  let eS := canonicalStateEmb State
  have hlog_pair : ∀ p : Option SCfg × β, Nat.log2 (encPair (encOption eCfg) encB p).length + 1 ≤
        4 * ((encOption eCfg p.1).length + Nat.log2 (encB p.2).length + 1) := by
    intro p
    simp only [length_encPair]
    have := log2_two_mul_add_le (encOption eCfg p.1).length (encB p.2).length
    omega
  let fetchBit : Option SCfg × β → Option SCfg × Option Bool := fun p =>
    match p.1 with
    | none => (none, none)
    | some s => (some s, (encB p.2)[s.inputPos - 1]?)
  have hfetch : ∃ t c, ComputableInTimeAndSpace fetchBit
      (encPair (encOption eCfg) encB) (encPair (encOption eCfg) (encOption encBool)) t
      (fun p => c * ((encOption eCfg p.1).length + Nat.log2 (encB p.2).length + 1)) := by
    let getIdx : Option SCfg → ℕ := fun opt => opt.elim 0 (fun s => s.inputPos - 1)
    have hgetIdx : ComputableInSpace getIdx (encOption eCfg) encNat
        (fun opt => (encOption eCfg opt).length) := by
      have hid := budget_id (enc := encOption eCfg) (.refl _)
      have hs := budget_optionGetD (Universal.init (M.desc0 eS)) hid
      exact (budget_ite (budget_optionIsSome hid)
        (budget_natPred (eCfg_inputPos_budget hs)) (budget_const 0)).of_enc_eq fun opt => by
          cases opt <;> rfl
    obtain ⟨t1, c1, h1⟩ := ComputableInLogSpace.frame.comp
      (ComputableInLogSpace.snd (encOption eCfg) encB)
    have h1' : ComputableInTimeAndSpace (fun p : Option SCfg × β => frame (encB p.2))
        (encPair (encOption eCfg) encB) encBits t1
        (fun p => (c1 * 4) * ((encOption eCfg p.1).length + Nat.log2 (encB p.2).length + 1)) :=
      h1.mono (fun _ => le_rfl) fun p => by
        rw [mul_assoc]; exact Nat.mul_le_mul_left c1 (hlog_pair p)
    obtain ⟨t2, c2, h2, _⟩ := hgetIdx.comp_logSpace
      (ComputableInLogSpace.fst (encOption eCfg) encB)
    have h2' : ComputableInTimeAndSpace (fun p : Option SCfg × β => getIdx p.1)
        (encPair (encOption eCfg) encB) encNat t2
        (fun p => (c2 * 5) * ((encOption eCfg p.1).length + Nat.log2 (encB p.2).length + 1)) :=
      h2.mono (fun _ => le_rfl) fun p => by
        have := hlog_pair p
        dsimp only
        rw [mul_assoc]; exact Nat.mul_le_mul_left c2 (by omega)
    obtain ⟨tp, cp, hp⟩ := its_append (encOut := encPair encBits encNat) h1' h2'
      (g := fun p : Option SCfg × β => (encB p.2, getIdx p.1)) (fun _ => rfl)
    obtain ⟨tg, cg, hg⟩ := computableInLogSpace_bitsGetElem?
    obtain ⟨cc, hbit⟩ := ComputableInTimeAndSpace.comp_space hp hg
    obtain ⟨tb, hbit_raw⟩ : ∃ tb, ComputableInTimeAndSpace
        (fun p : Option SCfg × β => (encB p.2)[getIdx p.1]?)
        (encPair (encOption eCfg) encB) (encOption encBool) tb
        (fun p => (cc * (cp + 4 * cg + 15)) *
          ((encOption eCfg p.1).length + Nat.log2 (encB p.2).length + 1)) := by
      refine ⟨_, hbit.mono (fun _ => le_rfl) fun p => ?_⟩
      have hidx_len : (encNat (getIdx p.1)).length ≤ (encOption eCfg p.1).length := by
        cases hopt : p.1 with
        | none => simp [getIdx]
        | some s =>
          simp only [getIdx, Option.elim_some, encOption_some, List.length_cons, eCfg_apply,
            length_encPair]
          have hsub : (encNat (s.inputPos - 1)).length ≤ (encNat s.inputPos).length := by
            simp only [encNat_apply, Nat.size_eq_bits_len]
            exact Nat.size_le_size (Nat.sub_le _ _)
          omega
      have hlog_mid : Nat.log2 (encPair encBits encNat (encB p.2, getIdx p.1)).length + 1 ≤
          4 * ((encOption eCfg p.1).length + Nat.log2 (encB p.2).length + 1) := by
        simp only [length_encPair, encBits_apply]
        have hle1 : 2 * (encB p.2).length + 1 + (encNat (getIdx p.1)).length ≤
            2 * (encB p.2).length + 1 + (encOption eCfg p.1).length := by omega
        have hle2 : Nat.log2 (2 * (encB p.2).length + 1 + (encNat (getIdx p.1)).length) ≤
            Nat.log2 (2 * (encB p.2).length + 1 + (encOption eCfg p.1).length) := by
          rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hle1
        have h3 : Nat.log2 (2 * (encB p.2).length + 1 + (encOption eCfg p.1).length) ≤
            (encOption eCfg p.1).length + Nat.log2 (encB p.2).length + 3 := by
          rcases Nat.eq_zero_or_pos (2 * (encB p.2).length + 1 + (encOption eCfg p.1).length) with
            h0 | hpos
          · omega
          · refine Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').2 ?_)
            set E := (encOption eCfg p.1).length
            set L := Nat.log2 (encB p.2).length
            have h1' : (encB p.2).length < 2 ^ (L + 1) := Nat.lt_log2_self
            have h2' : 2 * (encB p.2).length + 1 ≤ 2 ^ (L + 2) := by
              rw [show L + 2 = (L + 1) + 1 by omega, pow_succ]; omega
            have h3' : E < 2 ^ E := Nat.lt_two_pow_self
            have hp1 : 2 ^ (L + 2) ≤ 2 ^ (E + L + 3) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have hp2 : 2 ^ E ≤ 2 ^ (E + L + 3) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have hsum : 2 ^ (E + L + 3) + 2 ^ (E + L + 3) = 2 ^ (E + L + 3 + 1) := by
              rw [pow_succ]; ring
            omega
        omega
      have hen1 := encNat_succ_len_le (encPair (encOption eCfg) encB p).length
      have hen2 := encNat_succ_len_le (encPair encBits encNat (encB p.2, getIdx p.1)).length
      have hlp := hlog_pair p
      set X := (encOption eCfg p.1).length + Nat.log2 (encB p.2).length + 1
      have hX : 1 ≤ X := by omega
      rw [mul_assoc]
      exact Nat.mul_le_mul_left cc (by nlinarith)
    obtain ⟨t_fr, c_fr, h_fr⟩ := ComputableInLogSpace.frame.comp
      (ComputableInLogSpace.fst (encOption eCfg) encB)
    have h_fr' : ComputableInTimeAndSpace (fun p : Option SCfg × β => frame (encOption eCfg p.1))
        (encPair (encOption eCfg) encB) encBits t_fr
        (fun p => (c_fr * 4) * ((encOption eCfg p.1).length + Nat.log2 (encB p.2).length + 1)) :=
      h_fr.mono (fun _ => le_rfl) fun p => by
        rw [mul_assoc]; exact Nat.mul_le_mul_left c_fr (hlog_pair p)
    obtain ⟨t_is, c_is, h_is, _⟩ := (budget_optionIsSome
      (budget_id (enc := encOption eCfg) (.refl _))).comp_logSpace
      (ComputableInLogSpace.fst (encOption eCfg) encB)
    have h_is' : ComputableInTimeAndSpace (fun p : Option SCfg × β => p.1.isSome)
        (encPair (encOption eCfg) encB) encBool t_is
        (fun p => (c_is * 5) * ((encOption eCfg p.1).length + Nat.log2 (encB p.2).length + 1)) :=
      h_is.mono (fun _ => le_rfl) fun p => by
        have := hlog_pair p; dsimp only; rw [mul_assoc]; exact Nat.mul_le_mul_left c_is (by omega)
    obtain ⟨t_cn, c_cn, h_cn, _⟩ := budget_const (encIn := encPair (encOption eCfg) encB)
      (encB := encOption encBool)
      (Bs := fun p => (encOption eCfg p.1).length + Nat.log2 (encB p.2).length) (none : Option Bool)
    obtain ⟨t_b2, c_b2, h_b2⟩ := its_ite h_is' hbit_raw h_cn
    exact its_append (encOut := encPair (encOption eCfg) (encOption encBool)) h_fr' h_b2
      (g := fetchBit) fun ⟨opt, b⟩ => by cases opt <;> rfl
  let stepOfBit : Option SCfg × Option Bool → AROSMCmd (Option SCfg)
    | (none, _) => .det none (some (Universal.init (M.desc0 eS)))
    | (some s, bit) =>
      match s.state with
      | none => .halt (scfgFinalIndex s)
      | some st =>
        let sym := VirtualWord.Native.input s bit
        let r0 := stepWith (M.desc0 eS) s sym
        let r1 := stepWith (M.desc1 eS) s sym
        let p0 := r0.2.map VirtualWord.Native.outputBit
        let p1 := r1.2.map VirtualWord.Native.outputBit
        match M.kindOfNat eS st with
        | .det => .det p0 (some r0.1)
        | .exist => .exist p0 (some r0.1) p1 (some r1.1)
        | .univ => .univ p0 (some r0.1) p1 (some r1.1)
  have hstepOfBit : ComputableInSpace stepOfBit
      (encPair (encOption eCfg) (encOption encBool)) (encAROSMCmd (encOption eCfg))
      (fun q => (encPair (encOption eCfg) (encOption encBool) q).length) := by
    let encQ := encPair (encOption eCfg) (encOption encBool)
    have hq_opt := fst (encOption eCfg) (encOption encBool)
    have hq_bit := snd (encOption eCfg) (encOption encBool)
    have hisSome := budget_optionIsSome hq_opt
    have hs := budget_optionGetD (Universal.init (M.desc0 eS)) hq_opt
    have hst := eCfg_state_budget hs
    have hstSome := budget_optionIsSome hst
    have hstVal := budget_optionGetD 0 hst
    have hkind := budget_comp_linear M.kindCode_inSpace hstVal
    have hfin := budget_cmdHalt (encR := encOption eCfg)
      (budget_comp_linear computableInSpace_scfgFinalIndex hs)
    obtain ⟨-, hn0, he0, -, -⟩ := VirtualWord.Native.components_inSpace (M.desc0 eS)
    obtain ⟨-, hn1, he1, -, -⟩ := VirtualWord.Native.components_inSpace (M.desc1 eS)
    have hsb := budget_prod hs hq_bit
    have hs0 := budget_optionSome (budget_comp_linear hn0 hsb)
    have hs1 := budget_optionSome (budget_comp_linear hn1 hsb)
    have hheadOpt : ComputableInSpace (fun l : List Bool => l.head?) encBits (encOption encBool)
        (fun l => l.length) := by
      have hempty : ComputableInSpace (fun l : List Bool => l.isEmpty) encBits encBool
          (fun l => l.length) :=
        of_inO (ComputableInDegree.isEmpty (enc₁ := encBool) (enc := encBits)).inO_one
      have hhd : ComputableInSpace (fun l : List Bool => l.headD false) encBits encBool
          (fun l => l.length) :=
        of_inO (.of_linear (ListEncoding.headD false))
      exact (budget_ite hempty (budget_const none) (budget_optionSome hhd)).of_enc_eq fun l => by
        cases l <;> rfl
    have hp0 := budget_comp_linear hheadOpt (budget_comp_linear he0 hsb)
    have hp1 := budget_comp_linear hheadOpt (budget_comp_linear he1 hsb)
    have hcmdDet := budget_cmdDet (encR := encOption eCfg) hp0 hs0
    have hcmdEx := budget_cmdExist (encR := encOption eCfg) hp0 hs0 hp1 hs1
    have hcmdUn := budget_cmdUniv (encR := encOption eCfg) hp0 hs0 hp1 hs1
    have hboot : ComputableInSpace
        (fun _ : Option SCfg × Option Bool =>
          AROSMCmd.det none (some (Universal.init (M.desc0 eS))))
        encQ (encAROSMCmd (encOption eCfg)) (fun q => (encQ q).length) :=
      budget_const _
    have hbr := budget_ite (budget_natEq hkind (budget_const 0)) hcmdDet
      (budget_ite (budget_natEq hkind (budget_const 1)) hcmdEx hcmdUn)
    have hsomeCase := budget_ite hstSome hbr hfin
    refine (budget_ite hisSome hsomeCase hboot).of_enc_eq fun ⟨opt, bit⟩ => ?_
    cases opt with
    | none => rfl
    | some s =>
      rcases s with ⟨stOpt, inpPos, wts⟩
      cases stOpt with
      | none => rfl
      | some st =>
        have hhead : ∀ o : Option Bool, o.toList.head? = o := fun o => by cases o <;> rfl
        simp only [stepOfBit, Option.isSome_some, ↓reduceIte, Option.getD_some,
          VirtualWord.Native.machine, hhead]
        congr 1; dsimp only [eS]
        have hkd : ∀ (kd : AROSMStateKind) (a b c : AROSMCmd (Option SCfg)),
            (match kd with | .det => a | .exist => b | .univ => c) =
              if decide (kindCode kd = 0) = true then a
              else if decide (kindCode kd = 1) = true then b else c := fun kd _ _ _ => by
          cases kd <;> rfl
        exact hkd (M.kindOfNat (canonicalStateEmb State) st) _ _ _
  obtain ⟨tf, cf, hfetch'⟩ := hfetch
  obtain ⟨ts, cs, hstep', _⟩ := hstepOfBit
  obtain ⟨cc, hcomp⟩ := ComputableInTimeAndSpace.comp_space hfetch' hstep'
  have heq_fn : stepOfBit ∘ fetchBit = arosmSimStep M encB :=
    funext fun ⟨opt, b⟩ => by cases opt <;> rfl
  rw [heq_fn] at hcomp
  refine ⟨_, cc * (cf + 4 * cs + 14), hcomp.mono (fun _ => le_rfl) fun p => ?_⟩
  have hq_len : (encPair (encOption eCfg) (encOption encBool) (fetchBit p)).length ≤
      2 * (encOption eCfg p.1).length + 3 := by
    cases hopt : p.1 with
    | none => simp [fetchBit, hopt]
    | some s =>
      simp only [fetchBit, hopt, length_encPair]
      have hbit_le : (encOption encBool (encB p.2)[s.inputPos - 1]?).length ≤ 2 := by
        cases (encB p.2)[s.inputPos - 1]? <;> simp
      omega
  have hen1 : (encNat ((encPair (encOption eCfg) encB p).length + 1)).length ≤
      4 * ((encOption eCfg p.1).length + Nat.log2 (encB p.2).length + 1) + 1 := by
    have h1 := encNat_succ_len_le (encPair (encOption eCfg) encB p).length
    have h2 := hlog_pair p
    omega
  have hen2 :
      (encNat ((encPair (encOption eCfg) (encOption encBool) (fetchBit p)).length + 1)).length ≤
      2 * (encOption eCfg p.1).length + 4 := by
    have :
        (encNat ((encPair (encOption eCfg) (encOption encBool) (fetchBit p)).length + 1)).length ≤
        (encPair (encOption eCfg) (encOption encBool) (fetchBit p)).length + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self
    omega
  set X := (encOption eCfg p.1).length + Nat.log2 (encB p.2).length + 1
  have hX : 1 ≤ X := by omega
  have hcs : cs * ((encPair (encOption eCfg) (encOption encBool) (fetchBit p)).length + 1) ≤
      4 * cs * X := by
    calc cs * ((encPair (encOption eCfg) (encOption encBool) (fetchBit p)).length + 1)
        ≤ cs * (4 * X) := Nat.mul_le_mul_left cs (by dsimp only [X]; omega)
      _ = 4 * cs * X := by ring
  have hdist : (cf + 4 * cs + 14) * X = cf * X + 4 * cs * X + 14 * X := by ring
  rw [mul_assoc]
  refine Nat.mul_le_mul_left cc ?_
  dsimp only at hcs ⊢
  omega

private theorem typedProgTree_of_forallCompTree {k : ℕ} {State β : Type} [Fintype State]
    (M : AROSM k State) (encB : β ↪ List Bool) (b : β) (S : ℕ) :
    ∀ {c : M.Config (encB b)} (T : ForallCompTree M (encB b) c) (s : SCfg) (stk : List Bool),
      stk = c.output →
      AROSimInv M (canonicalStateEmb State) (encB b) S s c →
      T.workingSpace ≤ S →
      ∃ P : TypedProgTree (fun r => arosmSimStep M encB (r, b)) (some s) stk,
        (P.Accepting ↔ T.Accepting) ∧
        P.stackSize = T.stackSize ∧
        P.nondeterminism = T.nondeterminism ∧
        P.conondeterminism = T.conondeterminism ∧
        (∀ cur, TypedProgTree.alternationAux cur P = ForallCompTree.alternationAux cur T) ∧
        P.AllRegs (fun r => ∃ s' c', r = some s' ∧
          AROSimInv M (canonicalStateEmb State) (encB b) S s' c' ∧ AROSM.cfgSpace c' ≤ S) := by
  let eS := canonicalStateEmb State
  intro c T
  induction T with
  | @leaf c hfin =>
    intro s stk hstk hinv hsp
    subst hstk
    have hs_none : s.state = none := by
      have := congrArg Cfg.state hinv.toCfg_eq
      simpa [SCfg.toCfg, Cfg.map, hfin] using this
    have hstep : arosmSimStep M encB (some s, b) = .halt (scfgFinalIndex s) := by
      simp [arosmSimStep, hs_none]
    refine ⟨.halt hstep, ?_, rfl, rfl, rfl, fun _ => rfl, ⟨s, c, rfl, hinv, hsp⟩⟩
    simp only [TypedProgTree.Accepting_halt, ForallCompTree.Accepting_leaf,
      AROSM.acceptsFinal_eq, hfin, true_and, hinv.finalIndex_eq]
  | @det c q hq hk ch ih =>
    intro s stk hstk hinv hsp
    subst hstk
    have hs_st : s.state = some (eS q) := by
      have := congrArg Cfg.state hinv.toCfg_eq
      simpa [SCfg.toCfg, Cfg.map, hq] using this
    have hsp0 : AROSM.cfgSpace c ≤ S := le_trans (le_max_left _ _) hsp
    have hsp_ch : ch.workingSpace ≤ S := le_trans (le_max_right _ _) hsp
    have hsp1 : AROSM.cfgSpace (M.stepDet q c) ≤ S := by
      have hle : ∀ {x : M.Config (encB b)} (V : ForallCompTree M (encB b) x),
          AROSM.cfgSpace x ≤ V.workingSpace := by
        intro x V; cases V <;> simp [ForallCompTree.workingSpace_leaf,
          ForallCompTree.workingSpace_det, ForallCompTree.workingSpace_exist,
          ForallCompTree.workingSpace_univ]
      exact (hle ch).trans hsp_ch
    obtain ⟨hinv', hout'⟩ := hinv.stepDet M eS hq hk hsp0 hsp1
    have hsym : VirtualWord.Native.input s ((encB b)[s.inputPos - 1]?) =
        inputSymbol ((encB b).map eBit) s.inputPos := by
      simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
        VirtualWord.Native.input_read (M.desc0 eS) (encB b) s
    have hstep : arosmSimStep M encB (some s, b) =
        .det ((Universal.step (M.desc0 eS) ((encB b).map eBit) s).2.map
            VirtualWord.Native.outputBit)
          (some (Universal.step (M.desc0 eS) ((encB b).map eBit) s).1) := by
      simp [arosmSimStep, hs_st, hsym, ← step_eq_stepWith, eS, AROSM.kindOfNat_apply, hk]
    have hcout : c.output ++ ((Universal.step (M.desc0 eS) ((encB b).map eBit) s).2.map
          VirtualWord.Native.outputBit).toList = (M.stepDet q c).output := by
      rw [hout']; rfl
    obtain ⟨Pch, h1, h2, h3, h4, h5, hall⟩ := ih _ _ hcout hinv' hsp_ch
    refine ⟨.det hstep Pch, h1, by simp [TypedProgTree.stackSize_det, ForallCompTree.stackSize_det,
      h2], h3, h4, h5, ⟨⟨s, c, rfl, hinv, hsp0⟩, hall⟩⟩
  | @exist c q hq hk bit ch ih =>
    intro s stk hstk hinv hsp
    subst hstk
    have hs_st : s.state = some (eS q) := by
      have := congrArg Cfg.state hinv.toCfg_eq
      simpa [SCfg.toCfg, Cfg.map, hq] using this
    have hsp0 : AROSM.cfgSpace c ≤ S := le_trans (le_max_left _ _) hsp
    have hsp_ch : ch.workingSpace ≤ S := le_trans (le_max_right _ _) hsp
    have hsp1 : AROSM.cfgSpace (M.stepBranch q bit c) ≤ S := by
      have hle : ∀ {x : M.Config (encB b)} (V : ForallCompTree M (encB b) x),
          AROSM.cfgSpace x ≤ V.workingSpace := by
        intro x V; cases V <;> simp [ForallCompTree.workingSpace_leaf,
          ForallCompTree.workingSpace_det, ForallCompTree.workingSpace_exist,
          ForallCompTree.workingSpace_univ]
      exact (hle ch).trans hsp_ch
    obtain ⟨hinv', hout'⟩ := hinv.stepBranch M eS hq (by rw [hk]; decide) bit hsp0 hsp1
    have hsym : VirtualWord.Native.input s ((encB b)[s.inputPos - 1]?) =
        inputSymbol ((encB b).map eBit) s.inputPos := by
      simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
        VirtualWord.Native.input_read (M.desc0 eS) (encB b) s
    have hstep : arosmSimStep M encB (some s, b) =
        .exist
          ((Universal.step (M.desc0 eS) ((encB b).map eBit) s).2.map VirtualWord.Native.outputBit)
          (some (Universal.step (M.desc0 eS) ((encB b).map eBit) s).1)
          ((Universal.step (M.desc1 eS) ((encB b).map eBit) s).2.map VirtualWord.Native.outputBit)
          (some (Universal.step (M.desc1 eS) ((encB b).map eBit) s).1) := by
      simp [arosmSimStep, hs_st, hsym, ← step_eq_stepWith, eS, AROSM.kindOfNat_apply, hk]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte] at hinv' hout'
      have hcout : c.output ++ ((Universal.step (M.desc0 eS) ((encB b).map eBit) s).2.map
            VirtualWord.Native.outputBit).toList = (M.stepBranch q false c).output := by
        rw [hout']; rfl
      obtain ⟨Pch, h1, h2, h3, h4, h5, hall⟩ := ih _ _ hcout hinv' hsp_ch
      refine ⟨.exist hstep false Pch, h1, by simp [TypedProgTree.stackSize_exist,
          ForallCompTree.stackSize_exist, h2], by simp [TypedProgTree.nondeterminism_exist,
          ForallCompTree.nondeterminism_exist, h3], h4, fun cur => by simp [
          TypedProgTree.alternationAux_exist, ForallCompTree.alternationAux_exist, h5],
        ⟨⟨s, c, rfl, hinv, hsp0⟩, hall⟩⟩
    · simp only [↓reduceIte] at hinv' hout'
      have hcout : c.output ++ ((Universal.step (M.desc1 eS) ((encB b).map eBit) s).2.map
            VirtualWord.Native.outputBit).toList = (M.stepBranch q true c).output := by
        rw [hout']; rfl
      obtain ⟨Pch, h1, h2, h3, h4, h5, hall⟩ := ih _ _ hcout hinv' hsp_ch
      refine ⟨.exist hstep true Pch, h1, by simp [TypedProgTree.stackSize_exist,
          ForallCompTree.stackSize_exist, h2], by simp [TypedProgTree.nondeterminism_exist,
          ForallCompTree.nondeterminism_exist, h3], h4, fun cur => by simp [
          TypedProgTree.alternationAux_exist, ForallCompTree.alternationAux_exist, h5],
        ⟨⟨s, c, rfl, hinv, hsp0⟩, hall⟩⟩
  | @univ c q hq hk l r ihl ihr =>
    intro s stk hstk hinv hsp
    subst hstk
    have hs_st : s.state = some (eS q) := by
      have := congrArg Cfg.state hinv.toCfg_eq
      simpa [SCfg.toCfg, Cfg.map, hq] using this
    have hsp0 : AROSM.cfgSpace c ≤ S := le_trans (le_max_left _ _) hsp
    have hspl : l.workingSpace ≤ S := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hsp)
    have hspr : r.workingSpace ≤ S := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hsp)
    have hle : ∀ {x : M.Config (encB b)} (V : ForallCompTree M (encB b) x),
        AROSM.cfgSpace x ≤ V.workingSpace := by
      intro x V; cases V <;> simp [ForallCompTree.workingSpace_leaf,
        ForallCompTree.workingSpace_det, ForallCompTree.workingSpace_exist,
        ForallCompTree.workingSpace_univ]
    obtain ⟨hinvL, houtL⟩ := hinv.stepBranch M eS hq (by rw [hk]; decide) false hsp0
      ((hle l).trans hspl)
    obtain ⟨hinvR, houtR⟩ := hinv.stepBranch M eS hq (by rw [hk]; decide) true hsp0
      ((hle r).trans hspr)
    simp only [Bool.false_eq_true, ↓reduceIte] at hinvL houtL
    simp only [↓reduceIte] at hinvR houtR
    have hsym : VirtualWord.Native.input s ((encB b)[s.inputPos - 1]?) =
        inputSymbol ((encB b).map eBit) s.inputPos := by
      simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
        VirtualWord.Native.input_read (M.desc0 eS) (encB b) s
    have hstep : arosmSimStep M encB (some s, b) =
        .univ
          ((Universal.step (M.desc0 eS) ((encB b).map eBit) s).2.map VirtualWord.Native.outputBit)
          (some (Universal.step (M.desc0 eS) ((encB b).map eBit) s).1)
          ((Universal.step (M.desc1 eS) ((encB b).map eBit) s).2.map VirtualWord.Native.outputBit)
          (some (Universal.step (M.desc1 eS) ((encB b).map eBit) s).1) := by
      simp [arosmSimStep, hs_st, hsym, ← step_eq_stepWith, eS, AROSM.kindOfNat_apply, hk]
    have hcoutL : c.output ++ ((Universal.step (M.desc0 eS) ((encB b).map eBit) s).2.map
          VirtualWord.Native.outputBit).toList = (M.stepBranch q false c).output := by
      rw [houtL]; rfl
    have hcoutR : c.output ++ ((Universal.step (M.desc1 eS) ((encB b).map eBit) s).2.map
          VirtualWord.Native.outputBit).toList = (M.stepBranch q true c).output := by
      rw [houtR]; rfl
    obtain ⟨Pl, l1, l2, l3, l4, l5, hallL⟩ := ihl _ _ hcoutL hinvL hspl
    obtain ⟨Pr, r1, r2, r3, r4, r5, hallR⟩ := ihr _ _ hcoutR hinvR hspr
    refine ⟨.univ hstep Pl Pr, and_congr l1 r1, by simp [TypedProgTree.stackSize_univ,
        ForallCompTree.stackSize_univ, l2, r2], by simp [TypedProgTree.nondeterminism_univ,
        ForallCompTree.nondeterminism_univ, l3, r3], by simp [TypedProgTree.conondeterminism_univ,
        ForallCompTree.conondeterminism_univ, l4, r4], fun cur => by simp [
        TypedProgTree.alternationAux_univ, ForallCompTree.alternationAux_univ, l5, r5],
      ⟨⟨s, c, rfl, hinv, hsp0⟩, hallL, hallR⟩⟩

private theorem step_toCfg_branchTM {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (eS : State ↪ ℕ) {input : List Bool} {s : SCfg} {c : M.Config input}
    (hws : s.WellShaped k (input.map eBit))
    (hto : s.toCfg k (input.map eBit) (c.output.map eBit) = c.map eS eBit) (b : Bool) :
    let d := if b then M.desc1 eS else M.desc0 eS
    (Universal.step d (input.map eBit) s).1.WellShaped k (input.map eBit) ∧
    (Universal.step d (input.map eBit) s).1.toCfg k (input.map eBit)
      (((M.branchTM b).step c).output.map eBit) = ((M.branchTM b).step c).map eS eBit ∧
    (∀ q, c.state = some q →
      (Universal.step d (input.map eBit) s).2.map VirtualWord.Native.outputBit =
        ((M.branchTM b).tr q c.inputSymbol c.workTapeSymbols).output) := by
  dsimp only
  set d := if b then M.desc1 eS else M.desc0 eS
  have hd_eq : d = Universal.desc eS eBit (M.branchTM b) := by cases b <;> rfl
  have hstep := toCfg_step (tm := (M.branchTM b).map eS eBit) (d := d) (s := s)
    (out := c.output.map eBit) hws (fun q hq => by
      rw [hto] at hq ⊢
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
      rw [Cfg.inputSymbol_map]
      have hw : (c.map eS eBit).workTapeSymbols = Option.map eBit ∘ c.workTapeSymbols := by
        funext i; rfl
      rw [hw, hd_eq]
      exact holds_desc_local eS eBit (M.branchTM b) q' c.inputSymbol c.workTapeSymbols)
  rw [hto, MultiTapeTM.step_map] at hstep
  have hout_eq : c.output.map eBit ++ (Universal.step d (input.map eBit) s).2.toList =
      ((M.branchTM b).step c).output.map eBit := by
    have := congrArg Cfg.output hstep.1; simpa [SCfg.toCfg] using this
  refine ⟨hstep.2, by rw [← hout_eq]; exact hstep.1, fun q hq => ?_⟩
  rw [step_of_state hq] at hout_eq
  simp only [Action.apply_output, List.map_append] at hout_eq
  have htoL := List.append_cancel_left hout_eq
  have hopt : (Universal.step d (input.map eBit) s).2 =
      ((M.branchTM b).tr q c.inputSymbol c.workTapeSymbols).output.map eBit := by
    cases h1 : (Universal.step d (input.map eBit) s).2 <;>
      cases h2 : ((M.branchTM b).tr q c.inputSymbol c.workTapeSymbols).output <;> simp_all
  rw [hopt, Option.map_map]
  have hid : VirtualWord.Native.outputBit ∘ eBit = id := by funext x; cases x <;> rfl
  simp [hid]

private theorem forallCompTree_of_typedProgTree {k : ℕ} {State β : Type} [Fintype State]
    (M : AROSM k State) (encB : β ↪ List Bool) (b : β) :
    ∀ {r : Option SCfg} {stk : List Bool}
      (P : TypedProgTree (fun r => arosmSimStep M encB (r, b)) r stk)
      (s : SCfg) (c : M.Config (encB b)), r = some s → stk = c.output →
      s.WellShaped k ((encB b).map eBit) →
      s.toCfg k ((encB b).map eBit) (c.output.map eBit) = c.map (canonicalStateEmb State) eBit →
      ∃ T : ForallCompTree M (encB b) c, (T.Accepting ↔ P.Accepting) := by
  let eS := canonicalStateEmb State
  intro r stk P
  induction P with
  | @halt r stk idx h =>
    intro s c hr hstk hws hto
    subst hr hstk
    cases hst : s.state with
    | some st =>
      simp only [arosmSimStep, hst] at h
      cases hk : M.kindOfNat (canonicalStateEmb State) st <;> simp [hk] at h
    | none =>
      simp only [arosmSimStep, hst, AROSMCmd.halt.injEq] at h
      subst h
      have hfin : c.state = none := by
        have := congrArg Cfg.state hto
        simpa [SCfg.toCfg, Cfg.map, hst] using this.symm
      have hidx_eq := scfgFinalIndex_eq_of_toCfg M eS hto
      refine ⟨.leaf hfin, ?_⟩
      simp [ForallCompTree.Accepting_leaf, TypedProgTree.Accepting_halt,
        AROSM.acceptsFinal_eq, hfin, hidx_eq]
  | @det r stk p next h ch ih =>
    intro s c hr hstk hws hto
    subst hr hstk
    cases hst : s.state with
    | none => simp [arosmSimStep, hst] at h
    | some st =>
      have hc_st : ∃ q : State, c.state = some q ∧ eS q = st := by
        have := congrArg Cfg.state hto
        simp only [SCfg.toCfg, Cfg.map, hst] at this
        cases hcs : c.state with
        | none => simp [hcs] at this
        | some q => exact ⟨q, rfl, Option.some.inj (by simpa [hcs] using this.symm)⟩
      obtain ⟨q, hq, rfl⟩ := hc_st
      have hsym : VirtualWord.Native.input s ((encB b)[s.inputPos - 1]?) =
          inputSymbol ((encB b).map eBit) s.inputPos := by
        simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
          VirtualWord.Native.input_read (M.desc0 eS) (encB b) s
      simp only [arosmSimStep, hst, hsym, ← step_eq_stepWith, eS, AROSM.kindOfNat_apply] at h
      cases hk : M.kind q with
      | exist => simp [hk] at h
      | univ => simp [hk] at h
      | det =>
        simp only [hk, AROSMCmd.det.injEq] at h
        obtain ⟨hp, hnx⟩ := h
        obtain ⟨hws', hto', hout'⟩ := step_toCfg_branchTM M eS hws hto false
        simp only [Bool.false_eq_true, ↓reduceIte] at hws' hto' hout'
        have htr : (M.branchTM false).tr q c.inputSymbol c.workTapeSymbols =
            M.trDet q c.inputSymbol c.workTapeSymbols := by
          simp [AROSM.branchTM_eq, tr_ofTr, hk]
        have heq_step : (M.branchTM false).step c = M.stepDet q c := by
          rw [step_of_state hq, htr]; rfl
        rw [heq_step] at hto'
        have hp_eq : p = (M.trDet q c.inputSymbol c.workTapeSymbols).output := by
          rw [← hp, hout' q hq, htr]
        obtain ⟨Tch, t1⟩ := ih _ (M.stepDet q c) hnx.symm (by rw [hp_eq]; rfl) hws' hto'
        exact ⟨.det hq hk Tch, t1⟩
  | @exist r stk p0 p1 r0 r1 h bit ch ih =>
    intro s c hr hstk hws hto
    subst hr hstk
    cases hst : s.state with
    | none => simp [arosmSimStep, hst] at h
    | some st =>
      have hc_st : ∃ q : State, c.state = some q ∧ eS q = st := by
        have := congrArg Cfg.state hto
        simp only [SCfg.toCfg, Cfg.map, hst] at this
        cases hcs : c.state with
        | none => simp [hcs] at this
        | some q => exact ⟨q, rfl, Option.some.inj (by simpa [hcs] using this.symm)⟩
      obtain ⟨q, hq, rfl⟩ := hc_st
      have hsym : VirtualWord.Native.input s ((encB b)[s.inputPos - 1]?) =
          inputSymbol ((encB b).map eBit) s.inputPos := by
        simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
          VirtualWord.Native.input_read (M.desc0 eS) (encB b) s
      simp only [arosmSimStep, hst, hsym, ← step_eq_stepWith, eS, AROSM.kindOfNat_apply] at h
      cases hk : M.kind q with
      | det => simp [hk] at h
      | univ => simp [hk] at h
      | exist =>
        simp only [hk, AROSMCmd.exist.injEq] at h
        obtain ⟨hp0, hr0, hp1, hr1⟩ := h
        obtain ⟨hws', hto', hout'⟩ := step_toCfg_branchTM M eS hws hto bit
        have htr : (M.branchTM bit).tr q c.inputSymbol c.workTapeSymbols =
            M.trBranch q bit c.inputSymbol c.workTapeSymbols := by
          simp [AROSM.branchTM_eq, tr_ofTr, hk]
        have heq_step : (M.branchTM bit).step c = M.stepBranch q bit c := by
          rw [step_of_state hq, htr]; rfl
        rw [heq_step] at hto'
        have hr_eq : (if bit then r1 else r0) =
            some (Universal.step (if bit then M.desc1 eS else M.desc0 eS)
              ((encB b).map eBit) s).1 := by
          cases bit <;> simp [hr0.symm, hr1.symm, eS]
        have hp_eq : (if bit then p1 else p0) =
            (M.trBranch q bit c.inputSymbol c.workTapeSymbols).output := by
          cases bit
          · simp only [Bool.false_eq_true, ↓reduceIte] at hout' ⊢
            rw [← hp0, hout' q hq, htr]
          · simp only [↓reduceIte] at hout' ⊢
            rw [← hp1, hout' q hq, htr]
        obtain ⟨Tch, t1⟩ := ih _ (M.stepBranch q bit c) hr_eq (by rw [hp_eq]; rfl) hws' hto'
        exact ⟨.exist hq hk bit Tch, t1⟩
  | @univ r stk p0 p1 r0 r1 h l r' ihl ihr =>
    intro s c hr hstk hws hto
    subst hr hstk
    cases hst : s.state with
    | none => simp [arosmSimStep, hst] at h
    | some st =>
      have hc_st : ∃ q : State, c.state = some q ∧ eS q = st := by
        have := congrArg Cfg.state hto
        simp only [SCfg.toCfg, Cfg.map, hst] at this
        cases hcs : c.state with
        | none => simp [hcs] at this
        | some q => exact ⟨q, rfl, Option.some.inj (by simpa [hcs] using this.symm)⟩
      obtain ⟨q, hq, rfl⟩ := hc_st
      have hsym : VirtualWord.Native.input s ((encB b)[s.inputPos - 1]?) =
          inputSymbol ((encB b).map eBit) s.inputPos := by
        simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
          VirtualWord.Native.input_read (M.desc0 eS) (encB b) s
      simp only [arosmSimStep, hst, hsym, ← step_eq_stepWith, eS, AROSM.kindOfNat_apply] at h
      cases hk : M.kind q with
      | det => simp [hk] at h
      | exist => simp [hk] at h
      | univ =>
        simp only [hk, AROSMCmd.univ.injEq] at h
        obtain ⟨hp0, hr0, hp1, hr1⟩ := h
        obtain ⟨hwsL, htoL, houtL⟩ := step_toCfg_branchTM M eS hws hto false
        obtain ⟨hwsR, htoR, houtR⟩ := step_toCfg_branchTM M eS hws hto true
        simp only [Bool.false_eq_true, ↓reduceIte] at hwsL htoL houtL
        simp only [↓reduceIte] at hwsR htoR houtR
        have htrL : (M.branchTM false).tr q c.inputSymbol c.workTapeSymbols =
            M.trBranch q false c.inputSymbol c.workTapeSymbols := by
          simp [AROSM.branchTM_eq, tr_ofTr, hk]
        have htrR : (M.branchTM true).tr q c.inputSymbol c.workTapeSymbols =
            M.trBranch q true c.inputSymbol c.workTapeSymbols := by
          simp [AROSM.branchTM_eq, tr_ofTr, hk]
        have heqL : (M.branchTM false).step c = M.stepBranch q false c := by
          rw [step_of_state hq, htrL]; rfl
        have heqR : (M.branchTM true).step c = M.stepBranch q true c := by
          rw [step_of_state hq, htrR]; rfl
        rw [heqL] at htoL
        rw [heqR] at htoR
        obtain ⟨Tl, l1⟩ := ihl _ (M.stepBranch q false c) hr0.symm
          (by rw [← hp0, houtL q hq, htrL]; rfl) hwsL htoL
        obtain ⟨Tr, r1'⟩ := ihr _ (M.stepBranch q true c) hr1.symm
          (by rw [← hp1, houtR q hq, htrR]; rfl) hwsR htoR
        exact ⟨.univ hq hk Tl Tr, and_congr l1 r1'⟩

/-- **`DecidedByXSLPAROSM` pullback from an unconditionally sound XSLP-AROSM**: if `(A, κA)`
reduces in parameterized logspace to `(B, κB)` and `(B, κB)` is decided by an unconditionally sound
finite-state AROSM `M` within the XSLP resource bounds, then `(A, κA)` is decided by a finite-state
AROSM within the XSLP resource bounds. -/
theorem decidedByXSLPAROSM_of_plReducible_sound {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {B : Set β}
    (hred : PLReducible encA encB κA κB A B)
    {kM : ℕ} {StateM : Type} [Finite StateM] (M : AROSM kM StateM)
    {fB : ℕ → ℕ} {dB : ℕ} (hfB_comp : ComputableNat fB)
    (hM_sound : ∀ b : β,
      (∃ T : ForallCompTree M (encB b) (M.initCfg (encB b)), T.Accepting) → b ∈ B)
    (hM_compl : ∀ b : β, b ∈ B →
      ∃ T : ForallCompTree M (encB b) (M.initCfg (encB b)), T.Accepting ∧
        T.workingSpace ≤ fB (κB b) + dB * (Nat.log2 (encB b).length + 1) ∧
        T.stackSize ≤ fB (κB b) * (Nat.log2 (encB b).length + 1) ∧
        T.nondeterminism ≤ fB (κB b) * (Nat.log2 (encB b).length + 1) ∧
        T.conondeterminism ≤ fB (κB b) + dB * (Nat.log2 (encB b).length + 1) ∧
        T.alternation ≤ fB (κB b)) :
    DecidedByXSLPAROSM encA κA A := by
  obtain ⟨f, gP, hgP_comp, hf_pl, hf_k, hf_mem⟩ := hred
  let := Fintype.ofFinite StateM
  let eS := canonicalStateEmb StateM
  let liftF : Option SCfg × α → Option SCfg × β := fun p => (p.1, f p.2)
  obtain ⟨Flen, cLen, hFlen_comp, hlenB⟩ := hf_pl.fpt_length
  obtain ⟨tf, Ff, cf, hFf_comp, hf_tm⟩ := hf_pl
  have hlog_pair : ∀ (p : Option SCfg × α), Nat.log2 (encPair (encOption eCfg) encA p).length + 1 ≤
        4 * ((encOption eCfg p.1).length + Nat.log2 (encA p.2).length + 1) := by
    intro p
    simp only [length_encPair]
    have := log2_two_mul_add_le (encOption eCfg p.1).length (encA p.2).length
    omega
  have hlogB_add : ∀ a : α, Nat.log2 (encB (f a)).length + 1 ≤
      Nat.size (Flen (κA a) + 1) + (cLen + 2) * (Nat.log2 (encA a).length + 1) := by
    intro a
    have hb := hlenB a
    have h1 : Flen (κA a) < 2 ^ Nat.size (Flen (κA a) + 1) :=
      lt_of_le_of_lt (Nat.le_succ _) (Nat.lt_size_self _)
    have h2 : ((encA a).length + 1) ^ cLen ≤ 2 ^ (cLen * (Nat.log2 (encA a).length + 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_log2_self cLen
    have hlt : (encB (f a)).length <
        2 ^ (Nat.size (Flen (κA a) + 1) + cLen * (Nat.log2 (encA a).length + 1)) := by
      have hpos : 0 < 2 ^ (cLen * (Nat.log2 (encA a).length + 1)) := Nat.two_pow_pos _
      calc (encB (f a)).length
          ≤ Flen (κA a) * ((encA a).length + 1) ^ cLen := hb
        _ ≤ Flen (κA a) * 2 ^ (cLen * (Nat.log2 (encA a).length + 1)) := Nat.mul_le_mul_left _ h2
        _ < 2 ^ Nat.size (Flen (κA a) + 1) * 2 ^ (cLen * (Nat.log2 (encA a).length + 1)) :=
            Nat.mul_lt_mul_of_pos_right h1 hpos
        _ = 2 ^ (Nat.size (Flen (κA a) + 1) + cLen * (Nat.log2 (encA a).length + 1)) :=
            (pow_add ..).symm
    rcases Nat.eq_zero_or_pos (encB (f a)).length with h0 | hpos
    · rw [h0]
      have hpos1 : 1 ≤ (cLen + 2) * (Nat.log2 (encA a).length + 1) :=
        Nat.mul_pos (by omega) (Nat.succ_pos _)
      simp only [Nat.log2_zero]; omega
    · have hlg := (Nat.log2_lt hpos.ne').2 hlt
      have hL : 1 ≤ Nat.log2 (encA a).length + 1 := Nat.succ_pos _
      nlinarith
  have hliftF : ∃ t c, ComputableInTimeAndSpace liftF
      (encPair (encOption eCfg) encA) (encPair (encOption eCfg) encB) t
      (fun p => c * ((encOption eCfg p.1).length + Ff (κA p.2) +
        Nat.log2 (encA p.2).length + 1)) := by
    obtain ⟨t1, c1, h1⟩ := ComputableInLogSpace.frame.comp
      (ComputableInLogSpace.fst (encOption eCfg) encA)
    have h1' : ComputableInTimeAndSpace (fun p : Option SCfg × α => frame (encOption eCfg p.1))
        (encPair (encOption eCfg) encA) encBits t1
        (fun p => (c1 * 4) * ((encOption eCfg p.1).length + Ff (κA p.2) +
          Nat.log2 (encA p.2).length + 1)) := by
      refine h1.mono (fun _ => le_rfl) fun p => ?_
      have := hlog_pair p
      rw [mul_assoc]; exact Nat.mul_le_mul_left c1 (by omega)
    obtain ⟨t2, c2, h2⟩ := ComputableInLogSpace.snd (encOption eCfg) encA
    obtain ⟨cc, h2f⟩ := ComputableInTimeAndSpace.comp_space h2 hf_tm
    obtain ⟨t2f, h2'⟩ : ∃ t2f, ComputableInTimeAndSpace (fun p : Option SCfg × α => f p.2)
        (encPair (encOption eCfg) encA) encB t2f
        (fun p => (cc * (4 * c2 + cf + 10)) * ((encOption eCfg p.1).length + Ff (κA p.2) +
          Nat.log2 (encA p.2).length + 1)) := by
      refine ⟨_, h2f.mono (fun _ => le_rfl) fun p => ?_⟩
      have hlp := hlog_pair p
      have hen1 := encNat_succ_len_le (encPair (encOption eCfg) encA p).length
      have hen2 := encNat_succ_len_le (encA p.2).length
      rw [mul_assoc]
      exact Nat.mul_le_mul_left cc (by nlinarith)
    exact its_append (encOut := encPair (encOption eCfg) encB) h1' h2' (g := liftF) (fun _ => rfl)
  obtain ⟨tl, cl, hlift⟩ := hliftF
  obtain ⟨ts, cs, hsim⟩ := arosmSimStep_inTimeAndSpace M encB
  obtain ⟨cc, hstep_comp⟩ := ComputableInTimeAndSpace.comp_space hlift hsim
  obtain ⟨k', State', hfin', M', cC, _, hfwd, hbwd⟩ := exists_compiled_AROSM_typed
    (r₀ := (none : Option SCfg)) (encOption_none (enc := eCfg)) hstep_comp
  let maxFB : ℕ → ℕ := fun k => ∑ j ∈ Finset.range (gP k + 1), fB j
  have hmaxFB_comp : ComputableNat maxFB :=
    hfB_comp.sum_range.comp (hgP_comp.add (ComputableNat.const 1))
  have hmaxFB_ge : ∀ a : α, fB (κB (f a)) ≤ maxFB (κA a) := fun a =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hf_k a)))
  let Fsz : ℕ → ℕ := fun k => Nat.size (Flen k + 1)
  have hFsz_comp : ComputableNat Fsz :=
    ComputableNat.size.comp (hFlen_comp.add (ComputableNat.const 1))
  let D := M.descBound eS
  let K_cfg : ℕ := 2 * D + 3 + 1 + 12 * (2 * D + 5) * kM + kM + 10
  let C_sp : ℕ := cC * (cc * (cl + cs + 10) + 1) + 10
  let fA : ℕ → ℕ := fun k =>
    (C_sp + 4) * (10 * K_cfg * (maxFB k + dB * Fsz k + Fsz k + 1) +
      Ff k + Fsz k + maxFB k * (Fsz k + cLen + 2) + dB * Fsz k + 10)
  let dA : ℕ :=
    (C_sp + 4) * (10 * K_cfg * (dB * (cLen + 2) + (cLen + 2) + 2) + (cLen + 2) +
      dB * (cLen + 2) + 20)
  have hfA_comp : ComputableNat fA := by
    have h1 := (hmaxFB_comp.add ((ComputableNat.const dB).mul hFsz_comp)).add
      (hFsz_comp.add (ComputableNat.const 1))
    have h2 := ((ComputableNat.const (10 * K_cfg)).mul h1).add hFf_comp
    have h3 := (h2.add hFsz_comp).add
      (hmaxFB_comp.mul (hFsz_comp.add (ComputableNat.const (cLen + 2))))
    have h4 := (h3.add ((ComputableNat.const dB).mul hFsz_comp)).add (ComputableNat.const 10)
    exact (ComputableNat.const (C_sp + 4)).mul h4
  refine ⟨k', State', hfin', M', fA, dA, hfA_comp, fun a => ?_⟩
  rw [hf_mem a]
  constructor
  · intro hfb
    obtain ⟨T, hacc, hsp, hst, hnd, hco, halt⟩ := hM_compl (f a) hfb
    set S_B := fB (κB (f a)) + dB * (Nat.log2 (encB (f a)).length + 1)
    set L_A := Nat.log2 (encA a).length + 1
    set L_B := Nat.log2 (encB (f a)).length + 1
    have hLB_le : L_B ≤ Fsz (κA a) + (cLen + 2) * L_A := hlogB_add a
    have hfB_le : fB (κB (f a)) ≤ maxFB (κA a) := hmaxFB_ge a
    have hSB_le : S_B ≤ maxFB (κA a) + dB * Fsz (κA a) + dB * (cLen + 2) * L_A := by
      have hmul : dB * L_B ≤ dB * Fsz (κA a) + dB * (cLen + 2) * L_A := by
        calc dB * L_B ≤ dB * (Fsz (κA a) + (cLen + 2) * L_A) := Nat.mul_le_mul_left dB hLB_le
          _ = dB * Fsz (κA a) + dB * (cLen + 2) * L_A := by ring
      dsimp only [S_B, L_B] at hmul ⊢; omega
    obtain ⟨P0, p1, p2, p3, p4, p5, hall0⟩ := typedProgTree_of_forallCompTree M encB (f a) S_B T
      (Universal.init (M.desc0 eS)) [] rfl (AROSimInv.init M eS (encB (f a)) S_B) hsp
    have hboot : (arosmSimStep M encB ∘ liftF) (none, a) =
        .det none (some (Universal.init (M.desc0 eS))) := rfl
    let P : TypedProgTree (fun r => (arosmSimStep M encB ∘ liftF) (r, a)) none [] :=
      .det hboot P0
    set S_A := fA (κA a) + dA * L_A
    have heCfg_bound : ∀ (s : SCfg) (c : M.Config (encB (f a))),
        AROSimInv M eS (encB (f a)) S_B s c → AROSM.cfgSpace c ≤ S_B →
        (eCfg s).length ≤ K_cfg * (S_B + L_B + 1) := by
      intro s c hinv hsp_c
      have hlen := hinv.length_eCfg_le M eS hsp_c
      have henB := encNat_succ_len_le (encB (f a)).length
      have ht1 : 3 * (2 * D + 5) * 2 * (kM * (2 * S_B + 1)) ≤
          12 * (2 * D + 5) * kM * (S_B + L_B + 1) := by
        have h1 : 3 * (2 * D + 5) * 2 * (kM * (2 * S_B + 1)) =
            6 * (2 * D + 5) * kM * (2 * S_B + 1) := by ring
        have h2 : 12 * (2 * D + 5) * kM * (S_B + L_B + 1) =
            6 * (2 * D + 5) * kM * (2 * (S_B + L_B + 1)) := by ring
        rw [h1, h2]; exact Nat.mul_le_mul_left _ (by omega)
      have ht2 : 2 * D + 3 + 2 * (encNat ((encB (f a)).length + 1)).length + 1 + kM ≤
          (2 * D + 3 + 1 + kM + 10) * (S_B + L_B + 1) := by
        have h4 : (2 * D + 3 + 1 + kM + 10) * 1 + 2 * (L_B + 1) ≤
            (2 * D + 3 + 1 + kM + 10) * (S_B + L_B + 1) := by
          have hL1 : 1 ≤ L_B := Nat.succ_pos _
          have h2le : 2 * (L_B + 1) ≤ 4 * L_B := by omega
          have hmul : 4 * L_B ≤ (2 * D + 3 + 1 + kM + 10) * (S_B + L_B) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hdist : (2 * D + 3 + 1 + kM + 10) * (S_B + L_B + 1) =
              (2 * D + 3 + 1 + kM + 10) * (S_B + L_B) + (2 * D + 3 + 1 + kM + 10) * 1 := by ring
          omega
        dsimp only [L_B] at h4 ⊢; omega
      have hKdist : K_cfg * (S_B + L_B + 1) =
          (2 * D + 3 + 1 + kM + 10) * (S_B + L_B + 1) +
            12 * (2 * D + 5) * kM * (S_B + L_B + 1) := by dsimp only [K_cfg]; ring
      unfold cfgSpaceBound at hlen
      dsimp only [D] at hlen ht1 ht2 hKdist ⊢
      omega
    have hE_bound : ∀ (r : Option SCfg),
        (r = none ∨ ∃ s c, r = some s ∧ AROSimInv M eS (encB (f a)) S_B s c ∧
          AROSM.cfgSpace c ≤ S_B) →
        (encOption eCfg r).length ≤ K_cfg * (S_B + L_B + 1) + 1 := by
      rintro r (rfl | ⟨s, c, rfl, hinv, hsp_c⟩)
      · simp
      · simp only [encOption_some, List.length_cons]
        have := heCfg_bound s c hinv hsp_c; omega
    have hreg_ok : ∀ r : Option SCfg,
        (r = none ∨ ∃ s c, r = some s ∧ AROSimInv M eS (encB (f a)) S_B s c ∧
          AROSM.cfgSpace c ≤ S_B) →
        cC * (cc * (cl * ((encOption eCfg r).length + Ff (κA a) + Nat.log2 (encA a).length + 1) +
            cs * ((encOption eCfg (liftF (r, a)).1).length +
              Nat.log2 (encB (liftF (r, a)).2).length + 1) +
            (encNat ((encPair (encOption eCfg) encA (r, a)).length + 1)).length +
            (encNat ((encPair (encOption eCfg) encB (liftF (r, a))).length + 1)).length + 1) +
          1) ≤ S_A ∧
        2 * (encOption eCfg r).length + 2 ≤ S_A ∧
        (encCmdBits (encOption eCfg) ((arosmSimStep M encB ∘ liftF) (r, a))).length + 2 ≤ S_A := by
      intro r hr
      set E := (encOption eCfg r).length
      have hE : E ≤ K_cfg * (S_B + L_B + 1) + 1 := hE_bound r hr
      have hEA : (encNat ((encPair (encOption eCfg) encA (r, a)).length + 1)).length ≤
          2 * E + L_A + 4 := by
        have h1 := encNat_succ_len_le (encPair (encOption eCfg) encA (r, a)).length
        have h2 := log2_two_mul_add_le E (encA a).length
        simp only [length_encPair] at h1 ⊢
        dsimp only [E, L_A] at h2 ⊢
        omega
      have hEB : (encNat ((encPair (encOption eCfg) encB (r, f a)).length + 1)).length ≤
          2 * E + L_B + 4 := by
        have h1 := encNat_succ_len_le (encPair (encOption eCfg) encB (r, f a)).length
        have h2 := log2_two_mul_add_le E (encB (f a)).length
        simp only [length_encPair] at h1 ⊢
        dsimp only [E, L_B] at h2 ⊢
        omega
      have hK_le4 : K_cfg * (S_B + L_B + 1) ≤ 4 * K_cfg * (S_B + L_B + 2) := by
        have h1 : K_cfg * (S_B + L_B + 1) ≤ K_cfg * (S_B + L_B + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : K_cfg * (S_B + L_B + 2) ≤ 4 * K_cfg * (S_B + L_B + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        exact h1.trans h2
      have hcmd_len : (encCmdBits (encOption eCfg) ((arosmSimStep M encB ∘ liftF) (r, a))).length ≤
          4 * K_cfg * (S_B + L_B + 2) + 20 := by
        rcases hr with rfl | ⟨s, c, rfl, hinv, hsp_c⟩
        · have hinit_le : (eCfg (Universal.init (M.desc0 (canonicalStateEmb StateM)))).length ≤
              K_cfg * (S_B + L_B + 1) :=
            heCfg_bound _ _ (AROSimInv.init M eS (encB (f a)) S_B) (by
              simp [AROSM.initCfg_eq, AROSM.cfgSpace_eq])
          have hinit_le2 : 2 * (eCfg (Universal.init (M.desc0 (canonicalStateEmb StateM)))).length ≤
              4 * K_cfg * (S_B + L_B + 2) := by
            have hmul : 2 * (K_cfg * (S_B + L_B + 1)) ≤ 4 * K_cfg * (S_B + L_B + 2) := by
              have : 2 * (K_cfg * (S_B + L_B + 1)) = (2 * K_cfg) * (S_B + L_B + 1) := by ring
              rw [this]; exact Nat.mul_le_mul (by omega) (by omega)
            omega
          simp only [Function.comp_apply, liftF, arosmSimStep, encCmdBits_det, encPush_none,
            encOption_some, List.length_append, List.length_cons, List.length_nil, length_frame]
          omega
        · dsimp only [Function.comp_apply, liftF, arosmSimStep]
          cases hst_s : s.state with
          | none =>
            have hfb_le : tapeFirstBlank (s.workTapes.getD 0 .blank) ≤ (eCfg s).length := by
              have h1 := (tapeFirstBlank_spec (s.workTapes.getD 0 .blank)).2.2
              have hlen_r : (s.workTapes.getD 0 .blank).right.length ≤
                  (encList eSym (s.workTapes.getD 0 .blank).right).length :=
                length_le_length_encList eSym _
              have ht_le : (eTape (s.workTapes.getD 0 .blank)).length ≤ (eCfg s).length := by
                have hp : 0 < s.workTapes.length := by
                  rw [hinv.wellShaped.length_workTapes]; exact M.tapesPos
                have hget : s.workTapes.getD 0 .blank = s.workTapes[0] := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl
                rw [hget]
                have hmem := length_le_encList_of_mem eTape (List.getElem_mem hp)
                simp only [eCfg_apply, length_encPair]
                omega
              simp only [eTape_apply, length_encPair] at ht_le
              omega
            have hidx_len : (encNat (scfgFinalIndex s)).length ≤ (eCfg s).length := by
              rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
              have hlt_pow : ∀ bs : List Bool, AROSM.bitsToNat bs < 2 ^ bs.length := by
                intro bs
                induction bs with
                | nil => simp [AROSM.bitsToNat_nil]
                | cons x xs ih =>
                  simp only [AROSM.bitsToNat_cons, List.length_cons, pow_succ]
                  cases x <;> simp <;> omega
              calc scfgFinalIndex s
                  < 2 ^ ((List.range (tapeFirstBlank (s.workTapes.getD 0 .blank))).map _).length :=
                    hlt_pow _
                _ = 2 ^ tapeFirstBlank (s.workTapes.getD 0 .blank) := by simp
                _ ≤ 2 ^ (eCfg s).length := Nat.pow_le_pow_right (by norm_num) hfb_le
            have hEs := heCfg_bound s c hinv hsp_c
            simp only [encCmdBits_halt, List.length_append, List.length_cons, List.length_nil]
            omega
          | some st =>
            have hstep_le : ∀ bit : Bool, (eCfg (stepWith (if bit then M.desc1 eS else M.desc0 eS) s
                  (VirtualWord.Native.input s ((encB (f a))[s.inputPos - 1]?))).1).length ≤
                K_cfg * (S_B + L_B + 2) := by
              intro bit
              have hsym : VirtualWord.Native.input s ((encB (f a))[s.inputPos - 1]?) =
                  inputSymbol ((encB (f a)).map eBit) s.inputPos := by
                simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
                  VirtualWord.Native.input_read (M.desc0 eS) (encB (f a)) s
              rw [hsym, ← step_eq_stepWith]
              have hsp_next : AROSM.cfgSpace ((M.branchTM bit).step c) ≤ S_B + 1 := by
                rw [AROSM.cfgSpace_le_iff]
                intro i
                cases hcs : c.state with
                | none =>
                  rw [step_of_halt hcs]
                  have := AROSM.cfgSpace_le_iff.mp hsp_c i; omega
                | some q =>
                  rw [step_of_state hcs]
                  simp only [Action.apply_workTapePos]
                  have := AROSM.cfgSpace_le_iff.mp hsp_c i
                  generalize (((M.branchTM bit).tr q c.inputSymbol c.workTapeSymbols).workTapes i).2
                    = mv
                  cases mv <;> simp [SignType.cast] <;> omega
              have hinv_weak : AROSimInv M eS (encB (f a)) (S_B + 1) s c :=
                ⟨hinv.wellShaped, hinv.toCfg_eq, hinv.state_le, hinv.val_le, fun i hi =>
                  (hinv.covered i hi).mono (Finset.Icc_subset_Icc (by omega) (by omega))⟩
              have hinv_next := (hinv_weak.step_branchTM M eS bit (by omega) hsp_next).1
              have hlen := hinv_next.length_eCfg_le M eS hsp_next
              have henB := encNat_succ_len_le (encB (f a)).length
              have ht1 : 3 * (2 * D + 5) * 2 * (kM * (2 * (S_B + 1) + 1)) ≤
                  12 * (2 * D + 5) * kM * (S_B + L_B + 2) := by
                have h1 : 3 * (2 * D + 5) * 2 * (kM * (2 * (S_B + 1) + 1)) =
                    6 * (2 * D + 5) * kM * (2 * S_B + 3) := by ring
                have h2 : 12 * (2 * D + 5) * kM * (S_B + L_B + 2) =
                    6 * (2 * D + 5) * kM * (2 * (S_B + L_B + 2)) := by ring
                rw [h1, h2]; exact Nat.mul_le_mul_left _ (by dsimp only [L_B]; omega)
              have ht2 : 2 * D + 3 + 2 * (encNat ((encB (f a)).length + 1)).length + 1 + kM ≤
                  (2 * D + 3 + 1 + kM + 10) * (S_B + L_B + 2) := by
                have h4 : (2 * D + 3 + 1 + kM + 10) * 1 + 2 * (L_B + 1) ≤
                    (2 * D + 3 + 1 + kM + 10) * (S_B + L_B + 2) := by
                  have : 2 * (L_B + 1) ≤ (2 * D + 3 + 1 + kM + 10) * (S_B + L_B + 1) :=
                    Nat.mul_le_mul (by omega) (by omega)
                  have hdist : (2 * D + 3 + 1 + kM + 10) * (S_B + L_B + 2) =
                      (2 * D + 3 + 1 + kM + 10) * (S_B + L_B + 1) +
                        (2 * D + 3 + 1 + kM + 10) * 1 := by ring
                  omega
                dsimp only [L_B] at h4 ⊢; omega
              have hKdist : K_cfg * (S_B + L_B + 2) =
                  (2 * D + 3 + 1 + kM + 10) * (S_B + L_B + 2) +
                    12 * (2 * D + 5) * kM * (S_B + L_B + 2) := by dsimp only [K_cfg]; ring
              unfold cfgSpaceBound at hlen
              dsimp only [D] at hlen ht1 ht2 hKdist ⊢
              omega
            have h0 := hstep_le false; simp only [Bool.false_eq_true, ↓reduceIte, eS] at h0
            have h1 := hstep_le true; simp only [↓reduceIte, eS] at h1
            have hp_len : ∀ o : Option Bool, (encPush o).length = 2 := by
              intro o; cases o with | none => rfl | some x => cases x <;> rfl
            have h4eq : 4 * K_cfg * (S_B + L_B + 2) = 4 * (K_cfg * (S_B + L_B + 2)) := by ring
            cases hk : M.kindOfNat (canonicalStateEmb StateM) st <;>
              simp only [hk, encCmdBits_det, encCmdBits_exist, encCmdBits_univ,
                encOption_some, List.length_append, List.length_cons,
                List.length_nil, length_frame, hp_len] <;> omega
      set Z := 10 * K_cfg * (S_B + L_B + 2) + Ff (κA a) + L_A + L_B + 10
      have hSA_big : (C_sp + 4) * Z ≤ S_A := by
        have hL1 : 1 ≤ L_A := Nat.succ_pos _
        have h1 : S_B + L_B + 2 ≤
            (maxFB (κA a) + dB * Fsz (κA a) + Fsz (κA a) + 1) +
            (dB * (cLen + 2) + (cLen + 2) + 2) * L_A := by
          have hmul : (dB * (cLen + 2) + (cLen + 2) + 2) * L_A =
              dB * (cLen + 2) * L_A + (cLen + 2) * L_A + 2 * L_A := by ring
          omega
        have hKmul : 10 * K_cfg * (S_B + L_B + 2) ≤
            10 * K_cfg * (maxFB (κA a) + dB * Fsz (κA a) + Fsz (κA a) + 1) +
            10 * K_cfg * (dB * (cLen + 2) + (cLen + 2) + 2) * L_A := by
          calc 10 * K_cfg * (S_B + L_B + 2)
              ≤ 10 * K_cfg * ((maxFB (κA a) + dB * Fsz (κA a) + Fsz (κA a) + 1) +
                  (dB * (cLen + 2) + (cLen + 2) + 2) * L_A) :=
                Nat.mul_le_mul_left _ h1
            _ = 10 * K_cfg * (maxFB (κA a) + dB * Fsz (κA a) + Fsz (κA a) + 1) +
                  10 * K_cfg * (dB * (cLen + 2) + (cLen + 2) + 2) * L_A := by ring
        have hS_eq : S_A = (C_sp + 4) *
            ((10 * K_cfg * (maxFB (κA a) + dB * Fsz (κA a) + Fsz (κA a) + 1) +
                Ff (κA a) + Fsz (κA a) + maxFB (κA a) * (Fsz (κA a) + cLen + 2) +
                dB * Fsz (κA a) + 10) +
              (10 * K_cfg * (dB * (cLen + 2) + (cLen + 2) + 2) + (cLen + 2) +
                dB * (cLen + 2) + 20) * L_A) := by
          dsimp only [S_A, fA, dA]; ring
        rw [hS_eq]
        refine Nat.mul_le_mul_left (C_sp + 4) ?_
        have hdist : (10 * K_cfg * (dB * (cLen + 2) + (cLen + 2) + 2) + (cLen + 2) +
              dB * (cLen + 2) + 20) * L_A =
            10 * K_cfg * (dB * (cLen + 2) + (cLen + 2) + 2) * L_A +
              (cLen + 2) * L_A + dB * (cLen + 2) * L_A + 20 * L_A := by ring
        dsimp only [Z]
        omega
      have hK1 : 1 ≤ K_cfg := by dsimp only [K_cfg]; omega
      have hE_le_Z : E + Ff (κA a) + L_A + L_B ≤ Z := by
        dsimp only [Z]
        have h1 : K_cfg * (S_B + L_B + 1) ≤ 10 * K_cfg * (S_B + L_B + 2) := by
          calc K_cfg * (S_B + L_B + 1) ≤ K_cfg * (S_B + L_B + 2) :=
                Nat.mul_le_mul_left _ (by omega)
            _ ≤ 10 * K_cfg * (S_B + L_B + 2) :=
                Nat.mul_le_mul_right _ (by omega)
        omega
      have hZ_le_SA : 4 * Z ≤ S_A :=
        (Nat.mul_le_mul_right Z (by omega : 4 ≤ C_sp + 4)).trans hSA_big
      refine ⟨?_, ?_, ?_⟩
      · have hZ : 10 ≤ Z := by dsimp only [Z]; omega
        have hcl_le : cl * (E + Ff (κA a) + Nat.log2 (encA a).length + 1) ≤ cl * Z :=
          Nat.mul_le_mul_left cl (by dsimp only [L_A] at hE_le_Z; omega)
        have hcs_le : cs * (E + Nat.log2 (encB (f a)).length + 1) ≤ cs * Z :=
          Nat.mul_le_mul_left cs (by dsimp only [L_B] at hE_le_Z; omega)
        have hrem : (encNat ((encPair (encOption eCfg) encA (r, a)).length + 1)).length +
            (encNat ((encPair (encOption eCfg) encB (r, f a)).length + 1)).length + 1 ≤ 10 * Z := by
          omega
        have hsum : cl * (E + Ff (κA a) + Nat.log2 (encA a).length + 1) +
            cs * (E + Nat.log2 (encB (f a)).length + 1) +
            (encNat ((encPair (encOption eCfg) encA (r, a)).length + 1)).length +
            (encNat ((encPair (encOption eCfg) encB (r, f a)).length + 1)).length + 1 ≤
            (cl + cs + 10) * Z := by
          calc _ ≤ cl * Z + cs * Z + 10 * Z := by omega
            _ = (cl + cs + 10) * Z := by ring
        have hmul1 : cc * (cl * (E + Ff (κA a) + Nat.log2 (encA a).length + 1) +
            cs * (E + Nat.log2 (encB (f a)).length + 1) +
            (encNat ((encPair (encOption eCfg) encA (r, a)).length + 1)).length +
            (encNat ((encPair (encOption eCfg) encB (r, f a)).length + 1)).length + 1) + 1 ≤
            (cc * (cl + cs + 10) + 1) * Z := by
          calc _ ≤ cc * ((cl + cs + 10) * Z) + 1 :=
                Nat.add_le_add_right (Nat.mul_le_mul_left cc hsum) 1
            _ ≤ cc * ((cl + cs + 10) * Z) + Z := by omega
            _ = (cc * (cl + cs + 10) + 1) * Z := by ring
        have hinner : cC * (cc * (cl * (E + Ff (κA a) + Nat.log2 (encA a).length + 1) +
              cs * (E + Nat.log2 (encB (f a)).length + 1) +
              (encNat ((encPair (encOption eCfg) encA (r, a)).length + 1)).length +
              (encNat ((encPair (encOption eCfg) encB (r, f a)).length + 1)).length + 1) + 1) ≤
            C_sp * Z := by
          calc _ ≤ cC * ((cc * (cl + cs + 10) + 1) * Z) := Nat.mul_le_mul_left cC hmul1
            _ = (cC * (cc * (cl + cs + 10) + 1)) * Z := by ring
            _ ≤ C_sp * Z := Nat.mul_le_mul_right Z (by dsimp only [C_sp]; omega)
        exact hinner.trans ((Nat.mul_le_mul_right Z (by omega : C_sp ≤ C_sp + 4)).trans hSA_big)
      · omega
      · have h4k : 4 * K_cfg * (S_B + L_B + 2) ≤ 4 * (10 * K_cfg * (S_B + L_B + 2)) := by
          have : 4 * (10 * K_cfg * (S_B + L_B + 2)) = 10 * (4 * K_cfg * (S_B + L_B + 2)) := by ring
          omega
        have hcmd_le_4Z : 4 * K_cfg * (S_B + L_B + 2) + 20 + 2 ≤ 4 * Z := by
          dsimp only [Z]; omega
        omega
    have hP_regs : P.AllRegs fun r =>
        cC * (cc * (cl * ((encOption eCfg r).length + Ff (κA a) + Nat.log2 (encA a).length + 1) +
            cs * ((encOption eCfg (liftF (r, a)).1).length +
              Nat.log2 (encB (liftF (r, a)).2).length + 1) +
            (encNat ((encPair (encOption eCfg) encA (r, a)).length + 1)).length +
            (encNat ((encPair (encOption eCfg) encB (liftF (r, a))).length + 1)).length + 1) +
          1) ≤ S_A ∧
        2 * (encOption eCfg r).length + 2 ≤ S_A ∧
        (encCmdBits (encOption eCfg) ((arosmSimStep M encB ∘ liftF) (r, a))).length + 2 ≤ S_A := by
      refine ⟨hreg_ok none (Or.inl rfl), ?_⟩
      have hmono : ∀ {r sk}
          (V : TypedProgTree (fun r => (arosmSimStep M encB ∘ liftF) (r, a)) r sk),
          (V.AllRegs fun x => ∃ s c, x = some s ∧
            AROSimInv M eS (encB (f a)) S_B s c ∧ AROSM.cfgSpace c ≤ S_B) →
          V.AllRegs fun x =>
            cC * (cc * (cl * ((encOption eCfg x).length + Ff (κA a) +
                  Nat.log2 (encA a).length + 1) +
                cs * ((encOption eCfg (liftF (x, a)).1).length +
                  Nat.log2 (encB (liftF (x, a)).2).length + 1) +
                (encNat ((encPair (encOption eCfg) encA (x, a)).length + 1)).length +
                (encNat ((encPair (encOption eCfg) encB (liftF (x, a))).length + 1)).length + 1) +
              1) ≤ S_A ∧
            2 * (encOption eCfg x).length + 2 ≤ S_A ∧
            (encCmdBits (encOption eCfg) ((arosmSimStep M encB ∘ liftF) (x, a))).length + 2 ≤
              S_A := by
        intro r sk V
        induction V with
        | halt _ => intro h; exact hreg_ok _ (Or.inr h)
        | det _ ch ih => intro ⟨h1, h2⟩; exact ⟨hreg_ok _ (Or.inr h1), ih h2⟩
        | exist _ b ch ih => intro ⟨h1, h2⟩; cases b <;> exact ⟨hreg_ok _ (Or.inr h1), ih h2⟩
        | univ _ l r' ihl ihr => intro ⟨h1, h2, h3⟩; exact ⟨hreg_ok _ (Or.inr h1), ihl h2, ihr h3⟩
      exact hmono P0 hall0
    have hSA2 : 2 ≤ S_A := by
      have h1 : 10 ≤ 10 * K_cfg * (maxFB (κA a) + dB * Fsz (κA a) + Fsz (κA a) + 1) +
          Ff (κA a) + Fsz (κA a) + maxFB (κA a) * (Fsz (κA a) + cLen + 2) +
          dB * Fsz (κA a) + 10 := by omega
      have h2 : 4 * 10 ≤ fA (κA a) := Nat.mul_le_mul (by omega : 4 ≤ C_sp + 4) h1
      dsimp only [S_A]; omega
    obtain ⟨U, u1, u2, u3, u4, u5, u6, _⟩ := hfwd a S_A P hP_regs hSA2
    have hL1 : 1 ≤ L_A := Nat.succ_pos _
    have hprod_le : maxFB (κA a) * (Fsz (κA a) + (cLen + 2) * L_A) ≤ fA (κA a) * L_A := by
      have h1 : maxFB (κA a) * (Fsz (κA a) + cLen + 2) ≤ fA (κA a) := by
        have hinner : maxFB (κA a) * (Fsz (κA a) + cLen + 2) ≤
            10 * K_cfg * (maxFB (κA a) + dB * Fsz (κA a) + Fsz (κA a) + 1) +
              Ff (κA a) + Fsz (κA a) + maxFB (κA a) * (Fsz (κA a) + cLen + 2) +
              dB * Fsz (κA a) + 10 := by omega
        exact (Nat.le_mul_of_pos_left _ (by omega : 0 < C_sp + 4)).trans
          (Nat.mul_le_mul_left (C_sp + 4) hinner)
      calc maxFB (κA a) * (Fsz (κA a) + (cLen + 2) * L_A)
          ≤ maxFB (κA a) * ((Fsz (κA a) + cLen + 2) * L_A) := by
            refine Nat.mul_le_mul_left _ ?_
            have : (Fsz (κA a) + cLen + 2) * L_A = Fsz (κA a) * L_A + (cLen + 2) * L_A := by ring
            have : Fsz (κA a) ≤ Fsz (κA a) * L_A := Nat.le_mul_of_pos_right _ hL1
            omega
        _ = (maxFB (κA a) * (Fsz (κA a) + cLen + 2)) * L_A := by ring
        _ ≤ fA (κA a) * L_A := Nat.mul_le_mul_right L_A h1
    refine ⟨U, (u1.trans p1).mpr hacc, u2, ?_, ?_, ?_, ?_⟩
    · rw [u3]; change max 0 P0.stackSize ≤ fA (κA a) * L_A
      rw [Nat.zero_max, p2]; exact (hst.trans (Nat.mul_le_mul hfB_le hLB_le)).trans hprod_le
    · rw [u4]; change P0.nondeterminism ≤ fA (κA a) * L_A
      rw [p3]; exact (hnd.trans (Nat.mul_le_mul hfB_le hLB_le)).trans hprod_le
    · rw [u5]; change P0.conondeterminism ≤ fA (κA a) + dA * L_A
      rw [p4]
      have h1 : maxFB (κA a) + dB * Fsz (κA a) ≤ fA (κA a) := by
        have hKpos : 0 < 10 * K_cfg := by dsimp only [K_cfg]; omega
        have hmax_le : maxFB (κA a) ≤
            10 * K_cfg * (maxFB (κA a) + dB * Fsz (κA a) + Fsz (κA a) + 1) :=
          (by omega : maxFB (κA a) ≤ maxFB (κA a) + dB * Fsz (κA a) + Fsz (κA a) + 1).trans
            (Nat.le_mul_of_pos_left _ hKpos)
        have hinner : maxFB (κA a) + dB * Fsz (κA a) ≤
            10 * K_cfg * (maxFB (κA a) + dB * Fsz (κA a) + Fsz (κA a) + 1) +
              Ff (κA a) + Fsz (κA a) + maxFB (κA a) * (Fsz (κA a) + cLen + 2) +
              dB * Fsz (κA a) + 10 := by omega
        exact (Nat.le_mul_of_pos_left _ (by omega : 0 < C_sp + 4)).trans
          (Nat.mul_le_mul_left (C_sp + 4) hinner)
      have h2 : dB * (cLen + 2) ≤ dA := by
        have hinner : dB * (cLen + 2) ≤
            10 * K_cfg * (dB * (cLen + 2) + (cLen + 2) + 2) + (cLen + 2) +
              dB * (cLen + 2) + 20 := by omega
        exact (Nat.le_mul_of_pos_left _ (by omega : 0 < C_sp + 4)).trans
          (Nat.mul_le_mul_left (C_sp + 4) hinner)
      have h3 : dB * L_B ≤ dB * Fsz (κA a) + dB * (cLen + 2) * L_A := by
        calc dB * L_B ≤ dB * (Fsz (κA a) + (cLen + 2) * L_A) := Nat.mul_le_mul_left dB hLB_le
          _ = dB * Fsz (κA a) + dB * (cLen + 2) * L_A := by ring
      have h4 : dB * (cLen + 2) * L_A ≤ dA * L_A := Nat.mul_le_mul_right L_A h2
      omega
    · rw [u6]; change TypedProgTree.alternationAux none P0 ≤ fA (κA a)
      rw [p5 none]
      have h1 : maxFB (κA a) ≤ fA (κA a) := by
        have hKpos : 0 < 10 * K_cfg := by dsimp only [K_cfg]; omega
        have hmax_le : maxFB (κA a) ≤
            10 * K_cfg * (maxFB (κA a) + dB * Fsz (κA a) + Fsz (κA a) + 1) :=
          (by omega : maxFB (κA a) ≤ maxFB (κA a) + dB * Fsz (κA a) + Fsz (κA a) + 1).trans
            (Nat.le_mul_of_pos_left _ hKpos)
        have hinner : maxFB (κA a) ≤
            10 * K_cfg * (maxFB (κA a) + dB * Fsz (κA a) + Fsz (κA a) + 1) +
              Ff (κA a) + Fsz (κA a) + maxFB (κA a) * (Fsz (κA a) + cLen + 2) +
              dB * Fsz (κA a) + 10 := by omega
        exact (Nat.le_mul_of_pos_left _ (by omega : 0 < C_sp + 4)).trans
          (Nat.mul_le_mul_left (C_sp + 4) hinner)
      exact (halt.trans hfB_le).trans h1
  · rintro ⟨U, hacc, _, _, _, _, _⟩
    obtain ⟨P, p1, _, _, _, _, _⟩ := hbwd a U
    cases P with
    | halt h => simp [liftF, arosmSimStep] at h
    | exist h _ _ => simp [liftF, arosmSimStep] at h
    | univ h _ _ => simp [liftF, arosmSimStep] at h
    | @det _ _ push nx h P0 =>
      simp only [Function.comp_apply, liftF, arosmSimStep, AROSMCmd.det.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hinit := AROSimInv.init M eS (encB (f a)) 0
      obtain ⟨T, t1⟩ := forallCompTree_of_typedProgTree M encB (f a) P0
        (Universal.init (M.desc0 eS)) (M.initCfg (encB (f a))) rfl rfl
        hinit.wellShaped hinit.toCfg_eq
      exact hM_sound (f a) ⟨T, t1.mpr (p1.mpr hacc)⟩

end

end Papers.arxiv_2208_12543
