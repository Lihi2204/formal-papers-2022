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

public import Papers.arxiv_2208_12543.XSLPMachineRegCore
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regularization Lemma (Lemma 9, `lem:regularization`)

Proves **`exists_regular_AROSM`**: every finite-state AROSM deciding `(A, κ)` within the XSLP
resource bounds (with `ComputableInLogSpace κ enc encNat`) can be transformed into an equivalent
finite-state **regular** AROSM `M'` whose contracted `∀` computation tree on every yes-instance
`a ∈ A` is `regTree f d ((enc a).length, κ a) = universalTree2 (2 ^ Z) (f (κ a) + 4)`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

public section

variable {k : ℕ} {State α : Type} [Fintype State]
variable (M : AROSM k State) (enc : α ↪ List Bool) (κ : α → ℕ) (f : ℕ → ℕ) (d : ℕ)

/-- Fixed-input specialization of `regStep` for input `a`. -/
noncomputable abbrev regStepOf (a : α) : RegState → AROSMCmd RegState :=
  fun r => regStep M enc κ f d (r, a)

theorem regStepOf_eq (a : α) :
    regStepOf M enc κ f d a = (fun r => regStep M enc κ f d (r, a)) := rfl

/-- Transport a `TypedProgTree` along equalities of its register state and stack. -/
@[expose] def regCast {a : α} {r₁ r₂ : RegState} {s₁ s₂ : List Bool}
    (hr : r₁ = r₂) (hs : s₁ = s₂) (T : TypedProgTree (regStepOf M enc κ f d a) r₁ s₁) :
    TypedProgTree (regStepOf M enc κ f d a) r₂ s₂ :=
  hr ▸ hs ▸ T

theorem regCast_props {a : α} {r₁ r₂ : RegState} {s₁ s₂ : List Bool}
    (hr : r₁ = r₂) (hs : s₁ = s₂) (T : TypedProgTree (regStepOf M enc κ f d a) r₁ s₁) :
    ((regCast M enc κ f d hr hs T).Accepting ↔ T.Accepting) ∧
    (regCast M enc κ f d hr hs T).stackSize = T.stackSize ∧
    (regCast M enc κ f d hr hs T).nondeterminism = T.nondeterminism ∧
    (regCast M enc κ f d hr hs T).conondeterminism = T.conondeterminism ∧
    (∀ cur, (regCast M enc κ f d hr hs T).alternationAux cur = T.alternationAux cur) ∧
    (regCast M enc κ f d hr hs T).collectFromUnivBlock = T.collectFromUnivBlock ∧
    (regCast M enc κ f d hr hs T).collectFromExistBlock = T.collectFromExistBlock ∧
    (∀ P, (regCast M enc κ f d hr hs T).AllRegs P ↔ T.AllRegs P) := by
  subst hr; subst hs
  exact ⟨Iff.rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => Iff.rfl⟩

theorem typed_altAux_le_of_none {ρ : Type} {step : ρ → AROSMCmd ρ} {r : ρ} {stk : List Bool}
    (cur : Option Bool) (T : TypedProgTree step r stk) :
    T.alternationAux cur ≤ T.alternationAux none := by
  induction T generalizing cur with
  | halt _ => simp [TypedProgTree.alternationAux_halt]
  | det _ ch ih => exact ih cur
  | exist _ _ ch ih =>
    simp only [TypedProgTree.alternationAux_exist, reduceCtorEq, ↓reduceIte]
    split_ifs <;> omega
  | univ _ l r' ihl ihr =>
    simp only [TypedProgTree.alternationAux_univ, reduceCtorEq, ↓reduceIte]
    split_ifs <;> omega

theorem typed_altAux_switch_le {ρ : Type} {step : ρ → AROSMCmd ρ} {r : ρ} {stk : List Bool}
    (b : Bool) (T : TypedProgTree step r stk) :
    T.alternationAux none ≤ 1 + T.alternationAux (some b) := by
  induction T with
  | halt _ => simp [TypedProgTree.alternationAux_halt]
  | det _ ch ih => exact ih
  | exist _ _ ch _ => simp only [TypedProgTree.alternationAux_exist]; cases b <;> simp
  | univ _ l r' _ _ => simp only [TypedProgTree.alternationAux_univ]; cases b <;> simp

/-! ### Register-size invariant for `AllRegs` -/

/-- Register-size and simulation invariant for `AllRegs` during regularized AROSM execution. -/
@[expose] def regInv (a : α) (r : RegState) : Prop :=
  let eS := canonicalStateEmb State
  let S_a := f (κ a) + d * (Nat.log2 (enc a).length + 1)
  let N_a := f (κ a) * (Nat.log2 (enc a).length + 1)
  let Alt_a := f (κ a)
  match r with
  | none => True
  | some ((((mode, h), (curK, s)), ((aCnt, stkCnt), (altCnt, lastPol))), ((S', N'), Alt')) =>
    mode ≤ 10 ∧ h ≤ S_a ∧ curK ≤ Alt_a + 4 ∧
    aCnt ≤ N_a ∧ stkCnt ≤ N_a ∧ altCnt ≤ Alt_a ∧ lastPol ≤ 2 ∧
    S' = S_a ∧ N' = N_a ∧ Alt' = Alt_a ∧
    (∃ c : M.Config (enc a), AROSimInv M eS (enc a) S_a s c ∧ AROSM.cfgSpace c ≤ S_a)

theorem regInv_dummy {a : α} {m h curK : ℕ}
    (hm : m ≤ 10)
    (hh : h ≤ f (κ a) + d * (Nat.log2 (enc a).length + 1))
    (hk : curK ≤ f (κ a) + 4) :
    regInv M enc κ f d a
      (dummyReg M m h curK (f (κ a) + d * (Nat.log2 (enc a).length + 1))
        (f (κ a) * (Nat.log2 (enc a).length + 1)) (f (κ a))) := by
  refine ⟨hm, hh, hk, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by omega, rfl, rfl, rfl,
    M.initCfg (enc a), AROSimInv.init M (canonicalStateEmb State) (enc a) _, ?_⟩
  rw [AROSM.cfgSpace_le_iff]; intro i; simp [AROSM.initCfg_eq]

/-! ### Dummy-tree construction: exact `universalTree2 (2 ^ h) curK` contraction & bounds -/

theorem dummy_tree_build (a : α) :
    let S_a := f (κ a) + d * (Nat.log2 (enc a).length + 1)
    let N_a := f (κ a) * (Nat.log2 (enc a).length + 1)
    let Alt_a := f (κ a)
    ∀ (curK : ℕ), 1 ≤ curK → curK ≤ Alt_a + 4 →
      ∀ (h : ℕ), h ≤ S_a →
        (∀ (stk : List Bool), stk.getD 0 false = true →
          ∃ T : TypedProgTree (regStepOf M enc κ f d a) (dummyReg M 10 h curK S_a N_a Alt_a) stk,
            T.Accepting ∧
            T.stackSize = stk.length ∧
            T.nondeterminism ≤ curK - 1 ∧
            T.conondeterminism ≤ 2 * h + 2 * curK ∧
            T.alternationAux (some true) ≤ 2 * curK - 1 ∧
            T.collectFromUnivBlock = [universalTree2 (2 ^ h) curK] ∧
            T.AllRegs (regInv M enc κ f d a)) ∧
        (2 ≤ curK → ∀ (stk : List Bool), stk.getD 0 false = true →
          ∃ T : TypedProgTree (regStepOf M enc κ f d a) (dummyReg M 8 h curK S_a N_a Alt_a) stk,
            T.Accepting ∧
            T.stackSize = stk.length ∧
            T.nondeterminism ≤ curK - 2 ∧
            T.conondeterminism ≤ 2 * h + 2 * curK ∧
            T.alternationAux (some true) ≤ 2 * curK - 3 ∧
            T.collectFromUnivBlock = universalTree2Children (2 ^ h) curK ∧
            T.collectFromExistBlock = universalTree2 (2 ^ h) curK ∧
            T.AllRegs (regInv M enc κ f d a)) := by
  dsimp only
  set S_a := f (κ a) + d * (Nat.log2 (enc a).length + 1)
  set N_a := f (κ a) * (Nat.log2 (enc a).length + 1)
  set Alt_a := f (κ a)
  intro curK
  induction curK with
  | zero => intro h1; omega
  | succ k ihk =>
    intro _ hkLe h
    induction h with
    | zero =>
      intro hhLe
      have hsplit : 2 ≤ k + 1 → ∀ stk : List Bool, stk.getD 0 false = true →
          ∃ T : TypedProgTree (regStepOf M enc κ f d a) (dummyReg M 8 0 (k + 1) S_a N_a Alt_a) stk,
            T.Accepting ∧ T.stackSize = stk.length ∧ T.nondeterminism ≤ k + 1 - 2 ∧
            T.conondeterminism ≤ 2 * 0 + 2 * (k + 1) ∧
            T.alternationAux (some true) ≤ 2 * (k + 1) - 3 ∧
            T.collectFromUnivBlock = universalTree2Children (2 ^ 0) (k + 1) ∧
            T.collectFromExistBlock = universalTree2 (2 ^ 0) (k + 1) ∧
            T.AllRegs (regInv M enc κ f d a) := by
        intro hk2 stk hstk0
        have hcmd : regStepOf M enc κ f d a (dummyReg M 8 0 (k + 1) S_a N_a Alt_a) =
            .univ none (dummyReg M 10 0 k S_a N_a Alt_a)
              none (dummyReg M 10 0 k S_a N_a Alt_a) := by
          simp [regStepOf, regStep_eq, regStepCore_some, dummyReg_eq, mkReg_eq]
        obtain ⟨Tc, c1, c2, c3, c4, c5, c6, c7⟩ :=
          (ihk (by omega) (by omega) 0 (Nat.zero_le _)).1 stk hstk0
        have hnil : stk = stk ++ none.toList := by simp
        have hl := regCast_props M enc κ f d rfl hnil Tc
        set Tl := regCast M enc κ f d rfl hnil Tc
        let T : TypedProgTree (regStepOf M enc κ f d a) (dummyReg M 8 0 (k +
          1) S_a N_a Alt_a) stk :=
          .univ hcmd Tl Tl
        refine ⟨T, ⟨hl.1.mpr c1, hl.1.mpr c1⟩, ?_, ?_, ?_, ?_, ?_, ?_,
          ⟨regInv_dummy M enc κ f d (by omega) hhLe hkLe, hl.2.2.2.2.2.2.2 _ |>.mpr c7,
            hl.2.2.2.2.2.2.2 _ |>.mpr c7⟩⟩
        · simp only [T, TypedProgTree.stackSize_univ, hl.2.1, c2, max_self]
        · simp only [T, TypedProgTree.nondeterminism_univ, hl.2.2.1, max_self]; omega
        · simp only [T, TypedProgTree.conondeterminism_univ, hl.2.2.2.1, max_self]; omega
        · simp only [T, TypedProgTree.alternationAux_univ, hl.2.2.2.2.1,
          ↓reduceIte, max_self]; omega
        · simp only [T, TypedProgTree.collectFromUnivBlock_univ, hl.2.2.2.2.2.1, c6, pow_zero,
            universalTree2Children_one hk2, Nat.add_sub_cancel, List.singleton_append]
        · simp only [T, TypedProgTree.collectFromExistBlock_univ, hl.2.2.2.2.2.1, c6, pow_zero,
            universalTree2_eq, universalTree2Children_one hk2, Nat.add_sub_cancel,
            List.singleton_append]
      refine ⟨fun stk hstk0 => ?_, hsplit⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hcmd : regStepOf M enc κ f d a (dummyReg M 10 0 1 S_a N_a Alt_a) = .halt 0 := by
          simp [regStepOf, regStep_eq, regStepCore_some, dummyReg_eq, mkReg_eq]
        exact ⟨.halt hcmd, hstk0, rfl, by simp [TypedProgTree.nondeterminism_halt
          ], by simp [TypedProgTree.conondeterminism_halt
            ], by simp [TypedProgTree.alternationAux_halt
            ], by simp [TypedProgTree.collectFromUnivBlock_halt, universalTree2_eq,
            universalTree2Children_eq_nil_of_le_one], regInv_dummy M enc κ f d (by omega) hhLe hkLe⟩
      · have hk2 : 2 ≤ k + 1 := by omega
        have hcmd : regStepOf M enc κ f d a (dummyReg M 10 0 (k + 1) S_a N_a Alt_a) =
            .exist none (dummyReg M 8 0 (k + 1) S_a N_a Alt_a)
              none (dummyReg M 8 0 (k + 1) S_a N_a Alt_a) := by
          simp [regStepOf, regStep_eq, regStepCore_some, dummyReg_eq, mkReg_eq,
            show ¬ k + 1 ≤ 1 by omega]
        obtain ⟨Ts, s1, s2, s3, s4, s5, _, s6e, s7⟩ := hsplit hk2 stk hstk0
        have hnil : stk = stk ++ (if false then (none : Option Bool) else none).toList := by simp
        have hc := regCast_props M enc κ f d rfl hnil Ts
        set Tc := regCast M enc κ f d rfl hnil Ts
        let T : TypedProgTree (regStepOf M enc κ f d a) (dummyReg M 10 0 (k +
          1) S_a N_a Alt_a) stk :=
          .exist hcmd false Tc
        have halt_sw : Ts.alternationAux (some false) ≤ 1 + Ts.alternationAux (some true) :=
          (typed_altAux_le_of_none (some false) Ts).trans (typed_altAux_switch_le true Ts)
        refine ⟨T, hc.1.mpr s1, ?_, ?_, ?_, ?_, ?_,
          ⟨regInv_dummy M enc κ f d (by omega) hhLe hkLe, hc.2.2.2.2.2.2.2 _ |>.mpr s7⟩⟩
        · simp only [T, TypedProgTree.stackSize_exist, hc.2.1, s2, max_self]
        · simp only [T, TypedProgTree.nondeterminism_exist, hc.2.2.1]; omega
        · simp only [T, TypedProgTree.conondeterminism_exist, hc.2.2.2.1]; omega
        · simp only [T, TypedProgTree.alternationAux_exist, hc.2.2.2.2.1, Option.some.injEq,
            Bool.true_eq_false, ↓reduceIte]
          omega
        · simp only [T, TypedProgTree.collectFromUnivBlock_exist, hc.2.2.2.2.2.2.1, s6e]
    | succ h' ihh =>
      intro hhLe
      have hsplit : 2 ≤ k + 1 → ∀ stk : List Bool, stk.getD 0 false = true →
          ∃ T : TypedProgTree (regStepOf M enc κ f d a)
              (dummyReg M 8 (h' + 1) (k + 1) S_a N_a Alt_a) stk,
            T.Accepting ∧ T.stackSize = stk.length ∧ T.nondeterminism ≤ k + 1 - 2 ∧
            T.conondeterminism ≤ 2 * (h' + 1) + 2 * (k + 1) ∧
            T.alternationAux (some true) ≤ 2 * (k + 1) - 3 ∧
            T.collectFromUnivBlock = universalTree2Children (2 ^ (h' + 1)) (k + 1) ∧
            T.collectFromExistBlock = universalTree2 (2 ^ (h' + 1)) (k + 1) ∧
            T.AllRegs (regInv M enc κ f d a) := by
        intro hk2 stk hstk0
        have hcmd8 : regStepOf M enc κ f d a (dummyReg M 8 (h' + 1) (k + 1) S_a N_a Alt_a) =
            .univ none (dummyReg M 8 h' (k + 1) S_a N_a Alt_a)
              none (dummyReg M 9 h' (k + 1) S_a N_a Alt_a) := by
          simp [regStepOf, regStep_eq, regStepCore_some, dummyReg_eq, mkReg_eq]
        have hcmd9 : regStepOf M enc κ f d a (dummyReg M 9 h' (k + 1) S_a N_a Alt_a) =
            .univ none (dummyReg M 10 (h' + 1) k S_a N_a Alt_a)
              none (dummyReg M 8 h' (k + 1) S_a N_a Alt_a) := by
          simp [regStepOf, regStep_eq, regStepCore_some, dummyReg_eq, mkReg_eq]
        obtain ⟨Tsub, b1, b2, b3, b4, b5, b6, _, b7⟩ := (ihh (by omega)).2 hk2 stk hstk0
        obtain ⟨Tmid, m1, m2, m3, m4, m5, m6, m7⟩ :=
          (ihk (by omega) (by omega) (h' + 1) hhLe).1 stk hstk0
        have hnil : stk = stk ++ none.toList := by simp
        have hsub := regCast_props M enc κ f d rfl hnil Tsub
        set Tsub' := regCast M enc κ f d rfl hnil Tsub
        have hmid := regCast_props M enc κ f d rfl hnil Tmid
        set Tmid' := regCast M enc κ f d rfl hnil Tmid
        let T9 : TypedProgTree (regStepOf M enc κ f d a) (dummyReg M 9 h' (k +
          1) S_a N_a Alt_a) stk :=
          .univ hcmd9 Tmid' Tsub'
        have h9 := regCast_props M enc κ f d rfl hnil T9
        set T9' := regCast M enc κ f d rfl hnil T9
        let T : TypedProgTree (regStepOf M enc κ f d a)
            (dummyReg M 8 (h' + 1) (k + 1) S_a N_a Alt_a) stk :=
          .univ hcmd8 Tsub' T9'
        have hpow2 : 2 ≤ 2 ^ (h' + 1) := by
          rw [pow_succ]; have := Nat.one_le_two_pow (n := h'); omega
        have hdiv : 2 ^ (h' + 1) / 2 = 2 ^ h' := by
          rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
        have hstepU : universalTree2Children (2 ^ (h' + 1)) (k + 1) =
            universalTree2Children (2 ^ h') (k + 1) ++
              ([universalTree2 (2 ^ (h' + 1)) k] ++ universalTree2Children (2 ^ h') (k + 1)) := by
          rw [universalTree2Children_step hpow2 hk2, hdiv, Nat.add_sub_cancel, List.append_assoc]
        refine ⟨T, ⟨hsub.1.mpr b1, h9.1.mpr ⟨hmid.1.mpr m1, hsub.1.mpr b1⟩⟩, ?_, ?_, ?_, ?_, ?_,
          ?_, ⟨regInv_dummy M enc κ f d (by omega) hhLe hkLe, hsub.2.2.2.2.2.2.2 _ |>.mpr b7,
            h9.2.2.2.2.2.2.2 _ |>.mpr ⟨regInv_dummy M enc κ f d (by omega) (by omega) hkLe,
              hmid.2.2.2.2.2.2.2 _ |>.mpr m7, hsub.2.2.2.2.2.2.2 _ |>.mpr b7⟩⟩⟩
        · simp only [T, T9, TypedProgTree.stackSize_univ, h9.2.1, hsub.2.1, hmid.2.1,
          b2, m2, max_self]
        · simp only [T, T9, TypedProgTree.nondeterminism_univ, h9.2.2.1,
          hsub.2.2.1, hmid.2.2.1]; omega
        · simp only [T, T9,
          TypedProgTree.conondeterminism_univ, h9.2.2.2.1, hsub.2.2.2.1, hmid.2.2.2.1]
          omega
        · simp only [T, T9, TypedProgTree.alternationAux_univ, h9.2.2.2.2.1, hsub.2.2.2.2.1,
            hmid.2.2.2.2.1, ↓reduceIte]
          omega
        · simp only [T, T9,
          TypedProgTree.collectFromUnivBlock_univ, h9.2.2.2.2.2.1, hsub.2.2.2.2.2.1,
            hmid.2.2.2.2.2.1, b6, m6, hstepU]
        · rw [universalTree2_eq, hstepU]
          simp only [T, T9, TypedProgTree.collectFromExistBlock_univ,
            TypedProgTree.collectFromUnivBlock_univ,
            h9.2.2.2.2.2.1, hsub.2.2.2.2.2.1, hmid.2.2.2.2.2.1, b6, m6]
      refine ⟨fun stk hstk0 => ?_, hsplit⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hcmd : regStepOf M enc κ f d a (dummyReg M 10 (h' + 1) 1 S_a N_a Alt_a) = .halt 0 := by
          simp [regStepOf, regStep_eq, regStepCore_some, dummyReg_eq, mkReg_eq]
        exact ⟨.halt hcmd, hstk0, rfl, by simp [TypedProgTree.nondeterminism_halt
          ], by simp [TypedProgTree.conondeterminism_halt
            ], by simp [TypedProgTree.alternationAux_halt
            ], by simp [TypedProgTree.collectFromUnivBlock_halt,
            universalTree2_eq, universalTree2Children_eq_nil_of_le_one],
          regInv_dummy M enc κ f d (by omega) hhLe hkLe⟩
      · have hk2 : 2 ≤ k + 1 := by omega
        have hcmd : regStepOf M enc κ f d a (dummyReg M 10 (h' + 1) (k + 1) S_a N_a Alt_a) =
            .exist none (dummyReg M 8 (h' + 1) (k + 1) S_a N_a Alt_a)
              none (dummyReg M 8 (h' + 1) (k + 1) S_a N_a Alt_a) := by
          simp [regStepOf, regStep_eq, regStepCore_some, dummyReg_eq, mkReg_eq,
            show ¬ k + 1 ≤ 1 by omega]
        obtain ⟨Ts, s1, s2, s3, s4, s5, _, s6e, s7⟩ := hsplit hk2 stk hstk0
        have hnil : stk = stk ++ (if false then (none : Option Bool) else none).toList := by simp
        have hc := regCast_props M enc κ f d rfl hnil Ts
        set Tc := regCast M enc κ f d rfl hnil Ts
        let T : TypedProgTree (regStepOf M enc κ f d a)
            (dummyReg M 10 (h' + 1) (k + 1) S_a N_a Alt_a) stk :=
          .exist hcmd false Tc
        have halt_sw : Ts.alternationAux (some false) ≤ 1 + Ts.alternationAux (some true) :=
          (typed_altAux_le_of_none (some false) Ts).trans (typed_altAux_switch_le true Ts)
        refine ⟨T, hc.1.mpr s1, ?_, ?_, ?_, ?_, ?_,
          ⟨regInv_dummy M enc κ f d (by omega) hhLe hkLe, hc.2.2.2.2.2.2.2 _ |>.mpr s7⟩⟩
        · simp only [T, TypedProgTree.stackSize_exist, hc.2.1, s2, max_self]
        · simp only [T, TypedProgTree.nondeterminism_exist, hc.2.2.1]; omega
        · simp only [T, TypedProgTree.conondeterminism_exist, hc.2.2.2.1]; omega
        · simp only [T, TypedProgTree.alternationAux_exist, hc.2.2.2.2.1,
          Option.some.injEq, Bool.true_eq_false, ↓reduceIte]
          omega
        · simp only [T, TypedProgTree.collectFromUnivBlock_exist, hc.2.2.2.2.2.2.1, s6e]

/-! ### Polarity mapping between `lastPol ∈ {0, 1, 2}` and `Option Bool` -/

/-- Decode numeric polarity register `lastPol ∈ {0, 1, 2}` to `Option Bool`. -/
@[expose] def polOfNat : ℕ → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none

theorem polOfNat_zero : polOfNat 0 = none := rfl
theorem polOfNat_one : polOfNat 1 = some false := rfl
theorem polOfNat_two : polOfNat 2 = some true := rfl
theorem polOfNat_add3 (n : ℕ) : polOfNat (n + 3) = none := rfl

theorem polOfNat_alt_exist (lp : ℕ) :
    (if lp = 1 then 0 else 1) = (if polOfNat lp = some false then 0 else 1) := by
  cases lp with
  | zero => rfl
  | succ n => cases n with | zero => rfl | succ m => cases m <;> rfl

theorem polOfNat_alt_univ (lp : ℕ) :
    (if lp = 2 then 0 else 1) = (if polOfNat lp = some true then 0 else 1) := by
  cases lp with
  | zero => rfl
  | succ n => cases n with | zero => rfl | succ m => cases m <;> rfl

/-! ### Completeness: lockstep embedding of any bounded accepting `ForallCompTree` of `M` -/

/-- Completeness for `REAL_EXIST_LEAF` (`mode = 6`, `curK = 1`) on a `.univ`-free subtree `T`. -/
theorem real_exist_leaf_build (a : α) :
    let eS := canonicalStateEmb State
    let S_a := f (κ a) + d * (Nat.log2 (enc a).length + 1)
    let N_a := f (κ a) * (Nat.log2 (enc a).length + 1)
    let Alt_a := f (κ a)
    ∀ {c : M.Config (enc a)} (T : ForallCompTree M (enc a) c),
      T.Accepting → T.workingSpace ≤ S_a → T.stackSize ≤ N_a →
      T.alternationAux (some false) = 0 →
      ∀ (h : ℕ) (s : SCfg) (aCnt altCnt : ℕ),
        h ≤ S_a → aCnt + T.nondeterminism ≤ N_a → altCnt ≤ Alt_a →
        AROSimInv M eS (enc a) S_a s c →
        ∃ P : TypedProgTree (regStepOf M enc κ f d a)
            (mkReg 6 h 1 s aCnt c.output.length altCnt 1 S_a N_a Alt_a) ([true, false] ++ c.output),
          P.Accepting ∧
          P.stackSize ≤ 2 + T.stackSize ∧
          P.nondeterminism = T.nondeterminism ∧
          P.conondeterminism = 0 ∧
          P.alternationAux (some false) = 0 ∧
          P.collectFromExistBlock = .node [] ∧
          P.AllRegs (regInv M enc κ f d a) := by
  dsimp only
  set eS := canonicalStateEmb State
  set S_a := f (κ a) + d * (Nat.log2 (enc a).length + 1)
  set N_a := f (κ a) * (Nat.log2 (enc a).length + 1)
  set Alt_a := f (κ a)
  intro c T
  induction T with
  | @leaf c hfinal =>
    intro hacc hsp hst _ h s aCnt altCnt hh ha halt hinv
    have hsp_c : AROSM.cfgSpace c ≤ S_a := hsp
    have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp_c
    have hst_c : c.output.length ≤ N_a := hst
    have hs_st : s.state = none := by
      have := congrArg Cfg.state hinv.toCfg_eq
      simp only [SCfg.toCfg, Cfg.map, hfinal, Option.map_none] at this; exact this
    have hcmd : regStepOf M enc κ f d a
        (mkReg 6 h 1 s aCnt c.output.length altCnt 1 S_a N_a Alt_a) =
        .halt (scfgFinalIndex s + 2) := by
      simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst_c, show aCnt ≤ N_a by
        simp [ForallCompTree.nondeterminism_leaf] at ha; omega, halt, hs_st]
    refine ⟨.halt hcmd, ?_, ?_, rfl, rfl, rfl, rfl,
      ⟨by omega, hh, by omega, by simp [ForallCompTree.nondeterminism_leaf] at ha; omega, hst_c,
        halt, by omega, rfl, rfl, rfl, c, hinv, hsp_c⟩⟩
    · simp only [TypedProgTree.Accepting_halt]
      rw [hinv.finalIndex_eq M eS]
      have hget : ([true, false] ++ c.output).getD (M.finalIndex c + 2) false =
          c.output.getD (M.finalIndex c) false := by
        rfl
      rw [hget]
      exact hacc.2
    · simp [TypedProgTree.stackSize_halt, ForallCompTree.stackSize_leaf]; omega
  | @det c q hq hk ch ih =>
    intro hacc hsp hst halt0 h s aCnt altCnt hh ha halt hinv
    have hsp0 : AROSM.cfgSpace c ≤ S_a := le_trans (le_max_left _ _) hsp
    have hsp_ch : ch.workingSpace ≤ S_a := le_trans (le_max_right _ _) hsp
    have hsp1 : AROSM.cfgSpace (M.stepDet q c) ≤ S_a := by
      cases ch <;> (first | exact le_trans (le_max_left _ _) hsp_ch | exact hsp_ch)
    have hst0 : c.output.length ≤ N_a := le_trans (le_max_left _ _) hst
    have hst_ch : ch.stackSize ≤ N_a := le_trans (le_max_right _ _) hst
    have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp0
    have hs_st : s.state = some (eS q) := by
      have := congrArg Cfg.state hinv.toCfg_eq
      simp only [SCfg.toCfg, Cfg.map, hq, Option.map_some] at this; exact this
    obtain ⟨hinv', hout'⟩ := hinv.stepDet M eS hq hk hsp0 hsp1
    have hsym : VirtualWord.Native.input s ((enc a)[s.inputPos - 1]?) =
        inputSymbol ((enc a).map eBit) s.inputPos := by
      simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
        VirtualWord.Native.input_read (M.desc0 eS) (enc a) s
    set res0 := Universal.step (M.desc0 eS) ((enc a).map eBit) s
    set p0 := res0.2.map VirtualWord.Native.outputBit
    have hcout : c.output ++ p0.toList = (M.stepDet q c).output := by
      rw [hout']; rfl
    have hstk0 : c.output.length + (if p0.isSome then 1 else 0) =
      (M.stepDet q c).output.length := by
      rw [← hcout, List.length_append]; cases p0 <;> simp
    have hcmd : regStepOf M enc κ f d a
        (mkReg 6 h 1 s aCnt c.output.length altCnt 1 S_a N_a Alt_a) =
        .det p0 (mkReg 6 h 1 res0.1 aCnt (M.stepDet q c).output.length altCnt 1 S_a N_a Alt_a) := by
      have ha_le : aCnt ≤ N_a := by simp [ForallCompTree.nondeterminism_det] at ha; omega
      simp only [p0, Option.isSome_map] at hstk0
      simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst0,
        ha_le, halt, hs_st, hsym,
        ← step_eq_stepWith, eS, AROSM.kindOfNat_apply, hk, res0, p0, hstk0]
    obtain ⟨Pch, c1, c2, c3, c4, c5, c6, c7⟩ := ih hacc hsp_ch hst_ch halt0 h res0.1 aCnt altCnt hh
      ha halt hinv'
    have hstk_eq : [true, false] ++ (M.stepDet q c).output =
      ([true, false] ++ c.output) ++ p0.toList := by
      rw [← hcout, List.append_assoc]
    have hch := regCast_props M enc κ f d rfl hstk_eq Pch
    set Pch' := regCast M enc κ f d rfl hstk_eq Pch
    refine ⟨.det hcmd Pch', hch.1.mpr c1, ?_, ?_, ?_, ?_, ?_, ⟨⟨by omega, hh, by omega,
        by simp [ForallCompTree.nondeterminism_det] at ha; omega, hst0, halt,
        by omega, rfl, rfl, rfl, c, hinv, hsp0⟩, hch.2.2.2.2.2.2.2 _ |>.mpr c7⟩⟩
    · simp [TypedProgTree.stackSize_det, ForallCompTree.stackSize_det, hch.2.1]; omega
    · simp [TypedProgTree.nondeterminism_det, ForallCompTree.nondeterminism_det, hch.2.2.1, c3]
    · simp [TypedProgTree.conondeterminism_det, hch.2.2.2.1, c4]
    · simp [TypedProgTree.alternationAux_det, hch.2.2.2.2.1, c5]
    · simp [TypedProgTree.collectFromExistBlock_det, hch.2.2.2.2.2.2.1, c6]
  | @exist c q hq hk b ch ih =>
    intro hacc hsp hst halt0 h s aCnt altCnt hh ha halt hinv
    have hsp0 : AROSM.cfgSpace c ≤ S_a := le_trans (le_max_left _ _) hsp
    have hsp_ch : ch.workingSpace ≤ S_a := le_trans (le_max_right _ _) hsp
    have hsp1 : AROSM.cfgSpace (M.stepBranch q b c) ≤ S_a := by
      cases ch <;> (first | exact le_trans (le_max_left _ _) hsp_ch | exact hsp_ch)
    have hst0 : c.output.length ≤ N_a := le_trans (le_max_left _ _) hst
    have hst_ch : ch.stackSize ≤ N_a := le_trans (le_max_right _ _) hst
    have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp0
    have hs_st : s.state = some (eS q) := by
      have := congrArg Cfg.state hinv.toCfg_eq
      simp only [SCfg.toCfg, Cfg.map, hq, Option.map_some] at this; exact this
    obtain ⟨hinv', hout'⟩ := hinv.stepBranch M eS hq (by rw [hk]; simp) b hsp0 hsp1
    have hsym : VirtualWord.Native.input s ((enc a)[s.inputPos - 1]?) =
        inputSymbol ((enc a).map eBit) s.inputPos := by
      simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
        VirtualWord.Native.input_read (M.desc0 eS) (enc a) s
    set r0 := Universal.step (M.desc0 eS) ((enc a).map eBit) s
    set r1 := Universal.step (M.desc1 eS) ((enc a).map eBit) s
    set p0 := r0.2.map VirtualWord.Native.outputBit
    set p1 := r1.2.map VirtualWord.Native.outputBit
    set pb := if b then p1 else p0
    set rb := if b then r1 else r0
    have hrb_eq : rb =
      Universal.step (if b then M.desc1 eS else M.desc0 eS) ((enc a).map eBit) s := by
      cases b <;> rfl
    have hpb_eq : pb = rb.2.map VirtualWord.Native.outputBit := by cases b <;> rfl
    have hcout : c.output ++ pb.toList = (M.stepBranch q b c).output := by
      rw [hpb_eq, hrb_eq, hout']; rfl
    have hstkb : c.output.length + (if pb.isSome then 1 else 0) =
      (M.stepBranch q b c).output.length := by
      rw [← hcout, List.length_append]; cases pb <;> simp
    have ha1 : aCnt + 1 ≤ N_a := by simp [ForallCompTree.nondeterminism_exist] at ha; omega
    have halt_ch : ch.alternationAux (some false) = 0 := by
      simpa [ForallCompTree.alternationAux_leaf, ForallCompTree.alternationAux_det,
        ForallCompTree.alternationAux_exist, ForallCompTree.alternationAux_univ] using halt0
    have hcmd : regStepOf M enc κ f d a
        (mkReg 6 h 1 s aCnt c.output.length altCnt 1 S_a N_a Alt_a) =
        .exist p0 (mkReg 6 h 1 r0.1 (aCnt + 1) (c.output.length + if p0.isSome then 1 else 0)
            altCnt 1 S_a N_a Alt_a)
          p1 (mkReg 6 h 1 r1.1 (aCnt + 1) (c.output.length + if p1.isSome then 1 else 0)
            altCnt 1 S_a N_a Alt_a) := by
      simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst0,
        show aCnt ≤ N_a by omega, halt,
        show ¬ N_a < aCnt + 1 by omega, show ¬ Alt_a < altCnt by omega, hs_st, hsym,
        ← step_eq_stepWith, eS, AROSM.kindOfNat_apply, hk, r0, r1, p0, p1]
    obtain ⟨Pch, c1, c2, c3, c4, c5, c6, c7⟩ := ih hacc hsp_ch hst_ch halt_ch h rb.1 (aCnt + 1)
      altCnt hh (by simp [ForallCompTree.nondeterminism_exist] at ha; omega) halt (by rwa [hrb_eq])
    have hr_eq : mkReg 6 h 1 rb.1 (aCnt +
      1) (M.stepBranch q b c).output.length altCnt 1 S_a N_a Alt_a =
        if b then
          mkReg 6 h 1 r1.1 (aCnt + 1) (c.output.length +
            if p1.isSome then 1 else 0) altCnt 1 S_a N_a Alt_a
        else
          mkReg 6 h 1 r0.1 (aCnt + 1) (c.output.length +
            if p0.isSome then 1 else 0) altCnt 1 S_a N_a Alt_a := by
      rw [← hstkb]; cases b <;> rfl
    have hstk_eq : [true, false] ++ (M.stepBranch q b c).output =
        ([true, false] ++ c.output) ++ (if b then p1 else p0).toList := by
      rw [← hcout, List.append_assoc]
    have hch := regCast_props M enc κ f d hr_eq hstk_eq Pch
    set Pch' := regCast M enc κ f d hr_eq hstk_eq Pch
    refine ⟨.exist hcmd b Pch', hch.1.mpr c1, ?_, ?_, ?_, ?_, ?_,
      ⟨⟨by omega, hh, by omega, by omega, hst0, halt, by omega, rfl, rfl, rfl, c, hinv, hsp0⟩,
        hch.2.2.2.2.2.2.2 _ |>.mpr c7⟩⟩
    · simp [TypedProgTree.stackSize_exist, ForallCompTree.stackSize_exist, hch.2.1]; omega
    · simp [TypedProgTree.nondeterminism_exist, ForallCompTree.nondeterminism_exist, hch.2.2.1, c3]
    · simp [TypedProgTree.conondeterminism_exist, hch.2.2.2.1, c4]
    · simp [TypedProgTree.alternationAux_exist, hch.2.2.2.2.1, c5]
    · simp [TypedProgTree.collectFromExistBlock_exist, hch.2.2.2.2.2.2.1, c6]
  | @univ c q hq hk l r _ _ =>
    intro _ _ _ halt0; simp [ForallCompTree.alternationAux_univ] at halt0

/-- Mutual completeness for `REAL_SPLIT` (`mode = 2`) and `REAL_EXIT` (`mode = 5`) by induction on
`curK ≥ 1`: embeds any bounded accepting `ForallCompTree` `T` of `M` into
`universalTree2 (2 ^ h) curK`. -/
theorem real_tree_build (a : α) :
    let eS := canonicalStateEmb State
    let S_a := f (κ a) + d * (Nat.log2 (enc a).length + 1)
    let N_a := f (κ a) * (Nat.log2 (enc a).length + 1)
    let Alt_a := f (κ a)
    ∀ (curK : ℕ), 1 ≤ curK → curK ≤ Alt_a + 4 →
      -- Part A (`REAL_EXIT`, mode 5, valid when `c` is final or `.exist`):
      (∀ {c : M.Config (enc a)} (T : ForallCompTree M (enc a) c),
        T.Accepting → T.workingSpace ≤ S_a → T.stackSize ≤ N_a →
        (c.state = none ∨ ∃ q, c.state = some q ∧ M.kind q = .exist) →
        ∀ (h : ℕ) (s : SCfg) (aCnt altCnt lastPol : ℕ), h ≤ S_a → T.conondeterminism ≤ h →
          aCnt + T.nondeterminism ≤ N_a →
          altCnt + T.alternationAux (polOfNat lastPol) ≤ Alt_a →
          T.alternationAux (some true) ≤ curK →
          lastPol ≤ 2 →
          AROSimInv M eS (enc a) S_a s c →
          ∃ P : TypedProgTree (regStepOf M enc κ f d a)
              (mkReg 5 h curK s aCnt c.output.length altCnt lastPol S_a N_a Alt_a)
              ([true, false] ++ c.output), P.Accepting ∧
            P.stackSize ≤ 2 + T.stackSize ∧
            P.nondeterminism ≤ T.nondeterminism + (curK - 1) ∧
            P.conondeterminism ≤ 2 * h + 2 * curK ∧
            P.alternationAux (some true) ≤ 2 * curK - 1 ∧
            P.collectFromUnivBlock = [universalTree2 (2 ^ h) curK] ∧
            P.AllRegs (regInv M enc κ f d a)) ∧
      -- Part B (`REAL_SPLIT`, mode 2, requires `2 ≤ curK`):
      (2 ≤ curK → ∀ {c : M.Config (enc a)} (T : ForallCompTree M (enc a) c),
        T.Accepting → T.workingSpace ≤ S_a → T.stackSize ≤ N_a →
        ∀ (h : ℕ) (s : SCfg) (aCnt altCnt lastPol : ℕ), h ≤ S_a → T.conondeterminism ≤ h →
          aCnt + T.nondeterminism ≤ N_a →
          altCnt + T.alternationAux (polOfNat lastPol) ≤ Alt_a →
          T.alternationAux (some true) ≤ curK - 1 →
          lastPol ≤ 2 →
          AROSimInv M eS (enc a) S_a s c →
          ∃ P : TypedProgTree (regStepOf M enc κ f d a)
              (mkReg 2 h curK s aCnt c.output.length altCnt lastPol S_a N_a Alt_a)
              ([true, false] ++ c.output), P.Accepting ∧
            P.stackSize ≤ 2 + T.stackSize ∧
            P.nondeterminism ≤ T.nondeterminism + (curK - 2) ∧
            P.conondeterminism ≤ 2 * h + 2 * curK ∧
            P.alternationAux (some true) ≤ 2 * curK - 3 ∧
            P.collectFromUnivBlock = universalTree2Children (2 ^ h) curK ∧
            P.collectFromExistBlock = universalTree2 (2 ^ h) curK ∧
            P.AllRegs (regInv M enc κ f d a)) := by
  dsimp only
  set eS := canonicalStateEmb State
  set S_a := f (κ a) + d * (Nat.log2 (enc a).length + 1)
  set N_a := f (κ a) * (Nat.log2 (enc a).length + 1)
  set Alt_a := f (κ a)
  intro curK
  induction curK with
  | zero => intro h1; omega
  | succ k ihk =>
    intro _ hkLe
    -- First build Part B (`REAL_SPLIT` at `k + 1`, assuming `2 ≤ k + 1`) using `ihk.1` (`REAL_EXIT`
    -- at `k`)
    have hSplit : 2 ≤ k + 1 → ∀ {c : M.Config (enc a)} (T : ForallCompTree M (enc a) c),
        T.Accepting → T.workingSpace ≤ S_a → T.stackSize ≤ N_a →
        ∀ (h : ℕ) (s : SCfg) (aCnt altCnt lastPol : ℕ), h ≤ S_a → T.conondeterminism ≤ h →
          aCnt + T.nondeterminism ≤ N_a →
          altCnt + T.alternationAux (polOfNat lastPol) ≤ Alt_a →
          T.alternationAux (some true) ≤ k + 1 - 1 →
          lastPol ≤ 2 →
          AROSimInv M eS (enc a) S_a s c →
          ∃ P : TypedProgTree (regStepOf M enc κ f d a)
              (mkReg 2 h (k + 1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a)
              ([true, false] ++ c.output), P.Accepting ∧ P.stackSize ≤ 2 + T.stackSize ∧
            P.nondeterminism ≤ T.nondeterminism + (k + 1 - 2) ∧
            P.conondeterminism ≤ 2 * h + 2 * (k + 1) ∧
            P.alternationAux (some true) ≤ 2 * (k + 1) - 3 ∧
            P.collectFromUnivBlock = universalTree2Children (2 ^ h) (k + 1) ∧
            P.collectFromExistBlock = universalTree2 (2 ^ h) (k + 1) ∧
            P.AllRegs (regInv M enc κ f d a) := by
      intro hk2 c T
      -- Helper for passthrough (`c.state = none` or `M.kind q = .exist`)
      have hPass : ∀ {c : M.Config (enc a)} (T : ForallCompTree M (enc a) c),
          T.Accepting → T.workingSpace ≤ S_a → T.stackSize ≤ N_a →
          (c.state = none ∨ ∃ q, c.state = some q ∧ M.kind q = .exist) →
          ∀ (h : ℕ) (s : SCfg) (aCnt altCnt lastPol : ℕ), h ≤ S_a → T.conondeterminism ≤ h →
            aCnt + T.nondeterminism ≤ N_a →
            altCnt + T.alternationAux (polOfNat lastPol) ≤ Alt_a →
            T.alternationAux (some true) ≤ k →
            lastPol ≤ 2 →
            AROSimInv M eS (enc a) S_a s c →
            ∃ P : TypedProgTree (regStepOf M enc κ f d a)
                (mkReg 2 h (k + 1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a)
                ([true, false] ++ c.output), P.Accepting ∧ P.stackSize ≤ 2 + T.stackSize ∧
              P.nondeterminism ≤ T.nondeterminism + (k - 1) ∧
              P.conondeterminism ≤ 2 * h + 2 * (k + 1) ∧
              P.alternationAux (some true) ≤ 2 * k - 1 ∧
              P.collectFromUnivBlock = universalTree2Children (2 ^ h) (k + 1) ∧
              P.collectFromExistBlock = universalTree2 (2 ^ h) (k + 1) ∧
              P.AllRegs (regInv M enc κ f d a) := by
        intro c T hacc hsp hst hleaf h s aCnt altCnt lastPol hh hco ha halt htk hlp hinv
        have hsp0 : AROSM.cfgSpace c ≤ S_a := by
          cases T <;> (first | exact le_trans (le_max_left _ _) hsp | exact hsp)
        have hst0 : c.output.length ≤ N_a := by
          cases T <;> (first | exact le_trans (le_max_left _ _) hst | exact hst)
        have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp0
        have ha_le : aCnt ≤ N_a := by omega
        have halt_le : altCnt ≤ Alt_a := by omega
        have hstk0_true : ([true, false] ++ c.output).getD 0 false = true := rfl
        have hnil : [true, false] ++ c.output = ([true, false] ++ c.output) ++ none.toList := by
          simp
        obtain ⟨Pex, e1, e2, e3, e4, e5, e6, e7⟩ :=
          (ihk (by omega) (by omega)).1 T hacc hsp hst hleaf h s aCnt altCnt lastPol hh hco ha halt
            htk hlp hinv
        have hcmd_pass : regStepOf M enc κ f d a
            (mkReg 2 h (k + 1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a) =
            if h = 0 then
              .univ none (mkReg 5 0 k s aCnt c.output.length altCnt lastPol S_a N_a Alt_a)
                none (dummyReg M 10 0 k S_a N_a Alt_a)
            else
              .univ none (dummyReg M 8 (h - 1) (k + 1) S_a N_a Alt_a)
                none (mkReg 4 (h - 1) (k +
                  1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a) := by
          rcases hleaf with hnone | ⟨q, hq, hkq⟩
          · have hs_st : s.state = none := by
              have := congrArg Cfg.state hinv.toCfg_eq
              simp only [SCfg.toCfg, Cfg.map, hnone, Option.map_none] at this; exact this
            simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, dummyReg_eq,
              hscfg, hst0, ha_le, halt_le, hs_st]
          · have hs_st : s.state = some (eS q) := by
              have := congrArg Cfg.state hinv.toCfg_eq
              simp only [SCfg.toCfg, Cfg.map, hq, Option.map_some] at this; exact this
            simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, dummyReg_eq,
              hscfg, hst0, ha_le, halt_le, hs_st, eS, AROSM.kindOfNat_apply, hkq]
        cases h with
        | zero =>
          simp only [↓reduceIte] at hcmd_pass
          obtain ⟨Td, d1, d2, d3, d4, d5, d6, d7⟩ :=
            (dummy_tree_build M enc κ f d a k (by omega) (by omega) 0 (Nat.zero_le _)).1
              ([true, false] ++ c.output) hstk0_true
          have hex := regCast_props M enc κ f d rfl hnil Pex
          set Pex' := regCast M enc κ f d rfl hnil Pex
          have hd := regCast_props M enc κ f d rfl hnil Td
          set Td' := regCast M enc κ f d rfl hnil Td
          refine ⟨.univ hcmd_pass Pex' Td', ⟨hex.1.mpr e1, hd.1.mpr d1⟩, ?_, ?_, ?_, ?_, ?_, ?_,
            ⟨⟨by omega, hh, hkLe, ha_le, hst0, halt_le, hlp, rfl, rfl, rfl, c, hinv, hsp0⟩,
              hex.2.2.2.2.2.2.2 _ |>.mpr e7, hd.2.2.2.2.2.2.2 _ |>.mpr d7⟩⟩
          · simp only [TypedProgTree.stackSize_univ, hex.2.1, hd.2.1, d2,
            List.length_append, List.length_cons, List.length_nil]
            have : c.output.length ≤ T.stackSize := by
              cases T <;> (first | exact le_max_left _ _ | exact le_rfl)
            omega
          · simp only [TypedProgTree.nondeterminism_univ, hex.2.2.1, hd.2.2.1]; omega
          · simp only [TypedProgTree.conondeterminism_univ, hex.2.2.2.1, hd.2.2.2.1]; omega
          · simp only [TypedProgTree.alternationAux_univ, hex.2.2.2.2.1,
            hd.2.2.2.2.1, ↓reduceIte]; omega
          · simp only [
            TypedProgTree.collectFromUnivBlock_univ, hex.2.2.2.2.2.1, hd.2.2.2.2.2.1, e6, d6,
              pow_zero, universalTree2Children_one hk2, Nat.add_sub_cancel, List.singleton_append]
          · simp only [
            TypedProgTree.collectFromExistBlock_univ, hex.2.2.2.2.2.1, hd.2.2.2.2.2.1, e6, d6,
              pow_zero, universalTree2_eq, universalTree2Children_one hk2, Nat.add_sub_cancel,
              List.singleton_append]
        | succ h' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcmd_pass
          have hcmd4 : regStepOf M enc κ f d a
              (mkReg 4 h' (k + 1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a) =
              .univ none (mkReg 5 (h' + 1) k s aCnt c.output.length altCnt lastPol S_a N_a Alt_a)
                none (dummyReg M 8 h' (k + 1) S_a N_a Alt_a) := by
            simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, dummyReg_eq]
          obtain ⟨Tds, b1, b2, b3, b4, b5, b6, _, b7⟩ :=
            (dummy_tree_build M enc κ f d a (k + 1) (by omega) hkLe h' (by omega)).2 hk2
              ([true, false] ++ c.output) hstk0_true
          have hds := regCast_props M enc κ f d rfl hnil Tds
          set Tds' := regCast M enc κ f d rfl hnil Tds
          have hex := regCast_props M enc κ f d rfl hnil Pex
          set Pex' := regCast M enc κ f d rfl hnil Pex
          let P4 : TypedProgTree (regStepOf M enc κ f d a)
              (mkReg 4 h' (k + 1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a)
              ([true, false] ++ c.output) :=
            .univ hcmd4 Pex' Tds'
          have h4 := regCast_props M enc κ f d rfl hnil P4
          set P4' := regCast M enc κ f d rfl hnil P4
          have hpow2 : 2 ≤ 2 ^ (h' + 1) := by
            rw [pow_succ]; have := Nat.one_le_two_pow (n := h'); omega
          have hdiv : 2 ^ (h' + 1) / 2 = 2 ^ h' := by
            rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
          have hstepU : universalTree2Children (2 ^ (h' + 1)) (k + 1) =
              universalTree2Children (2 ^ h') (k + 1) ++
                ([universalTree2 (2 ^ (h' + 1)) k] ++ universalTree2Children (2 ^ h') (k + 1)) := by
            rw [universalTree2Children_step hpow2 hk2, hdiv, Nat.add_sub_cancel, List.append_assoc]
          refine ⟨.univ hcmd_pass Tds' P4',
            ⟨hds.1.mpr b1, h4.1.mpr ⟨hex.1.mpr e1, hds.1.mpr b1⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_,
            ⟨⟨by omega, hh, hkLe, ha_le, hst0, halt_le, hlp, rfl, rfl, rfl, c, hinv, hsp0⟩,
              hds.2.2.2.2.2.2.2 _ |>.mpr b7, h4.2.2.2.2.2.2.2 _ |>.mpr
                ⟨⟨by omega, by omega, hkLe, ha_le, hst0, halt_le, hlp, rfl, rfl, rfl, c, hinv,
                  hsp0⟩, hex.2.2.2.2.2.2.2 _ |>.mpr e7, hds.2.2.2.2.2.2.2 _ |>.mpr b7⟩⟩⟩
          · simp only [P4, TypedProgTree.stackSize_univ, h4.2.1, hds.2.1, hex.2.1,
            b2, List.length_append, List.length_cons, List.length_nil]
            have : c.output.length ≤ T.stackSize := by
              cases T <;> (first | exact le_max_left _ _ | exact le_rfl)
            omega
          · simp only [P4, TypedProgTree.nondeterminism_univ, h4.2.2.1, hds.2.2.1, hex.2.2.1]; omega
          · simp only [P4, TypedProgTree.conondeterminism_univ, h4.2.2.2.1,
            hds.2.2.2.1, hex.2.2.2.1]
            omega
          · simp only [P4, TypedProgTree.alternationAux_univ, h4.2.2.2.2.1,
            hds.2.2.2.2.1, hex.2.2.2.2.1, ↓reduceIte]
            omega
          · simp only [P4, TypedProgTree.collectFromUnivBlock_univ, h4.2.2.2.2.2.1, hds.2.2.2.2.2.1,
              hex.2.2.2.2.2.1, b6, e6, hstepU]
          · rw [universalTree2_eq, hstepU]
            simp only [P4, TypedProgTree.collectFromExistBlock_univ,
              TypedProgTree.collectFromUnivBlock_univ,
              h4.2.2.2.2.2.1, hds.2.2.2.2.2.1, hex.2.2.2.2.2.1, b6, e6]
      -- Now induct on `T` for `REAL_SPLIT` at `k + 1`
      induction T with
      | @leaf c hfinal =>
        intro hacc hsp hst h s aCnt altCnt lastPol hh hco ha halt htk hlp hinv
        simpa [Nat.add_sub_cancel, show 2 * (k + 1) - 3 = 2 * k - 1 by omega] using
          hPass (.leaf hfinal) hacc hsp hst (Or.inl hfinal) h s aCnt altCnt lastPol hh hco ha halt
            (by omega) hlp hinv
      | @exist c q hq hk b ch _ =>
        intro hacc hsp hst h s aCnt altCnt lastPol hh hco ha halt htk hlp hinv
        simpa [Nat.add_sub_cancel, show 2 * (k + 1) - 3 = 2 * k - 1 by omega] using
          hPass (.exist hq hk b ch) hacc hsp hst (Or.inr ⟨q, hq, hk⟩) h s aCnt altCnt lastPol hh
            hco ha halt (by omega) hlp hinv
      | @det c q hq hk ch ih =>
        intro hacc hsp hst h s aCnt altCnt lastPol hh hco ha halt htk hlp hinv
        have hsp0 : AROSM.cfgSpace c ≤ S_a := le_trans (le_max_left _ _) hsp
        have hsp_ch : ch.workingSpace ≤ S_a := le_trans (le_max_right _ _) hsp
        have hsp1 : AROSM.cfgSpace (M.stepDet q c) ≤ S_a := by
          cases ch <;> (first | exact le_trans (le_max_left _ _) hsp_ch | exact hsp_ch)
        have hst0 : c.output.length ≤ N_a := le_trans (le_max_left _ _) hst
        have hst_ch : ch.stackSize ≤ N_a := le_trans (le_max_right _ _) hst
        have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp0
        have hs_st : s.state = some (eS q) := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hq, Option.map_some] at this; exact this
        obtain ⟨hinv', hout'⟩ := hinv.stepDet M eS hq hk hsp0 hsp1
        have hsym : VirtualWord.Native.input s ((enc a)[s.inputPos - 1]?) =
            inputSymbol ((enc a).map eBit) s.inputPos := by
          simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
            VirtualWord.Native.input_read (M.desc0 eS) (enc a) s
        set res0 := Universal.step (M.desc0 eS) ((enc a).map eBit) s
        set p0 := res0.2.map VirtualWord.Native.outputBit
        have hcout : c.output ++ p0.toList = (M.stepDet q c).output := by
          rw [hout']; rfl
        have hstk0 : c.output.length + (if p0.isSome then 1 else 0) =
          (M.stepDet q c).output.length := by
          rw [← hcout, List.length_append]; cases p0 <;> simp
        have ha_le : aCnt ≤ N_a := by simp [ForallCompTree.nondeterminism_det] at ha; omega
        have halt_le : altCnt ≤ Alt_a := by omega
        have hcmd : regStepOf M enc κ f d a
            (mkReg 2 h (k + 1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a) =
            .det p0 (mkReg 2 h (k + 1) res0.1 aCnt (M.stepDet q c).output.length altCnt lastPol
              S_a N_a Alt_a) := by
          simp only [p0, Option.isSome_map] at hstk0
          simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst0,
            ha_le, halt_le, hs_st, hsym,
            ← step_eq_stepWith, eS, AROSM.kindOfNat_apply, hk, res0, p0, hstk0]
        obtain ⟨Pch, c1, c2, c3, c4, c5, c6u, c6e, c7⟩ := ih hacc hsp_ch hst_ch h res0.1 aCnt altCnt
          lastPol hh hco ha halt htk hlp hinv'
        have hstk_eq : [true, false] ++ (M.stepDet q c).output =
            ([true, false] ++ c.output) ++ p0.toList := by
          rw [← hcout, List.append_assoc]
        have hch := regCast_props M enc κ f d rfl hstk_eq Pch
        set Pch' := regCast M enc κ f d rfl hstk_eq Pch
        refine ⟨.det hcmd Pch', hch.1.mpr c1, ?_, ?_, ?_, ?_, ?_, ?_,
          ⟨⟨by omega, hh, hkLe, ha_le, hst0, halt_le, hlp, rfl, rfl, rfl, c, hinv, hsp0⟩,
            hch.2.2.2.2.2.2.2 _ |>.mpr c7⟩⟩
        · simp [TypedProgTree.stackSize_det, ForallCompTree.stackSize_det, hch.2.1]; omega
        · simp [TypedProgTree.nondeterminism_det, ForallCompTree.nondeterminism_det,
          hch.2.2.1]; omega
        · simp [TypedProgTree.conondeterminism_det, hch.2.2.2.1]; omega
        · simp [TypedProgTree.alternationAux_det, hch.2.2.2.2.1]; omega
        · simp [TypedProgTree.collectFromUnivBlock_det, hch.2.2.2.2.2.1, c6u]
        · simp [TypedProgTree.collectFromExistBlock_det, hch.2.2.2.2.2.2.1, c6e]
      | @univ c q hq hk l r ihl ihr =>
        intro hacc hsp hst h s aCnt altCnt lastPol hh hco ha halt htk hlp hinv
        have hpos_h : 1 ≤ h := by simp [ForallCompTree.conondeterminism_univ] at hco; omega
        obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
        have hsp0 : AROSM.cfgSpace c ≤ S_a := le_trans (le_max_left _ _) hsp
        have hsp_l : l.workingSpace ≤ S_a :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hsp)
        have hsp_r : r.workingSpace ≤ S_a :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hsp)
        have hsp1l : AROSM.cfgSpace (M.stepBranch q false c) ≤ S_a := by
          cases l <;> (first | exact le_trans (le_max_left _ _) hsp_l | exact hsp_l)
        have hsp1r : AROSM.cfgSpace (M.stepBranch q true c) ≤ S_a := by
          cases r <;> (first | exact le_trans (le_max_left _ _) hsp_r | exact hsp_r)
        have hst0 : c.output.length ≤ N_a := le_trans (le_max_left _ _) hst
        have hst_l : l.stackSize ≤ N_a :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hst)
        have hst_r : r.stackSize ≤ N_a :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hst)
        have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp0
        have hs_st : s.state = some (eS q) := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hq, Option.map_some] at this; exact this
        obtain ⟨hinv0, hout0⟩ := hinv.stepBranch M eS hq (by rw [hk]; simp) false hsp0 hsp1l
        obtain ⟨hinv1, hout1⟩ := hinv.stepBranch M eS hq (by rw [hk]; simp) true hsp0 hsp1r
        have hsym : VirtualWord.Native.input s ((enc a)[s.inputPos - 1]?) =
            inputSymbol ((enc a).map eBit) s.inputPos := by
          simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
            VirtualWord.Native.input_read (M.desc0 eS) (enc a) s
        set res0 := Universal.step (M.desc0 eS) ((enc a).map eBit) s
        set res1 := Universal.step (M.desc1 eS) ((enc a).map eBit) s
        set p0 := res0.2.map VirtualWord.Native.outputBit
        set p1 := res1.2.map VirtualWord.Native.outputBit
        have hcout0 : c.output ++ p0.toList = (M.stepBranch q false c).output := by
          simp only [Bool.false_eq_true, ↓reduceIte] at hout0
          simp only [AROSM.stepBranch_eq, Action.apply_output, p0, res0, ← hout0]
        have hcout1 : c.output ++ p1.toList = (M.stepBranch q true c).output := by
          simp only [↓reduceIte] at hout1
          simp only [AROSM.stepBranch_eq, Action.apply_output, p1, res1, ← hout1]
        have hstk0 : c.output.length + (if p0.isSome then 1 else 0) =
            (M.stepBranch q false c).output.length := by
          rw [← hcout0, List.length_append]; cases p0 <;> simp
        have hstk1 : c.output.length + (if p1.isSome then 1 else 0) =
            (M.stepBranch q true c).output.length := by
          rw [← hcout1, List.length_append]; cases p1 <;> simp
        set alt' := altCnt + if lastPol = 2 then 0 else 1
        have halt_eq : alt' + max (l.alternationAux (some true)) (r.alternationAux (some true)) ≤
          Alt_a := by
          have h1 := halt
          simp only [ForallCompTree.alternationAux_univ, ← polOfNat_alt_univ] at h1
          dsimp only [alt']; omega
        have halt'_le : alt' ≤ Alt_a := by omega
        have ha_le : aCnt ≤ N_a := by omega
        have halt_le : altCnt ≤ Alt_a := by omega
        have hcmd2 : regStepOf M enc κ f d a
            (mkReg 2 (h' + 1) (k + 1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a) =
            .univ p0 (mkReg 2 h' (k + 1) res0.1 aCnt (M.stepBranch q false c).output.length
                alt' 2 S_a N_a Alt_a)
              none (mkReg 3 h' (k + 1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a) := by
          simp only [p0, Option.isSome_map] at hstk0
          simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst0,
            ha_le, halt_le, hs_st, hsym,
            ← step_eq_stepWith, eS, AROSM.kindOfNat_apply, hk, res0, p0, hstk0, alt',
            show ¬ Alt_a < alt' by omega]
        have hcmd3 : regStepOf M enc κ f d a
            (mkReg 3 h' (k + 1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a) =
            .univ none (dummyReg M 10 (h' + 1) k S_a N_a Alt_a)
              p1 (mkReg 2 h' (k + 1) res1.1 aCnt (M.stepBranch q true c).output.length
                alt' 2 S_a N_a Alt_a) := by
          simp only [p1, Option.isSome_map] at hstk1
          simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, dummyReg_eq,
            hsym, ← step_eq_stepWith, eS, res1, p1, hstk1, alt']
        have hco_l : l.conondeterminism ≤ h' := by
          simp [ForallCompTree.conondeterminism_univ] at hco; omega
        have hco_r : r.conondeterminism ≤ h' := by
          simp [ForallCompTree.conondeterminism_univ] at hco; omega
        have ha_l : aCnt + l.nondeterminism ≤ N_a := by
          simp [ForallCompTree.nondeterminism_univ] at ha; omega
        have ha_r : aCnt + r.nondeterminism ≤ N_a := by
          simp [ForallCompTree.nondeterminism_univ] at ha; omega
        have htk_l : l.alternationAux (some true) ≤ k + 1 - 1 := by
          simp [ForallCompTree.alternationAux_univ] at htk; omega
        have htk_r : r.alternationAux (some true) ≤ k + 1 - 1 := by
          simp [ForallCompTree.alternationAux_univ] at htk; omega
        obtain ⟨Pl, l1, l2, l3, l4, l5, l6u, _, l7⟩ := ihl hacc.1 hsp_l hst_l h' res0.1 aCnt alt' 2
          (by omega) hco_l ha_l (by change alt' + l.alternationAux (some true) ≤ Alt_a; omega)
          htk_l (by omega) hinv0
        obtain ⟨Pr, r1, r2, r3, r4, r5, r6u, _, r7⟩ := ihr hacc.2 hsp_r hst_r h' res1.1 aCnt alt' 2
          (by omega) hco_r ha_r (by change alt' + r.alternationAux (some true) ≤ Alt_a; omega)
          htk_r (by omega) hinv1
        have hstk0_true : ([true, false] ++ c.output).getD 0 false = true := rfl
        obtain ⟨Tmid, m1, m2, m3, m4, m5, m6, m7⟩ :=
          (dummy_tree_build M enc κ f d a k (by omega) (by omega) (h' + 1) hh).1
            ([true, false] ++ c.output) hstk0_true
        have hnil : [true, false] ++ c.output = ([true, false] ++ c.output) ++ none.toList := by
          simp
        have hstk_l : [true, false] ++ (M.stepBranch q false c).output =
            ([true, false] ++ c.output) ++ p0.toList := by rw [← hcout0, List.append_assoc]
        have hstk_r : [true, false] ++ (M.stepBranch q true c).output =
            ([true, false] ++ c.output) ++ p1.toList := by rw [← hcout1, List.append_assoc]
        have hpl := regCast_props M enc κ f d rfl hstk_l Pl
        set Pl' := regCast M enc κ f d rfl hstk_l Pl
        have hpr := regCast_props M enc κ f d rfl hstk_r Pr
        set Pr' := regCast M enc κ f d rfl hstk_r Pr
        have hmid := regCast_props M enc κ f d rfl hnil Tmid
        set Tmid' := regCast M enc κ f d rfl hnil Tmid
        let P3 : TypedProgTree (regStepOf M enc κ f d a)
            (mkReg 3 h' (k + 1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a)
            ([true, false] ++ c.output) :=
          .univ hcmd3 Tmid' Pr'
        have hp3 := regCast_props M enc κ f d rfl hnil P3
        set P3' := regCast M enc κ f d rfl hnil P3
        have hpow2 : 2 ≤ 2 ^ (h' + 1) := by
          rw [pow_succ]; have := Nat.one_le_two_pow (n := h'); omega
        have hdiv : 2 ^ (h' + 1) / 2 = 2 ^ h' := by
          rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
        have hstepU : universalTree2Children (2 ^ (h' + 1)) (k + 1) =
            universalTree2Children (2 ^ h') (k + 1) ++
              ([universalTree2 (2 ^ (h' + 1)) k] ++ universalTree2Children (2 ^ h') (k + 1)) := by
          rw [universalTree2Children_step hpow2 hk2, hdiv, Nat.add_sub_cancel, List.append_assoc]
        refine ⟨.univ hcmd2 Pl' P3',
          ⟨hpl.1.mpr l1, hp3.1.mpr ⟨hmid.1.mpr m1, hpr.1.mpr r1⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_,
          ⟨⟨by omega, hh, hkLe, ha_le, hst0, halt_le, hlp, rfl, rfl, rfl, c, hinv, hsp0⟩,
            hpl.2.2.2.2.2.2.2 _ |>.mpr l7, hp3.2.2.2.2.2.2.2 _ |>.mpr
              ⟨⟨by omega, by omega, hkLe, ha_le, hst0, halt_le, hlp, rfl, rfl, rfl, c, hinv, hsp0⟩,
                hmid.2.2.2.2.2.2.2 _ |>.mpr m7, hpr.2.2.2.2.2.2.2 _ |>.mpr r7⟩⟩⟩
        · simp only [P3, TypedProgTree.stackSize_univ,
          ForallCompTree.stackSize_univ, hp3.2.1, hpl.2.1,
            hpr.2.1, hmid.2.1, m2, List.length_append, List.length_cons, List.length_nil]
          omega
        · simp only [P3, TypedProgTree.nondeterminism_univ,
          ForallCompTree.nondeterminism_univ, hp3.2.2.1, hpl.2.2.1, hpr.2.2.1, hmid.2.2.1]
          omega
        · simp only [P3, TypedProgTree.conondeterminism_univ, hp3.2.2.2.1,
          hpl.2.2.2.1, hpr.2.2.2.1, hmid.2.2.2.1]
          omega
        · simp only [P3, TypedProgTree.alternationAux_univ, hp3.2.2.2.2.1,
          hpl.2.2.2.2.1, hpr.2.2.2.2.1, hmid.2.2.2.2.1, ↓reduceIte]
          omega
        · simp only [P3, TypedProgTree.collectFromUnivBlock_univ, hp3.2.2.2.2.2.1, hpl.2.2.2.2.2.1,
            hpr.2.2.2.2.2.1, hmid.2.2.2.2.2.1, l6u, r6u, m6, hstepU]
        · rw [universalTree2_eq, hstepU]
          simp only [P3, TypedProgTree.collectFromExistBlock_univ,
            TypedProgTree.collectFromUnivBlock_univ,
            hp3.2.2.2.2.2.1, hpl.2.2.2.2.2.1, hpr.2.2.2.2.2.1, hmid.2.2.2.2.2.1, l6u, r6u, m6]
    -- Helper for `REAL_EXIST` (mode 7) at `curK = k + 1 ≥ 2`
    have hExist : 2 ≤ k + 1 → ∀ {c : M.Config (enc a)} (T : ForallCompTree M (enc a) c),
        T.Accepting → T.workingSpace ≤ S_a → T.stackSize ≤ N_a →
        ∀ (h : ℕ) (s : SCfg) (aCnt altCnt : ℕ), h ≤ S_a → T.conondeterminism ≤ h →
          aCnt + T.nondeterminism ≤ N_a →
          altCnt + T.alternationAux (some false) ≤ Alt_a →
          T.alternationAux (some false) ≤ k →
          AROSimInv M eS (enc a) S_a s c →
          ∃ P : TypedProgTree (regStepOf M enc κ f d a)
              (mkReg 7 h (k + 1) s aCnt c.output.length altCnt 1 S_a N_a Alt_a)
              ([true, false] ++ c.output), P.Accepting ∧ P.stackSize ≤ 2 + T.stackSize ∧
            P.nondeterminism ≤ T.nondeterminism + (k - 1) ∧
            P.conondeterminism ≤ 2 * h + 2 * (k + 1) ∧
            P.alternationAux (some false) ≤ 2 * k ∧
            P.collectFromExistBlock = universalTree2 (2 ^ h) (k + 1) ∧
            P.AllRegs (regInv M enc κ f d a) := by
      intro hk2 c T
      induction T with
      | @leaf c hfinal =>
        intro hacc hsp hst h s aCnt altCnt hh hco ha halt htk hinv
        have hsp0 : AROSM.cfgSpace c ≤ S_a := hsp
        have hst0 : c.output.length ≤ N_a := hst
        have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp0
        have hs_st : s.state = none := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hfinal, Option.map_none] at this; exact this
        have ha_le : aCnt ≤ N_a := by simp [ForallCompTree.nondeterminism_leaf] at ha; omega
        have halt_le : altCnt ≤ Alt_a := by simp [ForallCompTree.alternationAux_leaf] at halt; omega
        have hcmd : regStepOf M enc κ f d a
            (mkReg 7 h (k + 1) s aCnt c.output.length altCnt 1 S_a N_a Alt_a) =
            .det none (mkReg 2 h (k + 1) s aCnt c.output.length altCnt 1 S_a N_a Alt_a) := by
          simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst0,
            ha_le, halt_le, hs_st]
        obtain ⟨Ps, s1, s2, s3, s4, s5, _, s6e, s7⟩ := hSplit hk2 (.leaf hfinal) hacc hsp hst h s
          aCnt altCnt 1 hh hco ha halt (by simp [ForallCompTree.alternationAux_leaf
            ]) (by omega) hinv
        have hnil : [true, false] ++ c.output = ([true, false] ++ c.output) ++ none.toList := by
          simp
        have hps := regCast_props M enc κ f d rfl hnil Ps
        set Ps' := regCast M enc κ f d rfl hnil Ps
        have halt_sw : Ps.alternationAux (some false) ≤ 1 + Ps.alternationAux (some true) :=
          (typed_altAux_le_of_none (some false) Ps).trans (typed_altAux_switch_le true Ps)
        refine ⟨.det hcmd Ps', hps.1.mpr s1, ?_, ?_, ?_, ?_, ?_,
          ⟨⟨by omega, hh, hkLe, ha_le, hst0, halt_le, by omega, rfl, rfl, rfl, c, hinv, hsp0⟩,
            hps.2.2.2.2.2.2.2 _ |>.mpr s7⟩⟩
        · simp only [TypedProgTree.stackSize_det, ForallCompTree.stackSize_leaf, hps.2.1,
            List.length_append, List.length_cons, List.length_nil] at s2 ⊢
          omega
        · simp only [TypedProgTree.nondeterminism_det, hps.2.2.1]; omega
        · simp only [TypedProgTree.conondeterminism_det, hps.2.2.2.1]; omega
        · simp only [TypedProgTree.alternationAux_det, hps.2.2.2.2.1]; omega
        · simp only [TypedProgTree.collectFromExistBlock_det, hps.2.2.2.2.2.2.1, s6e]
      | @univ c q hq hk l r _ _ =>
        intro hacc hsp hst h s aCnt altCnt hh hco ha halt htk hinv
        have hsp0 : AROSM.cfgSpace c ≤ S_a := le_trans (le_max_left _ _) hsp
        have hst0 : c.output.length ≤ N_a := le_trans (le_max_left _ _) hst
        have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp0
        have hs_st : s.state = some (eS q) := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hq, Option.map_some] at this; exact this
        have ha_le : aCnt ≤ N_a := by omega
        have halt_le : altCnt ≤ Alt_a := by omega
        have hcmd : regStepOf M enc κ f d a
            (mkReg 7 h (k + 1) s aCnt c.output.length altCnt 1 S_a N_a Alt_a) =
            .det none (mkReg 2 h (k + 1) s aCnt c.output.length altCnt 1 S_a N_a Alt_a) := by
          simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst0,
            ha_le, halt_le, hs_st, eS, AROSM.kindOfNat_apply, hk]
        have htk' : (ForallCompTree.univ hq hk l r).alternationAux (some true) ≤ k + 1 - 1 := by
          simp [ForallCompTree.alternationAux_univ] at htk ⊢; omega
        obtain ⟨Ps, s1, s2, s3, s4, s5, _, s6e, s7⟩ := hSplit hk2 (.univ hq hk l r) hacc hsp hst h s
          aCnt altCnt 1 hh hco ha halt htk' (by omega) hinv
        have hnil : [true, false] ++ c.output = ([true, false] ++ c.output) ++ none.toList := by
          simp
        have hps := regCast_props M enc κ f d rfl hnil Ps
        set Ps' := regCast M enc κ f d rfl hnil Ps
        have halt_sw : Ps.alternationAux (some false) ≤ 1 + Ps.alternationAux (some true) :=
          (typed_altAux_le_of_none (some false) Ps).trans (typed_altAux_switch_le true Ps)
        refine ⟨.det hcmd Ps', hps.1.mpr s1, ?_, ?_, ?_, ?_, ?_,
          ⟨⟨by omega, hh, hkLe, ha_le, hst0, halt_le, by omega, rfl, rfl, rfl, c, hinv, hsp0⟩,
            hps.2.2.2.2.2.2.2 _ |>.mpr s7⟩⟩
        · simp only [TypedProgTree.stackSize_det, ForallCompTree.stackSize_univ, hps.2.1,
            List.length_append, List.length_cons, List.length_nil] at s2 ⊢
          omega
        · simp only [TypedProgTree.nondeterminism_det, hps.2.2.1]; omega
        · simp only [TypedProgTree.conondeterminism_det, hps.2.2.2.1]; omega
        · simp only [TypedProgTree.alternationAux_det, hps.2.2.2.2.1]; omega
        · simp only [TypedProgTree.collectFromExistBlock_det, hps.2.2.2.2.2.2.1, s6e]
      | @det c q hq hk ch ih =>
        intro hacc hsp hst h s aCnt altCnt hh hco ha halt htk hinv
        have hsp0 : AROSM.cfgSpace c ≤ S_a := le_trans (le_max_left _ _) hsp
        have hsp_ch : ch.workingSpace ≤ S_a := le_trans (le_max_right _ _) hsp
        have hsp1 : AROSM.cfgSpace (M.stepDet q c) ≤ S_a := by
          cases ch <;> (first | exact le_trans (le_max_left _ _) hsp_ch | exact hsp_ch)
        have hst0 : c.output.length ≤ N_a := le_trans (le_max_left _ _) hst
        have hst_ch : ch.stackSize ≤ N_a := le_trans (le_max_right _ _) hst
        have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp0
        have hs_st : s.state = some (eS q) := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hq, Option.map_some] at this; exact this
        obtain ⟨hinv', hout'⟩ := hinv.stepDet M eS hq hk hsp0 hsp1
        have hsym : VirtualWord.Native.input s ((enc a)[s.inputPos - 1]?) =
            inputSymbol ((enc a).map eBit) s.inputPos := by
          simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
            VirtualWord.Native.input_read (M.desc0 eS) (enc a) s
        set res0 := Universal.step (M.desc0 eS) ((enc a).map eBit) s
        set p0 := res0.2.map VirtualWord.Native.outputBit
        have hcout : c.output ++ p0.toList = (M.stepDet q c).output := by rw [hout']; rfl
        have hstk0 : c.output.length + (if p0.isSome then 1 else 0) =
          (M.stepDet q c).output.length := by
          rw [← hcout, List.length_append]; cases p0 <;> simp
        have ha_le : aCnt ≤ N_a := by simp [ForallCompTree.nondeterminism_det] at ha; omega
        have halt_le : altCnt ≤ Alt_a := by omega
        have hcmd : regStepOf M enc κ f d a
            (mkReg 7 h (k + 1) s aCnt c.output.length altCnt 1 S_a N_a Alt_a) =
            .det p0 (mkReg 7 h (k + 1) res0.1 aCnt (M.stepDet q c).output.length altCnt 1
              S_a N_a Alt_a) := by
          simp only [p0, Option.isSome_map] at hstk0
          simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst0,
            ha_le, halt_le, hs_st, hsym,
            ← step_eq_stepWith, eS, AROSM.kindOfNat_apply, hk, res0, p0, hstk0]
        obtain ⟨Pch, c1, c2, c3, c4, c5, c6e, c7⟩ := ih hacc hsp_ch hst_ch h res0.1 aCnt altCnt hh
          hco ha halt htk hinv'
        have hstk_eq : [true, false] ++ (M.stepDet q c).output =
            ([true, false] ++ c.output) ++ p0.toList := by rw [← hcout, List.append_assoc]
        have hch := regCast_props M enc κ f d rfl hstk_eq Pch
        set Pch' := regCast M enc κ f d rfl hstk_eq Pch
        refine ⟨.det hcmd Pch', hch.1.mpr c1, ?_, ?_, ?_, ?_, ?_,
          ⟨⟨by omega, hh, hkLe, ha_le, hst0, halt_le, by omega, rfl, rfl, rfl, c, hinv, hsp0⟩,
            hch.2.2.2.2.2.2.2 _ |>.mpr c7⟩⟩
        · simp [TypedProgTree.stackSize_det, ForallCompTree.stackSize_det, hch.2.1]; omega
        · simp [TypedProgTree.nondeterminism_det, ForallCompTree.nondeterminism_det,
          hch.2.2.1]; omega
        · simp [TypedProgTree.conondeterminism_det, hch.2.2.2.1]; omega
        · simp [TypedProgTree.alternationAux_det, hch.2.2.2.2.1]; omega
        · simp [TypedProgTree.collectFromExistBlock_det, hch.2.2.2.2.2.2.1, c6e]
      | @exist c q hq hk b ch ih =>
        intro hacc hsp hst h s aCnt altCnt hh hco ha halt htk hinv
        have hsp0 : AROSM.cfgSpace c ≤ S_a := le_trans (le_max_left _ _) hsp
        have hsp_ch : ch.workingSpace ≤ S_a := le_trans (le_max_right _ _) hsp
        have hsp1 : AROSM.cfgSpace (M.stepBranch q b c) ≤ S_a := by
          cases ch <;> (first | exact le_trans (le_max_left _ _) hsp_ch | exact hsp_ch)
        have hst0 : c.output.length ≤ N_a := le_trans (le_max_left _ _) hst
        have hst_ch : ch.stackSize ≤ N_a := le_trans (le_max_right _ _) hst
        have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp0
        have hs_st : s.state = some (eS q) := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hq, Option.map_some] at this; exact this
        obtain ⟨hinv', hout'⟩ := hinv.stepBranch M eS hq (by rw [hk]; simp) b hsp0 hsp1
        have hsym : VirtualWord.Native.input s ((enc a)[s.inputPos - 1]?) =
            inputSymbol ((enc a).map eBit) s.inputPos := by
          simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
            VirtualWord.Native.input_read (M.desc0 eS) (enc a) s
        set r0 := Universal.step (M.desc0 eS) ((enc a).map eBit) s
        set r1 := Universal.step (M.desc1 eS) ((enc a).map eBit) s
        set p0 := r0.2.map VirtualWord.Native.outputBit
        set p1 := r1.2.map VirtualWord.Native.outputBit
        set pb := if b then p1 else p0
        set rb := if b then r1 else r0
        have hrb_eq : rb =
          Universal.step (if b then M.desc1 eS else M.desc0 eS) ((enc a).map eBit) s := by
          cases b <;> rfl
        have hpb_eq : pb = rb.2.map VirtualWord.Native.outputBit := by cases b <;> rfl
        have hcout : c.output ++ pb.toList = (M.stepBranch q b c).output := by
          rw [hpb_eq, hrb_eq, hout']; rfl
        have hstkb : c.output.length + (if pb.isSome then 1 else 0) =
          (M.stepBranch q b c).output.length := by
          rw [← hcout, List.length_append]; cases pb <;> simp
        have ha1 : aCnt + 1 ≤ N_a := by simp [ForallCompTree.nondeterminism_exist] at ha; omega
        have halt_le : altCnt ≤ Alt_a := by
          simp [ForallCompTree.alternationAux_exist] at halt; omega
        have hcmd : regStepOf M enc κ f d a
            (mkReg 7 h (k + 1) s aCnt c.output.length altCnt 1 S_a N_a Alt_a) =
            .exist p0 (mkReg 7 h (k + 1) r0.1 (aCnt + 1) (c.output.length +
              if p0.isSome then 1 else 0)
                altCnt 1 S_a N_a Alt_a)
              p1 (mkReg 7 h (k + 1) r1.1 (aCnt + 1) (c.output.length + if p1.isSome then 1 else 0)
                altCnt 1 S_a N_a Alt_a) := by
          simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst0, show aCnt ≤
            N_a by omega, halt_le,
            show ¬ N_a < aCnt + 1 by omega, show ¬ Alt_a < altCnt by omega, hs_st, hsym,
            ← step_eq_stepWith, eS, AROSM.kindOfNat_apply, hk, r0, r1, p0, p1]
        obtain ⟨Pch, c1, c2, c3, c4, c5, c6e, c7⟩ := ih hacc hsp_ch hst_ch h rb.1 (aCnt + 1) altCnt
          hh hco (by simp [ForallCompTree.nondeterminism_exist] at ha; omega)
          (by simpa [ForallCompTree.alternationAux_leaf, ForallCompTree.alternationAux_det,
            ForallCompTree.alternationAux_exist, ForallCompTree.alternationAux_univ] using halt)
          (by simpa [ForallCompTree.alternationAux_leaf, ForallCompTree.alternationAux_det,
            ForallCompTree.alternationAux_exist,
            ForallCompTree.alternationAux_univ] using htk) (by rwa [hrb_eq])
        have hr_eq : mkReg 7 h (k + 1) rb.1 (aCnt + 1) (M.stepBranch q b c).output.length
              altCnt 1 S_a N_a Alt_a =
            if b then
              mkReg 7 h (k + 1) r1.1 (aCnt + 1) (c.output.length + if p1.isSome then 1 else 0)
                altCnt 1 S_a N_a Alt_a
            else
              mkReg 7 h (k + 1) r0.1 (aCnt + 1) (c.output.length + if p0.isSome then 1 else 0)
                altCnt 1 S_a N_a Alt_a := by rw [← hstkb]; cases b <;> rfl
        have hstk_eq : [true, false] ++ (M.stepBranch q b c).output =
            ([true, false] ++ c.output) ++ (if b then p1 else p0).toList := by
          rw [← hcout, List.append_assoc]
        have hch := regCast_props M enc κ f d hr_eq hstk_eq Pch
        set Pch' := regCast M enc κ f d hr_eq hstk_eq Pch
        refine ⟨.exist hcmd b Pch', hch.1.mpr c1, ?_, ?_, ?_, ?_, ?_,
          ⟨⟨by omega, hh, hkLe, by omega, hst0, halt_le, by omega, rfl, rfl, rfl, c, hinv, hsp0⟩,
            hch.2.2.2.2.2.2.2 _ |>.mpr c7⟩⟩
        · simp [TypedProgTree.stackSize_exist, ForallCompTree.stackSize_exist, hch.2.1]; omega
        · simp [TypedProgTree.nondeterminism_exist,
          ForallCompTree.nondeterminism_exist, hch.2.2.1]; omega
        · simp [TypedProgTree.conondeterminism_exist, hch.2.2.2.1]; omega
        · simp [TypedProgTree.alternationAux_exist, hch.2.2.2.2.1]; omega
        · simp [TypedProgTree.collectFromExistBlock_exist, hch.2.2.2.2.2.2.1, c6e]
    -- Now prove Part A (`REAL_EXIT` at `k + 1`) using `real_exist_leaf_build`, `hSplit`, `hExist`
    refine ⟨?_, hSplit⟩
    intro c T hacc hsp hst hleaf h s aCnt altCnt lastPol hh hco ha halt htk hlp hinv
    have hsp0 : AROSM.cfgSpace c ≤ S_a := by
      cases T <;> (first | exact le_trans (le_max_left _ _) hsp | exact hsp)
    have hst0 : c.output.length ≤ N_a := by
      cases T <;> (first | exact le_trans (le_max_left _ _) hst | exact hst)
    have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp0
    have ha_le : aCnt ≤ N_a := by omega
    have halt_le : altCnt ≤ Alt_a := by omega
    cases T with
    | @leaf c hfinal =>
      have hs_st : s.state = none := by
        have := congrArg Cfg.state hinv.toCfg_eq
        simp only [SCfg.toCfg, Cfg.map, hfinal, Option.map_none] at this; exact this
      by_cases hk0 : k = 0
      · subst hk0
        have hcmd : regStepOf M enc κ f d a
            (mkReg 5 h 1 s aCnt c.output.length altCnt lastPol S_a N_a Alt_a) =
            .halt (scfgFinalIndex s + 2) := by
          simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst0,
            ha_le, halt_le, hs_st]
        refine ⟨.halt hcmd, ?_, ?_, by simp [TypedProgTree.nondeterminism_halt
          ], by simp [TypedProgTree.conondeterminism_halt
            ], by simp [TypedProgTree.alternationAux_halt
            ], by simp [TypedProgTree.collectFromUnivBlock_halt,
            universalTree2_eq, universalTree2Children_eq_nil_of_le_one],
          ⟨by omega, hh, hkLe, ha_le, hst0, halt_le, hlp, rfl, rfl, rfl, c, hinv, hsp0⟩⟩
        · simp only [TypedProgTree.Accepting_halt]
          rw [hinv.finalIndex_eq M eS]
          have hget : ([true, false] ++ c.output).getD (M.finalIndex c + 2) false =
              c.output.getD (M.finalIndex c) false := by
            rfl
          rw [hget]; exact hacc.2
        · simp [TypedProgTree.stackSize_halt, ForallCompTree.stackSize_leaf]; omega
      · have hk2 : 2 ≤ k + 1 := by omega
        have hcmd : regStepOf M enc κ f d a
            (mkReg 5 h (k + 1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a) =
            .exist none (mkReg 2 h (k + 1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a)
              none (mkReg 2 h (k + 1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a) := by
          simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst0,
            ha_le, halt_le, hs_st, show ¬ k + 1 ≤ 1 by omega]
        obtain ⟨Ps, s1, s2, s3, s4, s5, _, s6e, s7⟩ := hSplit hk2 (.leaf hfinal) hacc hsp hst h s
          aCnt altCnt lastPol hh hco ha halt (by simp [ForallCompTree.alternationAux_leaf]) hlp hinv
        have hnil : [true, false] ++ c.output =
            ([true, false] ++ c.output) ++
              (if false then (none : Option Bool) else none).toList := by
          simp
        have hps := regCast_props M enc κ f d rfl hnil Ps
        set Ps' := regCast M enc κ f d rfl hnil Ps
        have halt_sw : Ps.alternationAux (some false) ≤ 1 + Ps.alternationAux (some true) :=
          (typed_altAux_le_of_none (some false) Ps).trans (typed_altAux_switch_le true Ps)
        refine ⟨.exist hcmd false Ps', hps.1.mpr s1, ?_, ?_, ?_, ?_, ?_,
          ⟨⟨by omega, hh, hkLe, ha_le, hst0, halt_le, hlp, rfl, rfl, rfl, c, hinv, hsp0⟩,
            hps.2.2.2.2.2.2.2 _ |>.mpr s7⟩⟩
        · simp only [TypedProgTree.stackSize_exist, ForallCompTree.stackSize_leaf, hps.2.1,
            List.length_append, List.length_cons, List.length_nil] at s2 ⊢
          omega
        · simp only [TypedProgTree.nondeterminism_exist, hps.2.2.1]; omega
        · simp only [TypedProgTree.conondeterminism_exist, hps.2.2.2.1]; omega
        · simp only [TypedProgTree.alternationAux_exist, hps.2.2.2.2.1,
          Option.some.injEq, Bool.true_eq_false, ↓reduceIte]
          omega
        · simp only [TypedProgTree.collectFromUnivBlock_exist, hps.2.2.2.2.2.2.1, s6e]
    | @det c q hq hk _ =>
      rcases hleaf with hnone | ⟨q', hq', hkq'⟩
      · rw [hq] at hnone; cases hnone
      · rw [hq] at hq'; injection hq' with hqq; subst hqq; rw [hk] at hkq'; cases hkq'
    | @univ c q hq hk _ _ =>
      rcases hleaf with hnone | ⟨q', hq', hkq'⟩
      · rw [hq] at hnone; cases hnone
      · rw [hq] at hq'; injection hq' with hqq; subst hqq; rw [hk] at hkq'; cases hkq'
    | @exist c q hq hk b ch =>
      have hsp_ch : ch.workingSpace ≤ S_a := le_trans (le_max_right _ _) hsp
      have hsp1 : AROSM.cfgSpace (M.stepBranch q b c) ≤ S_a := by
        cases ch <;> (first | exact le_trans (le_max_left _ _) hsp_ch | exact hsp_ch)
      have hst_ch : ch.stackSize ≤ N_a := le_trans (le_max_right _ _) hst
      have hs_st : s.state = some (eS q) := by
        have := congrArg Cfg.state hinv.toCfg_eq
        simp only [SCfg.toCfg, Cfg.map, hq, Option.map_some] at this; exact this
      obtain ⟨hinv', hout'⟩ := hinv.stepBranch M eS hq (by rw [hk]; simp) b hsp0 hsp1
      have hsym : VirtualWord.Native.input s ((enc a)[s.inputPos - 1]?) =
          inputSymbol ((enc a).map eBit) s.inputPos := by
        simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
          VirtualWord.Native.input_read (M.desc0 eS) (enc a) s
      set r0 := Universal.step (M.desc0 eS) ((enc a).map eBit) s
      set r1 := Universal.step (M.desc1 eS) ((enc a).map eBit) s
      set p0 := r0.2.map VirtualWord.Native.outputBit
      set p1 := r1.2.map VirtualWord.Native.outputBit
      set pb := if b then p1 else p0
      set rb := if b then r1 else r0
      have hrb_eq : rb =
        Universal.step (if b then M.desc1 eS else M.desc0 eS) ((enc a).map eBit) s := by
        cases b <;> rfl
      have hpb_eq : pb = rb.2.map VirtualWord.Native.outputBit := by cases b <;> rfl
      have hcout : c.output ++ pb.toList = (M.stepBranch q b c).output := by
        rw [hpb_eq, hrb_eq, hout']; rfl
      have hstkb : c.output.length + (if pb.isSome then 1 else 0) =
          (M.stepBranch q b c).output.length := by
        rw [← hcout, List.length_append]; cases pb <;> simp
      set alt' := altCnt + if lastPol = 1 then 0 else 1
      have halt_ch : alt' + ch.alternationAux (some false) ≤ Alt_a := by
        have h1 := halt
        simp only [ForallCompTree.alternationAux_exist, ← polOfNat_alt_exist] at h1
        dsimp only [alt']; omega
      have ha1 : aCnt + 1 ≤ N_a := by simp [ForallCompTree.nondeterminism_exist] at ha; omega
      have htk_ch : ch.alternationAux (some false) ≤ k := by
        simp [ForallCompTree.alternationAux_exist] at htk; omega
      by_cases hk0 : k = 0
      · subst hk0
        have hch0 : ch.alternationAux (some false) = 0 := by omega
        have hcmd : regStepOf M enc κ f d a
            (mkReg 5 h 1 s aCnt c.output.length altCnt lastPol S_a N_a Alt_a) =
            .exist p0 (mkReg 6 h 1 r0.1 (aCnt + 1) (c.output.length + if p0.isSome then 1 else 0)
                alt' 1 S_a N_a Alt_a)
              p1 (mkReg 6 h 1 r1.1 (aCnt + 1) (c.output.length + if p1.isSome then 1 else 0)
                alt' 1 S_a N_a Alt_a) := by
          simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst0,
            ha_le, halt_le, hs_st, hsym,
            ← step_eq_stepWith, eS, AROSM.kindOfNat_apply, hk, r0, r1, p0, p1, alt',
            show ¬ N_a < aCnt + 1 by omega, show ¬ Alt_a < alt' by omega]
        obtain ⟨Pch, c1, c2, c3, c4, c5, c6e, c7⟩ := real_exist_leaf_build M enc κ f d a ch hacc
          hsp_ch hst_ch hch0 h rb.1 (aCnt + 1) alt' hh
          (by simp [ForallCompTree.nondeterminism_exist] at ha; omega) (by omega) (by rwa [hrb_eq])
        have hr_eq : mkReg 6 h 1 rb.1 (aCnt + 1) (M.stepBranch q b c).output.length
              alt' 1 S_a N_a Alt_a =
            if b then
              mkReg 6 h 1 r1.1 (aCnt + 1) (c.output.length + if p1.isSome then 1 else 0)
                alt' 1 S_a N_a Alt_a
            else
              mkReg 6 h 1 r0.1 (aCnt + 1) (c.output.length + if p0.isSome then 1 else 0)
                alt' 1 S_a N_a Alt_a := by rw [← hstkb]; cases b <;> rfl
        have hstk_eq : [true, false] ++ (M.stepBranch q b c).output =
            ([true, false] ++ c.output) ++ (if b then p1 else p0).toList := by
          rw [← hcout, List.append_assoc]
        have hch := regCast_props M enc κ f d hr_eq hstk_eq Pch
        set Pch' := regCast M enc κ f d hr_eq hstk_eq Pch
        refine ⟨.exist hcmd b Pch', hch.1.mpr c1, ?_, ?_, ?_, ?_, ?_,
          ⟨⟨by omega, hh, hkLe, ha_le, hst0, halt_le, hlp, rfl, rfl, rfl, c, hinv, hsp0⟩,
            hch.2.2.2.2.2.2.2 _ |>.mpr c7⟩⟩
        · simp [TypedProgTree.stackSize_exist, ForallCompTree.stackSize_exist, hch.2.1]; omega
        · simp [TypedProgTree.nondeterminism_exist,
          ForallCompTree.nondeterminism_exist, hch.2.2.1, c3]
        · simp [TypedProgTree.conondeterminism_exist, hch.2.2.2.1, c4]
        · simp [TypedProgTree.alternationAux_exist, hch.2.2.2.2.1, c5]
        · simp [TypedProgTree.collectFromUnivBlock_exist,
          hch.2.2.2.2.2.2.1, c6e, universalTree2_eq, universalTree2Children_eq_nil_of_le_one]
      · have hk2 : 2 ≤ k + 1 := by omega
        have hcmd : regStepOf M enc κ f d a
            (mkReg 5 h (k + 1) s aCnt c.output.length altCnt lastPol S_a N_a Alt_a) =
            .exist p0 (mkReg 7 h (k + 1) r0.1 (aCnt + 1) (c.output.length +
              if p0.isSome then 1 else 0)
                alt' 1 S_a N_a Alt_a)
              p1 (mkReg 7 h (k + 1) r1.1 (aCnt + 1) (c.output.length + if p1.isSome then 1 else 0)
                alt' 1 S_a N_a Alt_a) := by
          simp [regStepOf, regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst0,
            ha_le, halt_le, hs_st, hsym,
            ← step_eq_stepWith, eS, AROSM.kindOfNat_apply, hk, r0, r1, p0, p1, alt',
            show ¬ k + 1 ≤ 1 by omega, show ¬ N_a < aCnt + 1 by omega, show ¬ Alt_a < alt' by omega]
        obtain ⟨Pch, c1, c2, c3, c4, c5, c6e, c7⟩ := hExist hk2 ch hacc hsp_ch hst_ch h rb.1
          (aCnt + 1) alt' hh hco
          (by simp [ForallCompTree.nondeterminism_exist] at ha; omega) halt_ch
          htk_ch (by rwa [hrb_eq])
        have hr_eq : mkReg 7 h (k + 1) rb.1 (aCnt + 1) (M.stepBranch q b c).output.length
              alt' 1 S_a N_a Alt_a =
            if b then
              mkReg 7 h (k + 1) r1.1 (aCnt + 1) (c.output.length + if p1.isSome then 1 else 0)
                alt' 1 S_a N_a Alt_a
            else
              mkReg 7 h (k + 1) r0.1 (aCnt + 1) (c.output.length + if p0.isSome then 1 else 0)
                alt' 1 S_a N_a Alt_a := by rw [← hstkb]; cases b <;> rfl
        have hstk_eq : [true, false] ++ (M.stepBranch q b c).output =
            ([true, false] ++ c.output) ++ (if b then p1 else p0).toList := by
          rw [← hcout, List.append_assoc]
        have hch := regCast_props M enc κ f d hr_eq hstk_eq Pch
        set Pch' := regCast M enc κ f d hr_eq hstk_eq Pch
        refine ⟨.exist hcmd b Pch', hch.1.mpr c1, ?_, ?_, ?_, ?_, ?_,
          ⟨⟨by omega, hh, hkLe, ha_le, hst0, halt_le, hlp, rfl, rfl, rfl, c, hinv, hsp0⟩,
            hch.2.2.2.2.2.2.2 _ |>.mpr c7⟩⟩
        · simp [TypedProgTree.stackSize_exist, ForallCompTree.stackSize_exist, hch.2.1]; omega
        · simp [TypedProgTree.nondeterminism_exist,
          ForallCompTree.nondeterminism_exist, hch.2.2.1]; omega
        · simp [TypedProgTree.conondeterminism_exist, hch.2.2.2.1]; omega
        · simp [TypedProgTree.alternationAux_exist, hch.2.2.2.2.1]; omega
        · simp [TypedProgTree.collectFromUnivBlock_exist, hch.2.2.2.2.2.2.1, c6e]


end

end Papers.arxiv_2208_12543
