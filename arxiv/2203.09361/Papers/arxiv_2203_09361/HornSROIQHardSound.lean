module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornSROIQHardPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import Mathlib.Tactic.Linarith

/-!
# Soundness and Intended Model for the Horn-SROIQ ATM Reduction

This module establishes the MSB-first binary-tree path arithmetic (`pathVal`, `natPath`,
`exists_succ_split`), the trivial 1-element consistency witness `mkATMSROIQTBox_always_consistent`,
and the explicit intended model `M_w` proving soundness of the Horn-$\mathcal{SROIQ}$ reduction:
`EntailsUCQ (mkATMSROIQInit w) (mkATMSROIQTBox tbl w.length B).toTBox (fun _ => 0) [cAcc(x)] →
atm.Accepts w`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM

/-! ### MSB-First Binary Tree Path Arithmetic -/

/-- Value of an MSB-first binary path (`false = 0`, `true = 1`). -/
@[expose] def pathVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + pathVal bs

/-- MSB-first `B`-bit binary path for `p : ℕ`. -/
@[expose] def natPath : ℕ → ℕ → List Bool
  | 0, _ => []
  | B + 1, p => p.testBit B :: natPath B p

theorem pathVal_append (l₁ l₂ : List Bool) :
    pathVal (l₁ ++ l₂) = pathVal l₁ * 2 ^ l₂.length + pathVal l₂ := by
  induction l₁ with
  | nil => simp [pathVal]
  | cons b bs ih =>
    simp only [List.cons_append, pathVal, List.length_append, ih, Nat.pow_add]
    split_ifs <;> ring
theorem pathVal_replicate_false (k : ℕ) : pathVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, pathVal, ih]
theorem pathVal_replicate_true (k : ℕ) : pathVal (List.replicate k true) + 1 = 2 ^ k := by
  induction k with
  | zero => simp [pathVal]
  | succ k ih =>
    simp only [List.replicate_succ, pathVal, List.length_replicate, ↓reduceIte, pow_succ]; omega
theorem pathVal_lt_two_pow (p : List Bool) : pathVal p < 2 ^ p.length := by
  induction p with
  | nil => simp [pathVal]
  | cons b bs ih =>
    simp only [pathVal, List.length_cons, pow_succ]
    split_ifs <;> omega
theorem pathVal_next (pref : List Bool) (k : ℕ) :
    pathVal (pref ++ [false] ++ List.replicate k true) + 1 =
      pathVal (pref ++ [true] ++ List.replicate k false) := by
  rw [pathVal_append, pathVal_append, pathVal_append, pathVal_append]
  have h1 := pathVal_replicate_true k
  have h0 := pathVal_replicate_false k
  simp only [pathVal, List.length_singleton, List.length_replicate, ↓reduceIte,
    Bool.false_eq_true, pow_one, add_zero, List.length_nil, pow_zero] at h1 h0 ⊢
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  zify [hpos] at h1 ⊢
  linarith
theorem natPath_length (B p : ℕ) : (natPath B p).length = B := by
  induction B with
  | zero => rfl
  | succ B ih => simp [natPath, ih]

theorem pathVal_natPath {B p : ℕ} (hp : p < 2 ^ B) : pathVal (natPath B p) = p := by
  induction B generalizing p with
  | zero => simp [natPath, pathVal]; omega
  | succ B ih =>
    simp only [natPath, pathVal, natPath_length]
    have hpow2 : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ']
    have hpos : 0 < 2 ^ B := by positivity
    have hdiv_lt : p / 2 ^ B < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow2]; exact hp)
    have hdiv : p / 2 ^ B = 0 ∨ p / 2 ^ B = 1 := by
      cases h : p / 2 ^ B with
      | zero => exact Or.inl rfl
      | succ k =>
        cases k with
        | zero => exact Or.inr rfl
        | succ _ => omega
    have hmod : p % 2 ^ B < 2 ^ B := Nat.mod_lt p hpos
    have hbit_mod : ∀ m, m ≤ B → natPath m p = natPath m (p % 2 ^ B) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [natPath]; congr 1
        · rw [Nat.testBit_mod_two_pow]; simp [show m < B by omega]
        · exact ihm (by omega)
    rw [hbit_mod B le_rfl, ih hmod]
    have htb : p.testBit B = decide (2 ^ B ≤ p) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; rcases hdiv with h0 | h1
      · have hlt : p < 2 ^ B := by
          have := Nat.div_add_mod p (2 ^ B); rw [h0, mul_zero, zero_add] at this; omega
        simp [h0, Nat.not_le.mpr hlt]
      · have hge : 2 ^ B ≤ p := by
          have := Nat.div_add_mod p (2 ^ B); rw [h1, mul_one] at this; omega
        simp [h1, hge]
    rw [htb]
    by_cases hge : 2 ^ B ≤ p
    · simp only [hge, decide_true, ↓reduceIte]
      have h1 : p / 2 ^ B = 1 := by
        rcases hdiv with h0 | h1
        · have := Nat.div_add_mod p (2 ^ B); rw [h0, mul_zero, zero_add] at this; omega
        · exact h1
      have := Nat.div_add_mod p (2 ^ B); rw [h1, mul_one] at this; omega
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact Nat.mod_eq_of_lt (Nat.not_le.mp hge)

theorem natPath_pathVal (p : List Bool) : natPath p.length (pathVal p) = p := by
  induction p with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, natPath, pathVal]
    have hlt := pathVal_lt_two_pow bs
    have htb : ((if b then 2 ^ bs.length else 0) + pathVal bs).testBit bs.length = b := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases b
      · simp [Nat.div_eq_of_lt hlt]
      · simp only [↓reduceIte]
        have hq : (2 ^ bs.length + pathVal bs) / 2 ^ bs.length = 1 := by
          rw [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt hlt]
        simp [hq]
    have htail : ∀ m, m ≤ bs.length →
        natPath m ((if b then 2 ^ bs.length else 0) + pathVal bs) = natPath m (pathVal bs) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [natPath]; congr 1
        · cases b
          · simp
          · simp only [↓reduceIte]
            rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            have hpow : 2 ^ bs.length = 2 ^ m * 2 ^ (bs.length - m) := by
              rw [← Nat.pow_add]; congr 1; omega
            have hge1 : 1 ≤ bs.length - m := by omega
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hge1
            have h2d : 2 ^ (bs.length - m) = 2 * 2 ^ d := by rw [hd, pow_succ']
            rw [hpow, Nat.mul_add_div (by positivity : 0 < 2 ^ m), h2d]; simp [Nat.add_mod]
        · exact ihm (by omega)
    rw [htb, htail bs.length le_rfl, ih]

theorem pathVal_inj {p₁ p₂ : List Bool} (hl : p₁.length = p₂.length)
    (hv : pathVal p₁ = pathVal p₂) : p₁ = p₂ := by
  rw [← natPath_pathVal p₁, ← natPath_pathVal p₂, hl, hv]

theorem exists_succ_split {B p : ℕ} (hp : p + 1 < 2 ^ B) :
    ∃ (pref : List Bool) (k : ℕ), pref.length + 1 + k = B ∧
      natPath B p = pref ++ [false] ++ List.replicate k true ∧
      natPath B (p + 1) = pref ++ [true] ++ List.replicate k false := by
  induction B generalizing p with
  | zero => simp at hp
  | succ B ih =>
    by_cases hlt : p + 1 < 2 ^ B
    · obtain ⟨pref, k, hlen, h1, h2⟩ := ih hlt
      have hb0 : p.testBit B = false := testBit_eq_false_of_lt_two_pow (by omega)
      have hb1 : (p + 1).testBit B = false := testBit_eq_false_of_lt_two_pow hlt
      refine ⟨false :: pref, k, by simp; omega, by simp [natPath, hb0, h1],
        by simp [natPath, hb1, h2]⟩
    · by_cases heq : p + 1 = 2 ^ B
      · refine ⟨[], B, by simp; omega, ?_, ?_⟩
        · apply pathVal_inj (by simp [natPath_length])
          rw [pathVal_natPath (by omega)]
          have ht := pathVal_replicate_true B
          simp only [List.nil_append, List.cons_append, pathVal, Bool.false_eq_true, ↓reduceIte,
            zero_add]; omega
        · apply pathVal_inj (by simp [natPath_length])
          rw [pathVal_natPath (by omega)]
          simp only [List.nil_append, List.cons_append, pathVal, List.length_replicate,
            ↓reduceIte, pathVal_replicate_false, add_zero, heq]
      · have hge : 2 ^ B ≤ p := by omega
        have hp' : (p - 2 ^ B) + 1 < 2 ^ B := by rw [pow_succ'] at hp; omega
        obtain ⟨pref, k, hlen, h1, h2⟩ := ih hp'
        have hsub : ∀ x m, m ≤ B → 2 ^ B ≤ x → x < 2 ^ (B + 1) →
            natPath m x = natPath m (x - 2 ^ B) := by
          intro x m hm hx1 hx2
          have : x = 2 ^ B + (x - 2 ^ B) := by omega
          conv_lhs => rw [this]
          induction m with
          | zero => rfl
          | succ m ihm =>
            simp only [natPath]; congr 1
            · rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
              have hpow : 2 ^ B = 2 ^ m * 2 ^ (B - m) := by rw [← Nat.pow_add]; congr 1; omega
              have hge1 : 1 ≤ B - m := by omega
              obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hge1
              have h2d : 2 ^ (B - m) = 2 * 2 ^ d := by rw [hd, pow_succ']
              rw [hpow, Nat.mul_add_div (by positivity : 0 < 2 ^ m), h2d]; simp [Nat.add_mod]
            · exact ihm (by omega)
        have htb1 : ∀ x, 2 ^ B ≤ x → x < 2 ^ (B + 1) → x.testBit B = true := by
          intro x hx1 hx2; rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hq : x / 2 ^ B = 1 := by
            have hpow2 : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ']
            have hpos : 0 < 2 ^ B := by positivity
            have hlt2 : x / 2 ^ B < 2 :=
              Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow2]; exact hx2)
            have hge1 : 1 ≤ x / 2 ^ B := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hx1)
            omega
          simp [hq]
        refine ⟨true :: pref, k, by simp; omega, ?_, ?_⟩
        · simp only [natPath, htb1 p hge (by omega), hsub p B le_rfl hge (by omega), h1,
            List.cons_append]
        · have heq1 : p + 1 - 2 ^ B = (p - 2 ^ B) + 1 := by omega
          simp only [natPath, htb1 (p + 1) (by omega) hp,
            hsub (p + 1) B le_rfl (by omega) hp, heq1, h2, List.cons_append]

theorem natPath_two_pow_pred {B : ℕ} (hB : 1 ≤ B) :
    natPath B (2 ^ (B - 1)) = true :: List.replicate (B - 1) false := by
  apply pathVal_inj
  · simp [natPath_length]; omega
  · rw [pathVal_natPath (Nat.pow_lt_pow_right (by norm_num) (by omega))]
    simp [pathVal, pathVal_replicate_false]

/-! ### ATM Step-Coins and Universal Consistency -/

theorem stepCoins_append_singleton {kT : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) {w : List Bool}
    (c : Cfg kT Bool State w) (coins : List Bool) (b : Bool) :
    atm.toPTM.stepCoins (coins ++ [b]) c = atm.next b (atm.toPTM.stepCoins coins c) := by
  induction coins generalizing c with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, MultiTapeATM.stepCoins_cons]; exact ih (atm.next a c)

theorem space_bound_stepCoins {kT : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) {w : List Bool} {S : ℕ}
    (hS : atm.toPTM.toNTM.RunsInSpace w S) (coins : List Bool) (i : Fin kT) :
    ((atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)).workTapePos i).natAbs ≤ S ∧
    ∀ z, (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)).workTapes i z ≠ none →
      z.natAbs ≤ S := by
  have hpos : ∀ cs : List Bool,
      ((atm.toPTM.stepCoins cs (atm.toPTM.toNTM.initCfg w)).workTapePos i).natAbs ≤ S := by
    intro cs
    obtain ⟨rp, hhead, _, hlast⟩ :=
      (atm.toPTM.exists_runPath_toNTM_iff (c := atm.toPTM.toNTM.initCfg w)).mpr ⟨cs, rfl, rfl⟩
    have hwin := MultiTapeNTM.RunPath.inWindow_of_space_le (p := rp) (s := S)
      (fun j => by rw [hhead]; rfl) (hS ⟨rp, hhead⟩)
    have hmem := hwin rp.last rp.last_mem i
    rw [hlast] at hmem; exact mem_window.mp hmem
  refine ⟨hpos coins, ?_⟩
  induction coins using List.reverseRecOn with
  | nil =>
    intro z hz; exact absurd rfl hz
  | append_singleton cs b ih =>
    intro z hz; rw [stepCoins_append_singleton] at hz
    set cfg := atm.toPTM.stepCoins cs (atm.toPTM.toNTM.initCfg w)
    cases hst : cfg.state with
    | none =>
      have : atm.next b cfg = cfg := by simp [MultiTapeATM.next, hst]
      rw [this] at hz; exact ih z hz
    | some qS =>
      rw [MultiTapeATM.next_of_state atm hst] at hz
      by_cases hzeq : z = cfg.workTapePos i
      · rw [hzeq]; exact hpos cs
      · apply ih z
        cases hwr : ((atm.action qS cfg.inputSymbol cfg.workTapeSymbols b).workTapes i).1 with
        | none => simpa [Action.apply, hwr] using hz
        | some s => simpa [Action.apply, hwr, Function.update_of_ne hzeq] using hz

private theorem allWReads_length : ∀ k w, w ∈ allWReads k → w.length = k
  | 0, w, hw => by simp [allWReads] at hw; simp [hw]
  | k + 1, w, hw => by
    simp only [allWReads, List.mem_flatMap, List.mem_range, List.mem_map] at hw
    obtain ⟨_, _, rest, hrest, rfl⟩ := hw
    simp [allWReads_length k rest hrest]

theorem atm_row_spec {kT numStates : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) (eS : State ≃ Fin numStates) :
    let tbl := compileATM atm eS
    ∀ r ∈ tbl.rows, ∃ qS : State,
      r.q = (eS qS).val ∧ r.out < 3 ∧ r.inSym < 3 ∧ r.wReads.length = kT ∧
      (∀ b : Bool,
        let act := atm.action qS (idxToOptBool r.inSym)
          (fun i => idxToOptBool (r.wReads.getD i.val 0)) b
        r.nextQ b = (match act.state with | some q' => (eS q').val | none => numStates) ∧
        r.nextOut b = stepOutStatus r.out act.output ∧
        r.inMove b = signIdx act.inputTape ∧
        (∀ i : Fin kT, (r.wWrites b).getD i.val 0 =
          optBoolIdx ((act.workTapes i).1.getD (idxToOptBool (r.wReads.getD i.val 0)))) ∧
        (∀ i : Fin kT, (r.wMoves b).getD i.val 1 = signIdx (act.workTapes i).2)) := by
  intro tbl r hr; simp only [tbl, compileATM_def, List.mem_map] at hr
  obtain ⟨⟨r0, idx⟩, hzip, rfl⟩ := hr
  have hr0 := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hzip)
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_range, List.mem_map, true_and] at hr0
  obtain ⟨q, out, hout, inSym, hinSym, wReads, hwReads, rfl⟩ := hr0
  refine ⟨eS.symm q, by simp, hout, hinSym, allWReads_length kT wReads hwReads, fun b => ?_⟩
  cases b <;>
    dsimp only [ATMRow.nextQ_def, ATMRow.nextOut_def, ATMRow.inMove_def, ATMRow.wWrites_def,
      ATMRow.wMoves_def]
  · refine ⟨rfl, rfl, rfl, fun i => ?_, fun i => ?_⟩ <;> simp [List.getD_eq_getElem?_getD]
  · refine ⟨rfl, rfl, rfl, fun i => ?_, fun i => ?_⟩ <;> simp [List.getD_eq_getElem?_getD]

/-- Since `mkATMSROIQTBox` contains no `⊥`, functionality, or nominal axioms, EVERY state set is
consistent with `(mkATMSROIQTBox tbl n B).toTBox` (witnessed by the 1-element all-true model). -/
theorem mkATMSROIQTBox_always_consistent (tbl : ATMTable) (n B : ℕ) (s : Set GroundAtom) :
    ConsistentSet s (mkATMSROIQTBox tbl n B).toTBox := by
  refine ⟨Unit, ⟨()⟩, ⟨fun _ => (), fun _ _ => True⟩, fun _ _ => trivial, ?_⟩
  rw [HornSROIQTBox.satisfiesTBox_iff]; refine ⟨?_, fun _ _ _ _ _ _ _ => trivial⟩
  rw [satisfies_hornALCHOIQ_iff]; refine ⟨fun _ _ _ _ _ => trivial, fun ax hax => ?_⟩
  have hnoBot : ∀ lhs, ax ≠ HornALCHOIQAxiom.conj lhs none := by
    intro lhs heq; subst heq; simp only [mkATMSROIQTBox_def, List.mem_append] at hax
    rcases hax with (((h | h) | h) | h) | h
    · simp only [atmTreeAxioms_def, axForall_def, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_flatMap, List.mem_map, List.mem_range] at h
      rcases h with (((h | h | h | h | h | h | h | h | h) | ⟨_, _, h | h⟩) | ⟨_, _, h⟩) |
        ⟨_, _, ((h | h | h | h | h | h | h | h) |
          ⟨_, _, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h⟩) |
          (h | h | h | h | h | h | h | h)⟩ <;> cases h
    · simp only [atmInputAxioms_def, axForall_def, List.mem_flatMap, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      obtain ⟨_, _, (h | h) | ⟨_, _, h | h | h⟩⟩ := h <;> cases h
    · simp only [List.mem_flatMap, atmRowAxioms_def, axForall_def, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      obtain ⟨_, _, ((h | h | h | h | h | h | h) | ⟨_, _, h | h⟩) | ⟨_, _, h | h | h | h⟩⟩ := h <;>
        cases h
    · simp only [atmAcceptAxioms_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap] at h
      rcases h with (h | h | h) | ⟨_, _, h⟩
      · cases h
      · cases h
      · cases h
      · split_ifs at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> cases h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> cases h
    · simp only [atmRoleSubAxioms_def, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with (h | h) | h
      · cases h
      · cases h
      · split_ifs at h <;> simp at h
  cases ax with
  | conj lhs rhs =>
    cases rhs with
    | none => exact absurd rfl (hnoBot lhs)
    | some _ => intro _ _; trivial
  | exR _ _ _ => intro _ _; exact ⟨(), trivial, trivial⟩
  | exL _ _ _ => intro _ _ _ _; trivial
  | func _ _ _ => intro _ _ _ _ _ _ _ _; rfl
  | nomR _ _ => intro _ _; rfl
  | roleSub _ _ => intro _ _ _; trivial
  | nomL _ _ => trivial

/-! ### Explicit Intended Model `M_w` and Soundness -/

/-- Reachable coin prefixes along `atm` on `w` (stopping once halted). -/
inductive ATMReach {kT : ℕ} {State : Type} (atm : MultiTapeATM kT Bool State) (w : List Bool) :
    List Bool → Prop
  | nil : ATMReach atm w []
  | snoc {c : List Bool} (b : Bool) :
      ATMReach atm w c → (atm.toPTM.stepCoins c (atm.toPTM.toNTM.initCfg w)).state ≠ none →
      ATMReach atm w (c ++ [b])

private theorem cId_mod {t i : ℕ} (ht : t < 64) : cId t i % 64 = t := by dsimp only [cId_def]; omega
private theorem cId_div {t i : ℕ} (ht : t < 64) : cId t i / 64 = i := by dsimp only [cId_def]; omega
private theorem rId_div2_mod {t i : ℕ} (ht : t < 16) : (rId t i / 2) % 16 = t := by
  dsimp only [rId_def]; omega
private theorem rId_div2_div {t i : ℕ} (ht : t < 16) : (rId t i / 2) / 16 = i := by
  dsimp only [rId_def]; omega
private theorem div2_bit (j : ℕ) (b : Bool) : (2 * j + if b then 1 else 0) / 2 = j := by
  cases b <;> dsimp <;> omega
private theorem mod2_bit (j : ℕ) (b : Bool) : ((2 * j + if b then 1 else 0) % 2 == 1) = b := by
  have h : (2 * j + if b then 1 else 0) % 2 = if b then 1 else 0 := by cases b <;> dsimp <;> omega
  rw [h]; cases b <;> rfl
private theorem beq_ite_bit (b : Bool) : ((if b then 1 else 0) == 1) = b := by cases b <;> rfl
private theorem div6_bit (i : ℕ) (b : Bool) {s : ℕ} (hs : s < 3) :
    (6 * i + 3 * (if b then 1 else 0) + s) / 6 = i := by cases b <;> dsimp <;> omega
private theorem mod6_bit (i : ℕ) (b : Bool) {s : ℕ} (hs : s < 3) :
    (6 * i + 3 * (if b then 1 else 0) + s) % 3 = s := by cases b <;> dsimp <;> omega
private theorem bit6_bit (i : ℕ) (b : Bool) {s : ℕ} (hs : s < 3) :
    (((6 * i + 3 * (if b then 1 else 0) + s) / 3) % 2 == 1) = b := by
  have h : ((6 * i + 3 * (if b then 1 else 0) + s) / 3) % 2 = if b then 1 else 0 := by
    cases b <;> dsimp <;> omega
  rw [h]; cases b <;> rfl
private theorem pathVal_next' (pref : List Bool) (k : ℕ) :
    pathVal (pref ++ true :: List.replicate k false) =
      pathVal (pref ++ false :: List.replicate k true) + 1 := by
  simpa [List.append_assoc] using (pathVal_next pref k).symm

private noncomputable def atmCfgOf {kT : ℕ} {State : Type} (atm : MultiTapeATM kT Bool State)
    (w : List Bool) (coins : List Bool) : Cfg kT Bool State w :=
  atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)

private theorem atmCfgOf_step {kT : ℕ} {State : Type} (atm : MultiTapeATM kT Bool State)
    (w : List Bool) {c : List Bool} {qS : State} (hq : (atmCfgOf atm w c).state = some qS)
    (b : Bool) :
    atmCfgOf atm w (c ++ [b]) =
      (atm.action qS (atmCfgOf atm w c).inputSymbol
        (atmCfgOf atm w c).workTapeSymbols b).apply (atmCfgOf atm w c) := by
  dsimp only [atmCfgOf] at hq ⊢; rw [stepCoins_append_singleton, MultiTapeATM.next_of_state atm hq]

private def atmFwdRoleRel {kT : ℕ} {State : Type} (atm : MultiTapeATM kT Bool State)
    (w : List Bool) (B : ℕ) (r : ℕ) (x y : List Bool × List Bool) : Prop :=
  let idx := (r / 2) / 16
  let c := x.1; let p := x.2
  match (r / 2) % 16 with
  | 0 => ATMReach atm w c ∧ p.length < B ∧ y = (c, p ++ [false])
  | 1 => ATMReach atm w c ∧ p.length < B ∧ y = (c, p ++ [true])
  | 2 => ATMReach atm w c ∧ (atmCfgOf atm w c).state ≠ none ∧ p = [] ∧
    y = (c ++ [idx == 1], [])
  | 3 => ATMReach atm w c ∧ (atmCfgOf atm w c).state ≠ none ∧
    p.length = idx / 2 ∧ idx / 2 ≤ B ∧ y = (c ++ [idx % 2 == 1], p)
  | 4 => ATMReach atm w c ∧ (atmCfgOf atm w c).state ≠ none ∧
    idx / 2 < B ∧ ∃ pref, pref.length = idx / 2 ∧ p = pref ++ [false] ∧
      y = (c ++ [idx % 2 == 1], pref)
  | 5 => ATMReach atm w c ∧ (atmCfgOf atm w c).state ≠ none ∧
    idx / 2 < B ∧ ∃ pref, pref.length = idx / 2 ∧ p = pref ++ [true] ∧
      y = (c ++ [idx % 2 == 1], pref)
  | 6 => 1 ≤ idx ∧ idx < B ∧ ATMReach atm w c ∧
    ∃ pref, pref.length + idx ≤ B ∧ p = pref ++ List.replicate idx true ∧ y = (c, pref)
  | 7 => 1 ≤ idx ∧ idx < B ∧ ATMReach atm w c ∧
    p.length + idx ≤ B ∧ y = (c, p ++ List.replicate idx false)
  | 8 => 1 ≤ idx ∧ idx < B ∧ ATMReach atm w c ∧
    ∃ pref, pref.length + 1 + idx ≤ B ∧ p = pref ++ [false] ++ List.replicate idx true ∧
      y = (c, pref)
  | 9 => 1 ≤ idx ∧ idx < B ∧ ATMReach atm w c ∧
    ∃ pref, pref.length + 1 + idx ≤ B ∧ p = pref ++ [false] ++ List.replicate idx true ∧
      y = (c, pref ++ [true])
  | 10 => ATMReach atm w c ∧
    ∃ pref k, pref.length + 1 + k ≤ B ∧ p = pref ++ [false] ++ List.replicate k true ∧
      y = (c, pref ++ [true] ++ List.replicate k false)
  | _ => False

private def atmConceptRel {kT numStates : ℕ} {State : Type} (atm : MultiTapeATM kT Bool State)
    (eS : State ≃ Fin numStates) (w : List Bool) (B : ℕ) (cid : ℕ)
    (x : List Bool × List Bool) : Prop :=
  let tbl := compileATM atm eS
  let offset : ℕ := 2 ^ (B - 1)
  let idx := cid / 64
  let c := x.1; let p := x.2
  match cid % 64 with
  | 0 => c = [] ∧ p = []
  | 1 => c = [] ∧ p.length ≤ B
  | 2 => ATMReach atm w c ∧ p = []
  | 3 => ATMReach atm w c ∧ p = [] ∧ (atmCfgOf atm w c).state = none
  | 4 => ATMReach atm w c ∧ p = [] ∧ ∃ t, atm.AcceptsWithin t (atmCfgOf atm w c)
  | 5 => ATMReach atm w c ∧ p = [] ∧ (atmCfgOf atm w c).state ≠ none ∧
    ∃ t, atm.AcceptsWithin t (atmCfgOf atm w (c ++ [idx == 1]))
  | 6 => ATMReach atm w c ∧ p.length = idx ∧ idx ≤ B
  | 7 => 1 ≤ idx ∧ idx ≤ B ∧ c = [] ∧ p = true :: List.replicate (idx - 1) false
  | 8 => ATMReach atm w c ∧ p = [] ∧
    ∃ qS, (atmCfgOf atm w c).state = some qS ∧ (eS qS).val = idx
  | 9 => ATMReach atm w c ∧ p = [] ∧
    ∃ qS, (atmCfgOf atm w c).state = some qS ∧ (eS qS).val = idx ∧ atm.universal qS = true ∧
      ∃ t, atm.AcceptsWithin t (atmCfgOf atm w (c ++ [false]))
  | 10 => ATMReach atm w c ∧ p = [] ∧ outStatus (atmCfgOf atm w c).output = idx
  | 11 => ATMReach atm w c ∧ p = [] ∧
    inputSymAt w (atmCfgOf atm w c).inputPos.val = idx
  | 12 => ATMReach atm w c ∧ p = [] ∧ (atmCfgOf atm w c).inputPos.val = idx
  | 13 => ATMReach atm w c ∧ p = [] ∧
    idx / 3 ≤ w.length + 1 ∧ inputSymAt w (idx / 3) = idx % 3
  | 14 => ATMReach atm w c ∧ p = [] ∧
    ∃ qS, (atmCfgOf atm w c).state = some qS ∧
      movePosNat w.length (atmCfgOf atm w c).inputPos.val
        (signIdx (atm.action qS (atmCfgOf atm w c).inputSymbol
          (atmCfgOf atm w c).workTapeSymbols (idx % 2 == 1)).inputTape) = idx / 2
  | 15 => ∃ hi : idx < kT, ATMReach atm w c ∧ p.length = B ∧
    pathVal p = ((atmCfgOf atm w c).workTapePos ⟨idx, hi⟩ + (offset : ℤ)).toNat
  | 16 => ∃ hi : idx < kT, ATMReach atm w c ∧ p.length = B ∧
    pathVal p < ((atmCfgOf atm w c).workTapePos ⟨idx, hi⟩ + (offset : ℤ)).toNat
  | 17 => ∃ hi : idx < kT, ATMReach atm w c ∧ p.length = B ∧
    ((atmCfgOf atm w c).workTapePos ⟨idx, hi⟩ + (offset : ℤ)).toNat < pathVal p
  | 18 => ∃ hi : idx < kT, ATMReach atm w c ∧ p.length = B ∧
    pathVal p ≠ ((atmCfgOf atm w c).workTapePos ⟨idx, hi⟩ + (offset : ℤ)).toNat
  | 19 => ∃ hi : idx / 3 < kT, ATMReach atm w c ∧ p.length = B ∧
    optBoolIdx ((atmCfgOf atm w c).workTapes ⟨idx / 3, hi⟩ ((pathVal p : ℤ) - offset)) = idx % 3
  | 20 => ∃ hi : idx / 3 < kT, ATMReach atm w c ∧ p.length ≤ B ∧
    p <+: natPath B ((atmCfgOf atm w c).workTapePos ⟨idx / 3, hi⟩ + (offset : ℤ)).toNat ∧
    optBoolIdx ((atmCfgOf atm w c).workTapeSymbols ⟨idx / 3, hi⟩) = idx % 3
  | 21 => ∃ hi : idx / 6 < kT, ATMReach atm w c ∧ p.length ≤ B ∧
    ∃ qS, (atmCfgOf atm w c).state = some qS ∧
      optBoolIdx (((atm.action qS (atmCfgOf atm w c).inputSymbol
        (atmCfgOf atm w c).workTapeSymbols ((idx / 3) % 2 == 1)).workTapes ⟨idx / 6, hi⟩).1.getD
        ((atmCfgOf atm w c).workTapeSymbols ⟨idx / 6, hi⟩)) = idx % 3
  | 22 => ∃ hi : idx / 6 < kT, ATMReach atm w c ∧ p.length ≤ B ∧
    ∃ qS, (atmCfgOf atm w c).state = some qS ∧
      signIdx (((atm.action qS (atmCfgOf atm w c).inputSymbol
        (atmCfgOf atm w c).workTapeSymbols ((idx / 3) % 2 == 1)).workTapes ⟨idx / 6, hi⟩).2) =
        idx % 3
  | 23 => ∃ hi : idx / 6 < kT, ATMReach atm w c ∧ p.length = B ∧
    pathVal p = ((atmCfgOf atm w c).workTapePos ⟨idx / 6, hi⟩ + (offset : ℤ)).toNat ∧
    ∃ qS, (atmCfgOf atm w c).state = some qS ∧
      signIdx (((atm.action qS (atmCfgOf atm w c).inputSymbol
        (atmCfgOf atm w c).workTapeSymbols ((idx / 3) % 2 == 1)).workTapes ⟨idx / 6, hi⟩).2) =
        idx % 3
  | 24 => ∃ hi : idx / 2 < kT, ATMReach atm w c ∧ p.length = B ∧
    (atmCfgOf atm w c).state ≠ none ∧
    pathVal p =
      ((atmCfgOf atm w (c ++ [idx % 2 == 1])).workTapePos ⟨idx / 2, hi⟩ + (offset : ℤ)).toNat
  | 25 => ATMReach atm w c ∧ p = [] ∧
    ∃ r ∈ tbl.rows, r.rowIdx = idx ∧
      ∃ qS, (atmCfgOf atm w c).state = some qS ∧ (eS qS).val = r.q ∧
        outStatus (atmCfgOf atm w c).output = r.out ∧
        inputSymAt w (atmCfgOf atm w c).inputPos.val = r.inSym ∧
        ∀ i : Fin kT, optBoolIdx ((atmCfgOf atm w c).workTapeSymbols i) = r.wReads.getD i.val 0
  | 26 => ∃ hi : idx / 3 < kT, ATMReach atm w c ∧ p.length = B ∧
    pathVal p ≠ ((atmCfgOf atm w c).workTapePos ⟨idx / 3, hi⟩ + (offset : ℤ)).toNat ∧
    optBoolIdx ((atmCfgOf atm w c).workTapes ⟨idx / 3, hi⟩ ((pathVal p : ℤ) - offset)) = idx % 3
  | 27 => ∃ hi : idx / 6 < kT, ATMReach atm w c ∧ p.length = B ∧
    pathVal p = ((atmCfgOf atm w c).workTapePos ⟨idx / 6, hi⟩ + (offset : ℤ)).toNat ∧
    ∃ qS, (atmCfgOf atm w c).state = some qS ∧
      optBoolIdx (((atm.action qS (atmCfgOf atm w c).inputSymbol
        (atmCfgOf atm w c).workTapeSymbols ((idx / 3) % 2 == 1)).workTapes ⟨idx / 6, hi⟩).1.getD
        ((atmCfgOf atm w c).workTapeSymbols ⟨idx / 6, hi⟩)) = idx % 3
  | _ => False

private def atmModel {kT numStates : ℕ} {State : Type} (atm : MultiTapeATM kT Bool State)
    (eS : State ≃ Fin numStates) (w : List Bool) (B : ℕ) : Interpretation (List Bool × List Bool) :=
  { const := fun _ => ([], [])
    interp := fun pred args =>
      if pred.arity = 1 then
        match args with | [x] => atmConceptRel atm eS w B pred.id x | _ => False
      else if pred.arity = 2 then
        match args with
        | [x, y] => if pred.id % 2 = 0 then atmFwdRoleRel atm w B pred.id x y
                    else atmFwdRoleRel atm w B (invRole pred.id) y x
        | _ => False
      else False }

private theorem atmModel_c {kT numStates : ℕ} {State : Type} (atm : MultiTapeATM kT Bool State)
    (eS : State ≃ Fin numStates) (w : List Bool) (B cid : ℕ) (x : List Bool × List Bool) :
    (atmModel atm eS w B).interp (conceptPred cid) [x] ↔ atmConceptRel atm eS w B cid x := Iff.rfl

private theorem atmModel_r {kT numStates : ℕ} {State : Type} (atm : MultiTapeATM kT Bool State)
    (eS : State ≃ Fin numStates) (w : List Bool) (B r : ℕ) (x y : List Bool × List Bool) :
    (atmModel atm eS w B).interp (rolePred r) [x, y] ↔
      if r % 2 = 0 then atmFwdRoleRel atm w B r x y
      else atmFwdRoleRel atm w B (invRole r) y x := Iff.rfl

private theorem atmModel_rf {kT numStates : ℕ} {State : Type} (atm : MultiTapeATM kT Bool State)
    (eS : State ≃ Fin numStates) (w : List Bool) (B tag idx : ℕ) (x y : List Bool × List Bool) :
    (atmModel atm eS w B).interp (rolePred (rId tag idx)) [x, y] ↔
      atmFwdRoleRel atm w B (rId tag idx) x y := by
  simp [atmModel_r, rId_even]

private theorem atmModel_ri {kT numStates : ℕ} {State : Type} (atm : MultiTapeATM kT Bool State)
    (eS : State ≃ Fin numStates) (w : List Bool) (B tag idx : ℕ) (x y : List Bool × List Bool) :
    (atmModel atm eS w B).interp (rolePred (invRole (rId tag idx))) [x, y] ↔
      atmFwdRoleRel atm w B (rId tag idx) y x := by
  have hodd : (invRole (rId tag idx)) % 2 ≠ 0 := by rw [invRole_rId]; dsimp only [rId_def]; omega
  simp [atmModel_r, hodd, invRole_invRole]

private def hornAxHolds {Δ : Type*} (I : Interpretation Δ) (ax : HornALCHOIQAxiom) : Prop :=
  match ax with
  | .conj lhs (some d) => ∀ x : Δ, (∀ c ∈ lhs, I.interp (conceptPred c) [x]) →
      I.interp (conceptPred d) [x]
  | .conj lhs none => ∀ x : Δ, ¬ (∀ c ∈ lhs, I.interp (conceptPred c) [x])
  | .exR c r d => ∀ x : Δ, I.interp (conceptPred c) [x] →
      ∃ y : Δ, I.interp (rolePred r) [x, y] ∧ I.interp (conceptPred d) [y]
  | .exL r c d => ∀ x y : Δ, I.interp (rolePred r) [x, y] →
      I.interp (conceptPred c) [y] → I.interp (conceptPred d) [x]
  | .func c r d => ∀ x y z : Δ, I.interp (conceptPred c) [x] →
      I.interp (rolePred r) [x, y] → I.interp (conceptPred d) [y] →
      I.interp (rolePred r) [x, z] → I.interp (conceptPred d) [z] → y = z
  | .nomR c a => ∀ x : Δ, I.interp (conceptPred c) [x] → x = I.const a
  | .roleSub r s => ∀ x y : Δ, I.interp (rolePred r) [x, y] →
      I.interp (rolePred s) [x, y]
  | .nomL a c => I.interp (conceptPred c) [I.const a]

private theorem atmModel_tree_tape_sym {kT numStates : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) (eS : State ≃ Fin numStates) (w : List Bool) {B : ℕ}
    (hheadBnd : ∀ coins (i : Fin kT),
      0 < (atmCfgOf atm w coins).workTapePos i + ((2 ^ (B - 1) : ℕ) : ℤ) ∧
      (atmCfgOf atm w coins).workTapePos i + ((2 ^ (B - 1) : ℕ) : ℤ) + 1 < (2 ^ B : ℤ))
    {i s : ℕ} (hi : i < kT) (hs : s < 3) {ax : HornALCHOIQAxiom}
    (hax : ax ∈ [HornALCHOIQAxiom.conj [cHead i, cCell i s] (some (cReadUp i s)),
      HornALCHOIQAxiom.exL rLeft (cReadUp i s) (cReadUp i s),
      HornALCHOIQAxiom.exL rRight (cReadUp i s) (cReadUp i s),
      HornALCHOIQAxiom.conj [cNoHead i, cCell i s] (some (cKeepCell i s)),
      axForall (cKeepCell i s) (rSame B false) (cCell i s),
      axForall (cKeepCell i s) (rSame B true) (cCell i s),
      axForall (cWrite i false s) rLeft (cWrite i false s),
      axForall (cWrite i false s) rRight (cWrite i false s),
      axForall (cWrite i true s) rLeft (cWrite i true s),
      axForall (cWrite i true s) rRight (cWrite i true s),
      axForall (cMove i false s) rLeft (cMove i false s),
      axForall (cMove i false s) rRight (cMove i false s),
      axForall (cMove i true s) rLeft (cMove i true s),
      axForall (cMove i true s) rRight (cMove i true s),
      HornALCHOIQAxiom.conj [cHead i, cWrite i false s] (some (cWriteCell i false s)),
      HornALCHOIQAxiom.conj [cHead i, cWrite i true s] (some (cWriteCell i true s)),
      axForall (cWriteCell i false s) (rSame B false) (cCell i s),
      axForall (cWriteCell i true s) (rSame B true) (cCell i s),
      HornALCHOIQAxiom.conj [cHead i, cMove i false s] (some (cHeadMove i false s)),
      HornALCHOIQAxiom.conj [cHead i, cMove i true s] (some (cHeadMove i true s))]) :
    hornAxHolds (atmModel atm eS w B) ax := by
  have hdiv3 : (3 * i + s) / 3 = i := by omega
  have hmod3 : (3 * i + s) % 3 = s := by omega
  have hKeep : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
      (axForall (cKeepCell i s) (rSame B b) (cCell i s)) := by
    intro b ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
    simp only [atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rSame_def, cKeepCell_def,
      cCell_def,
      rId_div2_mod (by omega : 3 < 16), rId_div2_div (by omega : 3 < 16),
      cId_mod (by omega : 26 < 64), cId_div (by omega : 26 < 64),
      cId_mod (by omega : 19 < 64), cId_div (by omega : 19 < 64),
      div2_bit, mod2_bit, hdiv3, hmod3, Prod.mk.injEq] at hrel hc2 ⊢
    rcases hrel with ⟨hr, hst, hlen, _, rfl, rfl⟩; rcases hc2 with ⟨_, _, _, hne, hsym⟩
    obtain ⟨qS, hqS⟩ := Option.ne_none_iff_exists'.mp hst
    refine ⟨hi, ATMReach.snoc b hr hst, hlen, ?_⟩
    rw [atmCfgOf_step atm w hqS b]; simp only [Action.apply]
    have hbnd := hheadBnd c2 ⟨i, hi⟩
    have hneqZ : (pathVal p1 : ℤ) - ((2 ^ (B - 1) : ℕ) : ℤ) ≠
        (atmCfgOf atm w c2).workTapePos ⟨i, hi⟩ := by omega
    cases ((atm.action qS (atmCfgOf atm w c2).inputSymbol
      (atmCfgOf atm w c2).workTapeSymbols b).workTapes ⟨i, hi⟩).1 with
    | none => exact hsym
    | some sym => dsimp only; rw [Function.update_of_ne hneqZ]; exact hsym
  have hWriteCell : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
      (axForall (cWriteCell i b s) (rSame B b) (cCell i s)) := by
    intro b ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
    simp only [atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rSame_def, cWriteCell_def,
      cCell_def,
      rId_div2_mod (by omega : 3 < 16), rId_div2_div (by omega : 3 < 16),
      cId_mod (by omega : 27 < 64), cId_div (by omega : 27 < 64),
      cId_mod (by omega : 19 < 64), cId_div (by omega : 19 < 64), div2_bit, mod2_bit,
      div6_bit i b hs, mod6_bit i b hs, bit6_bit i b hs, hdiv3, hmod3, Prod.mk.injEq] at hrel hc2 ⊢
    rcases hrel with ⟨hr, hst, hlen, _, rfl, rfl⟩
    rcases hc2 with ⟨_, _, _, hpv, qS, hqS, hwr⟩
    refine ⟨hi, ATMReach.snoc b hr hst, hlen, ?_⟩
    rw [atmCfgOf_step atm w hqS b]; simp only [Action.apply]
    have hbnd := hheadBnd c2 ⟨i, hi⟩
    have heqZ : (pathVal p1 : ℤ) - ((2 ^ (B - 1) : ℕ) : ℤ) =
        (atmCfgOf atm w c2).workTapePos ⟨i, hi⟩ := by omega
    rw [heqZ]
    cases hw : ((atm.action qS (atmCfgOf atm w c2).inputSymbol
        (atmCfgOf atm w c2).workTapeSymbols b).workTapes ⟨i, hi⟩).1 with
    | none => simp only [hw, Option.getD_none] at hwr; exact hwr
    | some sym => simpa [hw, Function.update_self] using hwr
  have hDownW : ∀ (b d : Bool), hornAxHolds (atmModel atm eS w B)
      (axForall (cWrite i b s) (if d then rRight else rLeft) (cWrite i b s)) := by
    intro b d ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
    cases d
    · simp only [↓reduceIte, Bool.false_eq_true, atmModel_ri, atmModel_c, atmFwdRoleRel,
        atmConceptRel, rLeft_def, cWrite_def, rId_div2_mod (by omega : 0 < 16),
        cId_mod (by omega : 21 < 64), cId_div (by omega : 21 < 64),
        div6_bit i b hs, mod6_bit i b hs, bit6_bit i b hs, Prod.mk.injEq] at hrel hc2 ⊢
      rcases hrel with ⟨hr, hlen, rfl, rfl⟩; rcases hc2 with ⟨_, _, _, hq⟩
      exact ⟨hi, hr, by simp; omega, hq⟩
    · simp only [↓reduceIte, atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rRight_def,
        cWrite_def,
        rId_div2_mod (by omega : 1 < 16), cId_mod (by omega : 21 < 64),
        cId_div (by omega : 21 < 64), div6_bit i b hs, mod6_bit i b hs, bit6_bit i b hs,
        Prod.mk.injEq] at hrel hc2 ⊢
      rcases hrel with ⟨hr, hlen, rfl, rfl⟩; rcases hc2 with ⟨_, _, _, hq⟩
      exact ⟨hi, hr, by simp; omega, hq⟩
  have hDownM : ∀ (b d : Bool), hornAxHolds (atmModel atm eS w B)
      (axForall (cMove i b s) (if d then rRight else rLeft) (cMove i b s)) := by
    intro b d ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
    cases d
    · simp only [↓reduceIte, Bool.false_eq_true, atmModel_ri, atmModel_c, atmFwdRoleRel,
        atmConceptRel, rLeft_def, cMove_def, rId_div2_mod (by omega : 0 < 16),
        cId_mod (by omega : 22 < 64), cId_div (by omega : 22 < 64),
        div6_bit i b hs, mod6_bit i b hs, bit6_bit i b hs, Prod.mk.injEq] at hrel hc2 ⊢
      rcases hrel with ⟨hr, hlen, rfl, rfl⟩; rcases hc2 with ⟨_, _, _, hq⟩
      exact ⟨hi, hr, by simp; omega, hq⟩
    · simp only [↓reduceIte, atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rRight_def,
        cMove_def,
        rId_div2_mod (by omega : 1 < 16), cId_mod (by omega : 22 < 64),
        cId_div (by omega : 22 < 64), div6_bit i b hs, mod6_bit i b hs, bit6_bit i b hs,
        Prod.mk.injEq] at hrel hc2 ⊢
      rcases hrel with ⟨hr, hlen, rfl, rfl⟩; rcases hc2 with ⟨_, _, _, hq⟩
      exact ⟨hi, hr, by simp; omega, hq⟩
  have hConjW : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
      (HornALCHOIQAxiom.conj [cHead i, cWrite i b s] (some (cWriteCell i b s))) := by
    intro b ⟨c, p⟩ hx
    have h1 := hx (cHead i) (by simp); have h2 := hx (cWrite i b s) (by simp)
    simp only [atmModel_c, atmConceptRel, cHead_def, cWrite_def, cWriteCell_def,
      cId_mod (by omega : 15 < 64), cId_div (by omega : 15 < 64),
      cId_mod (by omega : 21 < 64), cId_div (by omega : 21 < 64),
      cId_mod (by omega : 27 < 64), cId_div (by omega : 27 < 64),
      div6_bit i b hs, mod6_bit i b hs, bit6_bit i b hs] at h1 h2 ⊢
    rcases h1 with ⟨_, hr, hlen, hpv⟩; rcases h2 with ⟨_, _, _, hq⟩; exact ⟨hi, hr, hlen, hpv, hq⟩
  have hConjM : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
      (HornALCHOIQAxiom.conj [cHead i, cMove i b s] (some (cHeadMove i b s))) := by
    intro b ⟨c, p⟩ hx
    have h1 := hx (cHead i) (by simp); have h2 := hx (cMove i b s) (by simp)
    simp only [atmModel_c, atmConceptRel, cHead_def, cMove_def, cHeadMove_def,
      cId_mod (by omega : 15 < 64), cId_div (by omega : 15 < 64),
      cId_mod (by omega : 22 < 64), cId_div (by omega : 22 < 64),
      cId_mod (by omega : 23 < 64), cId_div (by omega : 23 < 64),
      div6_bit i b hs, mod6_bit i b hs, bit6_bit i b hs] at h1 h2 ⊢
    rcases h1 with ⟨_, hr, hlen, hpv⟩; rcases h2 with ⟨_, _, _, hq⟩; exact ⟨hi, hr, hlen, hpv, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro ⟨c, p⟩ hx
    have h1 := hx (cHead i) (by simp); have h2 := hx (cCell i s) (by simp)
    simp only [atmModel_c, atmConceptRel, cHead_def, cCell_def, cReadUp_def,
      cId_mod (by omega : 15 < 64), cId_div (by omega : 15 < 64),
      cId_mod (by omega : 19 < 64), cId_div (by omega : 19 < 64),
      cId_mod (by omega : 20 < 64), cId_div (by omega : 20 < 64), hdiv3, hmod3] at h1 h2 ⊢
    rcases h1 with ⟨_, hr, hlen, hpv⟩; rcases h2 with ⟨_, _, _, hsym⟩
    refine ⟨hi, hr, le_of_eq hlen, ?_, ?_⟩
    · rw [← hpv, ← hlen, natPath_pathVal]
    · have hbnd := hheadBnd c ⟨i, hi⟩
      have heq : (pathVal p : ℤ) - ((2 ^ (B - 1) : ℕ) : ℤ) =
          (atmCfgOf atm w c).workTapePos ⟨i, hi⟩ := by omega
      rw [heq] at hsym; exact hsym
  · intro ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
    simp only [atmModel_rf, atmModel_c, atmFwdRoleRel, atmConceptRel, rLeft_def, cReadUp_def,
      rId_div2_mod (by omega : 0 < 16), cId_mod (by omega : 20 < 64),
      cId_div (by omega : 20 < 64), hdiv3, hmod3, Prod.mk.injEq] at hrel hc2 ⊢
    rcases hrel with ⟨hr, hlen, rfl, rfl⟩; rcases hc2 with ⟨_, _, _, hpref, hsym⟩
    exact ⟨hi, hr, le_of_lt hlen, List.IsPrefix.trans (List.prefix_append _ _) hpref, hsym⟩
  · intro ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
    simp only [atmModel_rf, atmModel_c, atmFwdRoleRel, atmConceptRel, rRight_def, cReadUp_def,
      rId_div2_mod (by omega : 1 < 16), cId_mod (by omega : 20 < 64),
      cId_div (by omega : 20 < 64), hdiv3, hmod3, Prod.mk.injEq] at hrel hc2 ⊢
    rcases hrel with ⟨hr, hlen, rfl, rfl⟩; rcases hc2 with ⟨_, _, _, hpref, hsym⟩
    exact ⟨hi, hr, le_of_lt hlen, List.IsPrefix.trans (List.prefix_append _ _) hpref, hsym⟩
  · intro ⟨c, p⟩ hx
    have h1 := hx (cNoHead i) (by simp); have h2 := hx (cCell i s) (by simp)
    simp only [atmModel_c, atmConceptRel, cNoHead_def, cCell_def, cKeepCell_def,
      cId_mod (by omega : 18 < 64), cId_div (by omega : 18 < 64),
      cId_mod (by omega : 19 < 64), cId_div (by omega : 19 < 64),
      cId_mod (by omega : 26 < 64), cId_div (by omega : 26 < 64), hdiv3, hmod3] at h1 h2 ⊢
    rcases h1 with ⟨_, hr, hlen, hne⟩; rcases h2 with ⟨_, _, _, hsym⟩
    exact ⟨hi, hr, hlen, hne, hsym⟩
  · exact hKeep false
  · exact hKeep true
  · exact hDownW false false
  · exact hDownW false true
  · exact hDownW true false
  · exact hDownW true true
  · exact hDownM false false
  · exact hDownM false true
  · exact hDownM true false
  · exact hDownM true true
  · exact hConjW false
  · exact hConjW true
  · exact hWriteCell false
  · exact hWriteCell true
  · exact hConjM false
  · exact hConjM true

private theorem atmModel_tree {kT numStates : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) (eS : State ≃ Fin numStates) (w : List Bool) {B : ℕ}
    (hB : 2 ≤ B)
    (hheadBnd : ∀ coins (i : Fin kT),
      0 < (atmCfgOf atm w coins).workTapePos i + ((2 ^ (B - 1) : ℕ) : ℤ) ∧
      (atmCfgOf atm w coins).workTapePos i + ((2 ^ (B - 1) : ℕ) : ℤ) + 1 < (2 ^ B : ℤ))
    {ax : HornALCHOIQAxiom} (hax : ax ∈ atmTreeAxioms (compileATM atm eS) B) :
    hornAxHolds (atmModel atm eS w B) ax := by
  simp only [atmTreeAxioms_def, axForall_def, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_flatMap, List.mem_map, List.mem_range] at hax
  rcases hax with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    ⟨j, hj, rfl | rfl⟩) | ⟨j, hj, rfl⟩) | ⟨i, hi, hax⟩
  · intro ⟨c, p⟩ hx; have h0 := hx cInitRoot (by simp)
    simp only [atmModel_c, atmConceptRel, cInitRoot_def, cCfg_def,
      cId_mod (by omega : 0 < 64), cId_mod (by omega : 2 < 64)] at h0 ⊢
    rcases h0 with ⟨rfl, rfl⟩; exact ⟨ATMReach.nil, rfl⟩
  · intro ⟨c, p⟩ hx; have h0 := hx cInitRoot (by simp)
    simp only [atmModel_c, atmConceptRel, cInitRoot_def, cInitNode_def,
      cId_mod (by omega : 0 < 64), cId_mod (by omega : 1 < 64)] at h0 ⊢
    rcases h0 with ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
  · intro ⟨c, p⟩ hx; have h0 := hx cInitRoot (by simp)
    simp only [atmModel_c, atmConceptRel, cInitRoot_def, cState_def,
      cId_mod (by omega : 0 < 64), cId_mod (by omega : 8 < 64),
      cId_div (by omega : 8 < 64)] at h0 ⊢
    rcases h0 with ⟨rfl, rfl⟩
    exact ⟨ATMReach.nil, rfl, atm.toPTM.initial, rfl, rfl⟩
  · intro ⟨c, p⟩ hx; have h0 := hx cInitRoot (by simp)
    simp only [atmModel_c, atmConceptRel, cInitRoot_def, cOut_def,
      cId_mod (by omega : 0 < 64), cId_mod (by omega : 10 < 64),
      cId_div (by omega : 10 < 64)] at h0 ⊢
    rcases h0 with ⟨rfl, rfl⟩; exact ⟨ATMReach.nil, rfl, rfl⟩
  · intro ⟨c, p⟩ hx; have h0 := hx cInitRoot (by simp)
    simp only [atmModel_c, atmConceptRel, cInitRoot_def, cInPos_def,
      cId_mod (by omega : 0 < 64), cId_mod (by omega : 12 < 64),
      cId_div (by omega : 12 < 64)] at h0 ⊢
    rcases h0 with ⟨rfl, rfl⟩
    refine ⟨ATMReach.nil, rfl, ?_⟩
    change (1 : Fin (w.length + 2)).val = 1
    simp [Nat.mod_eq_of_lt (by omega : 1 < w.length + 2)]
  · intro ⟨c, p⟩ hx; have h0 := hx cCfg (by simp)
    simp only [atmModel_c, atmConceptRel, cCfg_def, cLevel_def,
      cId_mod (by omega : 2 < 64), cId_mod (by omega : 6 < 64),
      cId_div (by omega : 6 < 64)] at h0 ⊢
    rcases h0 with ⟨hr, rfl⟩; exact ⟨hr, rfl, Nat.zero_le _⟩
  · intro ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
    simp only [atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rLeft_def, cInitNode_def,
      rId_div2_mod (by omega : 0 < 16), cId_mod (by omega : 1 < 64), Prod.mk.injEq] at hrel hc2 ⊢
    rcases hrel with ⟨_, hlen, rfl, rfl⟩; rcases hc2 with ⟨rfl, _⟩; exact ⟨rfl, by simp; omega⟩
  · intro ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
    simp only [atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rRight_def, cInitNode_def,
      rId_div2_mod (by omega : 1 < 16), cId_mod (by omega : 1 < 64), Prod.mk.injEq] at hrel hc2 ⊢
    rcases hrel with ⟨_, hlen, rfl, rfl⟩; rcases hc2 with ⟨rfl, _⟩; exact ⟨rfl, by simp; omega⟩
  · intro ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
    simp only [atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rRight_def, cInitRoot_def,
      cInitHead_def,
      rId_div2_mod (by omega : 1 < 16), cId_mod (by omega : 0 < 64),
      cId_mod (by omega : 7 < 64), cId_div (by omega : 7 < 64), Prod.mk.injEq] at hrel hc2 ⊢
    rcases hrel with ⟨_, _, rfl, rfl⟩; rcases hc2 with ⟨rfl, rfl⟩
    exact ⟨le_rfl, by omega, rfl, rfl⟩
  · intro ⟨c, p⟩ hx
    simp only [atmModel_c, atmConceptRel, cLevel_def,
      cId_mod (by omega : 6 < 64), cId_div (by omega : 6 < 64)] at hx
    rcases hx with ⟨hr, rfl, _⟩
    refine ⟨(c, p ++ [false]), ?_, ?_⟩
    · simp [atmModel_rf, atmFwdRoleRel, rLeft_def, rId_div2_mod, hr, hj]
    · simp [atmModel_c, atmConceptRel, cLevel_def, cId_mod, cId_div, hr]; omega
  · intro ⟨c, p⟩ hx
    simp only [atmModel_c, atmConceptRel, cLevel_def,
      cId_mod (by omega : 6 < 64), cId_div (by omega : 6 < 64)] at hx
    rcases hx with ⟨hr, rfl, _⟩
    refine ⟨(c, p ++ [true]), ?_, ?_⟩
    · simp [atmModel_rf, atmFwdRoleRel, rRight_def, rId_div2_mod, hr, hj]
    · simp [atmModel_c, atmConceptRel, cLevel_def, cId_mod, cId_div, hr]; omega
  · intro ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
    simp only [atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rLeft_def, cInitHead_def,
      rId_div2_mod (by omega : 0 < 16), cId_mod (by omega : 7 < 64),
      cId_div (by omega : 7 < 64), Prod.mk.injEq] at hrel hc2 ⊢
    rcases hrel with ⟨_, _, rfl, rfl⟩; rcases hc2 with ⟨_, _, rfl, rfl⟩
    refine ⟨by omega, by omega, rfl, ?_⟩
    have hsub : j + 1 + 1 - 1 = j + 1 := by omega
    have hsub' : j + 1 - 1 = j := by omega
    rw [hsub, hsub', List.replicate_succ', ← List.cons_append]
  · have hiK : i < kT := hi
    have hStay : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
        (axForall (cHeadMove i b 1) (rSame B b) (cHead i)) := by
      intro b ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
      simp only [atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rSame_def, cHeadMove_def,
        cHead_def,
        rId_div2_mod (by omega : 3 < 16), rId_div2_div (by omega : 3 < 16),
        cId_mod (by omega : 23 < 64), cId_div (by omega : 23 < 64),
        cId_mod (by omega : 15 < 64), cId_div (by omega : 15 < 64), div2_bit, mod2_bit,
        div6_bit i b (by omega : 1 < 3), mod6_bit i b (by omega : 1 < 3),
        bit6_bit i b (by omega : 1 < 3), Prod.mk.injEq] at hrel hc2 ⊢
      rcases hrel with ⟨hr, hst, hlen, _, rfl, rfl⟩
      rcases hc2 with ⟨_, _, _, hpv, qS, hqS, hmv⟩
      refine ⟨hiK, ATMReach.snoc b hr hst, hlen, ?_⟩
      rw [atmCfgOf_step atm w hqS b]; simp only [Action.apply]
      have hmv0 : ((atm.action qS (atmCfgOf atm w c2).inputSymbol
          (atmCfgOf atm w c2).workTapeSymbols b).workTapes ⟨i, hiK⟩).2 = SignType.zero := by
        cases hm : ((atm.action qS (atmCfgOf atm w c2).inputSymbol
          (atmCfgOf atm w c2).workTapeSymbols b).workTapes ⟨i, hiK⟩).2 with
        | neg => rw [hm, signIdx_eq1] at hmv; simp at hmv
        | zero => rfl
        | pos => rw [hm, signIdx_eq3] at hmv; simp at hmv
      rw [hmv0]; have hz : ((SignType.zero : SignType) : ℤ) = 0 := rfl; rw [hz, add_zero]; exact hpv
    have hRight : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
        (axForall (cHeadMove i b 2) rNext (cNextHead i b)) := by
      intro b ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
      simp only [atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rNext_def, cHeadMove_def,
        cNextHead_def,
        rId_div2_mod (by omega : 10 < 16), cId_mod (by omega : 23 < 64),
        cId_div (by omega : 23 < 64), cId_mod (by omega : 24 < 64), cId_div (by omega : 24 < 64),
        div2_bit, mod2_bit, div6_bit i b (by omega : 2 < 3), mod6_bit i b (by omega : 2 < 3),
        bit6_bit i b (by omega : 2 < 3), Prod.mk.injEq] at hrel hc2 ⊢
      rcases hrel with ⟨hr, pref, k, _, hp2, rfl, rfl⟩; subst hp2
      rcases hc2 with ⟨_, _, hlen, hpv, qS, hqS, hmv⟩
      refine ⟨hiK, hr, by simp at hlen ⊢; omega, by simp [hqS], ?_⟩
      rw [atmCfgOf_step atm w hqS b]; simp only [Action.apply]
      have hmvp : ((atm.action qS (atmCfgOf atm w c1).inputSymbol
          (atmCfgOf atm w c1).workTapeSymbols b).workTapes ⟨i, hiK⟩).2 = SignType.pos := by
        cases hm : ((atm.action qS (atmCfgOf atm w c1).inputSymbol
          (atmCfgOf atm w c1).workTapeSymbols b).workTapes ⟨i, hiK⟩).2 with
        | neg => rw [hm, signIdx_eq1] at hmv; simp at hmv
        | zero => rw [hm, signIdx_eq2] at hmv; simp at hmv
        | pos => rfl
      rw [hmvp]; have hp : ((SignType.pos : SignType) : ℤ) = 1 := rfl; rw [hp]
      have hbnd := hheadBnd c1 ⟨i, hiK⟩; have hnx := pathVal_next' pref k
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hpv ⊢; omega
    have hLeft : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
        (axForall (cHeadMove i b 0) (invRole rNext) (cNextHead i b)) := by
      intro b ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2; simp only [invRole_invRole] at hrel
      simp only [atmModel_rf, atmModel_c, atmFwdRoleRel, atmConceptRel, rNext_def, cHeadMove_def,
        cNextHead_def,
        rId_div2_mod (by omega : 10 < 16), cId_mod (by omega : 23 < 64),
        cId_div (by omega : 23 < 64), cId_mod (by omega : 24 < 64), cId_div (by omega : 24 < 64),
        div2_bit, mod2_bit, div6_bit i b (by omega : 0 < 3), mod6_bit i b (by omega : 0 < 3),
        bit6_bit i b (by omega : 0 < 3), Prod.mk.injEq] at hrel hc2 ⊢
      rcases hrel with ⟨hr, pref, k, _, hp1, rfl, rfl⟩; subst hp1
      rcases hc2 with ⟨_, _, hlen, hpv, qS, hqS, hmv⟩
      refine ⟨hiK, hr, by simp at hlen ⊢; omega, by simp [hqS], ?_⟩
      rw [atmCfgOf_step atm w hqS b]; simp only [Action.apply]
      have hmvn : ((atm.action qS (atmCfgOf atm w c2).inputSymbol
          (atmCfgOf atm w c2).workTapeSymbols b).workTapes ⟨i, hiK⟩).2 = SignType.neg := by
        cases hm : ((atm.action qS (atmCfgOf atm w c2).inputSymbol
          (atmCfgOf atm w c2).workTapeSymbols b).workTapes ⟨i, hiK⟩).2 with
        | neg => rfl
        | zero => rw [hm, signIdx_eq2] at hmv; simp at hmv
        | pos => rw [hm, signIdx_eq3] at hmv; simp at hmv
      rw [hmvn]; have hn : ((SignType.neg : SignType) : ℤ) = -1 := rfl; rw [hn]
      have hbnd := hheadBnd c2 ⟨i, hiK⟩; have hnx := pathVal_next' pref k
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hpv ⊢; omega
    have hCarry : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
        (axForall (cNextHead i b) (rSame B b) (cHead i)) := by
      intro b ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
      simp only [atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rSame_def, cNextHead_def,
        cHead_def,
        rId_div2_mod (by omega : 3 < 16), rId_div2_div (by omega : 3 < 16),
        cId_mod (by omega : 24 < 64), cId_div (by omega : 24 < 64),
        cId_mod (by omega : 15 < 64), cId_div (by omega : 15 < 64),
        div2_bit, mod2_bit, Prod.mk.injEq] at hrel hc2 ⊢
      rcases hrel with ⟨hr, hst, hlen, _, rfl, rfl⟩; rcases hc2 with ⟨_, _, _, _, hpv⟩
      exact ⟨hiK, ATMReach.snoc b hr hst, hlen, hpv⟩
    rcases hax with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨s, hs, hax⟩) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · intro ⟨c, p⟩ hx
      have h1 := hx cInitNode (by simp); have h2 := hx (cLevel B) (by simp)
      have hdiv3 : (3 * i + 0) / 3 = i := by omega
      have hmod3 : (3 * i + 0) % 3 = 0 := by omega
      simp only [atmModel_c, atmConceptRel, cInitNode_def, cLevel_def, cCell_def,
        cId_mod (by omega : 1 < 64), cId_mod (by omega : 6 < 64), cId_div (by omega : 6 < 64),
        cId_mod (by omega : 19 < 64), cId_div (by omega : 19 < 64), hdiv3, hmod3] at h1 h2 ⊢
      rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨hr, hlen, _⟩
      exact ⟨hiK, hr, hlen,
        by simp [atmCfgOf, MultiTapePTM.stepCoins, MultiTapeNTM.initCfg, optBoolIdx_eq1]⟩
    · intro ⟨c, p⟩ hx; have h1 := hx (cInitHead B) (by simp)
      simp only [atmModel_c, atmConceptRel, cInitHead_def, cHead_def,
        cId_mod (by omega : 7 < 64), cId_div (by omega : 7 < 64),
        cId_mod (by omega : 15 < 64), cId_div (by omega : 15 < 64)] at h1 ⊢
      rcases h1 with ⟨_, _, rfl, rfl⟩
      refine ⟨hiK, ATMReach.nil, by simp; omega, ?_⟩
      have h0 : ((atmCfgOf atm w []).workTapePos ⟨i, hiK⟩ + ((2 ^ (B - 1) : ℕ) : ℤ)).toNat =
          2 ^ (B - 1) := by
        simp only [atmCfgOf, MultiTapePTM.stepCoins, MultiTapeNTM.initCfg, List.foldl_nil, Cfg.init,
          zero_add, Int.toNat_natCast]
      rw [h0]; simp [pathVal, pathVal_replicate_false]
    · intro ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
      simp only [atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rNext_def, cHead_def,
        cAfterHead_def,
        rId_div2_mod (by omega : 10 < 16), cId_mod (by omega : 15 < 64),
        cId_div (by omega : 15 < 64), cId_mod (by omega : 17 < 64), cId_div (by omega : 17 < 64),
        Prod.mk.injEq] at hrel hc2 ⊢
      rcases hrel with ⟨hr, pref, k, _, hp2, rfl, rfl⟩; subst hp2
      rcases hc2 with ⟨_, _, hlen, hpv⟩
      refine ⟨hiK, hr, by simp at hlen ⊢; omega, ?_⟩
      have := pathVal_next' pref k
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hpv ⊢; omega
    · intro ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
      simp only [atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rNext_def, cAfterHead_def,
        rId_div2_mod (by omega : 10 < 16), cId_mod (by omega : 17 < 64),
        cId_div (by omega : 17 < 64), Prod.mk.injEq] at hrel hc2 ⊢
      rcases hrel with ⟨hr, pref, k, _, hp2, rfl, rfl⟩; subst hp2
      rcases hc2 with ⟨_, _, hlen, hpv⟩
      refine ⟨hiK, hr, by simp at hlen ⊢; omega, ?_⟩
      have := pathVal_next' pref k
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hpv ⊢; omega
    · intro ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
      rw [invRole_invRole] at hrel
      simp only [atmModel_rf, atmModel_c, atmFwdRoleRel, atmConceptRel, rNext_def, cHead_def,
        cBeforeHead_def,
        rId_div2_mod (by omega : 10 < 16), cId_mod (by omega : 15 < 64),
        cId_div (by omega : 15 < 64), cId_mod (by omega : 16 < 64), cId_div (by omega : 16 < 64),
        Prod.mk.injEq] at hrel hc2 ⊢
      rcases hrel with ⟨hr, pref, k, _, hp1, rfl, rfl⟩; subst hp1
      rcases hc2 with ⟨_, _, hlen, hpv⟩
      refine ⟨hiK, hr, by simp at hlen ⊢; omega, ?_⟩
      have := pathVal_next' pref k
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hpv ⊢; omega
    · intro ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
      rw [invRole_invRole] at hrel
      simp only [atmModel_rf, atmModel_c, atmFwdRoleRel, atmConceptRel, rNext_def, cBeforeHead_def,
        rId_div2_mod (by omega : 10 < 16), cId_mod (by omega : 16 < 64),
        cId_div (by omega : 16 < 64), Prod.mk.injEq] at hrel hc2 ⊢
      rcases hrel with ⟨hr, pref, k, _, hp1, rfl, rfl⟩; subst hp1
      rcases hc2 with ⟨_, _, hlen, hpv⟩
      refine ⟨hiK, hr, by simp at hlen ⊢; omega, ?_⟩
      have := pathVal_next' pref k
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hpv ⊢; omega
    · intro ⟨c, p⟩ hx; have h1 := hx (cAfterHead i) (by simp)
      simp only [atmModel_c, atmConceptRel, cAfterHead_def, cNoHead_def,
        cId_mod (by omega : 17 < 64),
        cId_div (by omega : 17 < 64), cId_mod (by omega : 18 < 64),
        cId_div (by omega : 18 < 64)] at h1 ⊢
      rcases h1 with ⟨_, hr, hlen, hlt⟩; exact ⟨hiK, hr, hlen, by omega⟩
    · intro ⟨c, p⟩ hx; have h1 := hx (cBeforeHead i) (by simp)
      simp only [atmModel_c, atmConceptRel, cBeforeHead_def, cNoHead_def,
        cId_mod (by omega : 16 < 64),
        cId_div (by omega : 16 < 64), cId_mod (by omega : 18 < 64),
        cId_div (by omega : 18 < 64)] at h1 ⊢
      rcases h1 with ⟨_, hr, hlen, hlt⟩; exact ⟨hiK, hr, hlen, by omega⟩
    · exact atmModel_tree_tape_sym atm eS w hheadBnd hiK hs (by simpa [axForall_def] using hax)
    · exact hStay false
    · exact hStay true
    · exact hRight false
    · exact hRight true
    · exact hLeft false
    · exact hLeft true
    · exact hCarry false
    · exact hCarry true

private theorem atmModel_input {kT numStates : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) (eS : State ≃ Fin numStates) (w : List Bool) (B : ℕ)
    {ax : HornALCHOIQAxiom} (hax : ax ∈ atmInputAxioms w.length) :
    hornAxHolds (atmModel atm eS w B) ax := by
  simp only [atmInputAxioms_def, List.mem_flatMap, List.mem_range, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hax
  obtain ⟨m, hm, hax⟩ := hax
  have hStepIn : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
      (axForall (cInPosStep b m) (rStep b) (cInPos m)) := by
    intro b ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
    simp only [atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rStep_def, cInPosStep_def,
      cInPos_def,
      rId_div2_mod (by omega : 2 < 16), rId_div2_div (by omega : 2 < 16),
      cId_mod (by omega : 14 < 64), cId_div (by omega : 14 < 64),
      cId_mod (by omega : 12 < 64), cId_div (by omega : 12 < 64),
      beq_ite_bit b, div2_bit m b, mod2_bit m b, Prod.mk.injEq] at hrel hc2 ⊢
    rcases hrel with ⟨hr, hst, rfl, rfl, rfl⟩; rcases hc2 with ⟨_, _, qS, hqS, hmv⟩
    refine ⟨ATMReach.snoc b hr hst, rfl, ?_⟩
    rw [atmCfgOf_step atm w hqS b, Action.apply_inputPos, val_moveInputPos_eq_movePosNat]; exact hmv
  rcases hax with (rfl | rfl) | ⟨s, hs, hax⟩
  · exact hStepIn false
  · exact hStepIn true
  · have hdiv3 : (3 * m + s) / 3 = m := by omega
    have hmod3 : (3 * m + s) % 3 = s := by omega
    have hCarryIn : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
        (axForall (cInSym m s) (rStep b) (cInSym m s)) := by
      intro b ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
      simp only [atmModel_ri, atmModel_c, atmFwdRoleRel, atmConceptRel, rStep_def, cInSym_def,
        rId_div2_mod (by omega : 2 < 16), rId_div2_div (by omega : 2 < 16),
        cId_mod (by omega : 13 < 64), cId_div (by omega : 13 < 64),
        beq_ite_bit b, hdiv3, hmod3, Prod.mk.injEq] at hrel hc2 ⊢
      rcases hrel with ⟨hr, hst, rfl, rfl, rfl⟩; rcases hc2 with ⟨_, _, hm1, hsym⟩
      exact ⟨ATMReach.snoc b hr hst, rfl, hm1, hsym⟩
    rcases hax with rfl | rfl | rfl
    · intro ⟨c, p⟩ hx
      have h1 := hx (cInPos m) (by simp); have h2 := hx (cInSym m s) (by simp)
      simp only [atmModel_c, atmConceptRel, cInPos_def, cInSym_def, cCurInSym_def,
        cId_mod (by omega : 12 < 64),
        cId_div (by omega : 12 < 64), cId_mod (by omega : 13 < 64), cId_div (by omega : 13 < 64),
        cId_mod (by omega : 11 < 64), cId_div (by omega : 11 < 64), hdiv3, hmod3] at h1 h2 ⊢
      rcases h1 with ⟨hr, rfl, hp⟩; rcases h2 with ⟨_, _, _, hsym⟩
      exact ⟨hr, rfl, hp.symm ▸ hsym⟩
    · exact hCarryIn false
    · exact hCarryIn true

private theorem atmModel_rows {kT numStates : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) (eS : State ≃ Fin numStates) (w : List Bool) (B : ℕ)
    {ax : HornALCHOIQAxiom}
    (hax : ax ∈ (compileATM atm eS).rows.flatMap (atmRowAxioms (compileATM atm eS) w.length)) :
    hornAxHolds (atmModel atm eS w B) ax := by
  set tbl := compileATM atm eS
  have hval := compileATM_valid atm eS
  have hrowSp := atm_row_spec atm eS
  obtain ⟨row, hrow, hax⟩ := List.mem_flatMap.mp hax
  obtain ⟨qRow, hqRow, hro3, hri3, hrwLen, hrBr⟩ := hrowSp row hrow
  have hvalR := hval.2.2 row hrow
  have hfireEq : ∀ c, (atmModel atm eS w B).interp (conceptPred (cFire row.rowIdx)) [(c, [])] →
      ATMReach atm w c ∧ ∃ qS, (atmCfgOf atm w c).state = some qS ∧
        qS = qRow ∧ outStatus (atmCfgOf atm w c).output = row.out ∧
        idxToOptBool row.inSym = (atmCfgOf atm w c).inputSymbol ∧
        (fun i : Fin kT => idxToOptBool (row.wReads.getD i.val 0)) =
          (atmCfgOf atm w c).workTapeSymbols := by
    intro c hf
    simp only [atmModel_c, atmConceptRel, cFire_def,
      cId_mod (by omega : 25 < 64), cId_div (by omega : 25 < 64)] at hf
    rcases hf with ⟨hr, _, r', hr', hidxEq, qS, hqS, hqe, houte, hine, hwe⟩
    have hrEq : r' = row := by
      simp only [tbl, compileATM_def, List.mem_map] at hrow hr'; obtain ⟨⟨a, ia⟩, hza, rfl⟩ := hrow
      obtain ⟨⟨b, ib⟩, hzb, rfl⟩ := hr'
      dsimp only at hidxEq; subst hidxEq
      have h1 := List.mem_zipIdx_iff_getElem?.mp hza
      have h2 := List.mem_zipIdx_iff_getElem?.mp hzb
      rw [h1] at h2; cases h2; rfl
    subst hrEq; refine ⟨hr, qS, hqS, eS.injective (Fin.ext (hqe.trans hqRow)), houte, ?_, ?_⟩
    · rw [← hine, ← optBoolIdx_inputSymbol, idxToOptBool_optBoolIdx]
    · funext i; rw [← hwe i]; exact idxToOptBool_optBoolIdx _
  have hStepEx : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
      (HornALCHOIQAxiom.exR (cFire row.rowIdx) (rStep b) cCfg) := by
    intro b ⟨c, p⟩ hx
    have hp0 : p = [] := by
      simp only [atmModel_c, atmConceptRel, cFire_def, cId_mod (by omega : 25 < 64)] at hx
      exact hx.2.1
    subst hp0; obtain ⟨hr, qS, hqS, _⟩ := hfireEq c hx
    have hne : (atm.toPTM.stepCoins c (atm.toPTM.toNTM.initCfg w)).state ≠ none := by
      change (atmCfgOf atm w c).state ≠ none; simp [hqS]
    refine ⟨(c ++ [b], []), ?_, ?_⟩
    · simp only [atmModel_rf, atmFwdRoleRel, rStep_def, rId_div2_mod (by omega : 2 < 16),
        rId_div2_div (by omega : 2 < 16), beq_ite_bit b]
      exact ⟨hr, by simp [hqS], trivial, trivial⟩
    · simp only [atmModel_c, atmConceptRel, cCfg_def, cId_mod (by omega : 2 < 64)]
      exact ⟨ATMReach.snoc b hr hne, trivial⟩
  have hNextQ : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
      (axForall (cFire row.rowIdx) (rStep b)
        (if row.nextQ b < tbl.numStates then cState (row.nextQ b) else cHalted)) := by
    intro b ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
    simp only [atmModel_ri, atmFwdRoleRel, rStep_def, rId_div2_mod (by omega : 2 < 16),
      rId_div2_div (by omega : 2 < 16), beq_ite_bit b, Prod.mk.injEq] at hrel
    rcases hrel with ⟨hr, hst, rfl, rfl, rfl⟩
    obtain ⟨_, qS, hqS, rfl, _, hinE, hwE⟩ := hfireEq c2 hc2
    have hnq := (hrBr b).1; rw [hinE, hwE] at hnq
    have hst' := atmCfgOf_step atm w hqS b
    split_ifs with hlt
    · simp only [atmModel_c, atmConceptRel, cState_def,
        cId_mod (by omega : 8 < 64), cId_div (by omega : 8 < 64)]
      refine ⟨ATMReach.snoc b hr hst, trivial, ?_⟩
      rw [hst']; simp only [Action.apply]
      cases hs' : (atm.action qS (atmCfgOf atm w c2).inputSymbol
          (atmCfgOf atm w c2).workTapeSymbols b).state with
      | none => simp [hs'] at hnq; dsimp only [tbl, compileATM_def] at hlt; omega
      | some q' => simp [hs'] at hnq; exact ⟨q', rfl, hnq.symm⟩
    · simp only [atmModel_c, atmConceptRel, cHalted_def, cId_mod (by omega : 3 < 64)]
      refine ⟨ATMReach.snoc b hr hst, trivial, ?_⟩
      rw [hst']; simp only [Action.apply]
      cases hs' : (atm.action qS (atmCfgOf atm w c2).inputSymbol
          (atmCfgOf atm w c2).workTapeSymbols b).state with
      | none => rfl
      | some q' =>
        simp [hs'] at hnq; have := (eS q').isLt; dsimp only [tbl, compileATM_def] at hlt; omega
  have hNextOut : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
      (axForall (cFire row.rowIdx) (rStep b) (cOut (row.nextOut b))) := by
    intro b ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
    simp only [atmModel_ri, atmFwdRoleRel, rStep_def, rId_div2_mod (by omega : 2 < 16),
      rId_div2_div (by omega : 2 < 16), beq_ite_bit b, Prod.mk.injEq] at hrel
    rcases hrel with ⟨hr, hst, rfl, rfl, rfl⟩
    obtain ⟨_, qS, hqS, rfl, houtE, hinE, hwE⟩ := hfireEq c2 hc2
    have hno := (hrBr b).2.1; rw [hinE, hwE] at hno
    simp only [atmModel_c, atmConceptRel, cOut_def,
      cId_mod (by omega : 10 < 64), cId_div (by omega : 10 < 64)]
    refine ⟨ATMReach.snoc b hr hst, trivial, ?_⟩
    rw [atmCfgOf_step atm w hqS b]; simp only [Action.apply, outStatus_append, houtE]
    exact hno.symm
  have hInStep : ∀ (m : ℕ) (b : Bool), hornAxHolds (atmModel atm eS w B)
      (HornALCHOIQAxiom.conj [cFire row.rowIdx, cInPos m]
        (some (cInPosStep b (movePosNat w.length m (row.inMove b))))) := by
    intro m b ⟨c, p⟩ hx
    have h1 := hx (cFire row.rowIdx) (by simp); have h2 := hx (cInPos m) (by simp)
    simp only [atmModel_c, atmConceptRel, cInPos_def, cInPosStep_def, cId_mod (by omega : 12 < 64),
      cId_div (by omega : 12 < 64), cId_mod (by omega : 14 < 64), cId_div (by omega : 14 < 64),
      div2_bit, mod2_bit] at h2 ⊢
    rcases h2 with ⟨_, rfl, hp⟩
    obtain ⟨hr, qS, hqS, rfl, _, hinE, hwE⟩ := hfireEq c h1
    have hmv := (hrBr b).2.2.1; rw [hinE, hwE] at hmv
    exact ⟨hr, rfl, qS, hqS, by rw [← hmv, hp]⟩
  have hWriteAx : ∀ (i : ℕ) (hi : i < tbl.kT) (b : Bool), hornAxHolds (atmModel atm eS w B)
      (HornALCHOIQAxiom.conj [cFire row.rowIdx]
        (some (cWrite i b ((row.wWrites b).getD i 0)))) := by
    intro i hi b ⟨c, p⟩ hx
    have hiK : i < kT := hi; have h1 := hx (cFire row.rowIdx) (by simp)
    have hp0 : p = [] := by
      simp only [atmModel_c, atmConceptRel, cFire_def, cId_mod (by omega : 25 < 64)] at h1
      exact h1.2.1
    subst hp0; obtain ⟨hr, qS, hqS, rfl, _, hinE, hwE⟩ := hfireEq c h1
    have hwr := (hrBr b).2.2.2.1 ⟨i, hiK⟩; rw [hinE, hwE] at hwr
    have hw3 := (hvalR.2.2.2.2.2 b).2.2.1 i hi
    simp only [atmModel_c, atmConceptRel, cWrite_def, cId_mod (by omega : 21 < 64),
      cId_div (by omega : 21 < 64), div6_bit i b hw3, mod6_bit i b hw3, bit6_bit i b hw3]
    refine ⟨hiK, hr, Nat.zero_le _, qS, hqS, ?_⟩
    have hwi := congrFun hwE ⟨i, hiK⟩; dsimp only at hwi hwr; rw [← hwi]; exact hwr.symm
  have hMoveAx : ∀ (i : ℕ) (hi : i < tbl.kT) (b : Bool), hornAxHolds (atmModel atm eS w B)
      (HornALCHOIQAxiom.conj [cFire row.rowIdx] (some (cMove i b ((row.wMoves b).getD i 1)))) := by
    intro i hi b ⟨c, p⟩ hx
    have hiK : i < kT := hi; have h1 := hx (cFire row.rowIdx) (by simp)
    have hp0 : p = [] := by
      simp only [atmModel_c, atmConceptRel, cFire_def, cId_mod (by omega : 25 < 64)] at h1
      exact h1.2.1
    subst hp0; obtain ⟨hr, qS, hqS, rfl, _, hinE, hwE⟩ := hfireEq c h1
    have hmv := (hrBr b).2.2.2.2 ⟨i, hiK⟩; rw [hinE, hwE] at hmv
    have hm3' := (hvalR.2.2.2.2.2 b).2.2.2 i hi
    simp only [atmModel_c, atmConceptRel, cMove_def, cId_mod (by omega : 22 < 64),
      cId_div (by omega : 22 < 64), div6_bit i b hm3', mod6_bit i b hm3', bit6_bit i b hm3']
    exact ⟨hiK, hr, Nat.zero_le _, qS, hqS, hmv.symm⟩
  simp only [atmRowAxioms_def, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_flatMap, List.mem_range] at hax
  rcases hax with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨m, hm, rfl | rfl⟩) |
    ⟨i, hi, rfl | rfl | rfl | rfl⟩
  · intro ⟨c, p⟩ hx
    have hst := hx (cState row.q) (by simp)
    have hout := hx (cOut row.out) (by simp)
    have hin := hx (cCurInSym row.inSym) (by simp)
    simp only [atmModel_c, atmConceptRel, cState_def, cOut_def, cCurInSym_def, cFire_def,
      cId_mod (by omega : 8 < 64), cId_div (by omega : 8 < 64),
      cId_mod (by omega : 10 < 64), cId_div (by omega : 10 < 64),
      cId_mod (by omega : 11 < 64), cId_div (by omega : 11 < 64),
      cId_mod (by omega : 25 < 64), cId_div (by omega : 25 < 64)] at hst hout hin ⊢
    rcases hst with ⟨hr, rfl, qS, hqS, hqe⟩
    rcases hout with ⟨_, _, houte⟩; rcases hin with ⟨_, _, hine⟩
    refine ⟨hr, rfl, row, hrow, rfl, qS, hqS, hqe, houte, hine, fun i => ?_⟩
    have hri := hx (cReadUp i.val (row.wReads.getD i.val 0)) (by
      simp only [List.mem_append, List.mem_map, List.mem_range]; exact Or.inr ⟨i.val, i.isLt, rfl⟩)
    have hw3 := hvalR.2.2.2.2.1 i.val i.isLt
    have hd3 : (3 * i.val + row.wReads.getD i.val 0) / 3 = i.val := by omega
    have hm3 : (3 * i.val + row.wReads.getD i.val 0) % 3 = row.wReads.getD i.val 0 := by omega
    simp only [atmModel_c, atmConceptRel, cReadUp_def,
      cId_mod (by omega : 20 < 64), cId_div (by omega : 20 < 64), hd3, hm3] at hri
    rcases hri with ⟨_, _, _, _, hsym⟩; exact hsym
  · exact hStepEx false
  · exact hStepEx true
  · exact hNextQ false
  · exact hNextQ true
  · exact hNextOut false
  · exact hNextOut true
  · exact hInStep m false
  · exact hInStep m true
  · exact hWriteAx i hi false
  · exact hWriteAx i hi true
  · exact hMoveAx i hi false
  · exact hMoveAx i hi true

private theorem atmModel_acc_sub_chains {kT numStates : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) (eS : State ≃ Fin numStates) (w : List Bool) {B : ℕ}
    (hB : 2 ≤ B) :
    (∀ ax ∈ atmAcceptAxioms (compileATM atm eS) ++ atmRoleSubAxioms B,
      hornAxHolds (atmModel atm eS w B) ax) ∧
    (∀ ch ∈ atmRoleChains B, ∀ x y z,
      (atmModel atm eS w B).interp (rolePred ch.1) [x, y] →
      (atmModel atm eS w B).interp (rolePred ch.2.1) [y, z] →
      (atmModel atm eS w B).interp (rolePred ch.2.2) [x, z]) := by
  set tbl := compileATM atm eS
  constructor
  · intro ax hax
    simp only [List.mem_append] at hax; rcases hax with hax | hax
    · simp only [atmAcceptAxioms_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range] at hax
      rcases hax with (rfl | rfl | rfl) | ⟨q, hq, hax⟩
      · intro ⟨c, p⟩ hx
        have h1 := hx cHalted (by simp); have h2 := hx (cOut 1) (by simp)
        simp only [atmModel_c, atmConceptRel, cHalted_def, cOut_def, cAcc_def,
          cId_mod (by omega : 3 < 64), cId_mod (by omega : 10 < 64), cId_div (by omega : 10 < 64),
          cId_mod (by omega : 4 < 64)] at h1 h2 ⊢
        rcases h1 with ⟨hr, rfl, hst⟩; rcases h2 with ⟨_, _, hout⟩
        refine ⟨hr, rfl, 0, hst, ?_⟩
        cases ho : (atmCfgOf atm w c).output with
        | nil => simp [outStatus_eq1, ho] at hout
        | cons a tl => cases a <;> cases tl <;> simp [outStatus_eq2, outStatus_eq3, ho] at hout ⊢
      · intro ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
        simp only [atmModel_rf, atmModel_c, atmFwdRoleRel, atmConceptRel, rStep_def, cAcc_def,
          cHasAcc_def,
          rId_div2_mod (by omega : 2 < 16), rId_div2_div (by omega : 2 < 16),
          cId_mod (by omega : 4 < 64), cId_mod (by omega : 5 < 64),
          cId_div (by omega : 5 < 64), Prod.mk.injEq] at hrel hc2 ⊢
        rcases hrel with ⟨hr, hst, rfl, rfl, rfl⟩; rcases hc2 with ⟨_, _, ht⟩
        exact ⟨hr, rfl, hst, ht⟩
      · intro ⟨c1, p1⟩ ⟨c2, p2⟩ hrel hc2
        simp only [atmModel_rf, atmModel_c, atmFwdRoleRel, atmConceptRel, rStep_def, cAcc_def,
          cHasAcc_def,
          rId_div2_mod (by omega : 2 < 16), rId_div2_div (by omega : 2 < 16),
          cId_mod (by omega : 4 < 64), cId_mod (by omega : 5 < 64),
          cId_div (by omega : 5 < 64), Prod.mk.injEq] at hrel hc2 ⊢
        rcases hrel with ⟨hr, hst, rfl, rfl, rfl⟩; rcases hc2 with ⟨_, _, ht⟩
        exact ⟨hr, rfl, hst, ht⟩
      · have hqN : q < numStates := hq
        have huEq : tbl.isUniv.getD q false = atm.universal (eS.symm ⟨q, hqN⟩) := by
          have hlt : q < (List.finRange numStates).length := by simpa using hqN
          simp [tbl, compileATM_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        split_ifs at hax with hu
        · rw [huEq] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hax; rcases hax with rfl | rfl
          · intro ⟨c, p⟩ hx
            have h1 := hx (cState q) (by simp); have h2 := hx (cHasAcc false) (by simp)
            simp only [atmModel_c, atmConceptRel, cState_def, cHasAcc_def, cUnivHalf_def,
              cId_mod (by omega : 8 < 64), cId_div (by omega : 8 < 64),
              cId_mod (by omega : 5 < 64), cId_div (by omega : 5 < 64),
              cId_mod (by omega : 9 < 64), cId_div (by omega : 9 < 64)] at h1 h2 ⊢
            rcases h1 with ⟨hr, rfl, qS, hqS, hqe⟩; rcases h2 with ⟨_, _, _, ht⟩
            have hqEq : qS = eS.symm ⟨q, hqN⟩ := eS.injective (Fin.ext (by simpa using hqe))
            exact ⟨hr, rfl, qS, hqS, hqe, hqEq ▸ hu, ht⟩
          · intro ⟨c, p⟩ hx
            have h1 := hx (cUnivHalf q) (by simp); have h2 := hx (cHasAcc true) (by simp)
            simp only [atmModel_c, atmConceptRel, cUnivHalf_def, cHasAcc_def, cAcc_def,
              cId_mod (by omega : 9 < 64), cId_div (by omega : 9 < 64),
              cId_mod (by omega : 5 < 64), cId_div (by omega : 5 < 64),
              cId_mod (by omega : 4 < 64)] at h1 h2 ⊢
            rcases h1 with ⟨hr, rfl, qS, hqS, _, huniv, t0, ht0⟩
            rcases h2 with ⟨_, _, _, t1, ht1⟩
            refine ⟨hr, rfl, max t0 t1 + 1, ?_⟩
            rw [atm.acceptsWithin_succ_of_universal hqS huniv]; intro b; cases b
            · simpa [atmCfgOf, stepCoins_append_singleton] using ht0.mono (le_max_left t0 t1)
            · simpa [atmCfgOf, stepCoins_append_singleton] using ht1.mono (le_max_right t0 t1)
        · rw [huEq] at hu
          have huf : atm.universal (eS.symm ⟨q, hqN⟩) = false := Bool.eq_false_iff.mpr hu
          have hEx : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
              (HornALCHOIQAxiom.conj [cState q, cHasAcc b] (some cAcc)) := by
            intro b ⟨c, p⟩ hx
            have h1 := hx (cState q) (by simp); have h2 := hx (cHasAcc b) (by simp)
            simp only [atmModel_c, atmConceptRel, cState_def, cHasAcc_def, cAcc_def,
              cId_mod (by omega : 8 < 64), cId_div (by omega : 8 < 64),
              cId_mod (by omega : 5 < 64), cId_div (by omega : 5 < 64),
              cId_mod (by omega : 4 < 64), beq_ite_bit b] at h1 h2 ⊢
            rcases h1 with ⟨hr, rfl, qS, hqS, hqe⟩; rcases h2 with ⟨_, _, _, t0, ht0⟩
            have hqEq : qS = eS.symm ⟨q, hqN⟩ := eS.injective (Fin.ext (by simpa using hqe))
            refine ⟨hr, rfl, t0 + 1, ?_⟩
            rw [atm.acceptsWithin_succ_of_existential hqS (hqEq ▸ huf)]
            exact ⟨b, by simpa [atmCfgOf, stepCoins_append_singleton] using ht0⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hax; rcases hax with rfl | rfl
          · exact hEx false
          · exact hEx true
    · simp only [atmRoleSubAxioms_def, hB, ↓reduceIte, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hax
      have hStepSub : ∀ b : Bool, hornAxHolds (atmModel atm eS w B)
          (HornALCHOIQAxiom.roleSub (rStep b) (rSame 0 b)) := by
        intro b ⟨c1, p1⟩ ⟨c2, p2⟩ h
        simp only [atmModel_rf, atmFwdRoleRel, rStep_def, rSame_def,
          rId_div2_mod (by omega : 2 < 16),
          rId_div2_div (by omega : 2 < 16), rId_div2_mod (by omega : 3 < 16),
          rId_div2_div (by omega : 3 < 16), beq_ite_bit b, div2_bit 0 b, mod2_bit 0 b,
          Prod.mk.injEq] at h ⊢
        rcases h with ⟨hr, hst, rfl, rfl, rfl⟩; exact ⟨hr, hst, rfl, Nat.zero_le _, rfl, rfl⟩
      rcases hax with (rfl | rfl) | (rfl | rfl)
      · exact hStepSub false
      · exact hStepSub true
      · intro ⟨c1, p1⟩ ⟨c2, p2⟩ h
        simp only [atmModel_ri, atmModel_rf, atmFwdRoleRel, rRight_def, rGoUpR_def,
          rId_div2_mod (by omega : 1 < 16), rId_div2_mod (by omega : 6 < 16),
          rId_div2_div (by omega : 6 < 16), Prod.mk.injEq] at h ⊢
        rcases h with ⟨hr, hlen, rfl, rfl⟩
        exact ⟨le_rfl, by omega, hr, p2, by omega, rfl, rfl, rfl⟩
      · intro ⟨c1, p1⟩ ⟨c2, p2⟩ h
        simp only [atmModel_rf, atmFwdRoleRel, rLeft_def, rGoDownL_def,
          rId_div2_mod (by omega : 0 < 16), rId_div2_mod (by omega : 7 < 16),
          rId_div2_div (by omega : 7 < 16), Prod.mk.injEq] at h ⊢
        rcases h with ⟨hr, hlen, rfl, rfl⟩
        exact ⟨le_rfl, by omega, hr, by omega, rfl, rfl⟩
  · intro ch hch ⟨c1, p1⟩ ⟨c2, p2⟩ ⟨c3, p3⟩ h1 h2
    have hMidUp : ∀ (j : ℕ), j < B → ∀ (b d : Bool),
        (atmModel atm eS w B).interp (rolePred (invRole (if d then rRight else rLeft)))
          [(c1, p1), (c2, p2)] →
        (atmModel atm eS w B).interp (rolePred (rSame j b)) [(c2, p2), (c3, p3)] →
        (atmModel atm eS w B).interp (rolePred (if d then rMidR j b else rMidL j b))
          [(c1, p1), (c3, p3)] := by
      intro j hj b d h1' h2'
      cases d
      · simp only [Bool.false_eq_true, ↓reduceIte, atmModel_ri, atmModel_rf, atmFwdRoleRel,
          rLeft_def,
          rSame_def, rMidL_def, rId_div2_mod (by omega : 0 < 16), rId_div2_mod (by omega : 3 < 16),
          rId_div2_div (by omega : 3 < 16), rId_div2_mod (by omega : 4 < 16),
          rId_div2_div (by omega : 4 < 16), div2_bit, mod2_bit, Prod.mk.injEq] at h1' h2' ⊢
        rcases h1' with ⟨hr, _, rfl, rfl⟩; rcases h2' with ⟨_, hst, hlen, _, rfl, rfl⟩
        exact ⟨hr, hst, hj, p3, hlen, rfl, rfl, rfl⟩
      · simp only [↓reduceIte, atmModel_ri, atmModel_rf, atmFwdRoleRel, rRight_def,
          rSame_def, rMidR_def, rId_div2_mod (by omega : 1 < 16), rId_div2_mod (by omega : 3 < 16),
          rId_div2_div (by omega : 3 < 16), rId_div2_mod (by omega : 5 < 16),
          rId_div2_div (by omega : 5 < 16), div2_bit, mod2_bit, Prod.mk.injEq] at h1' h2' ⊢
        rcases h1' with ⟨hr, _, rfl, rfl⟩; rcases h2' with ⟨_, hst, hlen, _, rfl, rfl⟩
        exact ⟨hr, hst, hj, p3, hlen, rfl, rfl, rfl⟩
    have hMidDown : ∀ (j : ℕ), j < B → ∀ (b d : Bool),
        (atmModel atm eS w B).interp (rolePred (if d then rMidR j b else rMidL j b))
          [(c1, p1), (c2, p2)] →
        (atmModel atm eS w B).interp (rolePred (if d then rRight else rLeft))
          [(c2, p2), (c3, p3)] →
        (atmModel atm eS w B).interp (rolePred (rSame (j + 1) b)) [(c1, p1), (c3, p3)] := by
      intro j hj b d h1' h2'
      cases d
      · simp only [Bool.false_eq_true, ↓reduceIte, atmModel_rf, atmFwdRoleRel, rMidL_def, rLeft_def,
          rSame_def,
          rId_div2_mod (by omega : 4 < 16), rId_div2_div (by omega : 4 < 16),
          rId_div2_mod (by omega : 0 < 16), rId_div2_mod (by omega : 3 < 16),
          rId_div2_div (by omega : 3 < 16), div2_bit, mod2_bit, Prod.mk.injEq] at h1' h2' ⊢
        rcases h1' with ⟨hr, hst, _, pref, hlen, hp1, rfl, rfl⟩; subst hp1
        rcases h2' with ⟨_, _, rfl, rfl⟩
        exact ⟨hr, hst, by simp [hlen], by omega, rfl, rfl⟩
      · simp only [↓reduceIte, atmModel_rf, atmFwdRoleRel, rMidR_def, rRight_def, rSame_def,
          rId_div2_mod (by omega : 5 < 16), rId_div2_div (by omega : 5 < 16),
          rId_div2_mod (by omega : 1 < 16), rId_div2_mod (by omega : 3 < 16),
          rId_div2_div (by omega : 3 < 16), div2_bit, mod2_bit, Prod.mk.injEq] at h1' h2' ⊢
        rcases h1' with ⟨hr, hst, _, pref, hlen, hp1, rfl, rfl⟩; subst hp1
        rcases h2' with ⟨_, _, rfl, rfl⟩
        exact ⟨hr, hst, by simp [hlen], by omega, rfl, rfl⟩
    simp only [atmRoleChains_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hch
    rcases hch with ((rfl | ⟨j, hj, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩) |
      ⟨k, hk, rfl | rfl⟩) | ⟨k, hk, rfl | rfl | rfl⟩
    · simp only [atmModel_ri, atmModel_rf, atmFwdRoleRel, rLeft_def, rRight_def, rNext_def,
        rId_div2_mod (by omega : 0 < 16), rId_div2_mod (by omega : 1 < 16),
        rId_div2_mod (by omega : 10 < 16), Prod.mk.injEq] at h1 h2 ⊢
      rcases h1 with ⟨hr, hlen, rfl, rfl⟩; rcases h2 with ⟨_, _, rfl, rfl⟩
      exact ⟨hr, p2, 0, by omega, by simp, rfl, by simp⟩
    · exact hMidUp j hj false false h1 h2
    · exact hMidDown j hj false false h1 h2
    · exact hMidUp j hj true false h1 h2
    · exact hMidDown j hj true false h1 h2
    · exact hMidUp j hj false true h1 h2
    · exact hMidDown j hj false true h1 h2
    · exact hMidUp j hj true true h1 h2
    · exact hMidDown j hj true true h1 h2
    · simp only [atmModel_ri, atmModel_rf, atmFwdRoleRel, rRight_def, rGoUpR_def,
        rId_div2_mod (by omega : 1 < 16), rId_div2_mod (by omega : 6 < 16),
        rId_div2_div (by omega : 6 < 16), Prod.mk.injEq] at h1 h2 ⊢
      rcases h1 with ⟨hr, hlen, rfl, rfl⟩; rcases h2 with ⟨_, _, _, pref, hp, hp2, rfl, rfl⟩
      refine ⟨by omega, by omega, hr, p3, by simp [hp2] at hlen; omega, ?_, rfl, rfl⟩
      rw [hp2, List.append_assoc, ← List.replicate_succ']
    · simp only [atmModel_rf, atmFwdRoleRel, rGoDownL_def, rLeft_def,
        rId_div2_mod (by omega : 7 < 16), rId_div2_div (by omega : 7 < 16),
        rId_div2_mod (by omega : 0 < 16), Prod.mk.injEq] at h1 h2 ⊢
      rcases h1 with ⟨_, _, hr, _, rfl, rfl⟩; rcases h2 with ⟨_, hlen, rfl, rfl⟩
      refine ⟨by omega, by omega, hr, by simp at hlen; omega, rfl, ?_⟩
      rw [List.append_assoc, ← List.replicate_succ']
    · simp only [atmModel_ri, atmModel_rf, atmFwdRoleRel, rGoUpR_def, rLeft_def, rBridge1_def,
        rId_div2_mod (by omega : 6 < 16), rId_div2_div (by omega : 6 < 16),
        rId_div2_mod (by omega : 0 < 16), rId_div2_mod (by omega : 8 < 16),
        rId_div2_div (by omega : 8 < 16), Prod.mk.injEq] at h1 h2 ⊢
      rcases h1 with ⟨_, _, hr, pref, hp, hp1, rfl, rfl⟩; rcases h2 with ⟨_, _, rfl, rfl⟩
      refine ⟨by omega, by omega, hr, p3, by simp at hp; omega, ?_, rfl, rfl⟩
      rw [hp1, List.append_assoc]
    · simp only [atmModel_rf, atmFwdRoleRel, rBridge1_def, rRight_def, rBridge2_def,
        rId_div2_mod (by omega : 8 < 16), rId_div2_div (by omega : 8 < 16),
        rId_div2_mod (by omega : 1 < 16), rId_div2_mod (by omega : 9 < 16),
        rId_div2_div (by omega : 9 < 16), Prod.mk.injEq] at h1 h2 ⊢
      rcases h1 with ⟨_, _, hr, pref, hp, hp1, rfl, rfl⟩; rcases h2 with ⟨_, _, rfl, rfl⟩
      exact ⟨by omega, by omega, hr, p2, hp, hp1, rfl, rfl⟩
    · simp only [atmModel_rf, atmFwdRoleRel, rBridge2_def, rGoDownL_def, rNext_def,
        rId_div2_mod (by omega : 9 < 16), rId_div2_div (by omega : 9 < 16),
        rId_div2_mod (by omega : 7 < 16), rId_div2_div (by omega : 7 < 16),
        rId_div2_mod (by omega : 10 < 16), Prod.mk.injEq] at h1 h2 ⊢
      rcases h1 with ⟨_, _, hr, pref, hp, hp1, rfl, rfl⟩; rcases h2 with ⟨_, _, _, _, rfl, rfl⟩
      exact ⟨hr, pref, k + 1, hp, hp1, rfl, rfl⟩

/-- Soundness of the Horn-$\mathcal{SROIQ}$ ATM reduction via the explicit intended model `M_w`
on `List Bool × List Bool`. -/
theorem atm_entails_cAcc_sound {kT numStates : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) (eS : State ≃ Fin numStates)
    (w : List Bool) {B S : ℕ} (hB : 2 ≤ B)
    (hS : atm.toPTM.toNTM.RunsInSpace w S)
    (hSB : S + 2 ≤ 2 ^ (B - 1)) :
    let tbl := compileATM atm eS
    let T := mkATMSROIQTBox tbl w.length B
    let init := mkATMSROIQInit w
    EntailsUCQ init T.toTBox (fun _ => 0) (iqQuery cAcc 0) → atm.Accepts w := by
  intro tbl T init hent
  have h2B : 2 ^ B = 2 * 2 ^ (B - 1) := by
    have : B = (B - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hheadBnd : ∀ coins (i : Fin kT),
      0 < (atmCfgOf atm w coins).workTapePos i + ((2 ^ (B - 1) : ℕ) : ℤ) ∧
      (atmCfgOf atm w coins).workTapePos i + ((2 ^ (B - 1) : ℕ) : ℤ) + 1 < (2 ^ B : ℤ) := by
    intro coins i
    have habs : ((atmCfgOf atm w coins).workTapePos i).natAbs ≤ S :=
      (space_bound_stepCoins atm hS coins i).1
    have h2BZ : (2 ^ B : ℤ) = 2 * ((2 ^ (B - 1) : ℕ) : ℤ) := by exact_mod_cast h2B
    have hSBZ : (S : ℤ) + 2 ≤ ((2 ^ (B - 1) : ℕ) : ℤ) := by exact_mod_cast hSB
    omega
  have hM_init : (atmModel atm eS w B).satisfiesState init := by
    intro a ha
    simp only [init, mkATMSROIQInit_def, List.mem_cons, List.mem_map, List.mem_range] at ha
    rcases ha with rfl | ⟨m, hm, rfl⟩
    · simp [atmModel, conceptPred_def, atmConceptRel, cInitRoot_def, cId_def]
    · simp only [List.map_cons, List.map_nil, atmModel_c, atmConceptRel, cInSym_def, cId_def]
      have hlt3 : inputSymAt w m < 3 := by dsimp only [inputSymAt_def]; split_ifs <;> omega
      have hmod : (13 + 64 * (3 * m + inputSymAt w m)) % 64 = 13 := by omega
      have hdiv : (13 + 64 * (3 * m + inputSymAt w m)) / 64 = 3 * m + inputSymAt w m := by omega
      have hdiv3 : (3 * m + inputSymAt w m) / 3 = m := by omega
      have hmod3 : (3 * m + inputSymAt w m) % 3 = inputSymAt w m := by omega
      rw [hmod, hdiv, hdiv3, hmod3]; exact ⟨ATMReach.nil, rfl, by omega, rfl⟩
  have hM_tbox : (atmModel atm eS w B).satisfiesTBox T.toTBox := by
    have hacc := atmModel_acc_sub_chains atm eS w hB
    rw [HornSROIQTBox.satisfiesTBox_iff]; refine ⟨?_, hacc.2⟩
    rw [satisfies_hornALCHOIQ_iff]; constructor
    · intro r _ x y hxy
      change (if r % 2 = 0 then atmFwdRoleRel atm w B r x y
              else atmFwdRoleRel atm w B (invRole r) y x) at hxy
      change (if invRole r % 2 = 0 then atmFwdRoleRel atm w B (invRole r) y x
              else atmFwdRoleRel atm w B (invRole (invRole r)) x y)
      by_cases hev : r % 2 = 0
      · have hodd : invRole r % 2 ≠ 0 := by dsimp only [invRole_def]; simp [hev]; omega
        simp only [hev, ↓reduceIte] at hxy; simp only [hodd, ↓reduceIte, invRole_invRole]; exact hxy
      · have hev' : invRole r % 2 = 0 := by dsimp only [invRole_def]; simp [hev]; omega
        simp only [hev, ↓reduceIte] at hxy; simp only [hev', ↓reduceIte]; exact hxy
    · intro ax hax
      simp only [T, mkATMSROIQTBox_def, List.mem_append] at hax
      rcases hax with (((hax | hax) | hax) | hax) | hax
      · exact atmModel_tree atm eS w hB hheadBnd hax
      · exact atmModel_input atm eS w B hax
      · exact atmModel_rows atm eS w B hax
      · exact hacc.1 ax (List.mem_append_left _ hax)
      · exact hacc.1 ax (List.mem_append_right _ hax)
  have hq := hent (List Bool × List Bool) ⟨([], [])⟩ (atmModel atm eS w B) hM_init hM_tbox
  obtain ⟨q, hqmem, σ, hσ, hsat⟩ := hq
  simp only [iqQuery_def, List.mem_singleton] at hqmem; subst hqmem
  have hacc := hsat (.concept cAcc (.var 0)) (by simp)
  have hσ0 : σ 0 = ([], []) := hσ 0 (by simp)
  simp only [CQAtom.evalOW_eq3,
    Term.evalOW_eq1, hσ0, atmModel_c, atmConceptRel, cAcc_def, cId_def] at hacc
  simpa [atmCfgOf, MultiTapePTM.stepCoins, MultiTapeATM.Accepts] using hacc.2.2

end Papers.arxiv_2203_09361
