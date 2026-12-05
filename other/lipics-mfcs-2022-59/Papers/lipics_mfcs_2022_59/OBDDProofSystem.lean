module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Artur Riazanov,
   "Automating OBDD proofs is NP-hard", lipics-mfcs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_59.OBDDVerifier
public import CslibFrontier.Computability.Complexity.ProofSystem
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import Mathlib.Tactic.Linarith

/-!
# The `OBDD(∧, weakening)` Proof System and Automatability

This module constructs `obddProofSystem : Cslib.Complexity.ProofSystem encCNF UNSAT`, proves its
soundness bridge to `IsOBDDRefutation` (`obddProofSystem_sound_to_isOBDDRefutation`), proves the
polynomial-size Resolution-to-`obddProofSystem` simulation (`obddProofSystem_of_resolution`), and
defines Cook–Reckhow proof-system automatability (`ProofSystem.Automatable`).
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL Cslib.BranchingPrograms Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem list_getD_eq_getElem {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Part 1: Completeness, `obddProofSystem`, and Soundness Bridge -/

private theorem rawCheckAxiomClause_of_eval {order : List ℕ} (hnd : order.Nodup) {c : Clause ℕ}
    (hvars : ∀ l ∈ c, l.1 ∈ order) {D : RawBP} (hD : rawBPValid order.length D = true)
    (heval : ∀ α, (rawBPToBP order D).eval α = c.eval α) :
    rawCheckAxiomClause order c D = true := by
  rw [rawCheckAxiomClause_eq]
  by_cases htaut : rawClauseIsTaut c = true
  · simp only [htaut, ↓reduceIte, Bool.not_eq_true']
    cases h : rawPairBad (fun a _ => !a) D (rawConstBP false)
    · rfl
    · obtain ⟨α, hα⟩ := (rawPairBad_eq_true_iff hnd _ hD (rawBPValid_rawConstBP _ _)).1 h
      rw [heval α] at hα
      obtain ⟨v, h1, h2⟩ := (rawClauseIsTaut_eq_true_iff c).1 htaut
      have hc : c.eval α = true := by
        rw [Clause.eval_eq_true_iff]
        cases hv : α v with
        | false => exact ⟨(v, false), h2, by simp [hv]⟩
        | true => exact ⟨(v, true), h1, by simp [hv]⟩
      simp [hc] at hα
  · simp only [htaut, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, Bool.not_eq_true']
    have hnt : ¬ ClauseIsTaut c := fun h => htaut ((rawClauseIsTaut_eq_true_iff c).2 h)
    refine ⟨⟨fun l hl => List.idxOf_lt_length_iff.2 (hvars l hl), fun l hl => ?_⟩, ?_⟩
    · cases h : rawPairBad (fun a b => a && !b) (rawLitBP (order.idxOf l.1) l.2) D
      · rfl
      · have hrl := List.idxOf_lt_length_iff.2 (hvars l hl)
        obtain ⟨α, hα⟩ := (rawPairBad_eq_true_iff hnd _ (rawBPValid_rawLitBP hrl l.2) hD).1 h
        rw [eval_rawLitBP hrl l.2, List.getElem_idxOf hrl, heval α] at hα
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hα
        have hc : c.eval α = true :=
          (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, by simp [hα.1]⟩
        rw [hα.2] at hc; cases hc
    · cases h : rawClauseFalseReach order c D
      · rfl
      · obtain ⟨α, hc, hDt⟩ := (rawClauseFalseReach_eq_true_iff hnd hnt hD).1 h
        rw [heval α, hc] at hDt; cases hDt

/-- Completeness of `verifyOBDDProof`: every unsatisfiable CNF `φ` has a valid `RawProof`. -/
theorem exists_verifyOBDDProof_of_unsat {φ : CNF ℕ} (hunsat : ¬ φ.Satisfiable) :
    ∃ pf : RawProof, verifyOBDDProof φ pf = true := by
  have hne : φ ≠ [] := fun h => hunsat ⟨fun _ => false, by simp [h, CNF.eval]⟩
  let order := (φ.flatten.map Prod.fst).dedup
  have hnd : order.Nodup := List.nodup_dedup _
  have hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ order := fun c hc l hl =>
    List.mem_dedup.2 (List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨c, hc, hl⟩, rfl⟩)
  have hbuild : ∀ k ≤ φ.length, 1 ≤ k →
      ∃ (steps : List (RawBP × RawRule)) (acc : RawBP),
        0 < steps.length ∧
        (steps.getD (steps.length - 1) (rawConstBP false, .inl 0)).1 = acc ∧
        rawBPValid order.length acc = true ∧
        (∀ α, (rawBPToBP order acc).eval α = CNF.eval α (φ.take k)) ∧
        steps.zipIdx.all (fun entry =>
          rawBPValid order.length entry.1.1 &&
          entry.1.2.elim
            (fun ci => decide (ci < φ.length) &&
              rawCheckAxiomClause order (φ.getD ci []) entry.1.1)
            (fun r2 => r2.elim
              (fun jk => decide (jk.1 < entry.2) && decide (jk.2 < entry.2) &&
                !(rawPairBad (fun a b => a != b) entry.1.1
                  (rawProdBP (steps.getD jk.1 (rawConstBP false, .inl 0)).1
                             (steps.getD jk.2 (rawConstBP false, .inl 0)).1)))
              (fun j => decide (j < entry.2) &&
                !(rawPairBad (fun a b => a && !b)
                  (steps.getD j (rawConstBP false, .inl 0)).1 entry.1.1)))) = true := by
    intro k
    induction k with
    | zero => intro _ h1; omega
    | succ k ih =>
      intro hk _
      by_cases hk0 : k = 0
      · subst hk0
        let D₀ := rawClauseOBDD order (φ.getD 0 [])
        have hD₀_val : rawBPValid order.length D₀ = true := rawBPValid_rawClauseOBDD order _
        have hc₀_mem : φ.getD 0 [] ∈ φ := by
          rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        have hD₀_eval : ∀ α, (rawBPToBP order D₀).eval α = (φ.getD 0 []).eval α :=
          eval_rawClauseOBDD (hvars _ hc₀_mem)
        refine ⟨[(D₀, .inl 0)], D₀, by simp, rfl, hD₀_val, fun α => ?_, ?_⟩
        · rw [hD₀_eval, list_getD_eq_getElem _ _ (by omega),
            List.take_succ_eq_append_getElem (by omega), List.take_zero, List.nil_append]
          simp [CNF.eval]
        · simp only [List.zipIdx_cons, List.zipIdx_nil, List.all_cons, List.all_nil, Bool.and_true,
            Bool.and_eq_true, Sum.elim_inl, decide_eq_true_eq]
          exact ⟨hD₀_val, by omega,
            rawCheckAxiomClause_of_eval hnd (hvars _ hc₀_mem) hD₀_val hD₀_eval⟩
      · obtain ⟨steps, acc, hpos, hlast, hacc_val, hacc_eval, hsteps_ok⟩ :=
          ih (Nat.le_of_succ_le hk) (by omega)
        let Dk := rawClauseOBDD order (φ.getD k [])
        have hDk_val : rawBPValid order.length Dk = true := rawBPValid_rawClauseOBDD order _
        have hck_mem : φ.getD k [] ∈ φ := by
          rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        have hDk_eval : ∀ α, (rawBPToBP order Dk).eval α = (φ.getD k []).eval α :=
          eval_rawClauseOBDD (hvars _ hck_mem)
        let acc' := rawProdBP acc Dk
        have hacc'_val : rawBPValid order.length acc' = true :=
          rawBPValid_rawProdBP hacc_val hDk_val
        let steps' := steps ++ [(Dk, .inl k), (acc', .inr (.inl (steps.length - 1, steps.length)))]
        have hget_old : ∀ i < steps.length,
            steps'.getD i (rawConstBP false, .inl 0) = steps.getD i (rawConstBP false, .inl 0) :=
          fun i hi => by
            simp only [steps', List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
        have hget_Dk : steps'.getD steps.length (rawConstBP false, .inl 0) = (Dk, .inl k) := by
          simp [steps', List.getD_eq_getElem?_getD]
        have hget_last : (steps'.getD (steps'.length - 1) (rawConstBP false, .inl 0)).1 = acc' := by
          have hlen' : steps'.length = steps.length + 2 := by simp [steps']
          rw [hlen', show steps.length + 2 - 1 = steps.length + 1 by omega]
          simp [steps', List.getD_eq_getElem?_getD]
        refine ⟨steps', acc', by simp [steps'], hget_last, hacc'_val, fun α => ?_, ?_⟩
        · rw [eval_rawProdBP hacc_val hDk_val, hacc_eval, hDk_eval,
            list_getD_eq_getElem _ _ (by omega)]
          have htk : List.take (k + 1) φ = List.take k φ ++ [φ[k]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          simp only [CNF.eval, htk, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        · rw [List.all_eq_true]
          intro ⟨entry, idx⟩ hmem
          rw [List.mem_zipIdx_iff_getElem?] at hmem
          have hlen' : steps'.length = steps.length + 2 := by simp [steps']
          have hidx_lt : idx < steps.length + 2 := by
            by_contra hge; rw [List.getElem?_eq_none (by omega)] at hmem; cases hmem
          have hentry : steps'[idx]'(by omega) = entry := by
            rw [List.getElem?_eq_getElem (by omega)] at hmem; exact Option.some.inj hmem
          subst hentry
          by_cases hlt : idx < steps.length
          · have hmem_old : (steps[idx]'hlt, idx) ∈ steps.zipIdx := by
              simp [List.mem_zipIdx_iff_getElem?, hlt]
            have hok := (List.all_eq_true.1 hsteps_ok) _ hmem_old
            have heq_idx : steps'[idx]'(by omega) = steps[idx]'hlt := by
              simp [steps', List.getElem_append_left hlt]
            rw [heq_idx]
            cases hrl : (steps[idx]'hlt).2 with
            | inl ci => simpa [hrl] using hok
            | inr r2 =>
              cases r2 with
              | inl jk =>
                simp only [hrl, Sum.elim_inr, Sum.elim_inl, Bool.and_eq_true, decide_eq_true_eq,
                  Bool.not_eq_true'] at hok ⊢
                rw [hget_old jk.1 (by omega), hget_old jk.2 (by omega)]
                exact hok
              | inr j =>
                simp only [hrl, Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq,
                  Bool.not_eq_true'] at hok ⊢
                rw [hget_old j (by omega)]
                exact hok
          · by_cases heq1 : idx = steps.length
            · subst heq1
              have heq_e : steps'[steps.length]'(by omega) = (Dk, .inl k) := by
                simp [steps']
              rw [heq_e]
              simp only [Sum.elim_inl, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hDk_val, by omega,
                rawCheckAxiomClause_of_eval hnd (hvars _ hck_mem) hDk_val hDk_eval⟩
            · have heq2 : idx = steps.length + 1 := by omega
              subst heq2
              have heq_e : steps'[steps.length + 1]'(by omega) =
                  (acc', .inr (.inl (steps.length - 1, steps.length))) := by
                simp [steps',
                  List.getElem_append_right (show steps.length ≤ steps.length + 1 by omega)]
              rw [heq_e]
              simp only [Sum.elim_inr, Sum.elim_inl, Bool.and_eq_true, decide_eq_true_eq,
                Bool.not_eq_true']
              refine ⟨hacc'_val, ⟨by omega, by omega⟩, ?_⟩
              rw [hget_old (steps.length - 1) (by omega), hget_Dk, hlast]
              cases h : rawPairBad (fun a b => a != b) acc' (rawProdBP acc Dk)
              · rfl
              · obtain ⟨α, hα⟩ := (rawPairBad_eq_true_iff hnd _ hacc'_val hacc'_val).1 h
                simp at hα
  obtain ⟨steps, acc, hpos, hlast, hacc_val, hacc_eval, hsteps_ok⟩ :=
    hbuild φ.length le_rfl (List.length_pos_of_ne_nil hne)
  refine ⟨(order, steps), ?_⟩
  rw [verifyOBDDProof_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨⟨⟨(rawOrderDistinct_eq_true_iff order).2 hnd, hpos⟩, hsteps_ok⟩, ?_⟩
  rw [hlast]
  cases h : rawPairBad (fun a _ => a) acc (rawConstBP false)
  · rfl
  · obtain ⟨α, hα⟩ := (rawPairBad_eq_true_iff hnd _ hacc_val (rawBPValid_rawConstBP _ _)).1 h
    rw [hacc_eval α, List.take_length] at hα
    exact (hunsat ⟨α, hα⟩).elim

/-- The **OBDD(`∧`, weakening) propositional proof system** for `UNSAT` in the sense of Cook and
Reckhow (`Cslib.Complexity.ProofSystem`). A word `π` is decoded into `(φ, pf)`; if
`verifyOBDDProof φ pf` holds and `rawProofSize pf ≤ π.length`, then `π` proves `φ`, otherwise it
proves the default contradiction `[[]]`. -/
@[expose] def obddProofSystemFun (π : List Bool) : CNF ℕ :=
  let dec := (Decoder.pair decoderCNF decoderRawProof).decode π
  if verifyOBDDProof dec.1 dec.2 && decide (rawProofSize dec.2 ≤ π.length) then dec.1 else [[]]

theorem computableInPolyTime_obddProofSystemFun :
    ComputableInPolyTime obddProofSystemFun encBits encCNF := by
  obtain ⟨_, _, hD⟩ := (Decoder.pair decoderCNF decoderRawProof).computable
  have hdec : ComputableInPolyTime (Decoder.pair decoderCNF decoderRawProof).decode
      encBits (encPair encCNF encRawProof) := hD.computableInPolyTime
  have hsz : ComputableInPolyTime rawProofSize encRawProof encUnary := by
    have heq : rawProofSize = fun pf => (pf.2.map fun s => s.1.1.length).sum :=
      funext rawProofSize_eq
    rw [heq]
    have hmap : ComputableInPolyTime (fun pf : RawProof => pf.2.map fun s => s.1.1.length)
        encRawProof (encList encUnary) := by fun_prop
    have hsum : ComputableInPolyTime List.sum (encList encUnary) encUnary := by
      have h := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
        (encB := encUnary) (encP := encBool) (par := fun _ : List ℕ => false) (list := id)
        (init := fun _ => 0) (step := fun _ acc x => acc + x) (const false) id' (const 0)
        (by fun_prop) (growth := fun l => l.sum) (by
          have hle : ∀ l : List ℕ, l.sum ≤ (encList encUnary l).length := by
            intro l
            induction l with
            | nil => simp
            | cons a rest ih =>
              simp only [List.sum_cons, encList_cons, List.length_append, length_frame,
                encUnary_apply, List.length_replicate]
              omega
          exact PolyBounded.of_forall_le 1 1 fun l => by
            simpa using (hle l).trans (Nat.le_succ _))
        (fun l state val hmem => by
          simp only [encUnary_apply, List.length_replicate, id_eq] at hmem ⊢
          have := List.le_sum_of_mem hmem
          omega)
      convert h using 1
      funext l
      simp [List.sum_eq_foldl]
    exact hsum.comp hmap
  have hver : ComputableInPolyTime (fun π => verifyOBDDProof
      ((Decoder.pair decoderCNF decoderRawProof).decode π).1
      ((Decoder.pair decoderCNF decoderRawProof).decode π).2) encBits encBool :=
    computableInPolyTime_verifyOBDDProof.comp hdec
  have hlen_ok : ComputableInPolyTime
      (fun π => decide (rawProofSize ((Decoder.pair decoderCNF decoderRawProof).decode π).2 ≤
        π.length)) encBits encBool :=
    unary_le' (hsz.comp hdec.snd') length_bits
  unfold obddProofSystemFun
  exact (bool_and' hver hlen_ok).ite' hdec.fst' (const [[]])

/-- The Cook–Reckhow propositional proof system `OBDD(∧, weakening)` for `UNSAT`. -/
@[expose] def obddProofSystem : ProofSystem encCNF UNSAT where
  toFun := obddProofSystemFun
  computable := computableInPolyTime_obddProofSystemFun
  range_eq := by
    refine Set.Subset.antisymm ?_ fun φ hφ => ?_
    · rintro _ ⟨π, rfl⟩
      unfold obddProofSystemFun
      dsimp only
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨_, ds, href, _⟩ := verifyOBDDProof_sound h.1
        exact href.not_satisfiable
      · intro ⟨α, hα⟩; simp [CNF.eval, Clause.eval] at hα
    · obtain ⟨pf, hpf⟩ := exists_verifyOBDDProof_of_unsat hφ
      refine ⟨encPair encCNF encRawProof (φ, pf), ?_⟩
      unfold obddProofSystemFun
      have hdec := (Decoder.pair decoderCNF decoderRawProof).decode_enc (φ, pf)
      have hsz := rawProofSize_le_enc_length φ pf
      dsimp only
      rw [hdec, hpf]
      simp only [Bool.true_and, decide_eq_true hsz, ↓reduceIte]

/-- **Soundness bridge**: every `obddProofSystem` proof `π` of `φ ≠ [[]]` yields an injective
variable ordering `σ : ℕ → ℕ` and an `IsOBDDRefutation σ φ ds` with `obddProofSize ds ≤ π.length`.
-/
theorem obddProofSystem_sound_to_isOBDDRefutation {φ : CNF ℕ} (hne : φ ≠ [[]])
    {π : List Bool} (hπ : obddProofSystem π = φ) :
    ∃ (σ : ℕ → ℕ) (ds : List (BranchingProgram ℕ Bool)),
      Function.Injective σ ∧ IsOBDDRefutation σ φ ds ∧ obddProofSize ds ≤ π.length := by
  change obddProofSystemFun π = φ at hπ
  unfold obddProofSystemFun at hπ
  dsimp only at hπ
  split_ifs at hπ with h
  · subst hπ
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, ds, href, hsz⟩ := verifyOBDDProof_sound h.1
    exact ⟨orderRank _, ds, orderRank_injective _, href, hsz ▸ h.2⟩
  · exact (hne hπ.symm).elim

/-! ### Part 2: Polynomial-Size `obddProofSystem` Proof from Resolution (Proposition 2 Bridge) -/

private theorem length_encList_le {α : Type} (e : α ↪ List Bool) {l : List α} {B : ℕ}
    (hB : ∀ x ∈ l, (e x).length ≤ B) :
    (encList e l).length ≤ l.length * (2 * B + 2) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have ha := hB a List.mem_cons_self
    have hr := ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem length_le_length_encList_local {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]; omega

private theorem bits_length_le (n : ℕ) : n.bits.length ≤ n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.2 Nat.lt_two_pow_self

private theorem isProof_vars_lt_local {φ : CNF ℕ} {M : ℕ}
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < M) {ls : List (Clause ℕ)} (hp : φ.IsProof ls) :
    ∀ c ∈ ls, ∀ l ∈ c, l.1 < M := by
  induction hp with
  | nil => intro _ hc; exact (List.not_mem_nil hc).elim
  | @mem rest c _ hc ih =>
    intro d hd l hl
    rcases List.mem_cons.1 hd with rfl | hd'
    · exact hvars d hc l hl
    · exact ih d hd' l hl
  | @resolvent rest c₁ c₂ v _ h₁ h₂ _ _ ih =>
    intro d hd l hl
    rcases List.mem_cons.1 hd with rfl | hd'
    · simp only [Clause.resolvent, List.mem_append, List.mem_filter] at hl
      rcases hl with ⟨hl1, _⟩ | ⟨hl2, _⟩
      · exact ih c₁ h₁ l hl1
      · exact ih c₂ h₂ l hl2
    · exact ih d hd' l hl

private theorem length_enc_verified_proof {φ : CNF ℕ} {M : ℕ} {steps : List (RawBP × RawRule)}
    {B : ℕ} (hB1 : 1 ≤ B) (hM : M ≤ B)
    (hsz : ∀ e ∈ steps, e.1.1.length ≤ B)
    (hver : verifyOBDDProof φ (List.range M, steps) = true) :
    (encPair encCNF encRawProof (φ, (List.range M, steps))).length ≤
      2 * (encCNF φ).length + 4 * M * (M + 2) +
        steps.length * (180 * B ^ 2 + 2 * (encCNF φ).length + 12 * steps.length + 120) + 16 := by
  rw [verifyOBDDProof_eq] at hver
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hver
  obtain ⟨⟨⟨_, _⟩, hsteps⟩, _⟩ := hver
  have hord_len : (encList encNat (List.range M)).length ≤ M * (2 * M + 2) := by
    have h1 := length_encList_le encNat (l := List.range M) (B := M) fun x hx => by
      have hx' : x < M := List.mem_range.1 hx
      rw [encNat_apply]
      exact (bits_length_le x).trans (by omega)
    simpa [List.length_range] using h1
  have hφ_len : φ.length ≤ (encCNF φ).length := length_le_length_encList_local _ φ
  have hstep_enc : ∀ e ∈ steps,
      (encPair encRawBP encRawRule e).length ≤
        90 * B ^ 2 + (encCNF φ).length + 6 * steps.length + 53 := by
    intro e he
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem he
    have hmem_zip : (steps[idx]'hidx_lt, idx) ∈ steps.zipIdx := by
      simp [List.mem_zipIdx_iff_getElem?, hidx_lt]
    have hok := hsteps _ hmem_zip
    rw [hidx_eq] at hok
    obtain ⟨hval, hrule⟩ := hok
    obtain ⟨hst_lt, hnd_info⟩ := rawBPValid_node_info hval
    have he_len : e.1.1.length ≤ B := hsz e he
    have hrawstep_le : ∀ st ∈ e.1.1, (encRawStep st).length ≤ 5 * B + 5 := by
      intro st hst
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hst
      have hj_inf := hnd_info j hj_lt
      rw [list_getD_eq_getElem _ _ hj_lt, hj_eq] at hj_inf
      cases st with
      | inl b =>
        have hblen : (encBool b).length = 1 := rfl
        simp only [encRawStep_eq, length_encSum, Sum.elim_inl, hblen]
        omega
      | inr t =>
        rcases t with ⟨r, lo, hi⟩
        simp only [List.length_range] at hj_inf
        rcases hj_inf with ⟨hr, hlo, hhi, _, _⟩
        simp only [encRawStep_eq, length_encSum, Sum.elim_inr, length_encPair,
          encUnary_apply, List.length_replicate]
        omega
    have hnodes_le : (encList encRawStep e.1.1).length ≤ 10 * B ^ 2 + 12 * B := by
      have h1 := length_encList_le encRawStep (l := e.1.1) (B := 5 * B + 5) hrawstep_le
      have h1' : e.1.1.length * (2 * (5 * B + 5) + 2) = e.1.1.length * (10 * B + 12) := by ring
      rw [h1'] at h1
      have h2 := h1.trans (Nat.mul_le_mul_right (10 * B + 12) he_len)
      have hmul : B * (10 * B + 12) = 10 * B ^ 2 + 12 * B := by ring
      rwa [hmul] at h2
    have hbp_le : (encRawBP e.1).length ≤ 45 * B ^ 2 + 1 := by
      simp only [encRawBP_eq, length_encPair, encUnary_apply, List.length_replicate]
      have hB_le : B ≤ B ^ 2 := by rw [sq]; exact Nat.le_mul_self B
      have hst_B : e.1.2 < B := lt_of_lt_of_le hst_lt he_len
      omega
    have hrule_le : (encRawRule e.2).length ≤ (encCNF φ).length + 6 * steps.length + 4 := by
      cases hrl : e.2 with
      | inl ci =>
        rw [hrl] at hrule
        simp only [Sum.elim_inl, Bool.and_eq_true, decide_eq_true_eq] at hrule
        simp only [encRawRule_eq, length_encSum, Sum.elim_inl, encUnary_apply,
          List.length_replicate]
        omega
      | inr r2 =>
        cases r2 with
        | inl jk =>
          rw [hrl] at hrule
          simp only [Sum.elim_inr, Sum.elim_inl, Bool.and_eq_true, decide_eq_true_eq] at hrule
          simp only [encRawRule_eq, length_encSum, Sum.elim_inr, Sum.elim_inl, length_encPair,
            encUnary_apply, List.length_replicate]
          omega
        | inr j =>
          rw [hrl] at hrule
          simp only [Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq] at hrule
          simp only [encRawRule_eq, length_encSum, Sum.elim_inr, encUnary_apply,
            List.length_replicate]
          omega
    rw [length_encPair]
    omega
  have hsteps_enc := length_encList_le (encPair encRawBP encRawRule) hstep_enc
  simp only [length_encPair, encRawProof_eq]
  have h1 : 2 * (M * (2 * M + 2)) = 4 * M * (M + 1) := by ring
  have h2 : 4 * M * (M + 1) ≤ 4 * M * (M + 2) := Nat.mul_le_mul_left (4 * M) (by omega)
  have h3 : 2 * (90 * B ^ 2 + (encCNF φ).length + 6 * steps.length + 53) + 2 =
      180 * B ^ 2 + 2 * (encCNF φ).length + 12 * steps.length + 108 := by omega
  rw [h3] at hsteps_enc
  have h4 : steps.length * (180 * B ^ 2 + 2 * (encCNF φ).length + 12 * steps.length + 108) ≤
      steps.length * (180 * B ^ 2 + 2 * (encCNF φ).length + 12 * steps.length + 120) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- **Resolution-to-`obddProofSystem` simulation (Proposition 2 bridge)**: if `φ` (on variables
`< M`) has a resolution refutation of size `s`, then `obddProofSystem` has a proof word `π` of `φ`
of bit-length at most `2 * (encCNF φ).length + 4 * M * (M + 2) + (2 * s + 1) * (180 * (M + 2) ^ 4 +
2 * (encCNF φ).length + 24 * s + 132) + 16`. -/
theorem obddProofSystem_of_resolution {φ : CNF ℕ} {M s : ℕ}
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < M)
    (href : RefutableInSize φ s) :
    ∃ π : List Bool, obddProofSystem π = φ ∧
      π.length ≤ 2 * (encCNF φ).length + 4 * M * (M + 2) +
        (2 * s + 1) * (180 * (M + 2) ^ 4 + 2 * (encCNF φ).length + 24 * s + 132) + 16 := by
  obtain ⟨ls, hp, hnil, hlen⟩ := href
  obtain ⟨ls', hp', hlen', hnt_pair, hsub⟩ := exists_nontaut_isProof hp
  have hnt : ∀ c ∈ ls', ¬ ClauseIsTaut c := fun c hc => (hnt_pair c hc).1
  have hnil' : [] ∈ ls' := by
    obtain ⟨c', hc', hsc⟩ := hsub [] hnil (by simp [clauseIsTaut_iff])
    have : c' = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => List.not_mem_nil (hsc l hl)
    exact this ▸ hc'
  have hvars_ls : ∀ c ∈ ls', ∀ l ∈ c, l.1 < M := isProof_vars_lt_local hvars hp'
  let order := List.range M
  have hnd : order.Nodup := List.nodup_range
  have hvars_in : ∀ c ∈ ls', ∀ l ∈ c, l.1 ∈ order := fun c hc l hl =>
    List.mem_range.2 (hvars_ls c hc l hl)
  have hsim : ∀ (ms : List (Clause ℕ)), φ.IsProof ms →
      (∀ c ∈ ms, ¬ ClauseIsTaut c) →
      (∀ c ∈ ms, ∀ l ∈ c, l.1 ∈ order) →
      ∃ steps : List (RawBP × RawRule),
        steps.length ≤ 2 * ms.length ∧
        (∀ e ∈ steps, e.1.1.length ≤ (M + 2) ^ 2) ∧
        (∀ e ∈ steps, rawBPValid order.length e.1 = true) ∧
        (∀ c ∈ ms, ∃ idx < steps.length,
          (steps.getD idx (rawConstBP false, .inl 0)).1.1.length ≤ M + 2 ∧
          ∀ α, (rawBPToBP order (steps.getD idx (rawConstBP false, .inl 0)).1).eval α =
            c.eval α) ∧
        steps.zipIdx.all (fun entry =>
          rawBPValid order.length entry.1.1 &&
          entry.1.2.elim
            (fun ci => decide (ci < φ.length) &&
              rawCheckAxiomClause order (φ.getD ci []) entry.1.1)
            (fun r2 => r2.elim
              (fun jk => decide (jk.1 < entry.2) && decide (jk.2 < entry.2) &&
                !(rawPairBad (fun a b => a != b) entry.1.1
                  (rawProdBP (steps.getD jk.1 (rawConstBP false, .inl 0)).1
                             (steps.getD jk.2 (rawConstBP false, .inl 0)).1)))
              (fun j => decide (j < entry.2) &&
                !(rawPairBad (fun a b => a && !b)
                  (steps.getD j (rawConstBP false, .inl 0)).1 entry.1.1)))) = true := by
    intro ms hpm
    induction hpm with
    | nil =>
      intro _ _
      exact ⟨[], by simp, fun _ h => (List.not_mem_nil h).elim,
        fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, by simp⟩
    | @mem rest c _ hc ih =>
      intro hntm hvm
      obtain ⟨steps, hslen, hssz, hsval, hscov, hsok⟩ :=
        ih (fun e he => hntm e (List.mem_cons_of_mem _ he))
          (fun e he => hvm e (List.mem_cons_of_mem _ he))
      obtain ⟨ci, hci_lt, hci_eq⟩ := List.getElem_of_mem hc
      let Dc := rawClauseOBDD order c
      have hDc_val : rawBPValid order.length Dc = true := rawBPValid_rawClauseOBDD order c
      have hDc_eval : ∀ α, (rawBPToBP order Dc).eval α = c.eval α :=
        eval_rawClauseOBDD (hvm c List.mem_cons_self)
      have hDc_len : Dc.1.length = M + 2 := by
        simpa [Dc, order] using length_rawClauseOBDD order c
      have hDc_sz : Dc.1.length ≤ (M + 2) ^ 2 := by rw [hDc_len, sq]; exact Nat.le_mul_self (M + 2)
      let steps' := steps ++ [(Dc, .inl ci)]
      have hget_old : ∀ i < steps.length,
          steps'.getD i (rawConstBP false, .inl 0) = steps.getD i (rawConstBP false, .inl 0) :=
        fun i hi => by simp [steps', List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      refine ⟨steps', by simp [steps']; omega, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.1 he with h1 | h2
        · exact hssz e h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hDc_sz
      · intro e he
        rcases List.mem_append.1 he with h1 | h2
        · exact hsval e h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hDc_val
      · intro e he
        rcases List.mem_cons.1 he with rfl | her
        · refine ⟨steps.length, by simp [steps'], ?_, fun α => ?_⟩
          · have hg : steps'.getD steps.length (rawConstBP false, .inl 0) = (Dc, .inl ci) := by
              simp [steps', List.getD_eq_getElem?_getD]
            rw [hg]; dsimp only; omega
          · have hg : steps'.getD steps.length (rawConstBP false, .inl 0) = (Dc, .inl ci) := by
              simp [steps', List.getD_eq_getElem?_getD]
            rw [hg]; exact hDc_eval α
        · obtain ⟨idx, hidx, hsz_idx, hev⟩ := hscov e her
          refine ⟨idx, by simp [steps']; omega, ?_, fun α => ?_⟩
          · rw [hget_old idx hidx]; exact hsz_idx
          · rw [hget_old idx hidx]; exact hev α
      · rw [List.all_eq_true]
        intro ⟨entry, idx⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        have hlen' : steps'.length = steps.length + 1 := by simp [steps']
        have hidx_lt : idx < steps.length + 1 := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hmem; cases hmem
        have hentry : steps'[idx]'(by omega) = entry := by
          rw [List.getElem?_eq_getElem (by omega)] at hmem; exact Option.some.inj hmem
        subst hentry
        by_cases hlt : idx < steps.length
        · have hmem_old : (steps[idx]'hlt, idx) ∈ steps.zipIdx := by
            simp [List.mem_zipIdx_iff_getElem?, hlt]
          have hok := (List.all_eq_true.1 hsok) _ hmem_old
          have heq_idx : steps'[idx]'(by omega) = steps[idx]'hlt := by
            simp [steps', List.getElem_append_left hlt]
          rw [heq_idx]
          cases hrl : (steps[idx]'hlt).2 with
          | inl ci' => simpa [hrl] using hok
          | inr r2 =>
            cases r2 with
            | inl jk =>
              simp only [hrl, Sum.elim_inr, Sum.elim_inl, Bool.and_eq_true, decide_eq_true_eq,
                Bool.not_eq_true'] at hok ⊢
              rw [hget_old jk.1 (by omega), hget_old jk.2 (by omega)]
              exact hok
            | inr j =>
              simp only [hrl, Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq,
                Bool.not_eq_true'] at hok ⊢
              rw [hget_old j (by omega)]
              exact hok
        · have heq : idx = steps.length := by omega
          subst heq
          have heq_e : steps'[steps.length]'(by omega) = (Dc, .inl ci) := by simp [steps']
          rw [heq_e]
          simp only [Sum.elim_inl, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hDc_val, hci_lt, ?_⟩
          rw [list_getD_eq_getElem _ _ hci_lt, hci_eq]
          exact rawCheckAxiomClause_of_eval hnd (hvm c List.mem_cons_self) hDc_val hDc_eval
    | @resolvent rest c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
      intro hntm hvm
      obtain ⟨steps, hslen, hssz, hsval, hscov, hsok⟩ :=
        ih (fun e he => hntm e (List.mem_cons_of_mem _ he))
          (fun e he => hvm e (List.mem_cons_of_mem _ he))
      obtain ⟨i₁, hi₁, hsz₁, hev₁⟩ := hscov c₁ h₁
      obtain ⟨i₂, hi₂, hsz₂, hev₂⟩ := hscov c₂ h₂
      let D₁ := (steps.getD i₁ (rawConstBP false, .inl 0)).1
      let D₂ := (steps.getD i₂ (rawConstBP false, .inl 0)).1
      have hD₁_val : rawBPValid order.length D₁ = true := by
        dsimp only [D₁]; rw [list_getD_eq_getElem _ _ hi₁]
        exact hsval _ (List.getElem_mem hi₁)
      have hD₂_val : rawBPValid order.length D₂ = true := by
        dsimp only [D₂]; rw [list_getD_eq_getElem _ _ hi₂]
        exact hsval _ (List.getElem_mem hi₂)
      let P := rawProdBP D₁ D₂
      have hP_val : rawBPValid order.length P = true := rawBPValid_rawProdBP hD₁_val hD₂_val
      have hP_sz : P.1.length ≤ (M + 2) ^ 2 := by
        simp only [P, rawProdBP_fst_length, sq]
        exact Nat.mul_le_mul hsz₁ hsz₂
      let cr := c₁.resolvent c₂ v
      let Dr := rawClauseOBDD order cr
      have hDr_val : rawBPValid order.length Dr = true := rawBPValid_rawClauseOBDD order cr
      have hDr_len : Dr.1.length = M + 2 := by
        simpa [Dr, order] using length_rawClauseOBDD order cr
      have hDr_sz : Dr.1.length ≤ (M + 2) ^ 2 := by rw [hDr_len, sq]; exact Nat.le_mul_self (M + 2)
      have hDr_eval : ∀ α, (rawBPToBP order Dr).eval α = cr.eval α :=
        eval_rawClauseOBDD (hvm cr List.mem_cons_self)
      have hres_imp : ∀ α, (rawBPToBP order P).eval α = true →
          (rawBPToBP order Dr).eval α = true := by
        intro α hPα
        rw [eval_rawProdBP hD₁_val hD₂_val, hev₁, hev₂, Bool.and_eq_true] at hPα
        rw [hDr_eval]
        exact Clause.eval_resolvent v hPα.1 hPα.2
      let steps' := steps ++ [(P, .inr (.inl (i₁, i₂))), (Dr, .inr (.inr steps.length))]
      have hget_old : ∀ i < steps.length,
          steps'.getD i (rawConstBP false, .inl 0) = steps.getD i (rawConstBP false, .inl 0) :=
        fun i hi => by simp [steps', List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      have hget_P : steps'.getD steps.length (rawConstBP false, .inl 0) =
          (P, .inr (.inl (i₁, i₂))) := by
        simp [steps', List.getD_eq_getElem?_getD]
      have hget_Dr : steps'.getD (steps.length + 1) (rawConstBP false, .inl 0) =
          (Dr, .inr (.inr steps.length)) := by
        simp [steps', List.getD_eq_getElem?_getD]
      refine ⟨steps', by simp [steps']; omega, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.1 he with h1' | h2'
        · exact hssz e h1'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2'
          rcases h2' with rfl | rfl
          · exact hP_sz
          · exact hDr_sz
      · intro e he
        rcases List.mem_append.1 he with h1' | h2'
        · exact hsval e h1'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2'
          rcases h2' with rfl | rfl
          · exact hP_val
          · exact hDr_val
      · intro e he
        rcases List.mem_cons.1 he with rfl | her
        · refine ⟨steps.length + 1, by simp [steps'], ?_, fun α => ?_⟩
          · rw [hget_Dr]; dsimp only; omega
          · rw [hget_Dr]; exact hDr_eval α
        · obtain ⟨idx, hidx, hsz_idx, hev⟩ := hscov e her
          refine ⟨idx, by simp [steps']; omega, ?_, fun α => ?_⟩
          · rw [hget_old idx hidx]; exact hsz_idx
          · rw [hget_old idx hidx]; exact hev α
      · rw [List.all_eq_true]
        intro ⟨entry, idx⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        have hlen' : steps'.length = steps.length + 2 := by simp [steps']
        have hidx_lt : idx < steps.length + 2 := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hmem; cases hmem
        have hentry : steps'[idx]'(by omega) = entry := by
          rw [List.getElem?_eq_getElem (by omega)] at hmem; exact Option.some.inj hmem
        subst hentry
        by_cases hlt : idx < steps.length
        · have hmem_old : (steps[idx]'hlt, idx) ∈ steps.zipIdx := by
            simp [List.mem_zipIdx_iff_getElem?, hlt]
          have hok := (List.all_eq_true.1 hsok) _ hmem_old
          have heq_idx : steps'[idx]'(by omega) = steps[idx]'hlt := by
            simp [steps', List.getElem_append_left hlt]
          rw [heq_idx]
          cases hrl : (steps[idx]'hlt).2 with
          | inl ci' => simpa [hrl] using hok
          | inr r2 =>
            cases r2 with
            | inl jk =>
              simp only [hrl, Sum.elim_inr, Sum.elim_inl, Bool.and_eq_true, decide_eq_true_eq,
                Bool.not_eq_true'] at hok ⊢
              rw [hget_old jk.1 (by omega), hget_old jk.2 (by omega)]
              exact hok
            | inr j =>
              simp only [hrl, Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq,
                Bool.not_eq_true'] at hok ⊢
              rw [hget_old j (by omega)]
              exact hok
        · by_cases heq1 : idx = steps.length
          · subst heq1
            have heq_e : steps'[steps.length]'(by omega) = (P, .inr (.inl (i₁, i₂))) := by
              simp [steps']
            rw [heq_e]
            simp only [Sum.elim_inr, Sum.elim_inl, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true']
            refine ⟨hP_val, ⟨hi₁, hi₂⟩, ?_⟩
            rw [hget_old i₁ hi₁, hget_old i₂ hi₂]
            cases h : rawPairBad (fun a b => a != b) P (rawProdBP D₁ D₂)
            · rfl
            · obtain ⟨α, hα⟩ := (rawPairBad_eq_true_iff hnd _ hP_val hP_val).1 h
              simp at hα
          · have heq2 : idx = steps.length + 1 := by omega
            subst heq2
            have heq_e : steps'[steps.length + 1]'(by omega) =
                (Dr, .inr (.inr steps.length)) := by
              simp [steps',
                List.getElem_append_right (show steps.length ≤ steps.length + 1 by omega)]
            rw [heq_e]
            simp only [Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
            refine ⟨hDr_val, by omega, ?_⟩
            rw [hget_P]
            cases h : rawPairBad (fun a b => a && !b) P Dr
            · rfl
            · obtain ⟨α, hα⟩ := (rawPairBad_eq_true_iff hnd _ hP_val hDr_val).1 h
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hα
              have ht := hres_imp α hα.1
              rw [hα.2] at ht; cases ht
  obtain ⟨steps, hslen, hssz, hsval, hscov, hsok⟩ := hsim ls' hp' hnt hvars_in
  obtain ⟨i_nil, hi_nil, _, hev_nil⟩ := hscov [] hnil'
  let stepsFinal := steps ++ [(rawConstBP false, .inr (.inr i_nil))]
  have hget_old : ∀ i < steps.length,
      stepsFinal.getD i (rawConstBP false, .inl 0) = steps.getD i (rawConstBP false, .inl 0) :=
    fun i hi => by simp [stepsFinal, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have hfinal_ver : verifyOBDDProof φ (order, stepsFinal) = true := by
    rw [verifyOBDDProof_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨⟨⟨(rawOrderDistinct_eq_true_iff order).2 hnd, by simp [stepsFinal]⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro ⟨entry, idx⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      have hlenf : stepsFinal.length = steps.length + 1 := by simp [stepsFinal]
      have hidx_lt : idx < steps.length + 1 := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hmem; cases hmem
      have hentry : stepsFinal[idx]'(by omega) = entry := by
        rw [List.getElem?_eq_getElem (by omega)] at hmem; exact Option.some.inj hmem
      subst hentry
      by_cases hlt : idx < steps.length
      · have hmem_old : (steps[idx]'hlt, idx) ∈ steps.zipIdx := by
          simp [List.mem_zipIdx_iff_getElem?, hlt]
        have hok := (List.all_eq_true.1 hsok) _ hmem_old
        have heq_idx : stepsFinal[idx]'(by omega) = steps[idx]'hlt := by
          simp [stepsFinal, List.getElem_append_left hlt]
        rw [heq_idx]
        cases hrl : (steps[idx]'hlt).2 with
        | inl ci' => simpa [hrl] using hok
        | inr r2 =>
          cases r2 with
          | inl jk =>
            simp only [hrl, Sum.elim_inr, Sum.elim_inl, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at hok ⊢
            rw [hget_old jk.1 (by omega), hget_old jk.2 (by omega)]
            exact hok
          | inr j =>
            simp only [hrl, Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at hok ⊢
            rw [hget_old j (by omega)]
            exact hok
      · have heq : idx = steps.length := by omega
        subst heq
        have heq_e : stepsFinal[steps.length]'(by omega) =
            (rawConstBP false, .inr (.inr i_nil)) := by simp [stepsFinal]
        rw [heq_e]
        simp only [Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        refine ⟨rawBPValid_rawConstBP _ _, hi_nil, ?_⟩
        rw [hget_old i_nil hi_nil]
        have hval_nil : rawBPValid order.length
            (steps.getD i_nil (rawConstBP false, .inl 0)).1 = true := by
          rw [list_getD_eq_getElem _ _ hi_nil]; exact hsval _ (List.getElem_mem hi_nil)
        cases h : rawPairBad (fun a b => a && !b)
            (steps.getD i_nil (rawConstBP false, .inl 0)).1 (rawConstBP false)
        · rfl
        · obtain ⟨α, hα⟩ := (rawPairBad_eq_true_iff hnd _ hval_nil (rawBPValid_rawConstBP _ _)).1 h
          rw [hev_nil α] at hα
          simp [Clause.eval] at hα
    · have hlast : (stepsFinal.getD (stepsFinal.length - 1) (rawConstBP false, .inl 0)).1 =
          rawConstBP false := by
        simp [stepsFinal, List.getD_eq_getElem?_getD]
      rw [hlast]
      cases h : rawPairBad (fun a _ => a) (rawConstBP false) (rawConstBP false)
      · rfl
      · obtain ⟨α, hα⟩ := (rawPairBad_eq_true_iff hnd _ (rawBPValid_rawConstBP _ _)
          (rawBPValid_rawConstBP _ _)).1 h
        rw [eval_rawConstBP] at hα; cases hα
  let π := encPair encCNF encRawProof (φ, (order, stepsFinal))
  refine ⟨π, ?_, ?_⟩
  · change obddProofSystemFun π = φ
    unfold obddProofSystemFun
    have hdec := (Decoder.pair decoderCNF decoderRawProof).decode_enc (φ, (order, stepsFinal))
    have hszp := rawProofSize_le_enc_length φ (order, stepsFinal)
    dsimp only [π]
    rw [hdec, hfinal_ver]
    simp only [Bool.true_and, decide_eq_true hszp, ↓reduceIte]
  · have hsz_f : ∀ e ∈ stepsFinal, e.1.1.length ≤ (M + 2) ^ 2 := by
      intro e he
      rcases List.mem_append.1 he with h1 | h2
      · exact hssz e h1
      · simp only [List.mem_singleton] at h2; subst h2
        simp only [rawConstBP_eq, List.length_singleton]
        have : 1 ≤ (M + 2) ^ 2 := by nlinarith
        exact this
    have hB1 : 1 ≤ (M + 2) ^ 2 := by nlinarith
    have hMB : M ≤ (M + 2) ^ 2 := by nlinarith
    have hlen_bound := length_enc_verified_proof hB1 hMB hsz_f hfinal_ver
    have hsf_len : stepsFinal.length ≤ 2 * s + 1 := by
      simp only [stepsFinal, List.length_append, List.length_singleton]
      omega
    have hpow : ((M + 2) ^ 2) ^ 2 = (M + 2) ^ 4 := by ring
    rw [hpow] at hlen_bound
    have hmul_le :
        stepsFinal.length *
            (180 * (M + 2) ^ 4 + 2 * (encCNF φ).length + 12 * stepsFinal.length + 120) ≤
          (2 * s + 1) *
            (180 * (M + 2) ^ 4 + 2 * (encCNF φ).length + 24 * s + 132) :=
      Nat.mul_le_mul hsf_len (by omega)
    exact hlen_bound.trans (by omega)

/-- **Automatability of a proof system**: `P` is automatable if there exist a Turing machine
description `d` and a polynomial `p` such that for every proved instance `a` and every proof `π₀`
of `a` (`P π₀ = a`), running `d` on `enc a` for `p.eval ((enc a).length + π₀.length)` steps halts
and produces a valid proof `π` of `a` (`P π = a`). -/
@[expose] def ProofSystem.Automatable {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (P : ProofSystem enc L) : Prop :=
  ∃ (d : Turing.MultiTapeTM.Universal.Desc) (p : Polynomial ℕ),
    ∀ (a : α) (π₀ : List Bool), P π₀ = a →
      ∃ π : List Bool,
        Turing.MultiTapeTM.Universal.runWord d (enc a)
          (p.eval ((enc a).length + π₀.length)) = some π ∧
        P π = a

end Papers.lipics_mfcs_2022_59

end
