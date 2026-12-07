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

public import Papers.arxiv_2203_09361.PDDLComplexity
public import Papers.arxiv_2203_09361.PDDLFOUpper
public import Papers.arxiv_2203_09361.PDDLFO
import Mathlib.Tactic.Linarith

/-!
# ExpTime-Completeness of Polynomial-Step and 1-Step Full FO-Rule PDDL Planning (Theorem 3)

This module proves **Theorem 3** of Borgwardt et al. (`arXiv:2203.09361`, Section 4) directly for
full FO-body derived-predicate PDDL (`PDDLFOTask`, Definition 2, `preliminaries.tex:169-192`):
- `polyStepPDDLFO_hard_EXP`: for every step-bound function `p : ℕ → ℕ`, `polyStepPDDLFOPlan p` is
  `EXP`-hard under polynomial-time many-one reductions.
- `polyStepPDDLFO_exptime_complete`: `PolyTimeComplete @EXP encPDDLFOTask (polyStepPDDLFOPlan p)`
  for every polynomial-time computable unary step bound `p`.
- `oneStepPDDLFO_exptime_complete`: `PolyTimeComplete @EXP encPDDLFOTask oneStepPDDLFOPlan`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM Cslib.Complexity

private theorem tmBasePreds_def (B : ℕ) :
    tmBasePreds B =
      [pTMBit, pInSym B 0, pInSym B 1, pInSym B 2, pInNext B 0, pInNext B 1, pInNext B 2] :=
  rfl

private theorem tmDerPreds_def (tbl : TMTable) (B : ℕ) :
    tmDerPreds tbl B =
      [pAccept, pSucc B, pNeq B, pInHead B] ++
        ((List.range tbl.kT).map fun i => pWHead B i) ++
        ((List.range tbl.kT).flatMap fun i => (List.range 3).map fun s => pWTape B tbl.kT i s) ++
        ((List.range (tbl.numStates + 1)).flatMap fun q =>
          (List.range 3).map fun out => pState B tbl.kT q out) :=
  rfl

private theorem mkTMPDDLTask_har_hbody {kT numStates : ℕ} {State : Type*}
    (tm : MultiTapeTM kT Bool State) (eS : State ≃ Fin numStates) (B : ℕ) (hB : 1 ≤ B)
    (w : List Bool) :
    let tbl := compileTM tm eS
    (∀ r ∈ (mkTMPDDLTask tbl B w).domain.rules, r.head.args.length = r.head.pred.arity) ∧
    (∀ r ∈ (mkTMPDDLTask tbl B w).domain.rules, ∀ l ∈ r.body,
      l.atom.pred ∈ (mkTMPDDLTask tbl B w).domain.basePreds ++
        (mkTMPDDLTask tbl B w).domain.derPreds) := by
  intro tbl
  have hrows := (compileTM_rows_ok tm eS).2
  have hrow_extra : ∀ row ∈ tbl.rows,
      row.q < tbl.numStates ∧ row.out < 3 ∧ row.inSym < 3 ∧ row.inMove < 3 ∧
      ∀ i < tbl.kT, row.wReads.getD i 0 < 3 :=
    compileTM_row_bounds tm eS
  have hbit : pTMBit ∈ (mkTMPDDLTask tbl B w).domain.basePreds ++
      (mkTMPDDLTask tbl B w).domain.derPreds :=
    List.mem_append_left _ (by simp [mkTMPDDLTask_def, tmBasePreds_def])
  have hinSym : ∀ s < 3, pInSym B s ∈ (mkTMPDDLTask tbl B w).domain.basePreds ++
      (mkTMPDDLTask tbl B w).domain.derPreds := by
    intro s hs
    apply List.mem_append_left
    interval_cases s <;> simp [mkTMPDDLTask_def, tmBasePreds_def]
  have hinNext : ∀ d < 3, pInNext B d ∈ (mkTMPDDLTask tbl B w).domain.basePreds ++
      (mkTMPDDLTask tbl B w).domain.derPreds := by
    intro d hd
    apply List.mem_append_left
    interval_cases d <;> simp [mkTMPDDLTask_def, tmBasePreds_def]
  have hsucc : pSucc B ∈ (mkTMPDDLTask tbl B w).domain.basePreds ++
      (mkTMPDDLTask tbl B w).domain.derPreds :=
    List.mem_append_right _ (by simp [mkTMPDDLTask_def, tmDerPreds_def])
  have hneq : pNeq B ∈ (mkTMPDDLTask tbl B w).domain.basePreds ++
      (mkTMPDDLTask tbl B w).domain.derPreds :=
    List.mem_append_right _ (by simp [mkTMPDDLTask_def, tmDerPreds_def])
  have hinH : pInHead B ∈ (mkTMPDDLTask tbl B w).domain.basePreds ++
      (mkTMPDDLTask tbl B w).domain.derPreds :=
    List.mem_append_right _ (by simp [mkTMPDDLTask_def, tmDerPreds_def])
  have hwHead : ∀ i < tbl.kT, pWHead B i ∈ (mkTMPDDLTask tbl B w).domain.basePreds ++
      (mkTMPDDLTask tbl B w).domain.derPreds := by
    intro i hi
    apply List.mem_append_right
    simp only [mkTMPDDLTask_def, tmDerPreds_def, List.mem_append, List.mem_map, List.mem_range]
    left; left; right; exact ⟨i, hi, rfl⟩
  have hwTape : ∀ i < tbl.kT, ∀ s < 3,
      pWTape B tbl.kT i s ∈ (mkTMPDDLTask tbl B w).domain.basePreds ++
        (mkTMPDDLTask tbl B w).domain.derPreds := by
    intro i hi s hs
    apply List.mem_append_right
    simp only [mkTMPDDLTask_def, tmDerPreds_def, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    left; right; exact ⟨i, hi, s, hs, rfl⟩
  have hstate : ∀ q ≤ tbl.numStates, ∀ out < 3,
      pState B tbl.kT q out ∈ (mkTMPDDLTask tbl B w).domain.basePreds ++
        (mkTMPDDLTask tbl B w).domain.derPreds := by
    intro q hq out hout
    apply List.mem_append_right
    simp only [mkTMPDDLTask_def, tmDerPreds_def, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    right; exact ⟨q, Nat.lt_succ_of_le hq, out, hout, rfl⟩
  constructor
  · intro r hr
    simp only [mkTMPDDLTask_def, mkTMRules_def, List.mem_append, List.mem_singleton] at hr
    rcases hr with (((((h1 | h2) | h3) | h4) | h5) | rfl)
    · rcases List.mem_map.mp h1 with ⟨j, hj, rfl⟩
      have hjB := List.mem_range.mp hj
      simp [pSucc_def]; omega
    · rcases List.mem_flatMap.mp h2 with ⟨j, _, h2'⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2'
      rcases h2' with rfl | rfl <;> (simp [pNeq_def]; omega)
    · simp only [mkInitRules_def, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_range] at h3
      rcases h3 with rfl | rfl | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
      · simp [pState_def]
      · simp [pInHead_def]; omega
      · simp [pWHead_def]; omega
      · simp [pWTape_def, varVec_def]; omega
    · rcases List.mem_flatMap.mp h4 with ⟨row, _, hr'⟩
      simp only [mkRowRules_def, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_range] at hr'
      rcases hr' with rfl | rfl | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
      · simp [pState_def, varVec_def]
      · simp [pInHead_def, varVec_def]; omega
      · simp only [pWHead_def, varVec_def, List.length_append, List.length_map, List.length_range]
        split_ifs <;> simp <;> omega
      · simp [pWTape_def, varVec_def]; omega
    · rcases List.mem_flatMap.mp h5 with ⟨i, _, h5'⟩
      rcases List.mem_map.mp h5' with ⟨s, _, rfl⟩
      simp [pWTape_def, varVec_def]; omega
    · simp [mkAcceptRule_def, pAccept_def]
  · intro r hr l hl
    simp only [mkTMPDDLTask_def, mkTMRules_def, List.mem_append, List.mem_singleton] at hr
    rcases hr with (((((h1 | h2) | h3) | h4) | h5) | rfl)
    · rcases List.mem_map.mp h1 with ⟨j, _, rfl⟩
      rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; exact hbit
    · rcases List.mem_flatMap.mp h2 with ⟨j, _, h2'⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2'
      rcases h2' with rfl | rfl <;> (rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; exact hbit)
    · simp only [mkInitRules_def, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_range] at h3
      rcases h3 with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · cases hl
      · cases hl
      · cases hl
      · rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; exact hbit
    · rcases List.mem_flatMap.mp h4 with ⟨row, hrow, hr'⟩
      have hre := hrow_extra row hrow
      have hbodyMem : ∀ l' ∈ mkRowBody tbl.kT B row,
          l'.atom.pred ∈ (mkTMPDDLTask tbl B w).domain.basePreds ++
            (mkTMPDDLTask tbl B w).domain.derPreds := by
        intro l' hl'
        simp only [mkRowBody_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at hl'
        rcases hl' with (rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, hwi⟩
        · exact hsucc
        · exact hstate row.q (Nat.le_of_lt hre.1) row.out hre.2.1
        · exact hinH
        · exact hinSym row.inSym hre.2.2.1
        · exact hinNext row.inMove hre.2.2.2.1
        · split_ifs at hwi <;>
            (simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hwi;
             rcases hwi with (rfl | rfl) | rfl)
          · exact hwHead i hi
          · exact hwTape i hi _ (hre.2.2.2.2 i hi)
          · exact hsucc
          · exact hwHead i hi
          · exact hwTape i hi _ (hre.2.2.2.2 i hi)
          · exact hsucc
          · exact hwHead i hi
          · exact hwTape i hi _ (hre.2.2.2.2 i hi)
      simp only [mkRowRules_def, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_range] at hr'
      rcases hr' with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hbodyMem l hl
    · rcases List.mem_flatMap.mp h5 with ⟨i, hi, h5'⟩
      rcases List.mem_map.mp h5' with ⟨s, hs, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact hsucc
      · exact hwHead i (List.mem_range.mp hi)
      · exact hneq
      · exact hwTape i (List.mem_range.mp hi) s (List.mem_range.mp hs)
    · simp only [mkAcceptRule_def, List.mem_singleton] at hl; subst hl
      exact hstate tbl.numStates le_rfl 1 (by decide)

/-- **Theorem 3 (Full FO-Rule Hardness)** (`preliminaries.tex:190`, `no-compilation.tex:15`):
For every step-bound function `p : ℕ → ℕ`, the `p`-step full FO-rule PDDL planning problem
`polyStepPDDLFOPlan p` is `EXP`-hard under polynomial-time many-one reductions. -/
theorem polyStepPDDLFO_hard_EXP (p : ℕ → ℕ) :
    PolyTimeHard @EXP encPDDLFOTask (polyStepPDDLFOPlan p) := by
  intro α encA A hA
  obtain ⟨kExp, hk⟩ := mem_EXP_iff.mp hA
  obtain ⟨c₁, c₂, s, kT, State, hFin, tm, hdec⟩ := hk
  have : Finite State := hFin
  obtain ⟨numStates, ⟨eS⟩⟩ := Finite.exists_equiv_fin State
  let tbl := compileTM tm eS
  let C : ℕ := c₁ + c₂ + 6
  let fBase : α → PDDLTask := fun a =>
    let w := encA a
    mkTMPDDLTask tbl (w.length ^ kExp + w.length + C) w
  let f : α → PDDLFOTask := fun a => datalogTaskToFOTask (fBase a)
  refine ⟨f, ?_, ?_⟩
  · have henc : ComputableInPolyTime (fun a : α => encA a) encA encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact (poly_datalogTaskToFOTask.comp
      ((poly_mkTMPDDLTask tbl kExp C).comp henc)).of_enc_eq fun _ => rfl
  · intro a
    set w := encA a
    set B := w.length ^ kExp + w.length + C
    have hwfBase : (fBase a).WellFormed :=
      mkTMPDDLTask_wellFormed tbl B w (compileTM_rows_ok tm eS).1 (compileTM_rows_ok tm eS).2
    have hB2 : 2 ≤ B := by dsimp only [B, C]; omega
    have harBody := mkTMPDDLTask_har_hbody tm eS B (by omega) w
    have hwf : (f a).WellFormed :=
      datalogTaskToFOTask_wellFormed (fBase a) hwfBase harBody.1 harBody.2
    have hcomp := hdec a
    set T_bound := c₁ * 2 ^ w.length ^ kExp + c₂
    have hhaltT : (tm.runFrom (tm.initCfg w) T_bound).Halted :=
      hcomp.2.1 (MultiTapeNTM.ComputationPath.ofDeterministic tm w T_bound) le_rfl
    have houtT : (tm.runFrom (tm.initCfg w) T_bound).output =
        [MultiTapeTM.indicator A a] := by
      obtain ⟨u, hu, hou⟩ := hcomp.1
      have heq : tm.runFrom (tm.initCfg w) u = tm.runFrom (tm.initCfg w) T_bound := by
        rcases le_total u T_bound with hle | hle
        · exact (MultiTapeTM.runFrom_eq_of_halt tm _ hle hu).symm
        · exact MultiTapeTM.runFrom_eq_of_halt tm _ hle hhaltT
      rw [← heq, hou]; rfl
    have hTlt : T_bound < 2 ^ (B - 2) := by
      have h1 : c₁ ≤ 2 ^ c₁ := Nat.lt_two_pow_self.le
      have h2 : c₁ * 2 ^ w.length ^ kExp ≤ 2 ^ (c₁ + w.length ^ kExp) := by
        rw [pow_add]; exact Nat.mul_le_mul_right _ h1
      have h3 : c₂ ≤ 2 ^ c₂ := Nat.lt_two_pow_self.le
      have h4 : 2 ^ (c₁ + w.length ^ kExp) + 2 ^ c₂ ≤
          2 ^ (w.length ^ kExp + c₁ + c₂ + 1) := by
        have ha : 2 ^ (c₁ + w.length ^ kExp) ≤ 2 ^ (w.length ^ kExp + c₁ + c₂) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have hb : 2 ^ c₂ ≤ 2 ^ (w.length ^ kExp + c₁ + c₂) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ]; omega
      have hltB : w.length ^ kExp + c₁ + c₂ + 1 < B - 2 := by dsimp only [B, C]; omega
      have := Nat.pow_lt_pow_right (a := 2) (by norm_num) hltB
      omega
    have hnlt : w.length + 1 < 2 ^ B := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) (by dsimp only [B, C]; omega))
    have hiff := mkTMPDDLTask_plan_iff tm eS w B T_bound hB2 hTlt hnlt hhaltT
    have hplan0 : (f a ∈ polyStepPDDLFOPlan p) ↔ (fBase a).IsPlan [] := by
      rw [polyStepPDDLFOPlan_def]
      simp only [Set.mem_ofPred_eq, hwf, true_and]
      refine ⟨fun ⟨π, hπ, _⟩ => ?_, fun h0 => ?_⟩
      · have hbaseπ := (datalogTaskToFOTask_isPlan_iff (fBase a) hwfBase π).mp hπ
        cases π with
        | nil => exact hbaseπ
        | cons g _ =>
          rcases hbaseπ with ⟨_, ⟨happG, _⟩, _⟩
          simp [PDDLTask.Applicable_def, fBase, mkTMPDDLTask_def] at happG
      · exact ⟨[], (datalogTaskToFOTask_isPlan_iff (fBase a) hwfBase []).mpr h0, Nat.zero_le _⟩
    rw [hplan0, hiff, houtT]; simp only [List.cons.injEq, and_true, MultiTapeTM.indicator]
    by_cases haA : a ∈ A <;> simp [haA]

/-- **Theorem 3 (Full FO-Rule PDDL)** (`preliminaries.tex:190`, `no-compilation.tex:15`):
For every polynomial-time computable unary step bound `p : ℕ → ℕ`, the polynomial-step full
FO-rule PDDL planning problem `polyStepPDDLFOPlan p` is `EXP`-complete. -/
theorem polyStepPDDLFO_exptime_complete (p : ℕ → ℕ)
    (hpComp : ComputableInPolyTime p encUnary encUnary) :
    PolyTimeComplete @EXP encPDDLFOTask (polyStepPDDLFOPlan p) :=
  ⟨polyStepPDDLFO_mem_EXP hpComp, polyStepPDDLFO_hard_EXP p⟩

/-- **Theorem 3 (Full FO-Rule 1-Step Specialization)** (`preliminaries.tex:190`,
`no-compilation.tex:15`): The 1-step full FO-rule PDDL planning problem `oneStepPDDLFOPlan` is
`EXP`-complete. -/
theorem oneStepPDDLFO_exptime_complete :
    PolyTimeComplete @EXP encPDDLFOTask oneStepPDDLFOPlan :=
  ⟨constStepPDDLFO_mem_EXP 1, polyStepPDDLFO_hard_EXP (fun _ => 1)⟩

end Papers.arxiv_2203_09361
