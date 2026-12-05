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

public import Papers.arxiv_2208_12543.XSLPMachineBlockGenSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `ComputableInSpace` Certificates for `guidedEntry`, `relE`, `relF`, and Claim `cl:generate-block`

Continuation of `XSLPMachineBlockGenSpace.lean` providing `ComputableInSpace` certificates for
`guidedEntry`, `existBranchCheck`, `relE`, `relF`, and Claim `cl:generate-block`
(`cl_generate_block`, `arXiv:2208.12543` lines 598–604).
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

private def encGuided6 : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))

private def encGuidedState : GuidedState ↪ List Bool :=
  encPair encGuided6 (encPair encGuided6 (encPair encBool encBool))

private theorem computableInSpace_guidedStep {k : ℕ} {State α : Type} [Fintype State]
    {encIn : α ↪ List Bool} {inp : α → List Bool} {Bs S B Ncfg L j nU0 d0 r : α → ℕ}
    (M : AROSM k State)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs)
    (hN : ComputableInSpace Ncfg encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs)
    (hj : ComputableInSpace j encIn encNat Bs)
    (hnU0 : ComputableInSpace nU0 encIn encNat Bs)
    (hd0 : ComputableInSpace d0 encIn encNat Bs)
    (hr : ComputableInSpace r encIn encNat Bs)
    (hSle : ∃ c, ∀ x, S x ≤ c * (Bs x + 1))
    (hBle : ∃ c, ∀ x, B x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace
      (fun p : GuidedState × α =>
        guidedStep M (inp p.2) (S p.2) (B p.2) (Ncfg p.2) (L p.2) (j p.2) (nU0 p.2) (d0 p.2)
          (r p.2) p.1)
      (encPair encGuidedState encIn) encGuidedState
      (fun p => (encGuidedState p.1).length + Bs p.2) := by
  obtain ⟨c_s, hc_s⟩ := hSle
  obtain ⟨c_b, hc_b⟩ := hBle
  let T (p : GuidedState × α) : ℕ := (encGuidedState p.1).length + Bs p.2
  let T4 (p : GuidedState × α) : ℕ := 4 * (T p + 1)
  have hlogT : ∀ p, Nat.log2 (encPair encGuidedState encIn p).length ≤ T4 p := fun p => by
    have h1 : (encPair encGuidedState encIn p).length =
        2 * (encGuidedState p.1).length + 1 + (encIn p.2).length := by simp
    have h2 := bg_log2_pair_len_le (encGuidedState p.1).length (encIn p.2).length
    have h3 := hlog p.2; dsimp only [T4, T]; rw [h1]; omega
  have hs : ComputableInSpace Prod.fst (encPair encGuidedState encIn) encGuidedState T4 :=
    (computableInSpace_lift_fst (encR := encGuidedState) hlog).weaken
      (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
  have hS' : ComputableInSpace (fun p : GuidedState × α => S p.2) (encPair encGuidedState encIn)
      encNat T4 :=
    (computableInSpace_lift_snd (encR := encGuidedState) hS hlog).weaken
      (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
  have hB' : ComputableInSpace (fun p : GuidedState × α => B p.2) (encPair encGuidedState encIn)
      encNat T4 :=
    (computableInSpace_lift_snd (encR := encGuidedState) hB hlog).weaken
      (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
  have hN' : ComputableInSpace (fun p : GuidedState × α => Ncfg p.2) (encPair encGuidedState encIn)
      encNat T4 :=
    (computableInSpace_lift_snd (encR := encGuidedState) hN hlog).weaken
      (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
  have hL' : ComputableInSpace (fun p : GuidedState × α => L p.2) (encPair encGuidedState encIn)
      encNat T4 :=
    (computableInSpace_lift_snd (encR := encGuidedState) hL hlog).weaken
      (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
  have hj' : ComputableInSpace (fun p : GuidedState × α => j p.2) (encPair encGuidedState encIn)
      encNat T4 :=
    (computableInSpace_lift_snd (encR := encGuidedState) hj hlog).weaken
      (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
  have hnU0' : ComputableInSpace (fun p : GuidedState × α => nU0 p.2) (encPair encGuidedState encIn)
      encNat T4 :=
    (computableInSpace_lift_snd (encR := encGuidedState) hnU0 hlog).weaken
      (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
  have hd0' : ComputableInSpace (fun p : GuidedState × α => d0 p.2) (encPair encGuidedState encIn)
      encNat T4 :=
    (computableInSpace_lift_snd (encR := encGuidedState) hd0 hlog).weaken
      (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
  have hr' : ComputableInSpace (fun p : GuidedState × α => r p.2) (encPair encGuidedState encIn)
      encNat T4 :=
    (computableInSpace_lift_snd (encR := encGuidedState) hr hlog).weaken
      (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
  have hcur := fst' hs; have hsnap := fst' (snd' hs)
  have hdone := fst' (snd' (snd' hs)); have hok := snd' (snd' (snd' hs))
  have hcfg := fst' hcur; have hdet := fst' (snd' hcur); have hu := fst' (snd' (snd' hcur))
  have htp := fst' (snd' (snd' (snd' hcur)))
  have halt := fst' (snd' (snd' (snd' (snd' hcur))))
  have hpol := snd' (snd' (snd' (snd' (snd' hcur))))
  have hsp := fst' (snd' hsnap)
  have hstop := bg_boolOr (bg_boolNot hok) hdone
  have hkd := computableInSpace_compactStateKind M hcfg
  have hkd02 := bg_boolOr (budget_natIsZero hkd) (budget_natEq hkd (budget_const 2))
  have hkd1 := budget_natEq hkd (budget_const 1)
  have hinp' : ComputableInLogSpace (fun p : GuidedState × α => inp p.2)
      (encPair encGuidedState encIn) encBits :=
    hinp.comp (ComputableInLogSpace.snd encGuidedState encIn)
  have hinp_len' : ∀ p, (inp p.2).length ≤ (encPair encGuidedState encIn p).length := fun p => by
    have := hinp_len p.2; simp only [length_encPair]; omega
  have hfail := budget_prod hcur (budget_prod hsnap
    (budget_prod (budget_const (encB := encBool) false) (budget_const (encB := encBool) false)))
  have hdone_res := budget_prod hcur (budget_prod hsnap
    (budget_prod (budget_const (encB := encBool) true) (budget_const (encB := encBool) true)))
  have hjL := budget_natMul hj' hL'
  have hjm1L := budget_natMul (budget_natPred hj') hL'
  have hcs_det := computableInSpace_compactStep M hinp' hinp_len' hS' hcfg
    (budget_const (encB := encBool) false)
    ⟨c_s, fun p => by have := hc_s p.2; dsimp only [T4, T]; nlinarith⟩ hlogT
  have hdet_p := bg_optionGetD (0, 0) hcs_det
  have hcfg_d := fst' hdet_p; have hpc_d := snd' hdet_p
  have htp_d := budget_natAdd htp (budget_ite (budget_natIsZero hpc_d)
    (budget_const 0) (budget_const 1))
  have hsp_d := budget_ite (bg_boolAnd (bg_natNe hpc_d (budget_const 0))
    (budget_natLt hjm1L htp_d)) (computableInSpace_pushAppend hsp hpc_d) hsp
  have hsnap_d := budget_ite (bg_natLe htp_d hjL)
    (budget_prod hcfg_d (budget_prod hsp_d (budget_prod (budget_natAdd hnU0' hu)
      (budget_prod (budget_natAdd hd0' htp_d) (budget_prod halt hpol)))))
    hsnap
  have hdet_res := budget_ite (budget_natLt (budget_natSucc hdet) hN')
    (bg_optionMatch (0, 0) hcs_det hfail
      (budget_prod (budget_prod hcfg_d (budget_prod (budget_natSucc hdet) (budget_prod hu
        (budget_prod htp_d (budget_prod halt hpol)))))
        (budget_prod hsnap_d (budget_prod (budget_const (encB := encBool) false)
          (budget_const (encB := encBool) true)))))
    hfail
  have hexp := budget_natSub (budget_natPred hB') hu
  have hpow := computableInSpace_two_pow_of_le hexp
    ⟨c_b, fun p => by
      have := Nat.sub_le (B p.2 - 1) p.1.1.2.2.1
      have := Nat.sub_le (B p.2) 1
      have := hc_b p.2; dsimp only [T4, T]; nlinarith⟩ hlogT
  have hbit : ComputableInSpace
      (fun p : GuidedState × α => ((r p.2 / 2 ^ (B p.2 - 1 - p.1.1.2.2.1)) % 2) == 1)
      (encPair encGuidedState encIn) encBool T4 :=
    (budget_natEq (budget_natMod (budget_natDiv hr' hpow) (budget_const 2))
      (budget_const 1)).of_enc_eq fun _ => rfl
  have hcs_u := computableInSpace_compactStep M hinp' hinp_len' hS' hcfg hbit
    ⟨c_s, fun p => by have := hc_s p.2; dsimp only [T4, T]; nlinarith⟩ hlogT
  have hu_p := bg_optionGetD (0, 0) hcs_u
  have hcfg_u := fst' hu_p; have hpc_u := snd' hu_p
  have htp_u := budget_natAdd htp (budget_ite (budget_natIsZero hpc_u)
    (budget_const 0) (budget_const 1))
  have hu' := budget_natSucc hu
  have halt' := budget_natAdd halt (budget_ite (budget_natEq hpol (budget_const 2))
    (budget_const 0) (budget_const 1))
  have hsp_u := budget_ite (bg_boolAnd (bg_natNe hpc_u (budget_const 0))
    (budget_natLt hjm1L htp_u)) (computableInSpace_pushAppend hsp hpc_u) hsp
  have hsnap_u := budget_ite (bg_natLe htp_u hjL)
    (budget_prod hcfg_u (budget_prod hsp_u (budget_prod (budget_natAdd hnU0' hu')
      (budget_prod (budget_natAdd hd0' htp_u) (budget_prod halt' (budget_const 2))))))
    hsnap
  have huniv_res := budget_ite (budget_natLt hu hB')
    (bg_optionMatch (0, 0) hcs_u hfail
      (budget_prod (budget_prod hcfg_u (budget_prod (budget_const 0) (budget_prod hu'
        (budget_prod htp_u (budget_prod halt' (budget_const 2))))))
        (budget_prod hsnap_u (budget_prod (budget_const (encB := encBool) false)
          (budget_const (encB := encBool) true)))))
    hfail
  have hall := budget_ite hstop hs
    (budget_ite hkd02 hdone_res (budget_ite hkd1 hdet_res huniv_res))
  exact (hall.of_enc_eq fun p => congrArg encGuidedState (by
    dsimp only [guidedStep_eq]
    by_cases h1 : (!p.1.2.2.2 || p.1.2.2.1) = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      by_cases h2 : compactStateKind M p.1.1.1 = 0 ∨ compactStateKind M p.1.1.1 = 2
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : compactStateKind M p.1.1.1 = 1
        · simp only [h3, ↓reduceIte]
          by_cases h4 : p.1.1.2.1 + 1 < Ncfg p.2
          · simp only [h4, ↓reduceIte]
            cases compactStep M (inp p.2) (S p.2) p.1.1.1 false <;>
              simp [Bool.and_eq_true, decide_eq_true_eq]
          · simp [h4]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : p.1.1.2.2.1 < B p.2
          · simp only [h4, ↓reduceIte]
            cases compactStep M (inp p.2) (S p.2) p.1.1.1 _ <;>
              simp [Bool.and_eq_true, decide_eq_true_eq]
          · simp [h4])).weaken (.of_le_linear 4 4 fun p => by dsimp only [T4, T]; omega)

private theorem guidedStep_iter_bounds {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (inp : List Bool) (S B Ncfg L j r : ℕ) (q : DomTuple) :
    ∀ m, let init : GuidedState :=
        ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
         ((q.cfg, (1, (q.nU, (q.stackLen, (q.alt, q.pol))))), (false, true)))
      let s := (guidedStep M inp S B Ncfg L j q.nU q.stackLen r)^[m] init
      let M_cfg := max q.cfg (cfgCount (Fintype.card State) k inp.length S)
      s.1.1 ≤ M_cfg ∧ s.1.2.1 ≤ Ncfg ∧ s.1.2.2.1 ≤ B ∧ s.1.2.2.2.1 ≤ m ∧
      s.1.2.2.2.2.1 ≤ q.alt + s.1.2.2.1 ∧ s.1.2.2.2.2.2 ≤ max q.pol 2 ∧
      s.2.1.1 ≤ M_cfg ∧
      s.2.1.2.1 < 2 ^ (min (s.1.2.2.2.1 - (j - 1) * L) L + 1) ∧
      s.2.1.2.2.1 ≤ q.nU + B ∧ s.2.1.2.2.2.1 ≤ q.stackLen + m ∧
      s.2.1.2.2.2.2.1 ≤ q.alt + B ∧ s.2.1.2.2.2.2.2 ≤ max q.pol 2 := by
  intro m; induction m with
  | zero =>
    refine ⟨le_max_left _ _, Nat.zero_le _, Nat.zero_le _, le_rfl, by simp,
      le_max_left _ _, le_max_left _ _, ?_, by simp, by simp, by simp, le_max_left _ _⟩
    have : 1 < 2 ^ 1 := by norm_num
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  | succ m ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    set init : GuidedState :=
      ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
       ((q.cfg, (1, (q.nU, (q.stackLen, (q.alt, q.pol))))), (false, true)))
    set s := (guidedStep M inp S B Ncfg L j q.nU q.stackLen r)^[m] init
    set M_cfg := max q.cfg (cfgCount (Fintype.card State) k inp.length S)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := ih
    have hpush_upd : ∀ pc, let tp' := s.1.2.2.2.1 + if pc = 0 then 0 else 1
        (if tp' ≤ j * L then
          if pc ≠ 0 ∧ (j - 1) * L < tp' then pushAppend s.2.1.2.1 pc else s.2.1.2.1
         else s.2.1.2.1) < 2 ^ (min (tp' - (j - 1) * L) L + 1) := by
      intro pc tp'
      by_cases hle : tp' ≤ j * L
      · simp only [hle, ↓reduceIte]
        by_cases hpc : pc ≠ 0 ∧ (j - 1) * L < tp'
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hpc)]
          have htp_eq : tp' = s.1.2.2.2.1 + 1 := by simp [tp', hpc.1]
          have hmul : j * L ≤ (j - 1) * L + L := by
            by_cases hj0 : j = 0
            · simp [hj0]
            · have hjeq : j = (j - 1) + 1 := by omega
              conv_lhs => rw [hjeq]
              rw [Nat.add_mul, one_mul]
          have hltL : s.1.2.2.2.1 - (j - 1) * L < L := by omega
          have hmin1 : min (s.1.2.2.2.1 - (j - 1) * L) L = s.1.2.2.2.1 - (j - 1) * L :=
            Nat.min_eq_left (le_of_lt hltL)
          have hmin2 : min (tp' - (j - 1) * L) L = (s.1.2.2.2.1 - (j - 1) * L) + 1 := by
            rw [show tp' - (j - 1) * L = (s.1.2.2.2.1 - (j - 1) * L) + 1 by omega]
            exact Nat.min_eq_left (by omega)
          rw [hmin1] at h8; rw [hmin2]
          have hpa : pushAppend s.2.1.2.1 pc ≤ 2 * s.2.1.2.1 + 1 := by
            simp only [pushAppend_eq]; split_ifs <;> omega
          rw [pow_succ]
          generalize 2 ^ (s.1.2.2.2.1 - (j - 1) * L + 1) = P at h8 ⊢; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hpc)]
          exact lt_of_lt_of_le h8 (Nat.pow_le_pow_right (by norm_num) (by omega))
      · simp only [hle, ↓reduceIte]
        exact lt_of_lt_of_le h8 (Nat.pow_le_pow_right (by norm_num) (by omega))
    dsimp only [guidedStep_eq]
    by_cases hs1 : (!s.2.2.2 || s.2.2.1) = true
    · simp only [hs1, ↓reduceIte]
      exact ⟨h1, h2, h3, by omega, h5, h6, h7, h8, h9, by omega, h11, h12⟩
    · simp only [hs1, Bool.false_eq_true, ↓reduceIte]
      by_cases hs2 : compactStateKind M s.1.1 = 0 ∨ compactStateKind M s.1.1 = 2
      · simp only [hs2, ↓reduceIte]
        exact ⟨h1, h2, h3, by omega, h5, h6, h7, h8, h9, by omega, h11, h12⟩
      · simp only [hs2, ↓reduceIte]
        by_cases hs3 : compactStateKind M s.1.1 = 1
        · simp only [hs3, ↓reduceIte]
          by_cases hs4 : s.1.2.1 + 1 < Ncfg
          · simp only [hs4, ↓reduceIte]
            cases hcs : compactStep M inp S s.1.1 false with
            | none =>
              dsimp only
              exact ⟨h1, h2, h3, by omega, h5, h6, h7, h8, h9, by omega, h11, h12⟩
            | some p =>
              dsimp only
              have hlt := (compactStep_fst_lt M inp S s.1.1 false hcs).1
              have hle_c : p.1 ≤ M_cfg := (le_of_lt hlt).trans (le_max_right _ _)
              have hpu := hpush_upd p.2
              have htp_le : s.1.2.2.2.1 + (if p.2 = 0 then 0 else 1) ≤ m + 1 := by
                split_ifs <;> omega
              by_cases hsnap : s.1.2.2.2.1 + (if p.2 = 0 then 0 else 1) ≤ j * L
              · simp only [hsnap, ↓reduceIte] at hpu ⊢
                exact ⟨hle_c, by omega, h3, htp_le, h5, h6, hle_c, hpu, by omega, by omega,
                  by omega, h6⟩
              · simp only [hsnap, ↓reduceIte] at hpu ⊢
                exact ⟨hle_c, by omega, h3, htp_le, h5, h6, h7, hpu, h9, by omega, h11, h12⟩
          · simp only [hs4, ↓reduceIte]
            exact ⟨h1, h2, h3, by omega, h5, h6, h7, h8, h9, by omega, h11, h12⟩
        · simp only [hs3, ↓reduceIte]
          by_cases hs4 : s.1.2.2.1 < B
          · simp only [hs4, ↓reduceIte]
            cases hcs : compactStep M inp S s.1.1 _ with
            | none =>
              dsimp only
              exact ⟨h1, h2, h3, by omega, h5, h6, h7, h8, h9, by omega, h11, h12⟩
            | some p =>
              dsimp only
              have hlt := (compactStep_fst_lt M inp S s.1.1 _ hcs).1
              have hle_c : p.1 ≤ M_cfg := (le_of_lt hlt).trans (le_max_right _ _)
              have hpu := hpush_upd p.2
              have htp_le : s.1.2.2.2.1 + (if p.2 = 0 then 0 else 1) ≤ m + 1 := by
                split_ifs <;> omega
              have halt_le : s.1.2.2.2.2.1 + (if s.1.2.2.2.2.2 = 2 then 0 else 1) ≤
                  q.alt + (s.1.2.2.1 + 1) := by
                split_ifs <;> omega
              by_cases hsnap : s.1.2.2.2.1 + (if p.2 = 0 then 0 else 1) ≤ j * L
              · simp only [hsnap, ↓reduceIte] at hpu ⊢
                exact ⟨hle_c, Nat.zero_le _, by omega, htp_le, halt_le, le_max_right _ _,
                  hle_c, hpu, by omega, by omega, by omega, le_max_right _ _⟩
              · simp only [hsnap, ↓reduceIte] at hpu ⊢
                exact ⟨hle_c, Nat.zero_le _, by omega, htp_le, halt_le, le_max_right _ _,
                  h7, hpu, h9, by omega, h11, h12⟩
          · simp only [hs4, ↓reduceIte]
            exact ⟨h1, h2, h3, by omega, h5, h6, h7, h8, h9, by omega, h11, h12⟩

private theorem encGuidedState_len_le (g : GuidedState)
    {P a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℕ}
    (h1 : (encNat g.1.1).length ≤ a1 * P) (h2 : (encNat g.1.2.1).length ≤ a2 * P)
    (h3 : (encNat g.1.2.2.1).length ≤ a3 * P) (h4 : (encNat g.1.2.2.2.1).length ≤ a4 * P)
    (h5 : (encNat g.1.2.2.2.2.1).length ≤ a5 * P) (h6 : (encNat g.1.2.2.2.2.2).length ≤ a6 * P)
    (h7 : (encNat g.2.1.1).length ≤ b1 * P) (h8 : (encNat g.2.1.2.1).length ≤ b2 * P)
    (h9 : (encNat g.2.1.2.2.1).length ≤ b3 * P) (h10 : (encNat g.2.1.2.2.2.1).length ≤ b4 * P)
    (h11 : (encNat g.2.1.2.2.2.2.1).length ≤ b5 * P)
    (h12 : (encNat g.2.1.2.2.2.2.2).length ≤ b6 * P) (hP : 1 ≤ P) :
    (encGuidedState g).length ≤
      (4 * (a1 + a2 + a3 + a4 + a5 + a6) + 4 * (b1 + b2 + b3 + b4 + b5 + b6) + 49) * P := by
  have he6 : ∀ (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (x1 x2 x3 x4 x5 x6 : ℕ),
      (encNat t.1).length ≤ x1 * P → (encNat t.2.1).length ≤ x2 * P →
      (encNat t.2.2.1).length ≤ x3 * P → (encNat t.2.2.2.1).length ≤ x4 * P →
      (encNat t.2.2.2.2.1).length ≤ x5 * P → (encNat t.2.2.2.2.2).length ≤ x6 * P →
      (encGuided6 t).length ≤ (2 * (x1 + x2 + x3 + x4 + x5 + x6) + 10) * P := by
    intro t x1 x2 x3 x4 x5 x6 hx1 hx2 hx3 hx4 hx5 hx6
    dsimp only [encGuided6]
    simp only [length_encPair]
    have hmul : (2 * (x1 + x2 + x3 + x4 + x5 + x6) + 10) * P =
        2 * (x1 * P) + 2 * (x2 * P) + 2 * (x3 * P) + 2 * (x4 * P) +
        2 * (x5 * P) + 2 * (x6 * P) + 10 * P := by ring
    omega
  have hg1 := he6 g.1 a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6
  have hg2 := he6 g.2.1 b1 b2 b3 b4 b5 b6 h7 h8 h9 h10 h11 h12
  dsimp only [encGuidedState]
  simp only [length_encPair, bg_encBool_len]
  have hmul : (4 * (a1 + a2 + a3 + a4 + a5 + a6) + 4 * (b1 + b2 + b3 + b4 + b5 + b6) + 49) * P =
      2 * ((2 * (a1 + a2 + a3 + a4 + a5 + a6) + 10) * P) +
      2 * ((2 * (b1 + b2 + b3 + b4 + b5 + b6) + 10) * P) + 9 * P := by ring
  omega

private noncomputable def guidedIter {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (inp : List Bool) (S B Ncfg L j r : ℕ) (q : DomTuple) : GuidedState :=
  (guidedStep M inp S B Ncfg L j q.nU q.stackLen r)^[(B + 1) * Ncfg]
    ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
     ((q.cfg, (1, (q.nU, (q.stackLen, (q.alt, q.pol))))), (false, true)))

private theorem guidedIter_encLen_bound {g : GuidedState}
    {q : DomTuple} {cfgMax Ncfg B L j m Bs : ℕ}
    {c_qcfg c_cfg c_N c_B c_b c_L c_qnU c_qstk c_qalt c_qpol : ℕ}
    (hm : m ≤ (B + 1) * Ncfg)
    (h1 : g.1.1 ≤ max q.cfg cfgMax) (h2 : g.1.2.1 ≤ Ncfg) (h3 : g.1.2.2.1 ≤ B)
    (h4 : g.1.2.2.2.1 ≤ m) (h5 : g.1.2.2.2.2.1 ≤ q.alt + g.1.2.2.1)
    (h6 : g.1.2.2.2.2.2 ≤ max q.pol 2)
    (h7 : g.2.1.1 ≤ max q.cfg cfgMax)
    (h8 : g.2.1.2.1 < 2 ^ (min (g.1.2.2.2.1 - (j - 1) * L) L + 1))
    (h9 : g.2.1.2.2.1 ≤ q.nU + B) (h10 : g.2.1.2.2.2.1 ≤ q.stackLen + m)
    (h11 : g.2.1.2.2.2.2.1 ≤ q.alt + B) (h12 : g.2.1.2.2.2.2.2 ≤ max q.pol 2)
    (hlen_cfg : (encNat cfgMax).length ≤ c_cfg * (Bs + 1))
    (hlen_qcfg : (encNat q.cfg).length ≤ c_qcfg * (Bs + 1))
    (hlen_N : (encNat Ncfg).length ≤ c_N * (Bs + 1))
    (hlen_B : (encNat B).length ≤ c_B * (Bs + 1))
    (hc_L : L ≤ c_L * (Bs + 1))
    (hlen_qnU : (encNat q.nU).length ≤ c_qnU * (Bs + 1))
    (hlen_qstk : (encNat q.stackLen).length ≤ c_qstk * (Bs + 1))
    (hlen_qalt : (encNat q.alt).length ≤ c_qalt * (Bs + 1))
    (hlen_qpol : (encNat q.pol).length ≤ c_qpol * (Bs + 1)) :
    (encGuidedState g).length ≤
      1000 * (c_qcfg + c_cfg + c_N + c_B + c_b + c_L + c_qnU + c_qstk + c_qalt + c_qpol + 10) *
        (Bs + 1) := by
  have hM : (encNat (max q.cfg cfgMax)).length ≤ (c_qcfg + c_cfg) * (Bs + 1) := by
    rcases le_total q.cfg cfgMax with hle | hle
    · rw [max_eq_right hle]
      exact hlen_cfg.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · rw [max_eq_left hle]
      exact hlen_qcfg.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hBN : (encNat ((B + 1) * Ncfg)).length ≤ (c_B + c_N + 2) * (Bs + 1) := by
    have h1' := bg_encNat_mul_len_le (B + 1) Ncfg
    have h2' := bg_encNat_add_len_le B 1
    have h3' : (encNat 1).length = 1 := by decide
    have hBs : 1 ≤ Bs + 1 := Nat.succ_pos _
    calc (encNat ((B + 1) * Ncfg)).length
        ≤ (encNat (B + 1)).length + (encNat Ncfg).length := h1'
      _ ≤ ((encNat B).length + 1 + 1) + (encNat Ncfg).length := by omega
      _ ≤ (c_B * (Bs + 1) + 2 * (Bs + 1)) + c_N * (Bs + 1) := by omega
      _ = (c_B + c_N + 2) * (Bs + 1) := by ring
  have hpol_mx : (encNat (max q.pol 2)).length ≤ (c_qpol + 2) * (Bs + 1) := by
    have h2l : (encNat 2).length = 2 := by decide
    rcases le_total q.pol 2 with hle | hle
    · rw [max_eq_right hle, h2l]
      calc 2 ≤ 2 * (Bs + 1) := by omega
        _ ≤ (c_qpol + 2) * (Bs + 1) := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    · rw [max_eq_left hle]
      exact hlen_qpol.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hl_c1 : (encNat g.1.1).length ≤ (c_qcfg + c_cfg) * (Bs + 1) :=
    (bg_encNat_len_mono h1).trans hM
  have hl_c2 : (encNat g.1.2.1).length ≤ c_N * (Bs + 1) :=
    (bg_encNat_len_mono h2).trans hlen_N
  have hl_c3 : (encNat g.1.2.2.1).length ≤ c_B * (Bs + 1) :=
    (bg_encNat_len_mono h3).trans hlen_B
  have hl_c4 : (encNat g.1.2.2.2.1).length ≤ (c_B + c_N + 2) * (Bs + 1) :=
    (bg_encNat_len_mono (h4.trans hm)).trans hBN
  have hl_c5 : (encNat g.1.2.2.2.2.1).length ≤ (c_qalt + c_B + 1) * (Bs + 1) := by
    have h1' := (bg_encNat_len_mono (h5.trans (Nat.add_le_add_left h3 _))).trans
      (bg_encNat_add_len_le q.alt B)
    calc (encNat g.1.2.2.2.2.1).length
        ≤ (encNat q.alt).length + (encNat B).length + 1 := h1'
      _ ≤ c_qalt * (Bs + 1) + c_B * (Bs + 1) + (Bs + 1) :=
          Nat.add_le_add (Nat.add_le_add hlen_qalt hlen_B) (Nat.succ_pos _)
      _ = (c_qalt + c_B + 1) * (Bs + 1) := by ring
  have hl_c6 : (encNat g.1.2.2.2.2.2).length ≤ (c_qpol + 2) * (Bs + 1) :=
    (bg_encNat_len_mono h6).trans hpol_mx
  have hl_s1 : (encNat g.2.1.1).length ≤ (c_qcfg + c_cfg) * (Bs + 1) :=
    (bg_encNat_len_mono h7).trans hM
  have hl_s2 : (encNat g.2.1.2.1).length ≤ (c_L + 1) * (Bs + 1) := by
    have hlt2 : g.2.1.2.1 < 2 ^ (L + 1) :=
      lt_of_lt_of_le h8 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h1' := bg_encNat_len_le_of_lt_two_pow hlt2
    calc (encNat g.2.1.2.1).length ≤ L + 1 := h1'
      _ ≤ c_L * (Bs + 1) + (Bs + 1) := Nat.add_le_add hc_L (Nat.succ_pos _)
      _ = (c_L + 1) * (Bs + 1) := by ring
  have hl_s3 : (encNat g.2.1.2.2.1).length ≤ (c_qnU + c_B + 1) * (Bs + 1) := by
    have h1' := (bg_encNat_len_mono h9).trans (bg_encNat_add_len_le q.nU B)
    calc (encNat g.2.1.2.2.1).length
        ≤ (encNat q.nU).length + (encNat B).length + 1 := h1'
      _ ≤ c_qnU * (Bs + 1) + c_B * (Bs + 1) + (Bs + 1) :=
          Nat.add_le_add (Nat.add_le_add hlen_qnU hlen_B) (Nat.succ_pos _)
      _ = (c_qnU + c_B + 1) * (Bs + 1) := by ring
  have hl_s4 : (encNat g.2.1.2.2.2.1).length ≤ (c_qstk + c_B + c_N + 3) * (Bs + 1) := by
    have h1' := (bg_encNat_len_mono (h10.trans (Nat.add_le_add_left hm _))).trans
      (bg_encNat_add_len_le q.stackLen ((B + 1) * Ncfg))
    calc (encNat g.2.1.2.2.2.1).length
        ≤ (encNat q.stackLen).length + (encNat ((B + 1) * Ncfg)).length + 1 := h1'
      _ ≤ c_qstk * (Bs + 1) + (c_B + c_N + 2) * (Bs + 1) + (Bs + 1) :=
          Nat.add_le_add (Nat.add_le_add hlen_qstk hBN) (Nat.succ_pos _)
      _ = (c_qstk + c_B + c_N + 3) * (Bs + 1) := by ring
  have hl_s5 : (encNat g.2.1.2.2.2.2.1).length ≤ (c_qalt + c_B + 1) * (Bs + 1) := by
    have h1' := (bg_encNat_len_mono h11).trans (bg_encNat_add_len_le q.alt B)
    calc (encNat g.2.1.2.2.2.2.1).length
        ≤ (encNat q.alt).length + (encNat B).length + 1 := h1'
      _ ≤ c_qalt * (Bs + 1) + c_B * (Bs + 1) + (Bs + 1) :=
          Nat.add_le_add (Nat.add_le_add hlen_qalt hlen_B) (Nat.succ_pos _)
      _ = (c_qalt + c_B + 1) * (Bs + 1) := by ring
  have hl_s6 : (encNat g.2.1.2.2.2.2.2).length ≤ (c_qpol + 2) * (Bs + 1) :=
    (bg_encNat_len_mono h12).trans hpol_mx
  have hlen_g := encGuidedState_len_le g hl_c1 hl_c2 hl_c3 hl_c4 hl_c5 hl_c6
    hl_s1 hl_s2 hl_s3 hl_s4 hl_s5 hl_s6 (Nat.succ_pos _)
  exact hlen_g.trans (Nat.mul_le_mul_right _ (by omega))

private theorem computableInSpace_guidedIter {k : ℕ} {State α : Type} [Fintype State]
    {encIn : α ↪ List Bool} {inp : α → List Bool} {Bs S B Ncfg L j r : α → ℕ}
    {q : α → DomTuple}
    (M : AROSM k State)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs)
    (hN : ComputableInSpace Ncfg encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs)
    (hq : ComputableInSpace q encIn encDomTuple Bs)
    (hj : ComputableInSpace j encIn encNat Bs)
    (hr : ComputableInSpace r encIn encNat Bs)
    (hSle : ∃ c, ∀ x, S x ≤ c * (Bs x + 1))
    (hBle : ∃ c, ∀ x, B x ≤ c * (Bs x + 1))
    (hLle : ∃ c, ∀ x, L x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace
      (fun x => guidedIter M (inp x) (S x) (B x) (Ncfg x) (L x) (j x) (r x) (q x))
      encIn encGuidedState Bs := by
  obtain ⟨c_s, hc_s⟩ := hSle
  obtain ⟨c_b, hc_b⟩ := hBle
  obtain ⟨c_L, hc_L⟩ := hLle
  have ⟨_, c_N, _, hlen_N⟩ := hN
  have ⟨_, c_B, _, hlen_B⟩ := hB
  obtain ⟨_, c_qcfg, _, hlen_qcfg⟩ := budget_domCfg hq
  obtain ⟨_, c_qnU, _, hlen_qnU⟩ := budget_domNU hq
  obtain ⟨_, c_qstk, _, hlen_qstk⟩ := budget_domStackLen hq
  obtain ⟨_, c_qalt, _, hlen_qalt⟩ := budget_domAlt hq
  obtain ⟨_, c_qpol, _, hlen_qpol⟩ := budget_domPol hq
  let init : α → GuidedState := fun x =>
    (((q x).cfg, (0, (0, (0, ((q x).alt, (q x).pol))))),
     (((q x).cfg, (1, ((q x).nU, ((q x).stackLen, ((q x).alt, (q x).pol))))), (false, true)))
  let step : GuidedState × α → GuidedState := fun p =>
    guidedStep M (inp p.2) (S p.2) (B p.2) (Ncfg p.2) (L p.2) (j p.2)
      (q p.2).nU (q p.2).stackLen (r p.2) p.1
  have hinit1 : ComputableInSpace
      (fun x => ((q x).cfg, (0, (0, (0, ((q x).alt, (q x).pol)))))) encIn encGuided6 Bs :=
    budget_prod (budget_domCfg hq) (budget_prod (budget_const 0) (budget_prod (budget_const 0)
      (budget_prod (budget_const 0) (budget_prod (budget_domAlt hq) (budget_domPol hq)))))
  have hinit2 : ComputableInSpace
      (fun x => ((q x).cfg, (1, ((q x).nU, ((q x).stackLen, ((q x).alt, (q x).pol))))))
      encIn encGuided6 Bs :=
    budget_prod (budget_domCfg hq) (budget_prod (budget_const 1)
      (budget_prod (budget_domNU hq) (budget_prod (budget_domStackLen hq)
        (budget_prod (budget_domAlt hq) (budget_domPol hq)))))
  have hinit3 : ComputableInSpace (fun _ : α => (false, true)) encIn (encPair encBool encBool) Bs :=
    budget_prod (budget_const (encB := encBool) false) (budget_const (encB := encBool) true)
  have hinit : ComputableInSpace init encIn encGuidedState Bs :=
    budget_prod hinit1 (budget_prod hinit2 hinit3)
  have hsteps : ComputableInSpace (fun x => (B x + 1) * Ncfg x) encIn encNat Bs :=
    budget_natMul (budget_natSucc hB) hN
  have hstep : ComputableInSpace step (encPair encGuidedState encIn) encGuidedState
      (fun p => (encGuidedState p.1).length + Bs p.2) :=
    computableInSpace_guidedStep (nU0 := fun x => (q x).nU) (d0 := fun x => (q x).stackLen)
      M hinp hinp_len hS hB hN hL hj (budget_domNU hq)
      (budget_domStackLen hq) hr ⟨c_s, hc_s⟩ ⟨c_b, hc_b⟩ hlog
  have hcfg_len : ∃ c_cfg, ∀ x,
      (encNat (cfgCount (Fintype.card State) k (inp x).length (S x))).length ≤
        c_cfg * (Bs x + 1) := by
    obtain ⟨_, c_cfg, _, hlen_cfg⟩ :=
      computableInSpace_cfgCount (Fintype.card State) k hinp hinp_len hS ⟨c_s, hc_s⟩ hlog
    exact ⟨c_cfg, hlen_cfg⟩
  obtain ⟨c_cfg, hlen_cfg⟩ := hcfg_len
  have hiter_bd : ∃ c, ∀ x m, m ≤ (B x + 1) * Ncfg x →
      (encGuidedState ((fun r' => step (r', x))^[m] (init x))).length ≤ c * (Bs x + 1) := by
    refine ⟨1000 * (c_qcfg + c_cfg + c_N + c_B + c_b + c_L + c_qnU + c_qstk + c_qalt + c_qpol + 10),
      fun x m hm => ?_⟩
    have hfun : (fun r' => step (r', x)) =
        guidedStep M (inp x) (S x) (B x) (Ncfg x) (L x) (j x) (q x).nU (q x).stackLen (r x) :=
      funext fun _ => rfl
    have hstep_eq : (fun r' => step (r', x))^[m] (init x) =
        (guidedStep M (inp x) (S x) (B x) (Ncfg x) (L x) (j x) (q x).nU (q x).stackLen
          (r x))^[m]
          (((q x).cfg, (0, (0, (0, ((q x).alt, (q x).pol))))),
           (((q x).cfg, (1, ((q x).nU, ((q x).stackLen, ((q x).alt, (q x).pol))))),
            (false, true))) :=
      congrArg (fun f : GuidedState → GuidedState => f^[m] (init x)) hfun
    rw [hstep_eq]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      guidedStep_iter_bounds M (inp x) (S x) (B x) (Ncfg x) (L x) (j x) (r x) (q x) m
    exact guidedIter_encLen_bound (j := j x) (c_b := c_b) hm h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      h11 h12 (hlen_cfg x) (hlen_qcfg x) (hlen_N x) (hlen_B x) (hc_L x)
      (hlen_qnU x) (hlen_qstk x) (hlen_qalt x) (hlen_qpol x)
  have hiter0 := computableInSpace_iterate_with hsteps hinit hstep hiter_bd hlog
  exact hiter0.of_enc_eq fun x => congrArg encGuidedState (by
    have hfun : (fun r' => step (r', x)) =
        guidedStep M (inp x) (S x) (B x) (Ncfg x) (L x) (j x) (q x).nU (q x).stackLen (r x) :=
      funext fun _ => rfl
    exact congrArg (fun f : GuidedState → GuidedState => f^[(B x + 1) * Ncfg x] (init x)) hfun)

/-- `guidedEntry` is computable in space `Bs`. -/
public theorem computableInSpace_guidedEntry {k : ℕ} {State α : Type} [Fintype State]
    {encIn : α ↪ List Bool} {inp : α → List Bool} {Bs S B Ncfg L A Alt idx j : α → ℕ}
    {q : α → DomTuple}
    (M : AROSM k State)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs)
    (hN : ComputableInSpace Ncfg encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs)
    (hA : ComputableInSpace A encIn encNat Bs)
    (hAlt : ComputableInSpace Alt encIn encNat Bs)
    (hq : ComputableInSpace q encIn encDomTuple Bs)
    (hidx : ComputableInSpace idx encIn encNat Bs)
    (hj : ComputableInSpace j encIn encNat Bs)
    (hSle : ∃ c, ∀ x, S x ≤ c * (Bs x + 1))
    (hBle : ∃ c, ∀ x, B x ≤ c * (Bs x + 1))
    (hLle : ∃ c, ∀ x, L x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace
      (fun x => guidedEntry M (inp x) (S x) (B x) (Ncfg x) (L x) (A x) (Alt x)
        (q x) (idx x) (j x))
      encIn (encOption encDomTuple) Bs := by
  have hith := computableInSpace_univBlockIthBranch M hinp hinp_len hS hB hN
    (budget_domCfg hq) hidx hSle hBle hlog
  have hr : ComputableInSpace (fun x => (univBlockIthBranch M (inp x) (S x) (B x) (Ncfg x)
      (q x).cfg (idx x)).getD 0) encIn encNat Bs := bg_optionGetD 0 hith
  have hiter := computableInSpace_guidedIter M hinp hinp_len hS hB hN hL hq hj hr
    hSle hBle hLle hlog
  have hcur := fst' hiter; have hsnap := fst' (snd' hiter)
  have hdone := fst' (snd' (snd' hiter)); have hok := snd' (snd' (snd' hiter))
  have hcond := bg_boolAnd (bg_boolAnd (bg_boolAnd (bg_boolAnd hok hdone)
    (bg_natLe (budget_natAdd (budget_domNU hq) (fst' (snd' (snd' hcur)))) hB))
    (bg_natLe (budget_natAdd (budget_domStackLen hq) (fst' (snd' (snd' (snd' hcur))))) hA))
    (bg_natLe (fst' (snd' (snd' (snd' (snd' hcur))))) hAlt)
  have hdom := budget_mkDomTuple (fst' hsnap) (fst' (snd' hsnap)) (budget_domNE hq)
    (fst' (snd' (snd' hsnap))) (fst' (snd' (snd' (snd' hsnap))))
    (fst' (snd' (snd' (snd' (snd' hsnap))))) (snd' (snd' (snd' (snd' (snd' hsnap)))))
  have hbody := budget_ite hcond (budget_optionSome hdom) (budget_const none)
  exact (bg_optionMatch 0 hith (budget_const none) hbody).of_enc_eq fun x =>
    congrArg (encOption encDomTuple) (by
      simp only [guidedEntry_eq]
      cases h : univBlockIthBranch M (inp x) (S x) (B x) (Ncfg x) (q x).cfg (idx x) with
      | none => rfl
      | some r0 =>
        simp only [Option.getD_some, Option.isSome_some, ↓reduceIte]
        rfl)

/-- `existBranchCheck` is computable in space `Bs`. -/
public theorem computableInSpace_existBranchCheck {k : ℕ} {State α : Type} [Fintype State]
    {encIn : α ↪ List Bool} {inp : α → List Bool} {Bs S Ncfg L a r : α → ℕ}
    {q q' : α → DomTuple}
    (M : AROSM k State)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hN : ComputableInSpace Ncfg encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs)
    (hq : ComputableInSpace q encIn encDomTuple Bs)
    (hq' : ComputableInSpace q' encIn encDomTuple Bs)
    (ha : ComputableInSpace a encIn encNat Bs)
    (hr : ComputableInSpace r encIn encNat Bs)
    (hSle : ∃ c, ∀ x, S x ≤ c * (Bs x + 1))
    (hLle : ∃ c, ∀ x, L x ≤ c * (Bs x + 1))
    (hale : ∃ c, ∀ x, a x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace
      (fun x => existBranchCheck M (inp x) (S x) (Ncfg x) (L x) (q x) (q' x) (a x) (r x))
      encIn encBool Bs := by
  obtain ⟨c_s, hc_s⟩ := hSle
  obtain ⟨c_L, hc_L⟩ := hLle
  obtain ⟨c_a, hc_a⟩ := hale
  have ⟨_, c_N, _, hlen_N⟩ := hN
  have ⟨_, c_A, _, hlen_A⟩ := ha
  obtain ⟨_, c_qcfg, _, hlen_qcfg⟩ := budget_domCfg hq
  obtain ⟨_, c_qalt, _, hlen_qalt⟩ := budget_domAlt hq
  obtain ⟨_, c_qpol, _, hlen_qpol⟩ := budget_domPol hq
  let encE := encPair encNat (encPair encNat (encPair encNat (encPair encNat
    (encPair encNat (encPair encNat (encPair encBool encBool))))))
  let init : α → ExistBranchState := fun x =>
    ((q x).cfg, (1, (0, ((q x).alt, ((q x).pol, (0, (false, true)))))))
  let step : ExistBranchState × α → ExistBranchState := fun p =>
    existBranchStep M (inp p.2) (S p.2) (Ncfg p.2) (L p.2) (q' p.2) (a p.2) (r p.2) p.1
  have hinit : ComputableInSpace init encIn encE Bs :=
    budget_prod (budget_domCfg hq) (budget_prod (budget_const 1) (budget_prod (budget_const 0)
      (budget_prod (budget_domAlt hq) (budget_prod (budget_domPol hq) (budget_prod (budget_const 0)
        (budget_prod (budget_const (encB := encBool) false)
          (budget_const (encB := encBool) true)))))))
  have hsteps : ComputableInSpace (fun x => (a x + 1) * Ncfg x + 1) encIn encNat Bs :=
    budget_natSucc (budget_natMul (budget_natSucc ha) hN)
  have hstep : ComputableInSpace step (encPair encE encIn) encE
      (fun p => (encE p.1).length + Bs p.2) := by
    let T (p : ExistBranchState × α) : ℕ := (encE p.1).length + Bs p.2
    let T4 (p : ExistBranchState × α) : ℕ := 4 * (T p + 1)
    have hlogT : ∀ p, Nat.log2 (encPair encE encIn p).length ≤ T4 p := fun p => by
      have h1 : (encPair encE encIn p).length = 2 * (encE p.1).length + 1 + (encIn p.2).length := by
        simp
      have h2 := bg_log2_pair_len_le (encE p.1).length (encIn p.2).length
      have h3 := hlog p.2; dsimp only [T4, T]; rw [h1]; omega
    have hs : ComputableInSpace Prod.fst (encPair encE encIn) encE T4 :=
      (computableInSpace_lift_fst (encR := encE) hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hS' : ComputableInSpace (fun p : ExistBranchState × α => S p.2) (encPair encE encIn)
        encNat T4 :=
      (computableInSpace_lift_snd (encR := encE) hS hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hN' : ComputableInSpace (fun p : ExistBranchState × α => Ncfg p.2) (encPair encE encIn)
        encNat T4 :=
      (computableInSpace_lift_snd (encR := encE) hN hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hL' : ComputableInSpace (fun p : ExistBranchState × α => L p.2) (encPair encE encIn)
        encNat T4 :=
      (computableInSpace_lift_snd (encR := encE) hL hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hq'' : ComputableInSpace (fun p : ExistBranchState × α => q' p.2) (encPair encE encIn)
        encDomTuple T4 :=
      (computableInSpace_lift_snd (encR := encE) hq' hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have ha' : ComputableInSpace (fun p : ExistBranchState × α => a p.2) (encPair encE encIn)
        encNat T4 :=
      (computableInSpace_lift_snd (encR := encE) ha hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hr' : ComputableInSpace (fun p : ExistBranchState × α => r p.2) (encPair encE encIn)
        encNat T4 :=
      (computableInSpace_lift_snd (encR := encE) hr hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hcfg := fst' hs; have hpush := fst' (snd' hs); have heCnt := fst' (snd' (snd' hs))
    have halt := fst' (snd' (snd' (snd' hs)))
    have hpol := fst' (snd' (snd' (snd' (snd' hs))))
    have hdet := fst' (snd' (snd' (snd' (snd' (snd' hs)))))
    have hfound := fst' (snd' (snd' (snd' (snd' (snd' (snd' hs))))))
    have halive := snd' (snd' (snd' (snd' (snd' (snd' (snd' hs))))))
    have hstop := bg_boolOr hfound (bg_boolNot halive)
    have hhit := bg_boolAnd (bg_boolAnd (bg_boolAnd (bg_boolAnd
      (budget_natEq hcfg (budget_domCfg hq'')) (budget_natEq heCnt ha'))
      (budget_natEq hpush (budget_domPush hq''))) (budget_natEq halt (budget_domAlt hq'')))
      (budget_natEq hpol (budget_domPol hq''))
    have hhit_res := budget_prod hcfg (budget_prod hpush (budget_prod heCnt
      (budget_prod halt (budget_prod hpol (budget_prod hdet
        (budget_prod (budget_const (encB := encBool) true)
          (budget_const (encB := encBool) true)))))))
    have hdead := budget_prod hcfg (budget_prod hpush (budget_prod heCnt
      (budget_prod halt (budget_prod hpol (budget_prod hdet
        (budget_prod (budget_const (encB := encBool) false)
          (budget_const (encB := encBool) false)))))))
    have hkd := computableInSpace_compactStateKind M hcfg
    have hinp' : ComputableInLogSpace (fun p : ExistBranchState × α => inp p.2)
        (encPair encE encIn) encBits :=
      hinp.comp (ComputableInLogSpace.snd encE encIn)
    have hinp_len' : ∀ p, (inp p.2).length ≤ (encPair encE encIn p).length := fun p => by
      have := hinp_len p.2; simp only [length_encPair]; omega
    have hplen := computableInSpace_pushLen hpush
    have hcs_det := computableInSpace_compactStep M hinp' hinp_len' hS' hcfg
      (budget_const (encB := encBool) false)
      ⟨c_s, fun p => by have := hc_s p.2; dsimp only [T4, T]; nlinarith⟩ hlogT
    have hdp := bg_optionGetD (0, 0) hcs_det
    have hdet_res := budget_ite (budget_natLt (budget_natSucc hdet) hN')
      (bg_optionMatch (0, 0) hcs_det hdead
        (budget_ite (bg_boolAnd (bg_natNe (snd' hdp) (budget_const 0)) (bg_natLe hL' hplen)) hdead
          (budget_prod (fst' hdp) (budget_prod (computableInSpace_pushAppend hpush (snd' hdp))
            (budget_prod heCnt (budget_prod halt (budget_prod hpol
              (budget_prod (budget_natSucc hdet)
                (budget_prod (budget_const (encB := encBool) false)
                  (budget_const (encB := encBool) true))))))))))
      hdead
    have hexp := budget_natSub (budget_natPred ha') heCnt
    have hpow := computableInSpace_two_pow_of_le hexp
      ⟨c_a, fun p => by
        have := Nat.sub_le (a p.2 - 1) p.1.2.2.1
        have := Nat.sub_le (a p.2) 1
        have := hc_a p.2; dsimp only [T4, T]; nlinarith⟩ hlogT
    have hbit : ComputableInSpace
        (fun p : ExistBranchState × α => ((r p.2 / 2 ^ (a p.2 - 1 - p.1.2.2.1)) % 2) == 1)
        (encPair encE encIn) encBool T4 :=
      (budget_natEq (budget_natMod (budget_natDiv hr' hpow) (budget_const 2))
        (budget_const 1)).of_enc_eq fun _ => rfl
    have hcs_e := computableInSpace_compactStep M hinp' hinp_len' hS' hcfg hbit
      ⟨c_s, fun p => by have := hc_s p.2; dsimp only [T4, T]; nlinarith⟩ hlogT
    have hep := bg_optionGetD (0, 0) hcs_e
    have halt' := budget_natAdd halt (budget_ite (budget_natEq hpol (budget_const 1))
      (budget_const 0) (budget_const 1))
    have hex_res := budget_ite (budget_natLt heCnt ha')
      (bg_optionMatch (0, 0) hcs_e hdead
        (budget_ite (bg_boolAnd (bg_natNe (snd' hep) (budget_const 0)) (bg_natLe hL' hplen)) hdead
          (budget_prod (fst' hep) (budget_prod (computableInSpace_pushAppend hpush (snd' hep))
            (budget_prod (budget_natSucc heCnt) (budget_prod halt' (budget_prod (budget_const 1)
              (budget_prod (budget_const 0)
                (budget_prod (budget_const (encB := encBool) false)
                  (budget_const (encB := encBool) true))))))))))
      hdead
    have hall := budget_ite hstop hs (budget_ite hhit hhit_res
      (budget_ite (budget_natEq hkd (budget_const 1)) hdet_res
        (budget_ite (budget_natEq hkd (budget_const 2)) hex_res hdead)))
    exact (hall.of_enc_eq fun p => congrArg encE (by
      dsimp only [step, existBranchStep_eq]
      by_cases h1 : (p.1.2.2.2.2.2.2.1 || !p.1.2.2.2.2.2.2.2) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        by_cases h2 : p.1.1 = (q' p.2).cfg ∧ p.1.2.2.1 = a p.2 ∧ p.1.2.1 = (q' p.2).push ∧
            p.1.2.2.2.1 = (q' p.2).alt ∧ p.1.2.2.2.2.1 = (q' p.2).pol
        · simp [h2]
        · have h2' : ¬ ((((p.1.1 = (q' p.2).cfg ∧ p.1.2.2.1 = a p.2) ∧
              p.1.2.1 = (q' p.2).push) ∧ p.1.2.2.2.1 = (q' p.2).alt) ∧
              p.1.2.2.2.2.1 = (q' p.2).pol) := by tauto
          simp only [h2, h2', ↓reduceIte]
          by_cases h3 : compactStateKind M p.1.1 = 1
          · simp only [h3, ↓reduceIte]
            by_cases h4 : p.1.2.2.2.2.2.1 + 1 < Ncfg p.2
            · simp only [h4, ↓reduceIte]
              cases compactStep M (inp p.2) (S p.2) p.1.1 false <;> simp
            · simp [h4]
          · simp only [h3, ↓reduceIte]
            by_cases h4 : compactStateKind M p.1.1 = 2
            · simp only [h4, ↓reduceIte]
              by_cases h5 : p.1.2.2.1 < a p.2
              · simp only [h5, ↓reduceIte]
                cases compactStep M (inp p.2) (S p.2) p.1.1 _ <;> simp
              · simp [h5]
            · simp [h4])).weaken (.of_le_linear 4 4 fun p => by dsimp only [T4, T]; omega)
  have hcfg_len : ∃ c_cfg, ∀ x,
      (encNat (cfgCount (Fintype.card State) k (inp x).length (S x))).length ≤
        c_cfg * (Bs x + 1) := by
    obtain ⟨_, c_cfg, _, hlen_cfg⟩ :=
      computableInSpace_cfgCount (Fintype.card State) k hinp hinp_len hS ⟨c_s, hc_s⟩ hlog
    exact ⟨c_cfg, hlen_cfg⟩
  obtain ⟨c_cfg, hlen_cfg⟩ := hcfg_len
  have hinv : ∀ x m, let s := (fun r' => step (r', x))^[m] (init x)
      s.1 ≤ max (q x).cfg (cfgCount (Fintype.card State) k (inp x).length (S x)) ∧
      1 ≤ s.2.1 ∧ s.2.1 < 2 ^ (L x + 1) ∧ s.2.2.1 ≤ a x ∧
      s.2.2.2.1 ≤ (q x).alt + s.2.2.1 ∧ s.2.2.2.2.1 ≤ max (q x).pol 1 ∧
      s.2.2.2.2.2.1 ≤ Ncfg x := by
    intro x m; induction m with
    | zero =>
      refine ⟨le_max_left _ _, le_rfl, ?_, Nat.zero_le _, by simp [init], le_max_left _ _,
        Nat.zero_le _⟩
      dsimp only [init]; have : 1 < 2 ^ 1 := by norm_num
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      set s := (fun r' => step (r', x))^[m] (init x)
      obtain ⟨h1, hp1, hp2, h3, h4, h5, h6⟩ := ih
      have hpa_lt : ∀ pc, ¬ (pc ≠ 0 ∧ L x ≤ pushLen s.2.1) →
          pushAppend s.2.1 pc < 2 ^ (L x + 1) := by
        intro pc hno
        by_cases hpc0 : pc = 0
        · simp only [pushAppend_eq, hpc0, ↓reduceIte]; exact hp2
        · have hltL : Nat.log2 s.2.1 < L x := by
            simp only [pushLen_eq] at hno; omega
          have hs_lt : s.2.1 < 2 ^ L x := by
            have := Nat.lt_log2_self (n := s.2.1)
            exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hpa : pushAppend s.2.1 pc ≤ 2 * s.2.1 + 1 := by
            simp only [pushAppend_eq]; split_ifs <;> omega
          rw [pow_succ, mul_comm]; omega
      dsimp only [step, existBranchStep_eq]
      by_cases hs1 : (s.2.2.2.2.2.2.1 || !s.2.2.2.2.2.2.2) = true
      · simp only [hs1, ↓reduceIte]; exact ⟨h1, hp1, hp2, h3, h4, h5, h6⟩
      · simp only [hs1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs2 : s.1 = (q' x).cfg ∧ s.2.2.1 = a x ∧ s.2.1 = (q' x).push ∧
            s.2.2.2.1 = (q' x).alt ∧ s.2.2.2.2.1 = (q' x).pol
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hs2)]; dsimp only
          exact ⟨h1, hp1, hp2, h3, h4, h5, h6⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hs2)]
          by_cases hs3 : compactStateKind M s.1 = 1
          · simp only [hs3, ↓reduceIte]
            by_cases hs4 : s.2.2.2.2.2.1 + 1 < Ncfg x
            · simp only [hs4, ↓reduceIte]
              cases hcs : compactStep M (inp x) (S x) s.1 false with
              | none => dsimp only; exact ⟨h1, hp1, hp2, h3, h4, h5, h6⟩
              | some p =>
                dsimp only
                by_cases hovf : p.2 ≠ 0 ∧ L x ≤ pushLen s.2.1
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hovf)]; dsimp only
                  exact ⟨h1, hp1, hp2, h3, h4, h5, h6⟩
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hovf)]; dsimp only
                  have hlt := (compactStep_fst_lt M (inp x) (S x) s.1 false hcs).1
                  exact ⟨(le_of_lt hlt).trans (le_max_right _ _), one_le_pushAppend hp1 p.2,
                    hpa_lt p.2 hovf, h3, h4, h5, by omega⟩
            · simp only [hs4, ↓reduceIte]; exact ⟨h1, hp1, hp2, h3, h4, h5, h6⟩
          · simp only [hs3, ↓reduceIte]
            by_cases hs4 : compactStateKind M s.1 = 2
            · simp only [hs4, ↓reduceIte]
              by_cases hs5 : s.2.2.1 < a x
              · simp only [hs5, ↓reduceIte]
                cases hcs : compactStep M (inp x) (S x) s.1
                    (((r x / 2 ^ (a x - 1 - s.2.2.1)) % 2) == 1) with
                | none => dsimp only; exact ⟨h1, hp1, hp2, h3, h4, h5, h6⟩
                | some p =>
                  dsimp only
                  by_cases hovf : p.2 ≠ 0 ∧ L x ≤ pushLen s.2.1
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true hovf)]; dsimp only
                    exact ⟨h1, hp1, hp2, h3, h4, h5, h6⟩
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false hovf)]; dsimp only
                    have hlt := (compactStep_fst_lt M (inp x) (S x) s.1 _ hcs).1
                    exact ⟨(le_of_lt hlt).trans (le_max_right _ _), one_le_pushAppend hp1 p.2,
                      hpa_lt p.2 hovf, by omega, by split_ifs <;> omega, le_max_right _ _,
                      Nat.zero_le _⟩
              · simp only [hs5, ↓reduceIte]; exact ⟨h1, hp1, hp2, h3, h4, h5, h6⟩
            · simp only [hs4, ↓reduceIte]; exact ⟨h1, hp1, hp2, h3, h4, h5, h6⟩
  have hiter := computableInSpace_iterate_with hsteps hinit hstep
    ⟨200 * (c_qcfg + c_cfg + c_L + c_A + c_qalt + c_qpol + c_N + 6), fun x m _ => by
      set s := (fun r' => step (r', x))^[m] (init x)
      obtain ⟨h1, _, hp2, h3, h4, h5, h6⟩ := hinv x m
      have hM : (encNat (max (q x).cfg
          (cfgCount (Fintype.card State) k (inp x).length (S x)))).length ≤
          (c_qcfg + c_cfg) * (Bs x + 1) := by
        rcases le_total (q x).cfg (cfgCount (Fintype.card State) k (inp x).length (S x)) with
          hle | hle
        · rw [max_eq_right hle]
          exact (hlen_cfg x).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
        · rw [max_eq_left hle]
          exact (hlen_qcfg x).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      have hl1 : (encNat s.1).length ≤ (c_qcfg + c_cfg) * (Bs x + 1) :=
        (bg_encNat_len_mono h1).trans hM
      have hl2 : (encNat s.2.1).length ≤ (c_L + 1) * (Bs x + 1) := by
        have := bg_encNat_len_le_of_lt_two_pow hp2; have := hc_L x; nlinarith
      have hl3 : (encNat s.2.2.1).length ≤ c_A * (Bs x + 1) :=
        (bg_encNat_len_mono h3).trans (hlen_A x)
      have hl4 : (encNat s.2.2.2.1).length ≤ (c_qalt + c_A + 1) * (Bs x + 1) := by
        have := (bg_encNat_len_mono (h4.trans (Nat.add_le_add_left h3 _))).trans
          (bg_encNat_add_len_le (q x).alt (a x))
        have := hlen_qalt x; have := hlen_A x; nlinarith
      have hl5 : (encNat s.2.2.2.2.1).length ≤ (c_qpol + 1) * (Bs x + 1) := by
        have h1l : (encNat 1).length = 1 := by decide
        have hmx : (encNat (max (q x).pol 1)).length ≤ (c_qpol + 1) * (Bs x + 1) := by
          rcases le_total (q x).pol 1 with hle | hle
          · rw [max_eq_right hle, h1l]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
          · rw [max_eq_left hle]
            exact (hlen_qpol x).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        exact (bg_encNat_len_mono h5).trans hmx
      have hl6 : (encNat s.2.2.2.2.2.1).length ≤ c_N * (Bs x + 1) :=
        (bg_encNat_len_mono h6).trans (hlen_N x)
      dsimp only [encE]; simp only [length_encPair, bg_encBool_len]; nlinarith⟩ hlog
  exact fst' (snd' (snd' (snd' (snd' (snd' (snd' hiter))))))

/-- `relE` is computable in space `Bs`. -/
public theorem computableInSpace_relE {k : ℕ} {State α : Type} [Fintype State]
    {encIn : α ↪ List Bool} {inp : α → List Bool} {Bs S Ncfg L A B Alt : α → ℕ}
    {q q' : α → DomTuple}
    (M : AROSM k State)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hN : ComputableInSpace Ncfg encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs)
    (hA : ComputableInSpace A encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs)
    (hAlt : ComputableInSpace Alt encIn encNat Bs)
    (hq : ComputableInSpace q encIn encDomTuple Bs)
    (hq' : ComputableInSpace q' encIn encDomTuple Bs)
    (hSle : ∃ c, ∀ x, S x ≤ c * (Bs x + 1))
    (hLle : ∃ c, ∀ x, L x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace
      (fun x => relE M (inp x) (S x) (Ncfg x) (L x) (A x) (B x) (Alt x) (q x) (q' x))
      encIn encBool Bs := by
  obtain ⟨c_s, hc_s⟩ := hSle
  obtain ⟨c_L, hc_L⟩ := hLle
  have ha := budget_natSub (budget_domNE hq') (budget_domNE hq)
  have hplen := computableInSpace_pushLen (budget_domPush hq')
  have hcond := bg_boolAnd (bg_boolAnd (bg_boolAnd (bg_boolAnd (bg_boolAnd (bg_boolAnd (bg_boolAnd
    (bg_boolAnd (bg_boolAnd (bg_boolAnd
      (bg_natLe (budget_domNE hq) (budget_domNE hq'))
      (bg_natLe ha hL))
      (budget_natEq (budget_domNU hq') (budget_domNU hq)))
      (bg_natLe (budget_const 1) (budget_domPush hq')))
      (bg_natLe hplen hL))
      (budget_natEq (budget_domStackLen hq') (budget_natAdd (budget_domStackLen hq) hplen)))
      (bg_natLe (budget_domNE hq') hA))
      (bg_natLe (budget_domNU hq') hB))
      (bg_natLe (budget_domStackLen hq') hA))
      (bg_natLe (budget_domAlt hq') hAlt))
      (budget_natLt (budget_domPol hq') (budget_const 3))
  have haClamp : ComputableInSpace (fun x => min ((q' x).nE - (q x).nE) (L x)) encIn encNat Bs :=
    (budget_ite (bg_natLe ha hL) ha hL).of_enc_eq fun x => congrArg encNat (by
      by_cases h : (q' x).nE - (q x).nE ≤ L x
      · simp [h]
      · simp [h, le_of_not_ge h])
  have hsteps := computableInSpace_two_pow_of_le haClamp
    ⟨c_L, fun x => (Nat.min_le_right _ _).trans (hc_L x)⟩ hlog
  let encR := encPair encNat encBool
  let step : (ℕ × Bool) × α → ℕ × Bool := fun p =>
    (p.1.1 + 1, p.1.2 || existBranchCheck M (inp p.2) (S p.2) (Ncfg p.2) (L p.2)
      (q p.2) (q' p.2) (min ((q' p.2).nE - (q p.2).nE) (L p.2)) p.1.1)
  have hstep : ComputableInSpace step (encPair encR encIn) encR
      (fun p => (encR p.1).length + Bs p.2) := by
    let T (p : (ℕ × Bool) × α) : ℕ := (encR p.1).length + Bs p.2
    let T4 (p : (ℕ × Bool) × α) : ℕ := 4 * (T p + 1)
    have hlogT : ∀ p, Nat.log2 (encPair encR encIn p).length ≤ T4 p := fun p => by
      have h1 : (encPair encR encIn p).length = 2 * (encR p.1).length + 1 + (encIn p.2).length := by
        simp
      have h2 := bg_log2_pair_len_le (encR p.1).length (encIn p.2).length
      have h3 := hlog p.2; dsimp only [T4, T]; rw [h1]; omega
    have hs : ComputableInSpace Prod.fst (encPair encR encIn) encR T4 :=
      (computableInSpace_lift_fst (encR := encR) hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hS' : ComputableInSpace (fun p : (ℕ × Bool) × α => S p.2) (encPair encR encIn) encNat
        T4 :=
      (computableInSpace_lift_snd (encR := encR) hS hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hN' : ComputableInSpace (fun p : (ℕ × Bool) × α => Ncfg p.2) (encPair encR encIn) encNat
        T4 :=
      (computableInSpace_lift_snd (encR := encR) hN hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hL' : ComputableInSpace (fun p : (ℕ × Bool) × α => L p.2) (encPair encR encIn) encNat
        T4 :=
      (computableInSpace_lift_snd (encR := encR) hL hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hq1 : ComputableInSpace (fun p : (ℕ × Bool) × α => q p.2) (encPair encR encIn)
        encDomTuple T4 :=
      (computableInSpace_lift_snd (encR := encR) hq hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hq2 : ComputableInSpace (fun p : (ℕ × Bool) × α => q' p.2) (encPair encR encIn)
        encDomTuple T4 :=
      (computableInSpace_lift_snd (encR := encR) hq' hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have haC : ComputableInSpace (fun p : (ℕ × Bool) × α => min ((q' p.2).nE - (q p.2).nE) (L p.2))
        (encPair encR encIn) encNat T4 :=
      (computableInSpace_lift_snd (encR := encR) haClamp hlog).weaken
        (.of_le_linear 1 0 fun p => by dsimp only [T4, T]; omega)
    have hinp' : ComputableInLogSpace (fun p : (ℕ × Bool) × α => inp p.2)
        (encPair encR encIn) encBits :=
      hinp.comp (ComputableInLogSpace.snd encR encIn)
    have hinp_len' : ∀ p, (inp p.2).length ≤ (encPair encR encIn p).length := fun p => by
      have := hinp_len p.2; simp only [length_encPair]; omega
    have hchk := computableInSpace_existBranchCheck M hinp' hinp_len' hS' hN' hL' hq1 hq2 haC
      (fst' hs) ⟨c_s, fun p => by have := hc_s p.2; dsimp only [T4, T]; nlinarith⟩
      ⟨c_L, fun p => by have := hc_L p.2; dsimp only [T4, T]; nlinarith⟩
      ⟨c_L, fun p => by
        have h1 := (Nat.min_le_right ((q' p.2).nE - (q p.2).nE) (L p.2)).trans (hc_L p.2)
        dsimp only [T4, T]; nlinarith⟩
      hlogT
    exact (budget_prod (budget_natSucc (fst' hs)) (bg_boolOr (snd' hs) hchk)).weaken
      (.of_le_linear 4 4 fun p => by dsimp only [T4, T]; omega)
  have hinv : ∀ x m, (fun r' => step (r', x))^[m] (0, false) =
        (m, (List.range m).any fun r =>
          existBranchCheck M (inp x) (S x) (Ncfg x) (L x) (q x) (q' x)
            (min ((q' x).nE - (q x).nE) (L x)) r) := by
    intro x m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, List.range_succ, List.any_append, List.any_cons,
        List.any_nil, Bool.or_false]
  have hiter := computableInSpace_iterate_with hsteps (budget_const (0, false)) hstep
    ⟨4 * c_L + 8, fun x m hm => by
      rw [hinv x m]
      have h1 : (encNat m).length ≤ L x + 1 := by
        refine bg_encNat_len_le_of_lt_two_pow ?_
        have hlt1 : 2 ^ min ((q' x).nE - (q x).nE) (L x) ≤ 2 ^ L x :=
          Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _)
        have hlt2 : 2 ^ L x < 2 ^ (L x + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have := hc_L x
      dsimp only [encR]; simp only [length_encPair, bg_encBool_len]; nlinarith⟩ hlog
  exact (budget_ite hcond (snd' hiter) (budget_const (encB := encBool) false)).of_enc_eq fun x =>
    congrArg encBool (by
      simp only [relE_eq]
      rw [hinv x]
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      by_cases hc : (q x).nE ≤ (q' x).nE ∧ (q' x).nE - (q x).nE ≤ L x ∧ (q' x).nU = (q x).nU ∧
          1 ≤ (q' x).push ∧ pushLen (q' x).push ≤ L x ∧
          (q' x).stackLen = (q x).stackLen + pushLen (q' x).push ∧
          (q' x).nE ≤ A x ∧ (q' x).nU ≤ B x ∧ (q' x).stackLen ≤ A x ∧ (q' x).alt ≤ Alt x ∧
          (q' x).pol < 3
      · simp only [hc, Nat.min_eq_left hc.2.1]
      · simp only [hc, ↓reduceIte])

/-- `relF Q (inp x).length (S x) (qw x) (ql x)` is computable in space `Bs`. -/
public theorem computableInSpace_relF {α : Type} {encIn : α ↪ List Bool} {inp : α → List Bool}
    {Bs S : α → ℕ} {qw ql : α → DomTuple} (Q : ℕ)
    (hinp : ComputableInLogSpace inp encIn encBits)
    (hinp_len : ∀ x, (inp x).length ≤ (encIn x).length)
    (hS : ComputableInSpace S encIn encNat Bs)
    (hqw : ComputableInSpace qw encIn encDomTuple Bs)
    (hql : ComputableInSpace ql encIn encDomTuple Bs)
    (hSle : ∃ c, ∀ x, S x ≤ c * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ Bs x) :
    ComputableInSpace (fun x => relF Q (inp x).length (S x) (qw x) (ql x))
      encIn encBool Bs := by
  have hp := computableInSpace_compactFinalIndex Q hinp hinp_len hS (budget_domCfg hql) hSle hlog
  have hlen := computableInSpace_pushLen (budget_domPush hqw)
  have hlo := budget_natSub (budget_domStackLen hqw) hlen
  have hin := bg_boolAnd (bg_natLe hlo hp) (budget_natLt hp (budget_domStackLen hqw))
  have hbit := computableInSpace_pushBit (budget_domPush hqw) (budget_natSub hp hlo) hlog
  exact (budget_ite hin hbit (budget_const (encB := encBool) true)).of_enc_eq fun x =>
    congrArg encBool (by simp only [relF_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])

/-! ### Part 4: Claim `cl:generate-block` (`arXiv:2208.12543` lines 598–604) -/

/-- The universal block table `U(c)` of `M` on `input` within space `S` and conondeterminism `B`,
enumerating `(r, univBranchLeaf ... r)` for every branch `r < 2 ^ B` (empty if `c ≥ cfgCount`). -/
@[expose] public noncomputable def univBlockTable {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B c : ℕ) : List (Option (ℕ × ℕ)) :=
  let Ncfg := cfgCount (Fintype.card State) k input.length S
  if c < Ncfg then
    (List.range (2 ^ B)).map fun r => univBranchLeaf M input S B Ncfg c r
  else []

/-- **Claim `cl:generate-block`** (`arXiv:2208.12543`, lines 598–604):
given a stackless configuration code `c` and input `a` (with `κ a` log-space extractable),
the full universal block `U(c)` within space `S = f (κ a) + d * (log₂ |enc a| + 1)` and
conondeterminism `B = f (κ a) + d * (log₂ |enc a| + 1)` is computable in deterministic space
`h (κ a) + O(log |(c, a)|)` (`ComputableInPL`). -/
public theorem cl_generate_block {k : ℕ} {State α : Type} [Fintype State]
    (M : AROSM k State) (enc : α ↪ List Bool) (κ : α → ℕ)
    (f : ℕ → ℕ) (d : ℕ) (hf : ComputableNat f)
    (hκ : ComputableInLogSpace κ enc encNat) :
    ComputableInPL
      (fun p : ℕ × α =>
        let L := Nat.log2 (enc p.2).length + 1
        let S := f (κ p.2) + d * L
        univBlockTable M (enc p.2) S S p.1)
      (encPair encNat enc) (encList (encOption (encPair encNat encNat)))
      (fun p => κ p.2) := by
  let encP := encPair encNat enc
  obtain ⟨F0, hF0_comp, hf_sp⟩ := ComputableNat.exists_inSpace_computable hf
  let F : ℕ → ℕ := fun k => F0 k + f k
  have hF_comp : ComputableNat F := hF0_comp.add hf
  let Bs (p : ℕ × α) : ℕ := F (κ p.2) + (d + 4) * (Nat.log2 (encP p).length + 1)
  have hlog : ∀ p, Nat.log2 (encP p).length ≤ Bs p := fun p => by dsimp only [Bs]; nlinarith
  have hinp : ComputableInLogSpace (fun p : ℕ × α => enc p.2) encP encBits :=
    ComputableInLogSpace.snd encNat enc
  have hinp_len : ∀ p, (enc p.2).length ≤ (encP p).length := fun p => by
    simp only [encP, length_encPair]; omega
  have hκ_p : ComputableInLogSpace (fun p : ℕ × α => κ p.2) encP encNat :=
    hκ.comp (ComputableInLogSpace.snd encNat enc)
  have hfκ : ComputableInSpace (fun p : ℕ × α => f (κ p.2)) encP encNat Bs :=
    (hf_sp.comp_logSpace hκ_p).weaken
      (.of_le_linear 1 0 fun p => by dsimp only [Bs, F]; nlinarith)
  have hlenA := computableInSpace_bitsLen_of_logSpace hinp hinp_len hlog
  have hL : ComputableInSpace (fun p : ℕ × α => Nat.log2 (enc p.2).length + 1) encP encNat Bs :=
    budget_natSucc (computableInSpace_pushLen hlenA)
  have hS : ComputableInSpace
      (fun p : ℕ × α => f (κ p.2) + d * (Nat.log2 (enc p.2).length + 1)) encP encNat Bs :=
    budget_natAdd hfκ (budget_natMul (budget_const d) hL)
  have hSle : ∃ c, ∀ p, f (κ p.2) + d * (Nat.log2 (enc p.2).length + 1) ≤ c * (Bs p + 1) :=
    ⟨1, fun p => by
      have h1 : f (κ p.2) ≤ F (κ p.2) := Nat.le_add_left _ _
      have h2 : Nat.log2 (enc p.2).length ≤ Nat.log2 (encP p).length := by
        rcases Nat.eq_zero_or_pos (enc p.2).length with h0 | hpos
        · simp [h0]
        · exact Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').mpr
            (lt_of_le_of_lt (hinp_len p) Nat.lt_log2_self))
      dsimp only [Bs]; nlinarith⟩
  have hN := computableInSpace_cfgCount (Fintype.card State) k hinp hinp_len hS hSle hlog
  have hcLen : ComputableInSpace (fun p : ℕ × α => (encNat p.1).length) encP encNat Bs :=
    computableInSpace_bitsLen_of_logSpace (ComputableInLogSpace.fst encNat enc)
      (fun p => by simp only [encP, length_encPair]; omega) hlog
  have hencLen_eq : ∀ m : ℕ, (encNat m).length = if m = 0 then 0 else pushLen m + 1 := by
    intro m
    rw [encNat_apply, Nat.size_eq_bits_len]
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte, pushLen_eq]
      have h1 : Nat.size m ≤ Nat.log2 m + 1 := Nat.size_le.mpr Nat.lt_log2_self
      have h2 : Nat.log2 m < Nat.size m := (Nat.log2_lt hm).mpr (Nat.lt_size_self m)
      omega
  have hNLen : ComputableInSpace (fun p : ℕ × α =>
      (encNat (cfgCount (Fintype.card State) k (enc p.2).length
        (f (κ p.2) + d * (Nat.log2 (enc p.2).length + 1)))).length) encP encNat Bs :=
    (budget_ite (budget_natIsZero hN) (budget_const 0)
      (budget_natSucc (computableInSpace_pushLen hN))).of_enc_eq fun p =>
        congrArg encNat (by
          rw [hencLen_eq]
          by_cases h0 : cfgCount (Fintype.card State) k (enc p.2).length
              (f (κ p.2) + d * (Nat.log2 (enc p.2).length + 1)) = 0 <;> simp [h0])
  have ⟨_, c_N, _, hlen_N⟩ := hN
  let cClamp : ℕ × α → ℕ := fun p =>
    let Ncfg := cfgCount (Fintype.card State) k (enc p.2).length
      (f (κ p.2) + d * (Nat.log2 (enc p.2).length + 1))
    if (encNat p.1).length ≤ (encNat Ncfg).length then p.1 else Ncfg
  have hcClamp : ComputableInSpace cClamp encP encNat Bs := by
    let encR := encPair encNat (encPair encNat encNat)
    let step : (ℕ × (ℕ × ℕ)) × (ℕ × α) → ℕ × (ℕ × ℕ) := fun s =>
      let i := s.1.1; let acc := s.1.2.1; let pow2 := s.1.2.2
      let b := (encNat s.2.1)[i]? == some true
      (i + 1, (acc + if b then pow2 else 0, 2 * pow2))
    have hsteps := budget_ite (bg_natLe hcLen hNLen) hcLen (budget_const 0)
    have hstep : ComputableInSpace step (encPair encR encP) encR
        (fun s => (encR s.1).length + Bs s.2) := by
      let T (s : (ℕ × (ℕ × ℕ)) × (ℕ × α)) : ℕ := (encR s.1).length + Bs s.2
      let T4 (s : (ℕ × (ℕ × ℕ)) × (ℕ × α)) : ℕ := 4 * (T s + 1)
      have hlogT : ∀ s, Nat.log2 (encPair encR encP s).length ≤ T4 s := fun s => by
        have h1 : (encPair encR encP s).length =
            2 * (encR s.1).length + 1 + (encP s.2).length := by simp
        have h2 := bg_log2_pair_len_le (encR s.1).length (encP s.2).length
        have h3 := hlog s.2; dsimp only [T4, T]; rw [h1]; omega
      have hs : ComputableInSpace Prod.fst (encPair encR encP) encR T4 :=
        (computableInSpace_lift_fst (encR := encR) hlog).weaken
          (.of_le_linear 1 0 fun s => by dsimp only [T4, T]; omega)
      have hi := fst' hs; have hacc := fst' (snd' hs); have hp2 := snd' (snd' hs)
      have hcBits : ComputableInLogSpace (fun s : (ℕ × (ℕ × ℕ)) × (ℕ × α) => encNat s.2.1)
          (encPair encR encP) encBits :=
        (ComputableInLogSpace.fst encNat enc).comp (ComputableInLogSpace.snd encR encP)
      have hb : ComputableInSpace (fun s : (ℕ × (ℕ × ℕ)) × (ℕ × α) =>
          (encNat s.2.1)[s.1.1]? == some true) (encPair encR encP) encBool T4 :=
        (computableInSpace_bitsGetElem?_eq_of_logSpace true hcBits hi).weaken
          (.of_le_linear 2 0 fun s => by have := hlogT s; omega)
      exact (budget_prod (budget_natSucc hi) (budget_prod
        (budget_natAdd hacc (budget_ite hb hp2 (budget_const 0)))
        (budget_natMul (budget_const 2) hp2))).weaken
        (.of_le_linear 4 4 fun s => by dsimp only [T4, T]; omega)
    have hbits_nat : ∀ n : ℕ, AROSM.bitsToNat n.bits = n := by
      intro n
      induction n using Nat.binaryRec with
      | zero => rfl
      | bit b n ih =>
        by_cases h0 : b = false ∧ n = 0
        · rcases h0 with ⟨rfl, rfl⟩; rfl
        · have happ : (Nat.bit b n).bits = b :: n.bits :=
            Nat.bits_append_bit n b fun hn => by cases b <;> simp_all
          rw [happ, AROSM.bitsToNat_cons, ih]
          cases b <;> simp [Nat.bit] ; ring
    have hinv : ∀ p m, let s := (fun r' => step (r', p))^[m] (0, (0, 1))
        s.1 = m ∧ s.2.2 = 2 ^ m ∧ s.2.1 = AROSM.bitsToNat ((encNat p.1).take m) ∧
          s.2.1 < 2 ^ m := by
      intro p m; induction m with
      | zero => simp [AROSM.bitsToNat_nil]
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        set s := (fun r' => step (r', p))^[m] (0, (0, 1))
        obtain ⟨h1, h2, h3, h4⟩ := ih
        dsimp only [step]
        rw [h1, h2, h3]
        refine ⟨rfl, by rw [pow_succ, mul_comm], ?_, ?_⟩
        · by_cases hm : m < (encNat p.1).length
          · rw [List.take_succ_eq_append_getElem hm, List.getElem?_eq_getElem hm]
            have hof : ∀ (l : List Bool) (b : Bool), AROSM.bitsToNat (l ++ [b]) =
                  AROSM.bitsToNat l + (if b then 2 ^ l.length else 0) := by
              intro l b; induction l with
              | nil => cases b <;> decide
              | cons a as ihl =>
                simp only [List.cons_append, List.length_cons, AROSM.bitsToNat_cons, ihl, pow_succ]
                cases a <;> cases b <;> simp <;> ring
            rw [hof, List.length_take, Nat.min_eq_left (le_of_lt hm)]
            cases (encNat p.1)[m] <;> simp
          · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
              List.getElem?_eq_none (by omega)]
            simp
        · rw [pow_succ, mul_comm]; split_ifs <;> omega
    have hiter := computableInSpace_iterate_with hsteps (budget_const (0, (0, 1))) hstep
      ⟨12 * c_N + 20, fun p m hm => by
        set s := (fun r' => step (r', p))^[m] (0, (0, 1))
        obtain ⟨h1, h2, _, h4⟩ := hinv p m
        have hm_le : m ≤ c_N * (Bs p + 1) := by
          have hN_bd := hlen_N p
          dsimp only at hN_bd
          split_ifs at hm with hle
          · simp only [decide_eq_true_eq] at hle; omega
          · omega
        have hl1 : (encNat s.1).length ≤ c_N * (Bs p + 1) := by
          rw [h1]; exact (bg_encNat_len_le_self m).trans hm_le
        have hl2 : (encNat s.2.1).length ≤ c_N * (Bs p + 1) :=
          (bg_encNat_len_le_of_lt_two_pow h4).trans hm_le
        have hl3 : (encNat s.2.2).length ≤ c_N * (Bs p + 1) + 1 := by
          rw [h2]
          refine (bg_encNat_len_le_of_lt_two_pow (Nat.pow_lt_pow_right (by norm_num)
            (Nat.lt_succ_self m))).trans (by omega)
        dsimp only [encR]; simp only [length_encPair]; nlinarith⟩ hlog
    exact (budget_ite (bg_natLe hcLen hNLen) (fst' (snd' hiter)) hN).of_enc_eq fun p =>
      congrArg encNat (by
        dsimp only [cClamp]
        by_cases hle : (encNat p.1).length ≤ (encNat (cfgCount (Fintype.card State) k
            (enc p.2).length (f (κ p.2) + d * (Nat.log2 (enc p.2).length + 1)))).length
        · simp only [hle, decide_true, ↓reduceIte]
          have := (hinv p (encNat p.1).length).2.2.1
          rw [List.take_length, encNat_apply, hbits_nat] at this
          exact this.symm
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte])
  have hlt : ComputableInSpace (fun p : ℕ × α =>
      decide (p.1 < cfgCount (Fintype.card State) k (enc p.2).length
        (f (κ p.2) + d * (Nat.log2 (enc p.2).length + 1)))) encP encBool Bs :=
    (bg_boolAnd (bg_natLe hcLen hNLen) (budget_natLt hcClamp hN)).of_enc_eq fun p =>
      congrArg encBool (by
        dsimp only [cClamp]
        by_cases hle : (encNat p.1).length ≤ (encNat (cfgCount (Fintype.card State) k
            (enc p.2).length (f (κ p.2) + d * (Nat.log2 (enc p.2).length + 1)))).length
        · simp only [hle, decide_true, ↓reduceIte, Bool.true_and]
        · have hge : cfgCount (Fintype.card State) k (enc p.2).length
              (f (κ p.2) + d * (Nat.log2 (enc p.2).length + 1)) ≤ p.1 := by
            by_contra hlt'
            exact hle (bg_encNat_len_mono (le_of_lt (lt_of_not_ge hlt')))
          simp only [hle, decide_false, Bool.false_and, not_lt.mpr hge])
  have hm : ComputableInSpace (fun p : ℕ × α =>
      if p.1 < cfgCount (Fintype.card State) k (enc p.2).length
        (f (κ p.2) + d * (Nat.log2 (enc p.2).length + 1))
      then 2 ^ (f (κ p.2) + d * (Nat.log2 (enc p.2).length + 1)) else 0) encP encNat Bs :=
    (budget_ite hlt (computableInSpace_two_pow_of_le hS hSle hlog) (budget_const 0)).of_enc_eq
      fun p => congrArg encNat (by simp only [decide_eq_true_eq])
  let g : ℕ × (ℕ × α) → Option (ℕ × ℕ) := fun s =>
    let L := Nat.log2 (enc s.2.2).length + 1
    let S := f (κ s.2.2) + d * L
    let Ncfg := cfgCount (Fintype.card State) k (enc s.2.2).length S
    univBranchLeaf M (enc s.2.2) S S Ncfg (cClamp s.2) s.1
  have hg_sp : ComputableInSpace (fun s : ℕ × (ℕ × α) =>
      Turing.MultiTapeTM.frame (encOption (encPair encNat encNat) (g s)))
      (encPair encNat encP) encBits (fun s => (encNat s.1).length + Bs s.2) := by
    let T (s : ℕ × (ℕ × α)) : ℕ := (encNat s.1).length + Bs s.2
    let T4 (s : ℕ × (ℕ × α)) : ℕ := 4 * (T s + 1)
    have hlogT : ∀ s, Nat.log2 (encPair encNat encP s).length ≤ T4 s := fun s => by
      have h1 : (encPair encNat encP s).length =
          2 * (encNat s.1).length + 1 + (encP s.2).length := by simp
      have h2 := bg_log2_pair_len_le (encNat s.1).length (encP s.2).length
      have h3 := hlog s.2; dsimp only [T4, T]; rw [h1]; omega
    have hr : ComputableInSpace Prod.fst (encPair encNat encP) encNat T4 :=
      (computableInSpace_lift_fst (encR := encNat) hlog).weaken
        (.of_le_linear 1 0 fun s => by dsimp only [T4, T]; omega)
    have hS' : ComputableInSpace (fun s : ℕ × (ℕ × α) =>
        f (κ s.2.2) + d * (Nat.log2 (enc s.2.2).length + 1)) (encPair encNat encP) encNat T4 :=
      (computableInSpace_lift_snd (encR := encNat) hS hlog).weaken
        (.of_le_linear 1 0 fun s => by dsimp only [T4, T]; omega)
    have hN' : ComputableInSpace (fun s : ℕ × (ℕ × α) =>
        cfgCount (Fintype.card State) k (enc s.2.2).length
          (f (κ s.2.2) + d * (Nat.log2 (enc s.2.2).length + 1))) (encPair encNat encP) encNat T4 :=
      (computableInSpace_lift_snd (encR := encNat) hN hlog).weaken
        (.of_le_linear 1 0 fun s => by dsimp only [T4, T]; omega)
    have hc' : ComputableInSpace (fun s : ℕ × (ℕ × α) => cClamp s.2) (encPair encNat encP)
        encNat T4 :=
      (computableInSpace_lift_snd (encR := encNat) hcClamp hlog).weaken
        (.of_le_linear 1 0 fun s => by dsimp only [T4, T]; omega)
    have hinp' : ComputableInLogSpace (fun s : ℕ × (ℕ × α) => enc s.2.2)
        (encPair encNat encP) encBits :=
      hinp.comp (ComputableInLogSpace.snd encNat encP)
    have hinp_len' : ∀ s, (enc s.2.2).length ≤ (encPair encNat encP s).length := fun s => by
      have := hinp_len s.2; simp only [length_encPair]; omega
    obtain ⟨c_s, hc_s⟩ := hSle
    have hbl := computableInSpace_univBranchLeaf M hinp' hinp_len' hS' hS' hN' hc' hr
      ⟨c_s, fun s => by have := hc_s s.2; dsimp only [T4, T]; nlinarith⟩
      ⟨c_s, fun s => by have := hc_s s.2; dsimp only [T4, T]; nlinarith⟩ hlogT
    have hfr := budget_comp_linear (ComputableInSpace.frame encBits)
      (hbl.of_enc_eq fun _ => rfl)
    exact hfr.weaken (.of_le_linear 4 4 fun s => by dsimp only [T4, T]; omega)
  obtain ⟨tg, cg, htg, _⟩ := hg_sp
  have hmap := ComputableInPL.mapRange (κ := fun p : ℕ × α => κ p.2)
    (F := F) (c := d + 4) (cg := cg) hF_comp hm htg
  exact hmap.congr_fun fun p => by
    unfold univBlockTable
    dsimp only
    by_cases hc : p.1 < cfgCount (Fintype.card State) k (enc p.2).length
        (f (κ p.2) + d * (Nat.log2 (enc p.2).length + 1))
    · simp only [hc, ↓reduceIte]
      have hcl : cClamp p = p.1 := by
        dsimp only [cClamp]
        have hle := bg_encNat_len_mono (le_of_lt hc)
        simp only [hle, ↓reduceIte]
      simp [g, hcl]
    · simp [hc]

end Papers.arxiv_2208_12543
