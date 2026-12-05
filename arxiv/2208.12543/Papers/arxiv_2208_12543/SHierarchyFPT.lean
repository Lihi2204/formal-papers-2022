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

public import Papers.arxiv_2208_12543.SHierarchySim
public import CslibFrontier.Computability.Complexity.Parameterized
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FPT Time Complexity for `lem:fat-compute` and Optimal `k`-Fat Elimination Trees

This module combines the polynomial-time transition machine (`SHierarchyStep`) with the
stack-machine simulation (`SHierarchySim`) and an explicit polynomial bound on intermediate
encoded state lengths (`stateOk_enc_length_le`) to prove:
- **`lem_fat_compute`**: `dfsFindFatElim` is `ComputableInFPTTime` parameterized by `k + d`.
- **`computableInFPTTime_findOptimalFatElim`**: for every fixed `d ≥ 1`, `findOptimalFatElim d` is
  `ComputableInFPTTime` parameterized by `graphDFoldVertexCoverNum d`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Part 1: Top-level simulation for `dfsFindFatElim` and `findOptimalFatElim` -/

private def topStepBound (d k : ℕ) : ℕ :=
  match d with
  | 0 => 1
  | 1 => 1
  | d'' + 2 => branchStepBound (solveStepBound d'' k) (dfsObsBound d'' k) k + 1

private lemma topStepBound_mono_k (d : ℕ) {a b : ℕ} (hab : a ≤ b) :
    topStepBound d a ≤ topStepBound d b := by
  have hbr_m : ∀ {S₁ S₂ B₁ B₂ r₁ r₂ : ℕ}, S₁ ≤ S₂ → B₁ ≤ B₂ → r₁ ≤ r₂ →
      branchStepBound S₁ B₁ r₁ ≤ branchStepBound S₂ B₂ r₂ := by
    intro S₁ S₂ B₁ B₂ r₁ r₂ hS hB hr
    have hsame : ∀ r, branchStepBound S₁ B₁ r ≤ branchStepBound S₂ B₂ r := by
      intro r; induction r with
      | zero => dsimp [branchStepBound_zero, branchStepBound_succ]; omega
      | succ r ih =>
        dsimp [branchStepBound_zero, branchStepBound_succ]
        have := Nat.mul_le_mul hB (Nat.add_le_add_right ih 1)
        omega
    have hinc : ∀ u v, u ≤ v → branchStepBound S₂ B₂ u ≤ branchStepBound S₂ B₂ v := by
      intro u v huv
      induction huv with
      | refl => exact le_rfl
      | @step m _ ihm =>
        refine ihm.trans ?_
        dsimp [branchStepBound_zero, branchStepBound_succ]
        cases hB0 : B₂ with
        | zero => cases m <;> dsimp [branchStepBound_zero, branchStepBound_succ] <;> omega
        | succ B' =>
          have h1 : 1 * (branchStepBound S₂ (B' + 1) m + 1) ≤
              (B' + 1) * (branchStepBound S₂ (B' + 1) m + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
    exact (hsame r₁).trans (hinc r₁ r₂ hr)
  have hobs_m : ∀ (d' : ℕ) {u v : ℕ}, u ≤ v → dfsObsBound d' u ≤ dfsObsBound d' v := by
    intro d'
    induction d' with
    | zero => intro u v huv; dsimp [dfsObsBound_zero, dfsObsBound_succ]; omega
    | succ d' ih =>
      intro u v huv
      dsimp only [dfsObsBound_zero, dfsObsBound_succ]
      have hbrO : ∀ {x₁ x₂ r₁ r₂ : ℕ}, x₁ ≤ x₂ → r₁ ≤ r₂ →
          branchObsBound x₁ r₁ ≤ branchObsBound x₂ r₂ := by
        intro x₁ x₂ r₁ r₂ hx hr
        have hs : ∀ r, branchObsBound x₁ r ≤ branchObsBound x₂ r := by
          intro r; induction r with
          | zero => exact hx
          | succ r ihr =>
            dsimp [branchObsBound_zero, branchObsBound_succ]
            have := Nat.mul_le_mul hx ihr; omega
        have hi : ∀ p q, p ≤ q → branchObsBound x₂ p ≤ branchObsBound x₂ q := by
          intro p q hpq; induction hpq with
          | refl => exact le_rfl
          | @step m _ ihm =>
            refine ihm.trans ?_
            dsimp [branchObsBound_zero, branchObsBound_succ]
            cases hx2 : x₂ with
            | zero => cases m <;> simp [branchObsBound_zero, branchObsBound_succ]
            | succ x' =>
              have : 1 * branchObsBound (x' + 1) m ≤ (x' + 1) * branchObsBound (x' + 1) m :=
                Nat.mul_le_mul_right _ (by omega)
              omega
        exact (hs r₁).trans (hi r₁ r₂ hr)
      have h1 := hbrO (ih huv) huv
      have h2 : 2 ^ ((d' + 2) * u) + 1 ≤ 2 ^ ((d' + 2) * v) + 1 :=
        Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ huv)) 1
      exact max_le_max h2 (Nat.mul_le_mul h1 h2)
  have hsol_m : ∀ (d' : ℕ) {u v : ℕ}, u ≤ v → solveStepBound d' u ≤ solveStepBound d' v := by
    intro d'
    induction d' with
    | zero => intro _ _ _; exact le_rfl
    | succ d' ih =>
      intro u v huv
      dsimp [solveStepBound_zero, solveStepBound_succ]
      exact Nat.add_le_add_left (hbr_m (ih huv) (hobs_m d' huv) huv) 2
  cases d with
  | zero => exact le_rfl
  | succ d' =>
    cases d' with
    | zero => exact le_rfl
    | succ d'' =>
      dsimp [topStepBound]
      exact Nat.add_le_add_right (hbr_m (hsol_m d'' hab) (hobs_m d'' hab) hab) 1

private def topStepBoundSum (m : ℕ) : ℕ :=
  (List.range (m + 1)).foldl (fun acc d => max acc (topStepBound d m)) 0

private lemma le_topStepBoundSum {d k m : ℕ} (hd : d ≤ m) (hk : k ≤ m) :
    topStepBound d k ≤ topStepBoundSum m := by
  have hfold : ∀ (L : List ℕ) (init : ℕ),
      init ≤ L.foldl (fun acc i => max acc (topStepBound i m)) init ∧
      ∀ x ∈ L, topStepBound x m ≤ L.foldl (fun acc i => max acc (topStepBound i m)) init := by
    intro L
    induction L with
    | nil => intro init; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons a xs ih =>
      intro init
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max init (topStepBound a m))
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx'
  have h1 := (hfold (List.range (m + 1)) 0).2 d (List.mem_range.mpr (by omega))
  exact (topStepBound_mono_k d hk).trans h1

private lemma sim_dfsFind_core (d : ℕ) (G : Cslib.Complexity.Graph) (k : ℕ) (autoInc : Bool) :
    ∃ (t : ℕ) (res : FatElimData ⊕ List ℕ), t ≤ topStepBound d k * (G.vertices.length + 1) ∧
      res.getLeft? = dfsFindFatElim d G k ∧
      fatStep^[t] (some (((G, k), (d, autoInc)), (fatInitTask d G k, []))) =
        some (((G, k), (d, autoInc)), (Sum.inr (Sum.inr res), [])) ∧
      ∀ n ≤ t, ∃ st,
        fatStep^[n] (some (((G, k), (d, autoInc)), (fatInitTask d G k, []))) = some st ∧
        StateOk G d k st := by
  cases d with
  | zero =>
    dsimp only [fatInitTask_eq, dfsFindFatElim_eq]
    simp only [beq_self_eq_true, ↓reduceIte]
    split_ifs with h
    · refine ⟨0, Sum.inl [], by simp, rfl, rfl, fun n hn => ?_⟩
      rcases Nat.le_zero.mp hn with rfl
      exact ⟨_, rfl, rfl, le_rfl, rfl, ⟨by simp, fun _ h => nomatch h⟩, by simp,
        fun _ h => nomatch h⟩
    · refine ⟨0, Sum.inr [], by simp, rfl, rfl, fun n hn => ?_⟩
      rcases Nat.le_zero.mp hn with rfl
      exact ⟨_, rfl, rfl, le_rfl, rfl, ⟨by simp, fun _ h => nomatch h⟩, by simp,
        fun _ h => nomatch h⟩
  | succ d' =>
    cases d' with
    | zero =>
      have hne0 : (1 == 0) = false := rfl
      have heq1 : (1 == 1) = true := rfl
      dsimp only [fatInitTask_eq, dfsFindFatElim_eq]
      rw [hne0, heq1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with h
      · refine ⟨0, Sum.inl [(0, G.vertices.dedup)], by simp, rfl, rfl, fun n hn => ?_⟩
        rcases Nat.le_zero.mp hn with rfl
        refine ⟨_, rfl, rfl, le_rfl, rfl, ⟨by simp, fun e he => ?_⟩, by simp, fun _ h => nomatch h⟩
        rw [List.mem_singleton.mp he]
        exact ⟨by simp, list_dedup_length_le _, fun v hv => Or.inl (list_dedup_subset _ hv)⟩
      · refine ⟨0, Sum.inr [], by simp, rfl, rfl, fun n hn => ?_⟩
        rcases Nat.le_zero.mp hn with rfl
        exact ⟨_, rfl, rfl, le_rfl, rfl, ⟨by simp, fun _ h => nomatch h⟩, by simp,
          fun _ h => nomatch h⟩
    | succ d'' =>
      have hne0 : (d'' + 1 + 1 == 0) = false := by simp
      have hne1 : (d'' + 1 + 1 == 1) = false := by simp
      have hsub : d'' + 1 + 1 - 2 = d'' := by omega
      dsimp only [fatInitTask_eq, dfsFindFatElim_eq]
      rw [hne0, hne1, hsub]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hemp
      · refine ⟨0, Sum.inl [], by simp, rfl, rfl, fun n hn => ?_⟩
        rcases Nat.le_zero.mp hn with rfl
        exact ⟨_, rfl, rfl, le_rfl, rfl, ⟨by simp, fun _ h => nomatch h⟩, by simp,
          fun _ h => nomatch h⟩
      · obtain ⟨_, hBr⟩ := sim_solve_and_branch G (d'' + 2) k autoInc d'' (by omega)
        obtain ⟨t, ht_pos, ht_le, ht_eq, ht_ok⟩ := hBr k G.vertices.dedup [] [] le_rfl
          (List.nodup_dedup _) (fun v hv => list_dedup_subset _ hv) List.nodup_nil
          (fun _ h => nomatch h) (fun _ h => nomatch h) (by simp; nlinarith)
        have hlen : G.vertices.dedup.length ≤ G.vertices.length := list_dedup_length_le _
        refine ⟨t, dfsBranchFat d'' G k G.vertices.dedup k [], ?_, ?_, ht_eq, ht_ok⟩
        · dsimp only [topStepBound]
          have := Nat.mul_le_mul_left (branchStepBound (solveStepBound d'' k) (dfsObsBound d'' k) k)
            (Nat.add_le_add_right hlen 1)
          nlinarith
        · cases dfsBranchFat d'' G k G.vertices.dedup k [] <;> rfl

private lemma stateOk_mono_k {G : Cslib.Complexity.Graph} {d k₁ k₂ : ℕ} {st : FatState}
    (hk : k₁ ≤ k₂) (h : StateOk G d k₁ st) : StateOk G d k₂ st := by
  obtain ⟨hG, hkle, hd, htask, hslen, hfr⟩ := h
  refine ⟨hG, hkle.trans hk, hd, ?_, ?_, fun f hf => ?_⟩
  · cases hst : st.2.1 with
    | inl p => rw [hst] at htask; exact htask
    | inr t =>
      rw [hst] at htask
      cases t with
      | inl b => exact ⟨htask.1, htask.2.1.trans hk, htask.2.2⟩
      | inr r => cases r <;> exact htask
  · exact hslen.trans (by nlinarith)
  · have hff := hfr f hf
    cases f with
    | inl wm => exact hff
    | inr f' => cases f' with
      | inl cf => exact ⟨hff.1, hff.2.1.trans hk, hff.2.2⟩
      | inr bf => exact ⟨hff.1, hff.2.1.trans hk, hff.2.2⟩

private lemma sim_findOptimal_loop {d : ℕ} (hd : 1 ≤ d) (G : Cslib.Complexity.Graph) :
    let kStar := graphDFoldVertexCoverNum d G
    ∀ k ≤ kStar, ∃ t : ℕ,
        t ≤ (kStar - k + 1) * (topStepBound d kStar * (G.vertices.length + 1) + 1) ∧
        (∃ T : FatElimData, fatStep^[t] (some (((G, k), (d, true)), (fatInitTask d G k, []))) =
            some (((G, kStar), (d, true)), (Sum.inr (Sum.inr (Sum.inl T)), [])) ∧
          (kStar, T) = findOptimalFatElim d G) ∧
        ∀ n ≤ t, ∃ st, fatStep^[n] (some (((G, k), (d, true)), (fatInitTask d G k, []))) = some st ∧
          StateOk G d kStar st := by
  dsimp only
  set kStar := graphDFoldVertexCoverNum d G
  have hvc_le : kStar ≤ G.vertices.dedup.length := by
    have hcard : Nat.card {v : ℕ // v ∈ G.vertices} = G.vertices.dedup.length := by
      rw [Nat.card_eq_fintype_card]
      have hfin : Fintype.card {v : ℕ // v ∈ G.vertices} = G.vertices.toFinset.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)
      rw [hfin, ← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
    have hhas : HasDFoldVertexCoverLe d G.induced (Nat.card {v : ℕ // v ∈ G.vertices}) :=
      hasDFoldVertexCoverLe_card hd G.induced
    rw [hcard] at hhas
    exact (graphDFoldVertexCoverNum_le_iff hd).mpr hhas
  have hopt_eq : ∀ T, dfsFindFatElim d G kStar = some T → (kStar, T) = findOptimalFatElim d G := by
    intro T hT
    have hgo : ∀ fuel k, (∀ j < k, dfsFindFatElim d G j = none) → k ≤ kStar → kStar ≤ k + fuel →
        findOptimalFatElim.go d G fuel k = (kStar, T) := by
      intro fuel
      induction fuel with
      | zero =>
        intro k _ hk1 hk2
        have hkeq : k = kStar := by omega
        subst hkeq
        simp [findOptimalFatElim.go_zero, hT]
      | succ fuel ih =>
        intro k hprev hk1 hk2
        dsimp only [findOptimalFatElim.go_zero, findOptimalFatElim.go_succ]
        by_cases hkeq : k = kStar
        · subst hkeq; simp [hT]
        · have hnone : dfsFindFatElim d G k = none := by
            cases hf : dfsFindFatElim d G k with
            | none => rfl
            | some T' =>
              have hle := (dfsFindFatElim_isSome_iff hd G k).mp (by simp [hf])
              omega
          rw [hnone]
          exact ih (k + 1) (fun j hj => by
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | rfl
            · exact hprev j h
            · exact hnone) (by omega) (by omega)
    exact (hgo G.vertices.dedup.length 0 (fun _ h => nomatch h) (Nat.zero_le _) (by omega)).symm
  intro k hk
  suffices hgap : ∀ gap k, k + gap = kStar →
      ∃ t : ℕ, t ≤ (gap + 1) * (topStepBound d kStar * (G.vertices.length + 1) + 1) ∧
        (∃ T : FatElimData, fatStep^[t] (some (((G, k), (d, true)), (fatInitTask d G k, []))) =
            some (((G, kStar), (d, true)), (Sum.inr (Sum.inr (Sum.inl T)), [])) ∧
          (kStar, T) = findOptimalFatElim d G) ∧
        ∀ n ≤ t, ∃ st, fatStep^[n] (some (((G, k), (d, true)), (fatInitTask d G k, []))) = some st ∧
          StateOk G d kStar st by
    exact hgap (kStar - k) k (by omega)
  intro gap
  induction gap with
  | zero =>
    intro k hk
    have hkeq : k = kStar := by omega
    subst hkeq
    obtain ⟨t, res, ht_le, hres_eq, ht_eq, ht_ok⟩ := sim_dfsFind_core d G kStar true
    have hsome := dfsFindFatElim_complete hd G kStar le_rfl
    cases res with
    | inr obs => rw [← hres_eq] at hsome; simp at hsome
    | inl T => refine ⟨t, by simp; omega, ⟨T, ht_eq, hopt_eq T hres_eq.symm⟩, ht_ok⟩
  | succ gap ih =>
    intro k hk
    obtain ⟨t1, res, ht1_le, hres_eq, ht1_eq, ht1_ok⟩ := sim_dfsFind_core d G k true
    have hnone : dfsFindFatElim d G k = none := by
      cases hf : dfsFindFatElim d G k with
      | none => rfl
      | some T' =>
        have hle := (dfsFindFatElim_isSome_iff hd G k).mp (by simp [hf])
        omega
    cases res with
    | inl T => rw [hnone] at hres_eq; simp at hres_eq
    | inr obs =>
      have hk_lt : k < G.vertices.dedup.length := by omega
      have hstepN : fatStep (some (((G, k), (d, true)), (Sum.inr (Sum.inr (Sum.inr obs)), []))) =
          some (((G, k + 1), (d, true)), (fatInitTask d G (k + 1), [])) := by
        simp [fatStep_some, fatStepReturn_eq, hk_lt]
      obtain ⟨t2, ht2_le, ⟨T, ht2_eq, hTeq⟩, ht2_ok⟩ := ih (k + 1) (by omega)
      have ht1_ok' : ∀ n ≤ t1, ∃ st,
          fatStep^[n] (some (((G, k), (d, true)), (fatInitTask d G k, []))) = some st ∧
          StateOk G d kStar st := fun n hn =>
        let ⟨st, h1, h2⟩ := ht1_ok n hn
        ⟨st, h1, stateOk_mono_k (by omega) h2⟩
      have heq12 : fatStep^[t1 + 1] (some (((G, k), (d, true)), (fatInitTask d G k, []))) =
          some (((G, k + 1), (d, true)), (fatInitTask d G (k + 1), [])) := by
        rw [Function.iterate_succ_apply', ht1_eq, hstepN]
      have hok12 : ∀ n ≤ t1 + 1, ∃ st,
          fatStep^[n] (some (((G, k), (d, true)), (fatInitTask d G k, []))) = some st ∧
          StateOk G d kStar st := by
        intro n hn
        rcases Nat.le_succ_iff.mp hn with hle | rfl
        · exact ht1_ok' n hle
        · rw [heq12]; exact ht2_ok 0 (Nat.zero_le _)
      obtain ⟨heq_all, hok_all⟩ := iterate_comp_ok fatStep
        (P := fun s => ∃ st, s = some st ∧ StateOk G d kStar st)
        ⟨heq12, hok12⟩ ⟨ht2_eq, ht2_ok⟩
      have htop_le : topStepBound d k ≤ topStepBound d kStar := topStepBound_mono_k d (by omega)
      have ht1_le' : t1 ≤ topStepBound d kStar * (G.vertices.length + 1) :=
        ht1_le.trans (Nat.mul_le_mul_right _ htop_le)
      refine ⟨t1 + 1 + t2, ?_, ⟨T, heq_all, hTeq⟩, hok_all⟩
      calc t1 + 1 + t2
          ≤ (topStepBound d kStar * (G.vertices.length + 1) + 1) +
            (gap + 1) * (topStepBound d kStar * (G.vertices.length + 1) + 1) := by omega
        _ = (gap + 1 + 1) * (topStepBound d kStar * (G.vertices.length + 1) + 1) := by ring

/-! ### Part 2: Polynomial encoded-state-size bound from `StateOk` -/

private lemma length_encNat_le_self (n : ℕ) : (encNat n).length ≤ n := by
  rw [length_encNat_eq_size]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private lemma length_encPair_eq {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (p : α × β) : (encPair ea eb p).length = 2 * (ea p.1).length + 1 + (eb p.2).length :=
  length_encPair p

private lemma length_encSum_inl {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool) (a : α) :
    (encSum ea eb (Sum.inl a)).length = (ea a).length + 1 := rfl

private lemma length_encSum_inr {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool) (b : β) :
    (encSum ea eb (Sum.inr b)).length = (eb b).length + 1 := rfl

private lemma stateOk_enc_length_le {G : Cslib.Complexity.Graph} {d kmax : ℕ} {st : FatState}
    (h : StateOk G d kmax st) :
    (encOption encFatState (some st)).length ≤
      400 * (d + 2) ^ 3 * (kmax + 2) ^ 2 * ((encGraph G).length + 1) ^ 4 := by
  set N := (encGraph G).length
  set B3 := (d + 2) ^ 2 * (kmax + 2) * (N + 1) ^ 3
  set B4 := (d + 2) ^ 2 * (kmax + 2) * (N + 1) ^ 4
  set B5 := (d + 2) ^ 3 * (kmax + 2) ^ 2 * (N + 1) ^ 4
  have hVenc : (encList encNat G.vertices).length ≤ N := by
    have hGeq : encGraph G =
        encPair (encList encNat) (encList (encPair encNat encNat)) (G.vertices, G.edges) := rfl
    rw [show N = (encGraph G).length from rfl, hGeq]
    exact fst_length_le_encPair _ _ (G.vertices, G.edges)
  have hVlen : G.vertices.length ≤ N := (length_encList_ge_length encNat G.vertices).trans hVenc
  have hVert : ∀ v, VertOk G v → (encNat v).length ≤ N := by
    intro v hv
    rcases hv with hvG | rfl
    · exact (mem_encList_length_le encNat hvG).trans hVenc
    · simp
  have hList : ∀ B L, ListOk G B L → (encList encNat L).length ≤ B * (2 * N + 4) + 2 := by
    intro B L hL
    calc (encList encNat L).length
        ≤ L.length * (2 * N + 4) + 2 :=
          length_encList_le_mul encNat L N fun v hv => hVert v (hL.2 v hv)
      _ ≤ B * (2 * N + 4) + 2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hL.1) 2
  have hListN1 : ∀ L, ListOk G (G.vertices.length + 1) L →
      (encList encNat L).length ≤ 6 * (N + 1) ^ 2 := fun L hL => by
    have h1 := hList (G.vertices.length + 1) L hL
    have h2 : (G.vertices.length + 1) * (2 * N + 4) ≤ (N + 1) * (4 * (N + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : (N + 1) * (4 * (N + 1)) = 4 * (N + 1) ^ 2 := by ring
    have h4 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 (N + 1) (by omega)
    omega
  have hListN : ∀ L, ListOk G G.vertices.length L →
      (encList encNat L).length ≤ 6 * (N + 1) ^ 2 := fun L hL =>
    hListN1 L ⟨hL.1.trans (Nat.le_succ _), hL.2⟩
  obtain ⟨hG, hk, hd, htask, hslen, hfr⟩ := h
  have hd2_ge : 4 ≤ (d + 2) ^ 2 := by
    have : 2 * 2 ≤ (d + 2) * (d + 2) := Nat.mul_le_mul (by omega) (by omega)
    simpa [pow_two] using this
  have hN1_le2 : N + 1 ≤ (N + 1) ^ 2 := by
    rw [pow_two]; exact Nat.le_mul_of_pos_right (N + 1) (by omega)
  have hN2_le3 : (N + 1) ^ 2 ≤ (N + 1) ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hN3_le4 : (N + 1) ^ 3 ≤ (N + 1) ^ 4 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hTree : ∀ T, TreeOk G d T →
      (encFatElimData T).length ≤ 25 * ((d + 2) ^ 2 * (N + 1) ^ 3) := by
    intro T hT
    dsimp only [encFatElimData_eq]
    have hTlen : T.length ≤ (d + 2) * (N + 1) := by
      have h1 : T.length ≤ (d + 2) * G.vertices.length + 1 := hT.1
      have h2 : (d + 2) * G.vertices.length ≤ (d + 2) * N := Nat.mul_le_mul_left _ hVlen
      have h3 : (d + 2) * (N + 1) = (d + 2) * N + (d + 2) := by ring
      omega
    have hEnt : ∀ e ∈ T, (encPair encNat (encList encNat) e).length ≤
        2 * ((d + 2) * (N + 1)) + 2 + 6 * (N + 1) ^ 2 := by
      intro e he
      rw [length_encPair_eq]
      have hp : (encNat e.1).length ≤ (d + 2) * (N + 1) :=
        (length_encNat_le_self e.1).trans ((hT.2 e he).1.trans hTlen)
      have hb := hListN e.2 (hT.2 e he).2
      omega
    have h1 := length_encList_le_mul (encPair encNat (encList encNat)) T
      (2 * ((d + 2) * (N + 1)) + 2 + 6 * (N + 1) ^ 2) hEnt
    have hM : 2 * (2 * ((d + 2) * (N + 1)) + 2 + 6 * (N + 1) ^ 2) + 4 ≤
        24 * ((d + 2) * (N + 1) ^ 2) := by
      have hdn : (d + 2) * (N + 1) ≤ (d + 2) * (N + 1) ^ 2 := Nat.mul_le_mul_left _ hN1_le2
      have hnn : (N + 1) ^ 2 ≤ (d + 2) * (N + 1) ^ 2 :=
        Nat.le_mul_of_pos_left _ (by omega)
      have h1' : 1 ≤ (d + 2) * (N + 1) ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      omega
    have h2 : T.length * (2 * (2 * ((d + 2) * (N + 1)) + 2 + 6 * (N + 1) ^ 2) + 4) + 2 ≤
        ((d + 2) * (N + 1)) * (24 * ((d + 2) * (N + 1) ^ 2)) + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul hTlen hM) 2
    have h3 : ((d + 2) * (N + 1)) * (24 * ((d + 2) * (N + 1) ^ 2)) =
        24 * ((d + 2) ^ 2 * (N + 1) ^ 3) := by ring
    have h4 : 4 ≤ (d + 2) ^ 2 * (N + 1) ^ 3 :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)) |>.trans' hd2_ge
    omega
  have hSolv : ∀ (p : ℕ × List ℕ), p.1 ≤ max d kmax → ListOk G G.vertices.length p.2 →
      (encPair encNat (encList encNat) p).length ≤
        2 * (d + kmax) + 2 + 6 * (N + 1) ^ 2 := by
    intro p ha hb
    rw [length_encPair_eq]
    have ha' : (encNat p.1).length ≤ d + kmax := (length_encNat_le_self p.1).trans (by omega)
    have hb' := hListN p.2 hb
    omega
  have hBr : ∀ (b : (ℕ × List ℕ) × (ℕ × List ℕ)), b.1.1 ≤ d → b.2.1 ≤ kmax →
      ListOk G G.vertices.length b.1.2 → ListOk G G.vertices.length b.2.2 →
      (encPair (encPair encNat (encList encNat)) (encPair encNat (encList encNat)) b).length ≤
        6 * (d + kmax) + 8 + 18 * (N + 1) ^ 2 := by
    intro b h1 h2 h3 h4
    rw [length_encPair_eq]
    have ha := hSolv b.1 (h1.trans (le_max_left d kmax)) h3
    have hb := hSolv b.2 (h2.trans (le_max_right d kmax)) h4
    omega
  have hDK_B3 : d + kmax ≤ B3 := by
    have h1 : d + kmax ≤ (d + 2) * (kmax + 2) := by
      have : (d + 2) * (kmax + 2) = d * kmax + 2 * d + 2 * kmax + 4 := by ring
      omega
    have h2 : (d + 2) * (kmax + 2) ≤ (d + 2) ^ 2 * (kmax + 2) :=
      Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
    exact (h1.trans h2).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have hN2_B3 : (N + 1) ^ 2 ≤ B3 :=
    hN2_le3.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
  have hN3_B4 : (N + 1) ^ 3 ≤ B4 :=
    hN3_le4.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
  have hN4_B4 : (N + 1) ^ 4 ≤ B4 :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have h8_B3 : 8 ≤ B3 := by
    have h1 : 4 * 2 ≤ (d + 2) ^ 2 * (kmax + 2) := Nat.mul_le_mul hd2_ge (by omega)
    exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have hB3_B4 : B3 ≤ B4 := Nat.mul_le_mul_left _ hN3_le4
  have hB4_B5 : B4 ≤ B5 := by
    have h1 : (d + 2) ^ 2 ≤ (d + 2) ^ 3 := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : kmax + 2 ≤ (kmax + 2) ^ 2 := by
      rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
  have hTree_B3 : ∀ T, TreeOk G d T → (encFatElimData T).length ≤ 25 * B3 := fun T hT => by
    have h1 := hTree T hT
    have h2 : (d + 2) ^ 2 * (N + 1) ^ 3 ≤ B3 := by
      have : (d + 2) ^ 2 * (N + 1) ^ 3 * 1 ≤ (d + 2) ^ 2 * (N + 1) ^ 3 * (kmax + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have heq : (d + 2) ^ 2 * (N + 1) ^ 3 * (kmax + 2) = B3 := by dsimp only [B3]; ring
      omega
    omega
  have hTaskLen : (encFatTask st.2.1).length ≤ 30 * B3 := by
    dsimp only [encFatTask_eq]
    cases ht : st.2.1 with
    | inl p =>
      rw [ht] at htask; rw [length_encSum_inl]
      have := hSolv p (htask.1.trans (le_max_left d kmax)) htask.2; omega
    | inr t =>
      rw [ht] at htask
      cases t with
      | inl b =>
        rw [length_encSum_inr, length_encSum_inl]
        have := hBr b htask.1 htask.2.1 htask.2.2.1 htask.2.2.2; omega
      | inr r =>
        cases r with
        | inl T =>
          rw [length_encSum_inr, length_encSum_inr, length_encSum_inl]
          have := hTree_B3 T htask; omega
        | inr obs =>
          rw [length_encSum_inr, length_encSum_inr, length_encSum_inr]
          have := hListN1 obs htask; omega
  have hFrameLen : ∀ f ∈ st.2.2, (encFatFrame f).length ≤ 120 * B4 := by
    intro f hf
    have hff := hfr f hf
    dsimp only [encFatFrame_eq]
    cases f with
    | inl wm =>
      rw [length_encSum_inl, length_encPair_eq]
      have hseen : (encList (encPair encNat encNat) wm.1).length ≤ 10 * (N + 1) ^ 3 := by
        have h1 := length_encList_le_mul (encPair encNat encNat) wm.1 (3 * N + 2) fun p hp => by
          rw [length_encPair_eq]
          have ha := hVert p.1 (hff.2.2 p hp).1
          have hb := hVert p.2 (hff.2.2 p hp).2
          omega
        have h2 : wm.1.length ≤ (N + 1) ^ 2 := by
          have ha : wm.1.length ≤ 1 + N * N :=
            hff.1.trans (Nat.add_le_add_left (Nat.mul_le_mul hVlen hVlen) 1)
          have hb : (N + 1) ^ 2 = N * N + 2 * N + 1 := by ring
          omega
        have h3 : wm.1.length * (2 * (3 * N + 2) + 4) + 2 ≤ (N + 1) ^ 2 * (8 * (N + 1)) + 2 :=
          Nat.add_le_add_right (Nat.mul_le_mul h2 (by omega)) 2
        have h4 : (N + 1) ^ 2 * (8 * (N + 1)) = 8 * (N + 1) ^ 3 := by ring
        have h5 : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow 3 (N + 1) (by omega)
        omega
      have hm : (encUnary wm.2).length ≤ N := by
        rw [encUnary_apply, List.length_replicate]
        exact hff.2.1.trans hVlen
      omega
    | inr f' =>
      cases f' with
      | inl cf =>
        rw [length_encSum_inr, length_encSum_inl, length_encPair_eq]
        have hcf2 := length_encPair_eq (encList (encList encNat)) (encList encFatElimData) cf.2
        have hbr := hBr cf.1 hff.1 hff.2.1 hff.2.2.1 hff.2.2.2.1
        have hpend : (encList (encList encNat) cf.2.1).length ≤ 18 * (N + 1) ^ 3 := by
          have h1 := length_encList_le_mul (encList encNat) cf.2.1 (6 * (N + 1) ^ 2) fun C hC =>
            hListN C (hff.2.2.2.2.2.1 C hC)
          have hM : 2 * (6 * (N + 1) ^ 2) + 4 ≤ 16 * (N + 1) ^ 2 := by
            have : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 (N + 1) (by omega)
            omega
          have h2 : cf.2.1.length * (2 * (6 * (N + 1) ^ 2) + 4) + 2 ≤
              (N + 1) * (16 * (N + 1) ^ 2) + 2 :=
            Nat.add_le_add_right (Nat.mul_le_mul
              ((hff.2.2.2.2.1.trans hVlen).trans (Nat.le_succ N)) hM) 2
          have h3 : (N + 1) * (16 * (N + 1) ^ 2) = 16 * (N + 1) ^ 3 := by ring
          have h4 : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow 3 (N + 1) (by omega)
          omega
        have hacc : (encList encFatElimData cf.2.2).length ≤ 28 * B4 := by
          have h1 := length_encList_le_mul encFatElimData cf.2.2
            (25 * ((d + 2) ^ 2 * (N + 1) ^ 3)) fun T hT => hTree T (hff.2.2.2.2.2.2.2 T hT)
          have hM : 2 * (25 * ((d + 2) ^ 2 * (N + 1) ^ 3)) + 4 ≤
              54 * ((d + 2) ^ 2 * (N + 1) ^ 3) := by
            have : 1 ≤ (d + 2) ^ 2 * (N + 1) ^ 3 :=
              Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
            omega
          have h2 : cf.2.2.length * (2 * (25 * ((d + 2) ^ 2 * (N + 1) ^ 3)) + 4) + 2 ≤
              (N + 1) * (54 * ((d + 2) ^ 2 * (N + 1) ^ 3)) + 2 :=
            Nat.add_le_add_right (Nat.mul_le_mul
              ((hff.2.2.2.2.2.2.1.trans hVlen).trans (Nat.le_succ N)) hM) 2
          have h3 : (N + 1) * (54 * ((d + 2) ^ 2 * (N + 1) ^ 3)) =
              54 * ((d + 2) ^ 2 * (N + 1) ^ 4) := by ring
          have h4 : 2 * ((d + 2) ^ 2 * (N + 1) ^ 4) ≤ B4 := by
            have hle : 2 * ((d + 2) ^ 2 * (N + 1) ^ 4) ≤ (kmax + 2) * ((d + 2) ^ 2 * (N + 1) ^ 4) :=
              Nat.mul_le_mul_right _ (by omega)
            have heq : (kmax + 2) * ((d + 2) ^ 2 * (N + 1) ^ 4) = B4 := by dsimp only [B4]; ring
            omega
          have h5 : 1 ≤ (d + 2) ^ 2 * (N + 1) ^ 4 :=
            Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
          omega
        omega
      | inr bf =>
        rw [length_encSum_inr, length_encSum_inr, length_encPair_eq]
        have hbf2 := length_encPair_eq (encList encNat) (encList encNat) bf.2
        have hbr := hBr bf.1 hff.1 hff.2.1 hff.2.2.1 hff.2.2.2.1
        have hp := hListN1 bf.2.1 hff.2.2.2.2.1
        have ha := hListN1 bf.2.2 hff.2.2.2.2.2
        omega
  have hStackLen : (encList encFatFrame st.2.2).length ≤ 245 * B5 := by
    have h1 := length_encList_le_mul encFatFrame st.2.2 (120 * B4) hFrameLen
    have hsl : st.2.2.length ≤ (d + 2) * (kmax + 2) := by
      have heq : (d + 2) * (kmax + 2) = (d + 1) * (kmax + 2) + (kmax + 2) := by ring
      omega
    have hM : 2 * (120 * B4) + 4 ≤ 244 * B4 := by omega
    have h2 : st.2.2.length * (2 * (120 * B4) + 4) + 2 ≤
        ((d + 2) * (kmax + 2)) * (244 * B4) + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul hsl hM) 2
    have h3 : ((d + 2) * (kmax + 2)) * (244 * B4) = 244 * B5 := by dsimp only [B4, B5]; ring
    omega
  have hHdrLen : (encPair (encPair encGraph encNat) (encPair encNat encBool) st.1).length ≤
      4 * N + 2 * kmax + 2 * d + 10 := by
    rw [length_encPair_eq, length_encPair_eq, length_encPair_eq, hG]
    have hk' : (encNat st.1.1.2).length ≤ kmax := (length_encNat_le_self _).trans hk
    have hd' : (encNat st.1.2.1).length ≤ d := (length_encNat_le_self _).trans (by omega)
    have hb' : (encBool st.1.2.2).length = 1 := by cases st.1.2.2 <;> rfl
    omega
  rw [encOption_some, List.length_cons]
  dsimp only [encFatState_eq]
  rw [length_encPair_eq]
  have hst2 := length_encPair_eq encFatTask (encList encFatFrame) st.2
  have hGoal : 400 * (d + 2) ^ 3 * (kmax + 2) ^ 2 * (N + 1) ^ 4 = 400 * B5 := by
    dsimp only [B5]; ring
  rw [hGoal]
  omega

/-! ### Part 3: Main FPT-time theorems (`lem_fat_compute` and `findOptimalFatElim`) -/

/-- **Lemma `lem:fat-compute` (Bodlaender–Groenland–Pilipczuk)**: Given a graph `G` and parameters
`k, d`, deciding whether `vc_d(G) ≤ k` and outputting a witnessing `k`-fat elimination tree of
depth `≤ d` (when one exists) is computable in FPT time parameterized by `k + d`. -/
public theorem lem_fat_compute :
    ComputableInFPTTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => dfsFindFatElim p.2 p.1.1 p.1.2)
      (encPair (encPair encGraph encNat) encNat) (encOption encFatElimData)
      (fun p => p.1.2 + p.2) := by
  let encIn := encPair (encPair encGraph encNat) encNat
  -- Choose stopping round `r p` via `Classical.choose` on `sim_dfsFind_core`
  have hsim (p : (Cslib.Complexity.Graph × ℕ) × ℕ) :=
    sim_dfsFind_core p.2 p.1.1 p.1.2 false
  let r : (Cslib.Complexity.Graph × ℕ) × ℕ → ℕ := fun p => Classical.choose (hsim p)
  have hr_spec (p : (Cslib.Complexity.Graph × ℕ) × ℕ) := Classical.choose_spec (hsim p)
  let l : (Cslib.Complexity.Graph × ℕ) × ℕ → ℕ := fun p =>
    400 * (p.2 + 2) ^ 3 * (p.1.2 + 2) ^ 2 * ((encGraph p.1.1).length + 1) ^ 4
  have hfin_eq : ∀ p,
      fatFinFind (fatStep^[r p] (fatInitFind p)) = dfsFindFatElim p.2 p.1.1 p.1.2 := by
    intro p
    obtain ⟨res, _, hres_eq, ht_eq, _⟩ := hr_spec p
    dsimp only [fatInitFind_eq]
    rw [ht_eq]
    cases res <;> simpa [fatFinFind_none, fatFinFind_some] using hres_eq
  have hl : ∀ p, ∀ n ≤ r p, (encOption encFatState (fatStep^[n] (fatInitFind p))).length ≤ l p := by
    intro p n hn
    obtain ⟨_, _, _, _, ht_ok⟩ := hr_spec p
    obtain ⟨st, hst, hok⟩ := ht_ok n hn
    dsimp only [fatInitFind_eq]
    rw [hst]
    exact stateOk_enc_length_le hok
  have hne : ∀ p, ∀ n < r p, encOption encFatState (fatStep^[n + 1] (fatInitFind p)) ≠ [] := by
    intro p n hn
    dsimp only [r] at hn
    obtain ⟨_, _, _, _, ht_ok⟩ := hr_spec p
    obtain ⟨st, hst, _⟩ := ht_ok (n + 1) (by omega)
    dsimp only [fatInitFind_eq]
    rw [hst, encOption_some]
    simp
  have hnil : ∀ p, encOption encFatState (fatStep^[r p + 1] (fatInitFind p)) = [] := by
    intro p
    obtain ⟨res, _, _, ht_eq, _⟩ := hr_spec p
    dsimp only [fatInitFind_eq]
    rw [Function.iterate_succ_apply', ht_eq]
    have hnone : fatStep (some (((p.1.1, p.1.2), (p.2, false)), (Sum.inr (Sum.inr res), []))) =
        none := by
      simp [fatStep_some, fatStepReturn_eq]
    rw [hnone, encOption_none]
  obtain ⟨c, exp, hcomp⟩ := exists_computableInTimeAndSpace_iterateWhile
    computableInPolyTime_fatInitFind computableInPolyTime_fatStep computableInPolyTime_fatFinFind
    hl hne hnil
  have hcomp' : ComputableInTimeAndSpace
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => dfsFindFatElim p.2 p.1.1 p.1.2)
      encIn (encOption encFatElimData)
      (fun p => c * (r p + 1) * (l p + (encIn p).length + 1) ^ exp)
      (fun p => c * (l p + (encIn p).length + 1) ^ exp) := by
    obtain ⟨k, State, hfin, tm, htm⟩ := hcomp
    exact ⟨k, State, hfin, tm, fun p => by dsimp only; rw [← hfin_eq p]; exact htm p⟩
  -- Bound time by `F (k + d) * (|encIn p| + 1) ^ (1 + 4 * exp)`
  let F : ℕ → ℕ := fun m =>
    c * (topStepBoundSum m + 1) * (400 * (m + 2) ^ 5 + 1) ^ exp
  refine (hcomp'.mono (fun p => ?_) (fun _ => le_rfl)).computableInFPTTime
    (F := F) (c := 1 + 4 * exp)
  set M := (encIn p).length
  set m := p.1.2 + p.2
  have hG_le : (encGraph p.1.1).length ≤ M :=
    (fst_length_le_encPair encGraph encNat p.1).trans
      (fst_length_le_encPair (encPair encGraph encNat) encNat p)
  have hV_le : p.1.1.vertices.length ≤ M := by
    have hVenc : (encList encNat p.1.1.vertices).length ≤ (encGraph p.1.1).length := by
      have hGeq : encGraph p.1.1 =
          encPair (encList encNat) (encList (encPair encNat encNat))
            (p.1.1.vertices, p.1.1.edges) := rfl
      rw [hGeq]; exact fst_length_le_encPair _ _ (p.1.1.vertices, p.1.1.edges)
    exact ((length_encList_ge_length encNat p.1.1.vertices).trans hVenc).trans hG_le
  have hr_le : r p + 1 ≤ (topStepBoundSum m + 1) * (M + 1) := by
    dsimp only [r]
    obtain ⟨_, ht_le, _, _, _⟩ := hr_spec p
    have htb : topStepBound p.2 p.1.2 ≤ topStepBoundSum m :=
      le_topStepBoundSum (by omega) (by omega)
    have h1 : topStepBound p.2 p.1.2 * (p.1.1.vertices.length + 1) ≤
        topStepBoundSum m * (M + 1) := Nat.mul_le_mul htb (by omega)
    nlinarith
  have hl_le : l p + M + 1 ≤ (400 * (m + 2) ^ 5 + 1) * (M + 1) ^ 4 := by
    dsimp only [l]
    have hpowG : ((encGraph p.1.1).length + 1) ^ 4 ≤ (M + 1) ^ 4 :=
      Nat.pow_le_pow_left (by omega) 4
    have hdm : (p.2 + 2) ^ 3 * (p.1.2 + 2) ^ 2 ≤ (m + 2) ^ 5 := by
      have h1 : (p.2 + 2) ^ 3 ≤ (m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h2 : (p.1.2 + 2) ^ 2 ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc (p.2 + 2) ^ 3 * (p.1.2 + 2) ^ 2 ≤ (m + 2) ^ 3 * (m + 2) ^ 2 := Nat.mul_le_mul h1 h2
        _ = (m + 2) ^ 5 := by ring
    have hM4 : M + 1 ≤ (M + 1) ^ 4 := by
      have h1 : 1 ≤ M + 1 := by omega
      have h2 : M + 1 ≤ (M + 1) ^ 2 := by nlinarith
      have h3 : (M + 1) ^ 2 ≤ (M + 1) ^ 3 := by nlinarith
      nlinarith
    have hmul : 400 * (p.2 + 2) ^ 3 * (p.1.2 + 2) ^ 2 * ((encGraph p.1.1).length + 1) ^ 4 ≤
        400 * (m + 2) ^ 5 * (M + 1) ^ 4 := by
      have h1 : 400 * ((p.2 + 2) ^ 3 * (p.1.2 + 2) ^ 2) ≤ 400 * (m + 2) ^ 5 :=
        Nat.mul_le_mul_left 400 hdm
      have h2 := Nat.mul_le_mul h1 hpowG
      linarith
    nlinarith
  calc c * (r p + 1) * (l p + M + 1) ^ exp
      ≤ c * ((topStepBoundSum m + 1) * (M + 1)) * ((400 * (m + 2) ^ 5 + 1) * (M + 1) ^ 4) ^ exp :=
        Nat.mul_le_mul (Nat.mul_le_mul_left c hr_le) (Nat.pow_le_pow_left hl_le exp)
    _ = F m * (M + 1) ^ (1 + 4 * exp) := by
        dsimp only [F]
        rw [mul_pow, ← pow_mul, pow_add, pow_one]
        ring

/-- For every fixed `d ≥ 1`, computing the exact `d`-fold vertex cover number `vc_d(G)` together
with a witnessing `vc_d(G)`-fat elimination tree of depth `≤ d` is computable in FPT time
parameterized by `vc_d(G)`. -/
public theorem computableInFPTTime_findOptimalFatElim {d : ℕ} (hd : 1 ≤ d) :
    ComputableInFPTTime (findOptimalFatElim d) encGraph (encPair encNat encFatElimData)
      (graphDFoldVertexCoverNum d) := by
  have hsim (G : Cslib.Complexity.Graph) := sim_findOptimal_loop hd G 0 (Nat.zero_le _)
  let r : Cslib.Complexity.Graph → ℕ := fun G => Classical.choose (hsim G)
  have hr_spec (G : Cslib.Complexity.Graph) := Classical.choose_spec (hsim G)
  let l : Cslib.Complexity.Graph → ℕ := fun G =>
    400 * (d + 2) ^ 3 * (graphDFoldVertexCoverNum d G + 2) ^ 2 * ((encGraph G).length + 1) ^ 4
  have hfin_eq : ∀ G, fatFinOpt (fatStep^[r G] (fatInitOpt d G)) = findOptimalFatElim d G := by
    intro G
    obtain ⟨_, ⟨T, ht_eq, hTeq⟩, _⟩ := hr_spec G
    dsimp only [fatInitOpt_eq]
    rw [ht_eq]
    simpa [fatFinOpt_none, fatFinOpt_some, fatFinFind_none, fatFinFind_some] using hTeq
  have hl : ∀ G, ∀ n ≤ r G,
      (encOption encFatState (fatStep^[n] (fatInitOpt d G))).length ≤ l G := by
    intro G n hn
    obtain ⟨_, _, ht_ok⟩ := hr_spec G
    obtain ⟨st, hst, hok⟩ := ht_ok n hn
    dsimp only [fatInitOpt_eq]
    rw [hst]
    exact stateOk_enc_length_le hok
  have hne : ∀ G, ∀ n < r G, encOption encFatState (fatStep^[n + 1] (fatInitOpt d G)) ≠ [] := by
    intro G n hn
    dsimp only [r] at hn
    obtain ⟨_, _, ht_ok⟩ := hr_spec G
    obtain ⟨st, hst, _⟩ := ht_ok (n + 1) (by omega)
    dsimp only [fatInitOpt_eq]
    rw [hst, encOption_some]
    simp
  have hnil : ∀ G, encOption encFatState (fatStep^[r G + 1] (fatInitOpt d G)) = [] := by
    intro G
    obtain ⟨_, ⟨T, ht_eq, _⟩, _⟩ := hr_spec G
    dsimp only [fatInitOpt_eq]
    rw [Function.iterate_succ_apply', ht_eq]
    have hnone : fatStep (some (((G, graphDFoldVertexCoverNum d G), (d, true)),
        (Sum.inr (Sum.inr (Sum.inl T)), []))) = none := by
      simp [fatStep_some, fatStepReturn_eq]
    rw [hnone, encOption_none]
  obtain ⟨c, exp, hcomp⟩ := exists_computableInTimeAndSpace_iterateWhile
    (computableInPolyTime_fatInitOpt d) computableInPolyTime_fatStep computableInPolyTime_fatFinOpt
    hl hne hnil
  have hcomp' : ComputableInTimeAndSpace (findOptimalFatElim d)
      encGraph (encPair encNat encFatElimData)
      (fun G => c * (r G + 1) * (l G + (encGraph G).length + 1) ^ exp)
      (fun G => c * (l G + (encGraph G).length + 1) ^ exp) := by
    obtain ⟨k, State, hfin, tm, htm⟩ := hcomp
    exact ⟨k, State, hfin, tm, fun G => by rw [← hfin_eq G]; exact htm G⟩
  let F : ℕ → ℕ := fun k =>
    c * ((k + 1) * (topStepBound d k + 1) + 1) * (400 * (d + 2) ^ 3 * (k + 2) ^ 2 + 1) ^ exp
  refine (hcomp'.mono (fun G => ?_) (fun _ => le_rfl)).computableInFPTTime
    (F := F) (c := 1 + 4 * exp)
  set N := (encGraph G).length
  set kStar := graphDFoldVertexCoverNum d G
  have hV_le : G.vertices.length ≤ N := by
    have hVenc : (encList encNat G.vertices).length ≤ N := by
      have hGeq : encGraph G =
          encPair (encList encNat) (encList (encPair encNat encNat)) (G.vertices, G.edges) := rfl
      rw [show N = (encGraph G).length from rfl, hGeq]
      exact fst_length_le_encPair _ _ (G.vertices, G.edges)
    exact (length_encList_ge_length encNat G.vertices).trans hVenc
  have hr_le : r G + 1 ≤ ((kStar + 1) * (topStepBound d kStar + 1) + 1) * (N + 1) := by
    dsimp only [r]
    obtain ⟨ht_le, _, _⟩ := hr_spec G
    have h1 : topStepBound d kStar * (G.vertices.length + 1) + 1 ≤
        (topStepBound d kStar + 1) * (N + 1) := by
      have := Nat.mul_le_mul_left (topStepBound d kStar) (Nat.add_le_add_right hV_le 1)
      nlinarith
    have h2 : (kStar - 0 + 1) * (topStepBound d kStar * (G.vertices.length + 1) + 1) ≤
        (kStar + 1) * ((topStepBound d kStar + 1) * (N + 1)) :=
      Nat.mul_le_mul_left _ h1
    nlinarith
  have hl_le : l G + N + 1 ≤ (400 * (d + 2) ^ 3 * (kStar + 2) ^ 2 + 1) * (N + 1) ^ 4 := by
    dsimp only [l]
    have hN4 : N + 1 ≤ (N + 1) ^ 4 := by
      have h1 : 1 ≤ N + 1 := by omega
      have h2 : N + 1 ≤ (N + 1) ^ 2 := by nlinarith
      have h3 : (N + 1) ^ 2 ≤ (N + 1) ^ 3 := by nlinarith
      nlinarith
    nlinarith
  calc c * (r G + 1) * (l G + N + 1) ^ exp
      ≤ c * (((kStar + 1) * (topStepBound d kStar + 1) + 1) * (N + 1)) *
          ((400 * (d + 2) ^ 3 * (kStar + 2) ^ 2 + 1) * (N + 1) ^ 4) ^ exp :=
        Nat.mul_le_mul (Nat.mul_le_mul_left c hr_le) (Nat.pow_le_pow_left hl_le exp)
    _ = F kStar * (N + 1) ^ (1 + 4 * exp) := by
        dsimp only [F]
        rw [mul_pow, ← pow_mul, pow_add, pow_one]
        ring

end Papers.arxiv_2208_12543
