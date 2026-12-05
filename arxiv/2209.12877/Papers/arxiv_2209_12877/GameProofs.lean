module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Dahiya, Meena Mahajan, "On (Simple)
   Decision Tree Rank", arXiv:2209.12877, https://arxiv.org/abs/2209.12877, DOI:
   https://doi.org/10.1016/j.tcs.2023.114177. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12877.ProverDelayerGame
public import Papers.arxiv_2209_12877.ConjDecisionTrees

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 9: Explicit Proofs Using Symmetric Prover–Delayer Games

Formalizes the symmetric game proofs in Section 9 (*Proofs using Prover-Delayer Games*) of Yogesh
Dahiya and Meena Mahajan, *"On (Simple) Decision Tree Rank"* (`arXiv:2209.12877`), under standard
Lean axioms:

* Explicit row-major Prover and Delayer strategies for `Tribes^d_{n, m}` and `Tribes_{n, m}`
  (`dualTribesProver`, `dualTribesDelayer`, `tribesProver`, `tribesDelayer`), re-proving
  Lemmas 4.3 and 4.5 via Theorem 3.1.
* Explicit row-major Prover and Delayer strategies for `AND_n ∘ Parity_m` (`andParityProver`,
  `andParityDelayer`), re-proving Lemmas 4.6 and 4.7 via Theorem 3.1.
* Game-based certificate-complexity Prover strategy (`lem_rank_cert_game_prover`) and composed
  function Prover / rank-guided Delayer strategies (`thm_compose_rank_game_strategies`).
-/

public section

open scoped BigOperators
open PaperLib Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2209_12877

/-! ## Section 9.1 & 9.2: Explicit Row-Major Strategies for `Tribes^d_{n, m}` and `Tribes_{n, m}` -/

private def firstFin? : {n : ℕ} → (p : Fin n → Prop) → [DecidablePred p] → Option (Fin n)
  | 0, _, _ => none
  | _ + 1, p, _ =>
    if p 0 then some 0 else (firstFin? (fun i ↦ p i.succ)).map Fin.succ

private theorem firstFin?_spec :
    ∀ {n : ℕ} {p : Fin n → Prop} [DecidablePred p] {i₀ : Fin n},
      firstFin? p = some i₀ → p i₀
  | 0, _, _, i₀, _ => i₀.elim0
  | _ + 1, p, _, i₀, h => by
    dsimp [firstFin?] at h
    split_ifs at h with h0
    · cases h; exact h0
    · cases hf : firstFin? (fun i ↦ p i.succ) with
      | none => simp [hf] at h
      | some j =>
        simp only [hf, Option.map_some, Option.some.injEq] at h
        rw [← h]
        exact firstFin?_spec (p := fun i ↦ p i.succ) hf

private theorem exists_firstFin?_eq_some :
    ∀ {n : ℕ} {p : Fin n → Prop} [DecidablePred p],
      (∃ i, p i) → ∃ i₀, firstFin? p = some i₀
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | _ + 1, p, _, ⟨i, hi⟩ => by
    dsimp [firstFin?]
    split_ifs with h0
    · exact ⟨0, rfl⟩
    · cases i using Fin.cases with
      | zero => exact (h0 hi).elim
      | succ j =>
        obtain ⟨j₀, hj₀⟩ := exists_firstFin?_eq_some (p := fun k ↦ p k.succ) ⟨j, hi⟩
        exact ⟨j₀.succ, by simp [hj₀]⟩

private theorem firstFin?_eq_some_of_min :
    ∀ {n : ℕ} {p : Fin n → Prop} [DecidablePred p] {i₀ : Fin n},
      p i₀ → (∀ i < i₀, ¬ p i) → firstFin? p = some i₀
  | 0, _, _, i₀, _, _ => i₀.elim0
  | _ + 1, p, _, i₀, hi₀, hmin => by
    dsimp [firstFin?]
    cases i₀ using Fin.cases with
    | zero => rw [ite_eq_left hi₀]
    | succ j =>
      rw [ite_eq_right (hmin 0 (Fin.succ_pos j))]
      have ih := firstFin?_eq_some_of_min (p := fun k ↦ p k.succ) hi₀
        (fun k hk ↦ hmin k.succ (Fin.succ_lt_succ_iff.mpr hk))
      rw [ih]; rfl

/-- Explicit row-major Prover strategy for `Tribes^d_{n, m}` (`submission.tex:1249-1258`):
scans rows `i : Fin n` in order, skips any row that already has a variable set to `true`, queries
the first unassigned variable in the row, and chooses `true` if the Delayer defers. -/
def dualTribesProver (n m : ℕ) : ProverStrategy (Fin (n * m)) :=
  fun hist ↦
    let ρ := historyToAssign hist
    match firstFin? (fun i : Fin n ↦
        (∀ j : Fin m, ρ (finProdFinEquiv (i, j)) ≠ some true) ∧
          ∃ j : Fin m, ρ (finProdFinEquiv (i, j)) = none) with
    | none => none
    | some i =>
      match firstFin? (fun j : Fin m ↦ ρ (finProdFinEquiv (i, j)) = none) with
      | none => none
      | some j => some (finProdFinEquiv (i, j), true)

/-- `dualTribesProver n m` is a valid Prover strategy for `graphRel (dualTribes n m)`. -/
theorem validProverStrategy_dualTribesProver (n m : ℕ) :
    ValidProverStrategy (graphRel (dualTribes n m)) (dualTribesProver n m) := by
  intro hist hnd
  let ρ := historyToAssign hist
  have hex_row : ∃ i : Fin n,
      (∀ j : Fin m, ρ (finProdFinEquiv (i, j)) ≠ some true) ∧
        ∃ j : Fin m, ρ (finProdFinEquiv (i, j)) = none := by
    by_contra! hall
    by_cases hdead : ∃ i : Fin n, ∀ j : Fin m, ρ (finProdFinEquiv (i, j)) = some false
    · obtain ⟨i₀, hi₀⟩ := hdead
      refine hnd (relDetermined_graphRel_iff.mpr fun x₁ x₂ ↦ ?_)
      have hv : ∀ x, dualTribes n m (ρ.fill x) = false := fun x ↦ by
        rw [← Bool.not_eq_true, dualTribes_eq_true_iff]
        push Not
        refine ⟨i₀, fun j ↦ ?_⟩
        rw [PartialAssignment.fill_of_eq_some (hi₀ j)]
        decide
      exact (hv x₁).trans (hv x₂).symm
    · push Not at hdead
      have hall_true : ∀ i : Fin n, ∃ j : Fin m, ρ (finProdFinEquiv (i, j)) = some true := by
        intro i
        by_contra! hnot_t
        obtain ⟨j₁, hj₁⟩ := hdead i
        have hsome : ρ (finProdFinEquiv (i, j₁)) ≠ none := hall i hnot_t j₁
        cases hv : ρ (finProdFinEquiv (i, j₁)) with
        | none => exact hsome hv
        | some b =>
          cases b
          · exact hj₁ hv
          · exact hnot_t j₁ hv
      refine hnd (relDetermined_graphRel_iff.mpr fun x₁ x₂ ↦ ?_)
      have hv : ∀ x, dualTribes n m (ρ.fill x) = true := fun x ↦ by
        rw [dualTribes_eq_true_iff]
        intro i
        obtain ⟨j, hj⟩ := hall_true i
        exact ⟨j, PartialAssignment.fill_of_eq_some hj x⟩
      exact (hv x₁).trans (hv x₂).symm
  dsimp [dualTribesProver]
  obtain ⟨i₀, hi₀⟩ := exists_firstFin?_eq_some hex_row
  have hspec_i := firstFin?_spec hi₀
  obtain ⟨j₀, hj₀⟩ := exists_firstFin?_eq_some hspec_i.2
  have hspec_j := firstFin?_spec hj₀
  rw [hi₀]; dsimp
  change ∃ i bP, (match firstFin? (fun j : Fin m ↦ ρ (finProdFinEquiv (i₀, j)) = none) with
      | none => none
      | some j => some (finProdFinEquiv (i₀, j), true)) = some (i, bP) ∧ _
  rw [hj₀]
  exact ⟨finProdFinEquiv (i₀, j₀), true, rfl, hspec_j⟩

/-- `dualTribesProver n m` restricts every Delayer strategy to at most `n` points. -/
theorem gameScore_dualTribesProver_le (n m : ℕ)
    (D : DelayerStrategy (Fin (n * m))) :
    gameScore (graphRel (dualTribes n m)) (dualTribesProver n m) D ≤ n := by
  let unsatRows (ρ : PartialAssignment (Fin (n * m))) : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ ∀ j : Fin m, ρ (finProdFinEquiv (i, j)) ≠ some true
  suffices haux : ∀ (fuel : ℕ) (hist : PlayHistory (Fin (n * m))),
      gameScoreAux (graphRel (dualTribes n m)) (dualTribesProver n m) D fuel hist ≤
        (unsatRows (historyToAssign hist)).card by
    rw [gameScore_eq_aux]
    exact (haux (Fintype.card (Fin (n * m))) []).trans
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  intro fuel
  induction fuel with
  | zero => simp
  | succ fuel ih =>
    intro hist
    rw [gameScoreAux_succ]
    split_ifs with hdet
    · exact Nat.zero_le _
    · dsimp [dualTribesProver]
      cases hfi : firstFin? (fun i : Fin n ↦
          (∀ j : Fin m, historyToAssign hist (finProdFinEquiv (i, j)) ≠ some true) ∧
            ∃ j : Fin m, historyToAssign hist (finProdFinEquiv (i, j)) = none) with
      | none => dsimp; exact Nat.zero_le _
      | some i₀ =>
        dsimp
        have hspec_i := firstFin?_spec hfi
        cases hfj : firstFin? (fun j : Fin m ↦
            historyToAssign hist (finProdFinEquiv (i₀, j)) = none) with
        | none => dsimp; exact Nat.zero_le _
        | some j₀ =>
          have hnone : historyToAssign hist (finProdFinEquiv (i₀, j₀)) = none :=
            firstFin?_spec hfj
          dsimp
          rw [ite_eq_left hnone]
          have hi₀_mem : i₀ ∈ unsatRows (historyToAssign hist) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hspec_i.1⟩
          cases D (historyToAssign hist) (finProdFinEquiv (i₀, j₀)) with
          | choose b =>
            refine (ih (hist ++ [(finProdFinEquiv (i₀, j₀), b)])).trans ?_
            rw [historyToAssign_append_singleton]
            refine Finset.card_le_card fun i hi ↦ ?_
            have hpost := (Finset.mem_filter.mp hi).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j htrue ↦ ?_⟩
            by_cases heq : finProdFinEquiv (i, j) = finProdFinEquiv (i₀, j₀)
            · rw [heq, hnone] at htrue; cases htrue
            · exact hpost j (by simpa [Function.update_of_ne heq] using htrue)
          | defer =>
            dsimp
            have ih_t := ih (hist ++ [(finProdFinEquiv (i₀, j₀), true)])
            rw [historyToAssign_append_singleton] at ih_t
            have hsub : unsatRows (Function.update (historyToAssign hist)
                (finProdFinEquiv (i₀, j₀)) (some true)) ⊆
                (unsatRows (historyToAssign hist)).erase i₀ := fun i hi ↦ by
              have hpost := (Finset.mem_filter.mp hi).2
              have hne_i : i ≠ i₀ := fun h ↦ hpost j₀ (by rw [h, Function.update_self])
              refine Finset.mem_erase.mpr ⟨hne_i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
                fun j htrue ↦ hpost j ?_⟩⟩
              have hne_p : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i₀, j₀) := fun he ↦
                hne_i (Prod.mk.inj (finProdFinEquiv.injective he)).1
              simpa [Function.update_of_ne hne_p] using htrue
            have hcard_le := Finset.card_le_card hsub
            have herase := Finset.card_erase_add_one hi₀_mem
            omega

/-- Explicit row-major Prover strategy for `Tribes_{n, m} = OR_n ∘ AND_m` (dual to
`dualTribesProver`, choosing `false` on defer). -/
def tribesProver (n m : ℕ) : ProverStrategy (Fin (n * m)) :=
  fun hist ↦
    let ρ := historyToAssign hist
    match firstFin? (fun i : Fin n ↦
        (∀ j : Fin m, ρ (finProdFinEquiv (i, j)) ≠ some false) ∧
          ∃ j : Fin m, ρ (finProdFinEquiv (i, j)) = none) with
    | none => none
    | some i =>
      match firstFin? (fun j : Fin m ↦ ρ (finProdFinEquiv (i, j)) = none) with
      | none => none
      | some j => some (finProdFinEquiv (i, j), false)

/-- `tribesProver n m` is valid and restricts every Delayer to at most `n` points on
`Tribes_{n, m}`. -/
theorem tribesProver_valid_and_ub (n m : ℕ) :
    ValidProverStrategy (graphRel (tribes n m)) (tribesProver n m) ∧
      ∀ D : DelayerStrategy (Fin (n * m)),
        gameScore (graphRel (tribes n m)) (tribesProver n m) D ≤ n := by
  refine ⟨fun hist hnd ↦ ?_, fun D ↦ ?_⟩
  · let ρ := historyToAssign hist
    have hex_row : ∃ i : Fin n,
        (∀ j : Fin m, ρ (finProdFinEquiv (i, j)) ≠ some false) ∧
          ∃ j : Fin m, ρ (finProdFinEquiv (i, j)) = none := by
      by_contra! hall
      by_cases hwin : ∃ i : Fin n, ∀ j : Fin m, ρ (finProdFinEquiv (i, j)) = some true
      · obtain ⟨i₀, hi₀⟩ := hwin
        refine hnd (relDetermined_graphRel_iff.mpr fun x₁ x₂ ↦ ?_)
        have hv : ∀ x, tribes n m (ρ.fill x) = true := fun x ↦ by
          rw [tribes_eq_true_iff']
          exact ⟨i₀, fun j ↦ PartialAssignment.fill_of_eq_some (hi₀ j) x⟩
        exact (hv x₁).trans (hv x₂).symm
      · push Not at hwin
        have hall_false : ∀ i : Fin n, ∃ j : Fin m, ρ (finProdFinEquiv (i, j)) = some false := by
          intro i
          by_contra! hnot_f
          obtain ⟨j₁, hj₁⟩ := hwin i
          have hsome : ρ (finProdFinEquiv (i, j₁)) ≠ none := hall i hnot_f j₁
          cases hv : ρ (finProdFinEquiv (i, j₁)) with
          | none => exact hsome hv
          | some b => cases b <;> [exact hnot_f j₁ hv; exact hj₁ hv]
        refine hnd (relDetermined_graphRel_iff.mpr fun x₁ x₂ ↦ ?_)
        have hv : ∀ x, tribes n m (ρ.fill x) = false := fun x ↦ by
          rw [tribes_eq_false_iff']
          intro i
          obtain ⟨j, hj⟩ := hall_false i
          exact ⟨j, PartialAssignment.fill_of_eq_some hj x⟩
        exact (hv x₁).trans (hv x₂).symm
    dsimp [tribesProver]
    obtain ⟨i₀, hi₀⟩ := exists_firstFin?_eq_some hex_row
    have hspec_i := firstFin?_spec hi₀
    obtain ⟨j₀, hj₀⟩ := exists_firstFin?_eq_some hspec_i.2
    rw [hi₀]; dsimp
    change ∃ i bP, (match firstFin? (fun j : Fin m ↦ ρ (finProdFinEquiv (i₀, j)) = none) with
        | none => none
        | some j => some (finProdFinEquiv (i₀, j), false)) = some (i, bP) ∧ _
    rw [hj₀]
    exact ⟨finProdFinEquiv (i₀, j₀), false, rfl, firstFin?_spec hj₀⟩
  · let activeRows (ρ : PartialAssignment (Fin (n * m))) : Finset (Fin n) :=
      Finset.univ.filter fun i ↦ ∀ j : Fin m, ρ (finProdFinEquiv (i, j)) ≠ some false
    suffices haux : ∀ (fuel : ℕ) (hist : PlayHistory (Fin (n * m))),
        gameScoreAux (graphRel (tribes n m)) (tribesProver n m) D fuel hist ≤
          (activeRows (historyToAssign hist)).card by
      rw [gameScore_eq_aux]
      exact (haux (Fintype.card (Fin (n * m))) []).trans
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    intro fuel
    induction fuel with
    | zero => simp
    | succ fuel ih =>
      intro hist
      rw [gameScoreAux_succ]
      split_ifs with hdet
      · exact Nat.zero_le _
      · dsimp [tribesProver]
        cases hfi : firstFin? (fun i : Fin n ↦
            (∀ j : Fin m, historyToAssign hist (finProdFinEquiv (i, j)) ≠ some false) ∧
              ∃ j : Fin m, historyToAssign hist (finProdFinEquiv (i, j)) = none) with
        | none => dsimp; exact Nat.zero_le _
        | some i₀ =>
          dsimp
          have hspec_i := firstFin?_spec hfi
          cases hfj : firstFin? (fun j : Fin m ↦
              historyToAssign hist (finProdFinEquiv (i₀, j)) = none) with
          | none => dsimp; exact Nat.zero_le _
          | some j₀ =>
            have hnone : historyToAssign hist (finProdFinEquiv (i₀, j₀)) = none :=
              firstFin?_spec hfj
            dsimp
            rw [ite_eq_left hnone]
            have hi₀_mem : i₀ ∈ activeRows (historyToAssign hist) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hspec_i.1⟩
            cases D (historyToAssign hist) (finProdFinEquiv (i₀, j₀)) with
            | choose b =>
              refine (ih (hist ++ [(finProdFinEquiv (i₀, j₀), b)])).trans ?_
              rw [historyToAssign_append_singleton]
              refine Finset.card_le_card fun i hi ↦ ?_
              have hpost := (Finset.mem_filter.mp hi).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j hfalse ↦ ?_⟩
              by_cases heq : finProdFinEquiv (i, j) = finProdFinEquiv (i₀, j₀)
              · rw [heq, hnone] at hfalse; cases hfalse
              · exact hpost j (by simpa [Function.update_of_ne heq] using hfalse)
            | defer =>
              dsimp
              have ih_f := ih (hist ++ [(finProdFinEquiv (i₀, j₀), false)])
              rw [historyToAssign_append_singleton] at ih_f
              have hsub : activeRows (Function.update (historyToAssign hist)
                  (finProdFinEquiv (i₀, j₀)) (some false)) ⊆
                  (activeRows (historyToAssign hist)).erase i₀ := fun i hi ↦ by
                have hpost := (Finset.mem_filter.mp hi).2
                have hne_i : i ≠ i₀ := fun h ↦ hpost j₀ (by rw [h, Function.update_self])
                refine Finset.mem_erase.mpr ⟨hne_i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
                  fun j hfalse ↦ hpost j ?_⟩⟩
                have hne_p : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i₀, j₀) := fun he ↦
                  hne_i (Prod.mk.inj (finProdFinEquiv.injective he)).1
                simpa [Function.update_of_ne hne_p] using hfalse
              have hcard_le := Finset.card_le_card hsub
              have herase := Finset.card_erase_add_one hi₀_mem
              omega

private theorem validProver_round_step {ι W : Type*} [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} {P : ProverStrategy ι} (hP : ValidProverStrategy R P)
    (D : DelayerStrategy ι) (fuel : ℕ) {hist : PlayHistory ι} (ρ : PartialAssignment ι)
    (hρ : historyToAssign hist = ρ) (hnd : ¬ RelDetermined R ρ) :
    ∃ k bP, ρ k = none ∧
      (∀ b : Bool, historyToAssign (hist ++ [(k, b)]) = Function.update ρ k (some b)) ∧
      gameScoreAux R P D (fuel + 1) hist =
        DelayerMove.casesOn (motive := fun _ ↦ ℕ) (D ρ k)
          (fun b ↦ gameScoreAux R P D fuel (hist ++ [(k, b)]))
          (1 + gameScoreAux R P D fuel (hist ++ [(k, bP)])) := by
  subst hρ
  rw [gameScoreAux_succ_of_not_determined P D fuel hnd]
  obtain ⟨k, bP, hPhist, hnone⟩ := hP hist hnd
  rw [hPhist]; dsimp; rw [ite_eq_left hnone]
  refine ⟨k, bP, hnone, fun b ↦ historyToAssign_append_singleton hist k b, ?_⟩
  cases D (historyToAssign hist) k <;> rfl

/-- Explicit Delayer strategy for `Tribes^d_{n, m}` (`submission.tex:1260-1269`):
on query `x_{i, j}`, defers unless all other variables in row `i` have already been queried, in
which case responds with `true` (`1`). -/
def dualTribesDelayer (n m : ℕ) : DelayerStrategy (Fin (n * m)) :=
  fun ρ k ↦
    let i := (finProdFinEquiv.symm k).1
    let j := (finProdFinEquiv.symm k).2
    if (Finset.univ.filter fun j' : Fin m ↦
        j' ≠ j ∧ ρ (finProdFinEquiv (i, j')) = none).Nonempty
    then .defer
    else .choose true

/-- `dualTribesDelayer n m` (`m ≥ 2`) guarantees at least `n` points against every valid Prover
strategy on `Tribes^d_{n, m}`. -/
theorem dualTribesDelayer_guarantees {n m : ℕ} (hm : 2 ≤ m) :
    DelayerGuarantees (graphRel (dualTribes n m)) (dualTribesDelayer n m) n := by
  intro P hP
  have hm1 : 1 ≤ m := by omega
  let untouched (ρ : PartialAssignment (Fin (n * m))) : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ ∀ j : Fin m, ρ (finProdFinEquiv (i, j)) = none
  let Inv (ρ : PartialAssignment (Fin (n * m))) : Prop :=
    ∀ i : Fin n, (∃ j : Fin m, ρ (finProdFinEquiv (i, j)) = none) ∨
      (∃ j : Fin m, ρ (finProdFinEquiv (i, j)) = some true)
  suffices haux : ∀ (fuel : ℕ) (hist : PlayHistory (Fin (n * m))),
      (historyToAssign hist).free.card ≤ fuel →
      Inv (historyToAssign hist) →
      (untouched (historyToAssign hist)).card ≤
        gameScoreAux (graphRel (dualTribes n m)) P (dualTribesDelayer n m) fuel hist by
    have hinv0 : Inv PartialAssignment.empty := fun _ ↦ Or.inl ⟨⟨0, hm1⟩, rfl⟩
    have hunt0 : untouched PartialAssignment.empty = Finset.univ := by
      ext i; simp [untouched]
    have h0 := haux (Fintype.card (Fin (n * m))) [] (Finset.card_le_univ _)
      (by simpa [historyToAssign_nil] using hinv0)
    rw [gameScore_eq_aux]
    simpa [historyToAssign_nil, hunt0] using h0
  intro fuel
  induction fuel with
  | zero =>
    intro hist hcard hinv
    have hfree0 : (historyToAssign hist).free = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hunt0 : untouched (historyToAssign hist) = ∅ := by
      ext i
      simp only [untouched, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_forall]
      refine ⟨⟨0, hm1⟩, fun hnone ↦ ?_⟩
      exact Finset.notMem_empty _ (hfree0 ▸ PartialAssignment.mem_free.mpr hnone)
    simp [hunt0]
  | succ fuel ih =>
    intro hist hcard hinv
    set ρ := historyToAssign hist
    by_cases hdet : RelDetermined (graphRel (dualTribes n m)) ρ
    · -- If `RelDetermined` holds under `Inv ρ`, `untouched ρ` must be empty!
      rw [gameScoreAux_of_determined P (dualTribesDelayer n m) (fuel + 1) hdet]
      have hunt0 : untouched ρ = ∅ := by
        ext i₀
        simp only [Finset.notMem_empty, iff_false]
        intro hi₀
        have hall_none := (Finset.mem_filter.mp hi₀).2
        have hconst := relDetermined_graphRel_iff.mp hdet
        let x₁ : BitString (n * m) := fun _ ↦ true
        let x₀ : BitString (n * m) := fun k ↦ decide ((finProdFinEquiv.symm k).1 ≠ i₀)
        have h1 : dualTribes n m (ρ.fill x₁) = true := by
          rw [dualTribes_eq_true_iff]
          intro i
          rcases hinv i with ⟨j, hj⟩ | ⟨j, hj⟩
          · exact ⟨j, by rw [PartialAssignment.fill_of_eq_none hj]⟩
          · exact ⟨j, PartialAssignment.fill_of_eq_some hj x₁⟩
        have h0 : dualTribes n m (ρ.fill x₀) = false := by
          rw [← Bool.not_eq_true, dualTribes_eq_true_iff]
          push Not
          refine ⟨i₀, fun j ↦ ?_⟩
          rw [PartialAssignment.fill_of_eq_none (hall_none j)]
          simp only [x₀, finProdFinEquiv.symm_apply_apply, ne_self_iff_false, decide_false]
          decide
        exact Bool.false_ne_true (h0.symm.trans ((hconst x₀ x₁).trans h1))
      simp [hunt0]
    · obtain ⟨k, bP, hnone, hupd_eq, hstep⟩ :=
        validProver_round_step hP (dualTribesDelayer n m) fuel ρ rfl hdet
      rw [hstep]
      let i₀ := (finProdFinEquiv.symm k).1
      let j₀ := (finProdFinEquiv.symm k).2
      have hk_eq : finProdFinEquiv (i₀, j₀) = k := finProdFinEquiv.apply_symm_apply k
      let otherFree := Finset.univ.filter fun j' : Fin m ↦
        j' ≠ j₀ ∧ ρ (finProdFinEquiv (i₀, j')) = none
      have hcard_b : ∀ b : Bool, (historyToAssign (hist ++ [(k, b)])).free.card ≤ fuel :=
        fun b ↦ by
          have hc := card_free_update_some hnone b
          rw [hupd_eq]
          omega
      have hD : dualTribesDelayer n m ρ k =
          if otherFree.Nonempty then .defer else .choose true := rfl
      rw [hD]
      split_ifs with hother
      · -- Delayer defers!
        dsimp
        obtain ⟨j₁, hj₁⟩ := hother
        obtain ⟨hj₁_ne, hj₁_none⟩ := (Finset.mem_filter.mp hj₁).2
        have hinv' : Inv (historyToAssign (hist ++ [(k, bP)])) := by
          rw [hupd_eq]
          intro i
          rcases eq_or_ne i i₀ with rfl | hne
          · refine Or.inl ⟨j₁, ?_⟩
            have hne_k : finProdFinEquiv (i₀, j₁) ≠ k := fun he ↦
              hj₁_ne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).2
            simpa [Function.update_of_ne hne_k] using hj₁_none
          · rcases hinv i with ⟨j, hj⟩ | ⟨j, hj⟩
            · refine Or.inl ⟨j, ?_⟩
              have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
                hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
              simpa [Function.update_of_ne hne_k] using hj
            · refine Or.inr ⟨j, ?_⟩
              have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
                hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
              simpa [Function.update_of_ne hne_k] using hj
        have ih' := ih (hist ++ [(k, bP)]) (hcard_b bP) hinv'
        have hunt_sub : untouched ρ ⊆
            insert i₀ (untouched (historyToAssign (hist ++ [(k, bP)]))) := fun i hi ↦ by
          rcases eq_or_ne i i₀ with rfl | hne
          · exact Finset.mem_insert_self i₀ _
          · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ ?_⟩)
            rw [hupd_eq]
            have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
              hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
            simpa [Function.update_of_ne hne_k] using (Finset.mem_filter.mp hi).2 j
        have hcard_ins := (Finset.card_le_card hunt_sub).trans (Finset.card_insert_le _ _)
        exact hcard_ins.trans ((Nat.add_le_add_right ih' 1).trans_eq (Nat.add_comm _ 1))
      · -- `otherFree` is empty: row `i₀` could NOT have been in `untouched ρ` (since `m ≥ 2`), and
        -- Delayer chooses `true`!
        dsimp
        have hi₀_not_unt : i₀ ∉ untouched ρ := fun hi₀ ↦ by
          have hall_none := (Finset.mem_filter.mp hi₀).2
          let j₁ : Fin m := if j₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hj₁_ne : j₁ ≠ j₀ := by
            dsimp [j₁]; split_ifs <;> intro he <;>
              have := congrArg Fin.val he <;> dsimp at this <;> omega
          exact hother ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁_ne, hall_none j₁⟩⟩
        have hinv' : Inv (historyToAssign (hist ++ [(k, true)])) := by
          rw [hupd_eq]
          intro i
          rcases eq_or_ne i i₀ with rfl | hne
          · exact Or.inr ⟨j₀, by rw [hk_eq, Function.update_self]⟩
          · rcases hinv i with ⟨j, hj⟩ | ⟨j, hj⟩
            · refine Or.inl ⟨j, ?_⟩
              have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
                hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
              simpa [Function.update_of_ne hne_k] using hj
            · refine Or.inr ⟨j, ?_⟩
              have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
                hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
              simpa [Function.update_of_ne hne_k] using hj
        have ih' := ih (hist ++ [(k, true)]) (hcard_b true) hinv'
        have hunt_sub : untouched ρ ⊆ untouched (historyToAssign (hist ++ [(k, true)])) :=
          fun i hi ↦ by
            have hne : i ≠ i₀ := fun h ↦ hi₀_not_unt (h ▸ hi)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ ?_⟩
            rw [hupd_eq]
            have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
              hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
            simpa [Function.update_of_ne hne_k] using (Finset.mem_filter.mp hi).2 j
        exact (Finset.card_le_card hunt_sub).trans ih'

/-- Explicit Delayer strategy for `Tribes_{n, m} = OR_n ∘ AND_m` (dual to `dualTribesDelayer`,
responding with `false` on the last free variable of a row). -/
def tribesDelayer (n m : ℕ) : DelayerStrategy (Fin (n * m)) :=
  fun ρ k ↦
    let i := (finProdFinEquiv.symm k).1
    let j := (finProdFinEquiv.symm k).2
    if (Finset.univ.filter fun j' : Fin m ↦
        j' ≠ j ∧ ρ (finProdFinEquiv (i, j')) = none).Nonempty
    then .defer
    else .choose false

/-- `tribesDelayer n m` (`m ≥ 2`) guarantees at least `n` points on `Tribes_{n, m}`. -/
theorem tribesDelayer_guarantees {n m : ℕ} (hm : 2 ≤ m) :
    DelayerGuarantees (graphRel (tribes n m)) (tribesDelayer n m) n := by
  intro P hP
  have hm1 : 1 ≤ m := by omega
  let untouched (ρ : PartialAssignment (Fin (n * m))) : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ ∀ j : Fin m, ρ (finProdFinEquiv (i, j)) = none
  let Inv (ρ : PartialAssignment (Fin (n * m))) : Prop :=
    ∀ i : Fin n, (∃ j : Fin m, ρ (finProdFinEquiv (i, j)) = none) ∨
      (∃ j : Fin m, ρ (finProdFinEquiv (i, j)) = some false)
  suffices haux : ∀ (fuel : ℕ) (hist : PlayHistory (Fin (n * m))),
      (historyToAssign hist).free.card ≤ fuel →
      Inv (historyToAssign hist) →
      (untouched (historyToAssign hist)).card ≤
        gameScoreAux (graphRel (tribes n m)) P (tribesDelayer n m) fuel hist by
    have hinv0 : Inv PartialAssignment.empty := fun _ ↦ Or.inl ⟨⟨0, hm1⟩, rfl⟩
    have hunt0 : untouched PartialAssignment.empty = Finset.univ := by ext i; simp [untouched]
    have h0 := haux (Fintype.card (Fin (n * m))) [] (Finset.card_le_univ _)
      (by simpa [historyToAssign_nil] using hinv0)
    rw [gameScore_eq_aux]
    simpa [historyToAssign_nil, hunt0] using h0
  intro fuel
  induction fuel with
  | zero =>
    intro hist hcard _
    have hfree0 : (historyToAssign hist).free = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hunt0 : untouched (historyToAssign hist) = ∅ := by
      ext i
      simp only [untouched, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_forall]
      exact ⟨⟨0, hm1⟩, fun hnone ↦ Finset.notMem_empty _
        (hfree0 ▸ PartialAssignment.mem_free.mpr hnone)⟩
    simp [hunt0]
  | succ fuel ih =>
    intro hist hcard hinv
    set ρ := historyToAssign hist
    by_cases hdet : RelDetermined (graphRel (tribes n m)) ρ
    · rw [gameScoreAux_of_determined P (tribesDelayer n m) (fuel + 1) hdet]
      have hunt0 : untouched ρ = ∅ := by
        ext i₀
        simp only [Finset.notMem_empty, iff_false]
        intro hi₀
        have hall_none := (Finset.mem_filter.mp hi₀).2
        have hconst := relDetermined_graphRel_iff.mp hdet
        let x₀ : BitString (n * m) := fun _ ↦ false
        let x₁ : BitString (n * m) := fun k ↦ decide ((finProdFinEquiv.symm k).1 = i₀)
        have h0 : tribes n m (ρ.fill x₀) = false := by
          rw [tribes_eq_false_iff']
          intro i
          rcases hinv i with ⟨j, hj⟩ | ⟨j, hj⟩
          · exact ⟨j, PartialAssignment.fill_of_eq_none hj x₀⟩
          · exact ⟨j, PartialAssignment.fill_of_eq_some hj x₀⟩
        have h1 : tribes n m (ρ.fill x₁) = true := by
          rw [tribes_eq_true_iff']
          refine ⟨i₀, fun j ↦ ?_⟩
          rw [PartialAssignment.fill_of_eq_none (hall_none j)]
          simp only [x₁, finProdFinEquiv.symm_apply_apply, decide_true]
        exact Bool.false_ne_true (h0.symm.trans ((hconst x₀ x₁).trans h1))
      simp [hunt0]
    · obtain ⟨k, bP, hnone, hupd_eq, hstep⟩ :=
        validProver_round_step hP (tribesDelayer n m) fuel ρ rfl hdet
      rw [hstep]
      let i₀ := (finProdFinEquiv.symm k).1
      let j₀ := (finProdFinEquiv.symm k).2
      have hk_eq : finProdFinEquiv (i₀, j₀) = k := finProdFinEquiv.apply_symm_apply k
      let otherFree := Finset.univ.filter fun j' : Fin m ↦
        j' ≠ j₀ ∧ ρ (finProdFinEquiv (i₀, j')) = none
      have hcard_b : ∀ b : Bool, (historyToAssign (hist ++ [(k, b)])).free.card ≤ fuel :=
        fun b ↦ by
          have hc := card_free_update_some hnone b
          rw [hupd_eq]; omega
      have hD : tribesDelayer n m ρ k =
          if otherFree.Nonempty then .defer else .choose false := rfl
      rw [hD]
      split_ifs with hother
      · dsimp
        obtain ⟨j₁, hj₁⟩ := hother
        obtain ⟨hj₁_ne, hj₁_none⟩ := (Finset.mem_filter.mp hj₁).2
        have hinv' : Inv (historyToAssign (hist ++ [(k, bP)])) := by
          rw [hupd_eq]
          intro i
          rcases eq_or_ne i i₀ with rfl | hne
          · refine Or.inl ⟨j₁, ?_⟩
            have hne_k : finProdFinEquiv (i₀, j₁) ≠ k := fun he ↦
              hj₁_ne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).2
            simpa [Function.update_of_ne hne_k] using hj₁_none
          · rcases hinv i with ⟨j, hj⟩ | ⟨j, hj⟩
            · refine Or.inl ⟨j, ?_⟩
              have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
                hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
              simpa [Function.update_of_ne hne_k] using hj
            · refine Or.inr ⟨j, ?_⟩
              have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
                hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
              simpa [Function.update_of_ne hne_k] using hj
        have ih' := ih (hist ++ [(k, bP)]) (hcard_b bP) hinv'
        have hunt_sub : untouched ρ ⊆
            insert i₀ (untouched (historyToAssign (hist ++ [(k, bP)]))) := fun i hi ↦ by
          rcases eq_or_ne i i₀ with rfl | hne
          · exact Finset.mem_insert_self i₀ _
          · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ ?_⟩)
            rw [hupd_eq]
            have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
              hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
            simpa [Function.update_of_ne hne_k] using (Finset.mem_filter.mp hi).2 j
        have hcard_ins := (Finset.card_le_card hunt_sub).trans (Finset.card_insert_le _ _)
        exact hcard_ins.trans ((Nat.add_le_add_right ih' 1).trans_eq (Nat.add_comm _ 1))
      · dsimp
        have hi₀_not_unt : i₀ ∉ untouched ρ := fun hi₀ ↦ by
          have hall_none := (Finset.mem_filter.mp hi₀).2
          let j₁ : Fin m := if j₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hj₁_ne : j₁ ≠ j₀ := by
            dsimp [j₁]; split_ifs <;> intro he <;>
              have := congrArg Fin.val he <;> dsimp at this <;> omega
          exact hother ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁_ne, hall_none j₁⟩⟩
        have hinv' : Inv (historyToAssign (hist ++ [(k, false)])) := by
          rw [hupd_eq]
          intro i
          rcases eq_or_ne i i₀ with rfl | hne
          · exact Or.inr ⟨j₀, by rw [hk_eq, Function.update_self]⟩
          · rcases hinv i with ⟨j, hj⟩ | ⟨j, hj⟩
            · refine Or.inl ⟨j, ?_⟩
              have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
                hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
              simpa [Function.update_of_ne hne_k] using hj
            · refine Or.inr ⟨j, ?_⟩
              have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
                hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
              simpa [Function.update_of_ne hne_k] using hj
        have ih' := ih (hist ++ [(k, false)]) (hcard_b false) hinv'
        have hunt_sub : untouched ρ ⊆ untouched (historyToAssign (hist ++ [(k, false)])) :=
          fun i hi ↦ by
            have hne : i ≠ i₀ := fun h ↦ hi₀_not_unt (h ▸ hi)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ ?_⟩
            rw [hupd_eq]
            have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
              hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
            simpa [Function.update_of_ne hne_k] using (Finset.mem_filter.mp hi).2 j
        exact (Finset.card_le_card hunt_sub).trans ih'

/-! ## Section 9.3 & 9.4: Explicit Row-Major Strategies for `AND_n ∘ Parity_m` -/

/-- Explicit row-major Prover strategy for `AND_n ∘ Parity_m` (`submission.tex:1270-1275`):
queries variables in row-major order `(i, j)`; on defer, chooses `false` unless `(i, j)` is the
last free variable in row `i`, where it chooses the bit making row `i`'s parity `false` (`0`). -/
def andParityProver (n m : ℕ) : ProverStrategy (Fin (n * m)) :=
  fun hist ↦
    let ρ := historyToAssign hist
    match firstFin? (fun i : Fin n ↦ ∃ j : Fin m, ρ (finProdFinEquiv (i, j)) = none) with
    | none => none
    | some i =>
      match firstFin? (fun j : Fin m ↦ ρ (finProdFinEquiv (i, j)) = none) with
      | none => none
      | some j =>
        let otherFree := Finset.univ.filter fun j' : Fin m ↦
          j' ≠ j ∧ ρ (finProdFinEquiv (i, j')) = none
        let bP :=
          if otherFree.Nonempty then false
          else parityOn (Finset.univ.erase j)
            (fun j' ↦ (ρ (finProdFinEquiv (i, j'))).getD false)
        some (finProdFinEquiv (i, j), bP)

/-- `andParityProver n m` is a valid Prover strategy for `AND_n ∘ Parity_m`. -/
theorem validProverStrategy_andParityProver (n m : ℕ) :
    ValidProverStrategy (graphRel (comp (andFn n) (parityFn m))) (andParityProver n m) := by
  intro hist hnd
  obtain ⟨k, hk⟩ := exists_free_of_not_relDetermined
    (isCompleteRel_graphRel (comp (andFn n) (parityFn m))) hnd
  let p := finProdFinEquiv.symm k
  have hex : ∃ i : Fin n, ∃ j : Fin m, historyToAssign hist (finProdFinEquiv (i, j)) = none :=
    ⟨p.1, p.2, by rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]⟩
  dsimp [andParityProver]
  obtain ⟨i₀, hi₀⟩ := exists_firstFin?_eq_some hex
  have hspec_i := firstFin?_spec hi₀
  obtain ⟨j₀, hj₀⟩ := exists_firstFin?_eq_some hspec_i
  rw [hi₀]; dsimp
  rw [hj₀]
  exact ⟨finProdFinEquiv (i₀, j₀), _, rfl, firstFin?_spec hj₀⟩

/-- `andParityProver n m` (`n, m ≥ 1`) restricts every Delayer strategy to at most
`n * (m - 1) + 1` points on `AND_n ∘ Parity_m`. -/
theorem gameScore_andParityProver_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (D : DelayerStrategy (Fin (n * m))) :
    gameScore (graphRel (comp (andFn n) (parityFn m))) (andParityProver n m) D ≤
      n * (m - 1) + 1 := by
  -- Row-major state invariant: `i₀` is the first incomplete row (`i < i₀` complete, `i > i₀`
  -- completely unassigned).
  let RowMajorAt (ρ : PartialAssignment (Fin (n * m))) (i₀ : Fin n) : Prop :=
    (∀ i : Fin n, i < i₀ → ∀ j : Fin m, ρ (finProdFinEquiv (i, j)) ≠ none) ∧
      (∃ j : Fin m, ρ (finProdFinEquiv (i₀, j)) = none) ∧
      (∀ i : Fin n, i₀ < i → ∀ j : Fin m, ρ (finProdFinEquiv (i, j)) = none)
  let rowFree (ρ : PartialAssignment (Fin (n * m))) (i : Fin n) : ℕ :=
    (Finset.univ.filter fun j : Fin m ↦ ρ (finProdFinEquiv (i, j)) = none).card
  suffices haux : ∀ (fuel : ℕ) (hist : PlayHistory (Fin (n * m))) (i₀ : Fin n),
      RowMajorAt (historyToAssign hist) i₀ →
      gameScoreAux (graphRel (comp (andFn n) (parityFn m))) (andParityProver n m) D fuel hist ≤
        rowFree (historyToAssign hist) i₀ + (n - 1 - i₀.1) * (m - 1) by
    let zeroRow : Fin n := ⟨0, hn⟩
    have hrm0 : RowMajorAt PartialAssignment.empty zeroRow :=
      ⟨fun i hi ↦ (Nat.not_lt_zero i.1 hi).elim, ⟨⟨0, hm⟩, rfl⟩, fun _ _ _ ↦ rfl⟩
    have hrf0 : rowFree PartialAssignment.empty zeroRow = m := by simp [rowFree]
    have hbound := haux (Fintype.card (Fin (n * m))) [] zeroRow
      (by simpa [historyToAssign_nil] using hrm0)
    rw [gameScore_eq_aux]
    refine hbound.trans ?_
    rw [historyToAssign_nil, hrf0]
    dsimp [zeroRow]
    have h1 : m + (n - 1 - 0) * (m - 1) = n * (m - 1) + 1 := by
      obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.sub_zero]
      have : (d + 1) * (m - 1) = d * (m - 1) + (m - 1) := by ring
      omega
    exact h1.le
  intro fuel
  induction fuel with
  | zero => simp
  | succ fuel ih =>
    intro hist i₀ hrm
    rw [gameScoreAux_succ]
    let ρ := historyToAssign hist
    split_ifs with hdet
    · exact Nat.zero_le _
    · -- Under `RowMajorAt ρ i₀`, `firstFin?` selects `i₀`!
      have hfind_i₀ :
          firstFin? (fun i : Fin n ↦
            ∃ j : Fin m, historyToAssign hist (finProdFinEquiv (i, j)) = none) = some i₀ :=
        firstFin?_eq_some_of_min hrm.2.1 fun i hi ⟨j, hj⟩ ↦ hrm.1 i hi j hj
      dsimp [andParityProver]
      rw [hfind_i₀]
      dsimp
      obtain ⟨j₀, hj₀⟩ := exists_firstFin?_eq_some hrm.2.1
      have hnone : historyToAssign hist (finProdFinEquiv (i₀, j₀)) = none := firstFin?_spec hj₀
      rw [hj₀]
      dsimp
      rw [ite_eq_left hnone]
      let otherFree := Finset.univ.filter fun j' : Fin m ↦
        j' ≠ j₀ ∧ ρ (finProdFinEquiv (i₀, j')) = none
      have hrf_eq : rowFree ρ i₀ = otherFree.card + 1 := by
        have hins : (Finset.univ.filter fun j : Fin m ↦ ρ (finProdFinEquiv (i₀, j)) = none) =
            insert j₀ otherFree := by
          ext j
          rcases eq_or_ne j j₀ with rfl | hne
          · simp [otherFree, ρ, hnone]
          · simp [otherFree, hne]
        have hnot : j₀ ∉ otherFree := by simp [otherFree]
        dsimp [rowFree]
        rw [hins, Finset.card_insert_of_notMem hnot]
      let bKill := parityOn (Finset.univ.erase j₀)
        (fun j' ↦ (ρ (finProdFinEquiv (i₀, j'))).getD false)
      let bP := if otherFree.Nonempty then false else bKill
      by_cases hother : otherFree.Nonempty
      · -- `otherFree.Nonempty`: after assigning `(i₀, j₀)` to any `b`, `RowMajorAt ρ' i₀` holds
        -- with `rowFree ρ' i₀ = otherFree.card`!
        obtain ⟨j₁, hj₁⟩ := hother
        obtain ⟨hj₁_ne, hj₁_none⟩ := (Finset.mem_filter.mp hj₁).2
        have hrm_next : ∀ b : Bool,
            RowMajorAt (historyToAssign (hist ++ [(finProdFinEquiv (i₀, j₀), b)])) i₀ ∧
              rowFree (historyToAssign (hist ++ [(finProdFinEquiv (i₀, j₀), b)])) i₀ =
                otherFree.card := fun b ↦ by
          rw [historyToAssign_append_singleton]
          refine ⟨⟨fun i hi j ↦ ?_, ⟨j₁, ?_⟩, fun i hi j ↦ ?_⟩, ?_⟩
          · have hne_p : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i₀, j₀) := fun he ↦
              hi.ne (Prod.mk.inj (finProdFinEquiv.injective he)).1
            simpa [Function.update_of_ne hne_p] using hrm.1 i hi j
          · have hne_p : finProdFinEquiv (i₀, j₁) ≠ finProdFinEquiv (i₀, j₀) := fun he ↦
              hj₁_ne (Prod.mk.inj (finProdFinEquiv.injective he)).2
            simpa [Function.update_of_ne hne_p] using hj₁_none
          · have hne_p : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i₀, j₀) := fun he ↦
              hi.ne' (Prod.mk.inj (finProdFinEquiv.injective he)).1
            simpa [Function.update_of_ne hne_p] using hrm.2.2 i hi j
          · have heq_f : (Finset.univ.filter fun j : Fin m ↦
                Function.update ρ (finProdFinEquiv (i₀, j₀)) (some b)
                  (finProdFinEquiv (i₀, j)) = none) = otherFree := by
              ext j
              rcases eq_or_ne j j₀ with rfl | hne
              · simp [otherFree]
              · simp [otherFree, hne]
            dsimp [rowFree]; rw [heq_f]
        cases D (historyToAssign hist) (finProdFinEquiv (i₀, j₀)) with
        | choose b =>
          dsimp
          obtain ⟨hrm_b, hrf_b⟩ := hrm_next b
          have ih_b := ih (hist ++ [(finProdFinEquiv (i₀, j₀), b)]) i₀ hrm_b
          change _ ≤ rowFree ρ i₀ + (n - 1 - i₀.1) * (m - 1)
          omega
        | defer =>
          dsimp
          obtain ⟨hrm_b, hrf_b⟩ := hrm_next bP
          have ih_b := ih (hist ++ [(finProdFinEquiv (i₀, j₀), bP)]) i₀ hrm_b
          change 1 + gameScoreAux _ _ _ fuel (hist ++ [(finProdFinEquiv (i₀, j₀), bP)]) ≤
            rowFree ρ i₀ + (n - 1 - i₀.1) * (m - 1)
          omega
      · -- `otherFree = ∅`: `(i₀, j₀)` is the LAST free variable in row `i₀` (`rowFree ρ i₀ = 1`)!
        have hother_emp : otherFree = ∅ := Finset.not_nonempty_iff_eq_empty.mp hother
        have hrf1 : rowFree ρ i₀ = 1 := by rw [hrf_eq, hother_emp, Finset.card_empty]
        have hall_some : ∀ j : Fin m, j ≠ j₀ →
            ∃ b : Bool, ρ (finProdFinEquiv (i₀, j)) = some b := fun j hj ↦ by
          cases hv : ρ (finProdFinEquiv (i₀, j)) with
          | some b => exact ⟨b, rfl⟩
          | none =>
            exfalso
            have hm_in : j ∈ otherFree :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hv⟩
            exact Finset.notMem_empty j (hother_emp ▸ hm_in)
        -- Helper: if we assign `bKill` to `(i₀, j₀)`, row `i₀` has parity `false`, determining `f`!
        have hkill_det : RelDetermined (graphRel (comp (andFn n) (parityFn m)))
            (historyToAssign (hist ++ [(finProdFinEquiv (i₀, j₀), bKill)])) := by
          rw [historyToAssign_append_singleton, relDetermined_graphRel_iff]
          intro x₁ x₂
          have hv : ∀ x, comp (andFn n) (parityFn m)
              (PartialAssignment.fill
                (Function.update ρ (finProdFinEquiv (i₀, j₀)) (some bKill)) x) = false :=
            fun x ↦ by
              rw [comp_andFn_eq_false_iff]
              refine ⟨i₀, ?_⟩
              rw [parityFn_eq_parityOn, parityOn_eq_xor_erase (Finset.mem_univ j₀),
                PartialAssignment.fill_of_eq_some (Function.update_self _ _ _)]
              have hcong : parityOn (Finset.univ.erase j₀) (fun j ↦
                  PartialAssignment.fill
                    (Function.update ρ (finProdFinEquiv (i₀, j₀)) (some bKill)) x
                    (finProdFinEquiv (i₀, j))) = bKill := by
                dsimp [bKill]
                refine parityOn_congr fun j hj ↦ ?_
                have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
                have hne_p : finProdFinEquiv (i₀, j) ≠ finProdFinEquiv (i₀, j₀) := fun he ↦
                  hj_ne (Prod.mk.inj (finProdFinEquiv.injective he)).2
                obtain ⟨bj, hbj⟩ := hall_some j hj_ne
                have hupd : Function.update ρ (finProdFinEquiv (i₀, j₀)) (some bKill)
                    (finProdFinEquiv (i₀, j)) = some bj := by
                  simpa [Function.update_of_ne hne_p] using hbj
                rw [PartialAssignment.fill_of_eq_some hupd, hbj]
                rfl
              rw [hcong, Bool.xor_self]
          exact (hv x₁).trans (hv x₂).symm
        cases D (historyToAssign hist) (finProdFinEquiv (i₀, j₀)) with
        | defer =>
          have hbP_eq : bP = bKill := ite_eq_right hother
          change 1 + gameScoreAux _ _ _ fuel (hist ++ [(finProdFinEquiv (i₀, j₀), bP)]) ≤
            rowFree ρ i₀ + (n - 1 - i₀.1) * (m - 1)
          rw [hbP_eq]
          have h0 : gameScoreAux (graphRel (comp (andFn n) (parityFn m)))
              (andParityProver n m) D fuel (hist ++ [(finProdFinEquiv (i₀, j₀), bKill)]) = 0 :=
            gameScoreAux_of_determined _ _ fuel hkill_det
          omega
        | choose b =>
          dsimp
          by_cases hilast : i₀.1 + 1 < n
          · let i₁ : Fin n := ⟨i₀.1 + 1, hilast⟩
            have hrm₁ : RowMajorAt (historyToAssign
                (hist ++ [(finProdFinEquiv (i₀, j₀), b)])) i₁ := by
              rw [historyToAssign_append_singleton]
              refine ⟨fun i hi j ↦ ?_, ⟨⟨0, hm⟩, ?_⟩, fun i hi j ↦ ?_⟩
              · have hle : i ≤ i₀ := Fin.le_iff_val_le_val.mpr (by
                  have := Fin.lt_def.mp hi; dsimp [i₁] at this; omega)
                rcases lt_or_eq_of_le hle with hlt | rfl
                · have hne_p : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i₀, j₀) := fun he ↦
                    hlt.ne (Prod.mk.inj (finProdFinEquiv.injective he)).1
                  simpa [Function.update_of_ne hne_p] using hrm.1 i hlt j
                · rcases eq_or_ne j j₀ with rfl | hjne
                  · simp
                  · obtain ⟨bj, hbj⟩ := hall_some j hjne
                    have hne_p : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i, j₀) := fun he ↦
                      hjne (Prod.mk.inj (finProdFinEquiv.injective he)).2
                    rw [Function.update_of_ne hne_p]
                    change ρ (finProdFinEquiv (i, j)) ≠ none
                    rw [hbj]; rintro ⟨⟩
              · have hlt₁ : i₀ < i₁ := Fin.lt_def.mpr (by dsimp [i₁]; omega)
                have hne_p : finProdFinEquiv (i₁, ⟨0, hm⟩) ≠ finProdFinEquiv (i₀, j₀) := fun he ↦
                  hlt₁.ne' (Prod.mk.inj (finProdFinEquiv.injective he)).1
                simpa [Function.update_of_ne hne_p] using hrm.2.2 i₁ hlt₁ ⟨0, hm⟩
              · have hlt₁ : i₀ < i := Fin.lt_def.mpr (by
                  have := Fin.lt_def.mp hi; dsimp [i₁] at this; omega)
                have hne_p : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i₀, j₀) := fun he ↦
                  hlt₁.ne' (Prod.mk.inj (finProdFinEquiv.injective he)).1
                simpa [Function.update_of_ne hne_p] using hrm.2.2 i hlt₁ j
            have hrf₁ : rowFree (historyToAssign
                (hist ++ [(finProdFinEquiv (i₀, j₀), b)])) i₁ = m := by
              rw [historyToAssign_append_singleton]
              have heq_u : (Finset.univ.filter fun j : Fin m ↦
                  Function.update (historyToAssign hist) (finProdFinEquiv (i₀, j₀)) (some b)
                    (finProdFinEquiv (i₁, j)) = none) = Finset.univ := by
                ext j
                have hlt₁ : i₀ < i₁ := Fin.lt_def.mpr (by dsimp [i₁]; omega)
                have hne_p : finProdFinEquiv (i₁, j) ≠ finProdFinEquiv (i₀, j₀) := fun he ↦
                  hlt₁.ne' (Prod.mk.inj (finProdFinEquiv.injective he)).1
                simp [Function.update_of_ne hne_p, hrm.2.2 i₁ hlt₁ j]
              dsimp [rowFree]; rw [heq_u, Finset.card_univ, Fintype.card_fin]
            have ih₁ := ih (hist ++ [(finProdFinEquiv (i₀, j₀), b)]) i₁ hrm₁
            change _ ≤ rowFree ρ i₀ + (n - 1 - i₀.1) * (m - 1)
            rw [hrf₁] at ih₁
            rw [hrf1]
            refine ih₁.trans ?_
            have hstep : (n - 1 - i₀.1) * (m - 1) =
                (m - 1) + (n - 1 - (i₀.1 + 1)) * (m - 1) := by
              have hsub : n - 1 - i₀.1 = (n - 1 - (i₀.1 + 1)) + 1 := by omega
              rw [hsub, Nat.add_mul, Nat.one_mul, add_comm]
            dsimp [i₁]
            omega
          · -- `i₀` WAS the last row (`i₀.1 + 1 = n`): ALL variables are now assigned, so
            -- `RelDetermined` holds on the next step (`gameScoreAux = 0`)!
            have hall_assigned : ∀ k : Fin (n * m),
                ∃ c : Bool, (historyToAssign (hist ++ [(finProdFinEquiv (i₀, j₀), b)])) k =
                  some c := fun k ↦ by
              rw [historyToAssign_append_singleton]
              let p := finProdFinEquiv.symm k
              have hk_p : finProdFinEquiv (p.1, p.2) = k := finProdFinEquiv.apply_symm_apply k
              rw [← hk_p]
              have hp_le : p.1 ≤ i₀ := Fin.le_iff_val_le_val.mpr (by
                have := p.1.2; omega)
              rcases lt_or_eq_of_le hp_le with hlt | heq_i
              · have hne_p : finProdFinEquiv (p.1, p.2) ≠ finProdFinEquiv (i₀, j₀) := fun he ↦
                  hlt.ne (Prod.mk.inj (finProdFinEquiv.injective he)).1
                rw [Function.update_of_ne hne_p]
                cases hv : historyToAssign hist (finProdFinEquiv (p.1, p.2)) with
                | some c => exact ⟨c, rfl⟩
                | none => exact (hrm.1 p.1 hlt p.2 hv).elim
              · rw [heq_i]
                rcases eq_or_ne p.2 j₀ with heq_j | hne_j
                · rw [heq_j]; exact ⟨b, by simp⟩
                · obtain ⟨bj, hbj⟩ := hall_some p.2 hne_j
                  have hne_p : finProdFinEquiv (i₀, p.2) ≠ finProdFinEquiv (i₀, j₀) := fun he ↦
                    hne_j (Prod.mk.inj (finProdFinEquiv.injective he)).2
                  exact ⟨bj, by simpa [Function.update_of_ne hne_p, ρ] using hbj⟩
            have hdet_end : RelDetermined (graphRel (comp (andFn n) (parityFn m)))
                (historyToAssign (hist ++ [(finProdFinEquiv (i₀, j₀), b)])) := by
              rw [relDetermined_graphRel_iff]
              intro x₁ x₂
              dsimp only [Function.comp_apply]
              congr 1; ext k
              obtain ⟨c, hc⟩ := hall_assigned k
              rw [PartialAssignment.fill_of_eq_some hc, PartialAssignment.fill_of_eq_some hc]
            have h0 : gameScoreAux (graphRel (comp (andFn n) (parityFn m)))
                (andParityProver n m) D fuel (hist ++ [(finProdFinEquiv (i₀, j₀), b)]) = 0 :=
              gameScoreAux_of_determined _ _ fuel hdet_end
            rw [h0]
            exact Nat.zero_le _

/-- Explicit Delayer strategy for `AND_n ∘ Parity_m` (`submission.tex:1276-1286`):
on query `x_{i, j}`, defers if this is the last unqueried variable overall (`ρ.free.card ≤ 1`) or if
there is another unqueried variable in row `i`; otherwise chooses the bit making row `i`'s parity
evaluate to `true` (`1`). -/
def andParityDelayer (n m : ℕ) : DelayerStrategy (Fin (n * m)) :=
  fun ρ k ↦
    let i := (finProdFinEquiv.symm k).1
    let j := (finProdFinEquiv.symm k).2
    let otherRowFree := Finset.univ.filter fun j' : Fin m ↦
      j' ≠ j ∧ ρ (finProdFinEquiv (i, j')) = none
    if ρ.free.card ≤ 1 ∨ otherRowFree.Nonempty then .defer
    else .choose (!parityOn (Finset.univ.erase j)
      (fun j' ↦ (ρ (finProdFinEquiv (i, j'))).getD false))

/-- `andParityDelayer n m` (`n, m ≥ 1`) guarantees at least `n * (m - 1) + 1` points against every
valid Prover strategy on `AND_n ∘ Parity_m`. -/
theorem andParityDelayer_guarantees {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    DelayerGuarantees (graphRel (comp (andFn n) (parityFn m))) (andParityDelayer n m)
      (n * (m - 1) + 1) := by
  intro P hP
  let rowFree (ρ : PartialAssignment (Fin (n * m))) (i : Fin n) : ℕ :=
    (Finset.univ.filter fun j : Fin m ↦ ρ (finProdFinEquiv (i, j)) = none).card
  let APInv (ρ : PartialAssignment (Fin (n * m))) : Prop :=
    ∀ i : Fin n, rowFree ρ i = 0 →
      parityFn m (fun j ↦ (ρ (finProdFinEquiv (i, j))).getD false) = true
  suffices haux : ∀ (fuel : ℕ) (hist : PlayHistory (Fin (n * m))),
      (historyToAssign hist).free.card ≤ fuel →
      1 ≤ (historyToAssign hist).free.card →
      APInv (historyToAssign hist) →
      (∑ i : Fin n, (rowFree (historyToAssign hist) i - 1)) + 1 ≤
        gameScoreAux (graphRel (comp (andFn n) (parityFn m))) P (andParityDelayer n m) fuel hist by
    have hfree0 : (historyToAssign ([] : PlayHistory (Fin (n * m)))).free.card = n * m := by
      have heq :
          (PartialAssignment.empty : PartialAssignment (Fin (n * m))).free = Finset.univ := by
        ext k; simp
      simp [heq]
    have h1le : 1 ≤ (historyToAssign ([] : PlayHistory (Fin (n * m)))).free.card := by
      rw [hfree0]; exact Nat.mul_pos hn hm
    have hinv0 : APInv PartialAssignment.empty := fun i h0 ↦ by
      have : rowFree PartialAssignment.empty i = m := by simp [rowFree]
      omega
    have hsum0 : (∑ i : Fin n, (rowFree PartialAssignment.empty i - 1)) + 1 = n * (m - 1) + 1 := by
      have hrf : ∀ i : Fin n, rowFree PartialAssignment.empty i = m := fun _ ↦ by simp [rowFree]
      simp [hrf]
    have hres := haux (Fintype.card (Fin (n * m))) [] (Finset.card_le_univ _) h1le
      (by simpa [historyToAssign_nil] using hinv0)
    rw [gameScore_eq_aux]
    simpa [historyToAssign_nil, hsum0] using hres
  intro fuel
  induction fuel with
  | zero =>
    intro hist hle hge _
    omega
  | succ fuel ih =>
    intro hist hfuel h1le hinv
    set ρ := historyToAssign hist
    -- First show `¬ RelDetermined` holds whenever `1 ≤ ρ.free.card` and `APInv ρ`!
    have hnot_det : ¬ RelDetermined (graphRel (comp (andFn n) (parityFn m))) ρ := by
      intro hdet
      have hconst := relDetermined_graphRel_iff.mp hdet
      obtain ⟨k₀, hk₀_mem⟩ := Finset.card_pos.mp h1le
      let i₀ := (finProdFinEquiv.symm k₀).1
      let j₀ := (finProdFinEquiv.symm k₀).2
      have hk₀_none : ρ (finProdFinEquiv (i₀, j₀)) = none := by
        have h := PartialAssignment.mem_free.mp hk₀_mem
        rwa [show finProdFinEquiv (i₀, j₀) = k₀ from finProdFinEquiv.apply_symm_apply k₀]
      have hrow_target : ∀ (i : Fin n) (target : Bool),
          (rowFree ρ i = 0 → target = true) →
          ∃ y : Fin m → Bool,
            parityFn m (fun j ↦ match ρ (finProdFinEquiv (i, j)) with
              | some b => b | none => y j) = target := fun i target h0t ↦ by
        rcases Nat.eq_zero_or_pos (rowFree ρ i) with hrf0 | hrf_pos
        · refine ⟨fun _ ↦ false, ?_⟩
          rw [h0t hrf0, ← hinv i hrf0]
          congr 1; ext j
          cases hv : ρ (finProdFinEquiv (i, j)) with
          | some b => rfl
          | none =>
            have hm_in : j ∈ Finset.univ.filter
                (fun j' : Fin m ↦ ρ (finProdFinEquiv (i, j')) = none) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv⟩
            rw [Finset.card_eq_zero.mp hrf0] at hm_in
            exact (Finset.notMem_empty j hm_in).elim
        · obtain ⟨j_f, hj_f⟩ := Finset.card_pos.mp hrf_pos
          have hj_none : ρ (finProdFinEquiv (i, j_f)) = none := (Finset.mem_filter.mp hj_f).2
          let g (y : Fin m → Bool) : Fin m → Bool := fun j ↦
            match ρ (finProdFinEquiv (i, j)) with | some b => b | none => y j
          by_cases hbase : parityFn m (g fun _ ↦ false) = target
          · exact ⟨fun _ ↦ false, hbase⟩
          · refine ⟨Function.update (fun _ ↦ false) j_f true, ?_⟩
            have hupd : g (Function.update (fun _ ↦ false) j_f true) =
                Function.update (g fun _ ↦ false) j_f (!(g (fun _ ↦ false) j_f)) := by
              ext j
              rcases eq_or_ne j j_f with rfl | hne
              · simp [g, hj_none]
              · simp [g, Function.update_of_ne hne]
            change parityFn m (g (Function.update (fun _ ↦ false) j_f true)) = target
            rw [parityFn_eq_parityOn] at hbase ⊢
            rw [hupd, parityOn_update_not (Finset.mem_univ j_f)]
            revert hbase
            cases parityOn Finset.univ (g fun _ ↦ false) <;> cases target <;> decide
      choose yTrue hyTrue using fun i ↦ hrow_target i true (fun _ ↦ rfl)
      have hrf_i₀_pos : 0 < rowFree ρ i₀ :=
        Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hk₀_none⟩⟩
      obtain ⟨yFalse₀, hyFalse₀⟩ := hrow_target i₀ false (by omega)
      let x₁ : BitString (n * m) := fun k ↦
        yTrue (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      let x₀ : BitString (n * m) := fun k ↦
        if (finProdFinEquiv.symm k).1 = i₀ then yFalse₀ (finProdFinEquiv.symm k).2
        else yTrue (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      have hfill_row : ∀ (x : BitString (n * m)) (i : Fin n) (j : Fin m),
          ρ.fill x (finProdFinEquiv (i, j)) =
            match ρ (finProdFinEquiv (i, j)) with
            | some b => b | none => x (finProdFinEquiv (i, j)) := fun x i j ↦ by
        cases hv : ρ (finProdFinEquiv (i, j)) with
        | some b => exact PartialAssignment.fill_of_eq_some hv x
        | none => exact PartialAssignment.fill_of_eq_none hv x
      have hf1 : comp (andFn n) (parityFn m) (ρ.fill x₁) = true := by
        rw [comp_andFn_eq_true_iff]
        intro i
        simp only [hfill_row, x₁, finProdFinEquiv.symm_apply_apply]
        exact hyTrue i
      have hf0 : comp (andFn n) (parityFn m) (ρ.fill x₀) = false := by
        rw [comp_andFn_eq_false_iff]
        refine ⟨i₀, ?_⟩
        simp only [hfill_row, x₀, finProdFinEquiv.symm_apply_apply, ↓reduceIte]
        exact hyFalse₀
      exact Bool.false_ne_true (hf0.symm.trans ((hconst x₀ x₁).trans hf1))
    obtain ⟨k, bP, hnone, hupd_eq, hstep⟩ :=
      validProver_round_step hP (andParityDelayer n m) fuel ρ rfl hnot_det
    rw [hstep]
    let i₀ := (finProdFinEquiv.symm k).1
    let j₀ := (finProdFinEquiv.symm k).2
    have hk_eq : finProdFinEquiv (i₀, j₀) = k := finProdFinEquiv.apply_symm_apply k
    let otherRowFree := Finset.univ.filter fun j' : Fin m ↦
      j' ≠ j₀ ∧ ρ (finProdFinEquiv (i₀, j')) = none
    have hrf_i₀ : rowFree ρ i₀ = otherRowFree.card + 1 := by
      have hins : (Finset.univ.filter fun j : Fin m ↦ ρ (finProdFinEquiv (i₀, j)) = none) =
          insert j₀ otherRowFree := by
        ext j
        rcases eq_or_ne j j₀ with rfl | hne
        · simp [otherRowFree, hk_eq, hnone]
        · simp [otherRowFree, hne]
      dsimp [rowFree]
      rw [hins, Finset.card_insert_of_notMem (by simp [otherRowFree])]
    have hcard_upd : ∀ b : Bool,
        (historyToAssign (hist ++ [(k, b)])).free.card + 1 = ρ.free.card := fun b ↦ by
      rw [hupd_eq]
      exact card_free_update_some hnone b
    have hrf_upd_i₀ : ∀ b : Bool,
        rowFree (historyToAssign (hist ++ [(k, b)])) i₀ = otherRowFree.card := fun b ↦ by
      rw [hupd_eq]
      have heq_f : (Finset.univ.filter fun j : Fin m ↦
          Function.update ρ k (some b) (finProdFinEquiv (i₀, j)) = none) = otherRowFree := by
        ext j
        rcases eq_or_ne j j₀ with rfl | hne
        · simp [otherRowFree, hk_eq]
        · have hne_k : finProdFinEquiv (i₀, j) ≠ k := fun he ↦
            hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).2
          simp [otherRowFree, hne, Function.update_of_ne hne_k]
      dsimp [rowFree]; rw [heq_f]
    have hrf_upd_ne : ∀ (b : Bool) (i : Fin n), i ≠ i₀ →
        rowFree (historyToAssign (hist ++ [(k, b)])) i = rowFree ρ i := fun b i hne ↦ by
      rw [hupd_eq]
      dsimp [rowFree]
      congr 1; ext j
      have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
        hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
      simp [Function.update_of_ne hne_k]
    let bChoose := !parityOn (Finset.univ.erase j₀)
      (fun j' ↦ (ρ (finProdFinEquiv (i₀, j'))).getD false)
    have hD : andParityDelayer n m ρ k =
        if ρ.free.card ≤ 1 ∨ otherRowFree.Nonempty then .defer else .choose bChoose := rfl
    rw [hD]
    by_cases hlast1 : ρ.free.card ≤ 1
    · -- Last free variable overall (`ρ.free.card = 1`): `otherRowFree = ∅` and all other rows have
      -- `rowFree = 0`, so `(∑ (rowFree - 1)) + 1 = 1` and Delayer defers for `+1`!
      rw [ite_eq_left (Or.inl hlast1)]
      dsimp
      have hfree1 : ρ.free.card = 1 := le_antisymm hlast1 h1le
      have hsum0 : ∑ i : Fin n, (rowFree ρ i - 1) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hsub : (Finset.univ.filter fun j : Fin m ↦ ρ (finProdFinEquiv (i, j)) = none).map
            ⟨fun j ↦ finProdFinEquiv (i, j),
              fun j₁ j₂ he ↦ (Prod.mk.inj (finProdFinEquiv.injective he)).2⟩ ⊆ ρ.free :=
          fun q hq ↦ by
            rcases Finset.mem_map.mp hq with ⟨j, hj, rfl⟩
            exact PartialAssignment.mem_free.mpr (Finset.mem_filter.mp hj).2
        have hle1 : rowFree ρ i ≤ 1 := by
          have := (Finset.card_le_card hsub).trans_eq hfree1
          simpa [rowFree] using this
        omega
      rw [hsum0, Nat.zero_add]
      exact Nat.le_add_right 1 _
    · have hge2 : 2 ≤ ρ.free.card := by omega
      by_cases hother : otherRowFree.Nonempty
      · -- `otherRowFree.Nonempty`: Delayer defers (`+1` point), `APInv` holds because row `i₀`
        -- still has `otherRowFree.card ≥ 1` free vars!
        rw [ite_eq_left (Or.inr hother)]
        dsimp
        have hpos_o : 1 ≤ otherRowFree.card := Finset.one_le_card.mpr hother
        have hinv' : APInv (historyToAssign (hist ++ [(k, bP)])) := fun i h0 ↦ by
          rcases eq_or_ne i i₀ with rfl | hne
          · rw [hrf_upd_i₀ bP] at h0; omega
          · rw [hrf_upd_ne bP i hne] at h0
            rw [← hinv i h0, hupd_eq]
            congr 1; ext j
            have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
              hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
            simp [Function.update_of_ne hne_k]
        have h1le' : 1 ≤ (historyToAssign (hist ++ [(k, bP)])).free.card := by
          have := hcard_upd bP; omega
        have hfuel' : (historyToAssign (hist ++ [(k, bP)])).free.card ≤ fuel := by
          have := hcard_upd bP; omega
        have ih' := ih (hist ++ [(k, bP)]) hfuel' h1le' hinv'
        have hsum_step : ∑ i : Fin n, (rowFree ρ i - 1) =
            (∑ i : Fin n, (rowFree (historyToAssign (hist ++ [(k, bP)])) i - 1)) + 1 := by
          have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ rowFree ρ i - 1)
            (Finset.mem_univ i₀)
          have h2 := Finset.add_sum_erase Finset.univ
            (fun i ↦ rowFree (historyToAssign (hist ++ [(k, bP)])) i - 1) (Finset.mem_univ i₀)
          have hrest : ∑ i ∈ Finset.univ.erase i₀,
              (rowFree (historyToAssign (hist ++ [(k, bP)])) i - 1) =
              ∑ i ∈ Finset.univ.erase i₀, (rowFree ρ i - 1) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [hrf_upd_ne bP i (Finset.mem_erase.mp hi).1]
          rw [hrf_i₀] at h1
          rw [hrf_upd_i₀ bP, hrest] at h2
          omega
        rw [hsum_step]
        exact (Nat.add_le_add_right ih' 1).trans_eq (Nat.add_comm _ 1)
      · -- `ρ.free.card ≥ 2` and `otherRowFree = ∅`: Delayer chooses `bChoose`, making row `i₀`
        -- have parity `true`, preserving `APInv` and `∑ (rowFree - 1)`!
        rw [ite_eq_right (by tauto)]
        dsimp
        have hother_emp : otherRowFree = ∅ := Finset.not_nonempty_iff_eq_empty.mp hother
        have hrf1 : rowFree ρ i₀ = 1 := by rw [hrf_i₀, hother_emp, Finset.card_empty]
        have hinv' : APInv (historyToAssign (hist ++ [(k, bChoose)])) := fun i h0 ↦ by
          rcases eq_or_ne i i₀ with rfl | hne
          · rw [hupd_eq, parityFn_eq_parityOn, parityOn_eq_xor_erase (Finset.mem_univ j₀)]
            have hj₀_val : (Function.update ρ k (some bChoose)
                (finProdFinEquiv (i₀, j₀))).getD false = bChoose := by
              rw [hk_eq, Function.update_self]; rfl
            have hrest_val : parityOn (Finset.univ.erase j₀) (fun j ↦
                (Function.update ρ k (some bChoose) (finProdFinEquiv (i₀, j))).getD false) =
                parityOn (Finset.univ.erase j₀) (fun j ↦
                  (ρ (finProdFinEquiv (i₀, j))).getD false) :=
              parityOn_congr fun j hj ↦ by
                have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
                have hne_k : finProdFinEquiv (i₀, j) ≠ k := fun he ↦
                  hj_ne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).2
                simp [Function.update_of_ne hne_k]
            rw [hj₀_val, hrest_val]
            dsimp [bChoose]
            cases parityOn (Finset.univ.erase j₀)
              (fun j ↦ (ρ (finProdFinEquiv (i₀, j))).getD false) <;> rfl
          · rw [hrf_upd_ne bChoose i hne] at h0
            rw [← hinv i h0, hupd_eq]
            congr 1; ext j
            have hne_k : finProdFinEquiv (i, j) ≠ k := fun he ↦
              hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
            simp [Function.update_of_ne hne_k]
        have h1le' : 1 ≤ (historyToAssign (hist ++ [(k, bChoose)])).free.card := by
          have := hcard_upd bChoose; omega
        have hfuel' : (historyToAssign (hist ++ [(k, bChoose)])).free.card ≤ fuel := by
          have := hcard_upd bChoose; omega
        have ih' := ih (hist ++ [(k, bChoose)]) hfuel' h1le' hinv'
        have hsum_same : ∑ i : Fin n,
            (rowFree (historyToAssign (hist ++ [(k, bChoose)])) i - 1) =
            ∑ i : Fin n, (rowFree ρ i - 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases eq_or_ne i i₀ with rfl | hne
          · rw [hrf_upd_i₀ bChoose, hother_emp, Finset.card_empty, hrf1]
          · rw [hrf_upd_ne bChoose i hne]
        omega

/-! ## Section 9.5 & 9.6: Certificate-Complexity and Composed-Function Game Strategies -/

/-- Certificate-complexity Prover strategy bound (`submission.tex:1287-1291`, proving Lemma 5.4 via
Prover–Delayer games): for every `f : BooleanFunction n`, there exists a valid Prover strategy
restricting every Delayer to at most `(C_0(f) - 1)(C_1(f) - 1) + 1` points. -/
theorem lem_rank_cert_game_prover {n : ℕ} (f : BooleanFunction n) :
    ∃ P : ProverStrategy (Fin n), ValidProverStrategy (graphRel f) P ∧
      ∀ D : DelayerStrategy (Fin n),
        gameScore (graphRel f) P D ≤ (certZero f - 1) * (certOne f - 1) + 1 := by
  obtain ⟨P, hP, hub⟩ := lem_game_rank_ub (isCompleteRel_graphRel f)
  refine ⟨P, hP, fun D ↦ (hub D).trans ?_⟩
  rw [← dtRank_eq_relRank_graphRel]
  exact lem_rank_cert f

/-- Prover and Delayer strategies for composed functions (`submission.tex:1325-1333`, proving
Theorem 6.6 via Prover–Delayer games): for non-constant `f : BooleanFunction n` and
`g : BooleanFunction m`, there exists a valid Prover strategy restricting every Delayer to
`≤ Depth(f) * Rank(g)` points, and `rankDelayerStrategy` guarantees at least
`Depth(f) * (Rank(g) - 1) + 1` points. -/
theorem thm_compose_rank_game_strategies {n m : ℕ} {f : BooleanFunction n}
    {g : BooleanFunction m} (hf : ¬ Function.IsConst f) (hg : ¬ Function.IsConst g) :
    (∃ P : ProverStrategy (Fin (n * m)),
      ValidProverStrategy (graphRel (comp f g)) P ∧
        ∀ D : DelayerStrategy (Fin (n * m)),
          gameScore (graphRel (comp f g)) P D ≤ dtDepth f * dtRank g) ∧
    DelayerGuarantees (graphRel (comp f g)) (rankDelayerStrategy (graphRel (comp f g)))
      (dtDepth f * (dtRank g - 1) + 1) := by
  obtain ⟨P, hP, hub⟩ := lem_game_rank_ub (isCompleteRel_graphRel (comp f g))
  refine ⟨⟨P, hP, fun D ↦ (hub D).trans ?_⟩, fun P' hP' ↦ ?_⟩
  · rw [← dtRank_eq_relRank_graphRel]
    exact (thm_compose_rank_bounds hf hg).2
  · have hlb := rankDelayerStrategy_guarantees (isCompleteRel_graphRel (comp f g)) P' hP'
    rw [← dtRank_eq_relRank_graphRel] at hlb
    exact (thm_compose_rank_bounds hf hg).1.trans hlb

end Papers.arxiv_2209_12877
