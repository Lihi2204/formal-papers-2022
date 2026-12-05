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

public import Mathlib.Order.WithBot
public import Papers.arxiv_2209_12877.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Prover–Delayer Game Characterisations of Rank and Size

Formalizes Section 3 (*Game Characterisation for Rank*) of Yogesh Dahiya and Meena Mahajan,
*"On (Simple) Decision Tree Rank"* (`arXiv:2209.12877`), under standard Lean axioms:

* Symmetric Pudlák–Impagliazzo Prover–Delayer game on `X`-complete relations `R ⊆ {0, 1}^ι × W`,
  Lemma 3.2 (`lem_game_rank_ub`), Lemma 3.3 (`lem_game_rank_lb`), and Theorem 3.1 (`thm_game_rank`:
  `Rank(R) = Value(R)` and `Rank(f) = Value(R_f)`).
* Asymmetric Beyersdorff–Galesi–Lauria Prover–Delayer game with round scores in `WithTop ℝ`
  (`⊤` when `p_b = 0`, `log₂(1 / p_b)` when `p_b > 0`), mimicry `Value(R) ≤ ASym-Value(R)`,
  and Proposition 3.4 (`prop_game_size`: `log₂ DTSize(R) = ASym-Value(R)` and
  `log₂ DTSize(f) = ASym-Value(R_f)`).
-/

public section

open PaperLib Cslib Cslib.BitString

namespace Papers.arxiv_2209_12877

/-! ## Shared Game State and Termination -/

/-- A relation `R ⊆ {0, 1}^ι × W` is determined under partial assignment `ρ` when there exists a
single witness `w : W` valid for all inputs `x` consistent with `ρ`. -/
@[expose] def RelDetermined {ι W : Type*} (R : Set ((ι → Bool) × W)) (ρ : PartialAssignment ι) :
    Prop :=
  ∃ w : W, ∀ x : ι → Bool, ρ.Agrees x → (x, w) ∈ R

/-- For a functional graph relation `R_f`, `RelDetermined (graphRel f) ρ` holds if and only if
`f ∘ ρ.fill` is constant. -/
theorem relDetermined_graphRel_iff {ι W : Type*} {f : (ι → Bool) → W}
    {ρ : PartialAssignment ι} :
    RelDetermined (graphRel f) ρ ↔ Function.IsConst (f ∘ ρ.fill) := by
  refine ⟨fun ⟨w, hw⟩ x y ↦ ?_, fun hconst ↦ ⟨f (ρ.fill fun _ ↦ false), fun x hx ↦ ?_⟩⟩
  · have hx := hw (ρ.fill x) (PartialAssignment.agrees_fill ρ x)
    have hy := hw (ρ.fill y) (PartialAssignment.agrees_fill ρ y)
    exact hx.symm.trans hy
  · have hfill := PartialAssignment.agrees_iff_fill_eq.mp hx
    change f (ρ.fill fun _ ↦ false) = f x
    rw [← hfill]
    exact hconst (fun _ ↦ false) x

/-- Relation `R_ρ = {(x, w) | (ρ.fill x, w) ∈ R}` restricted by a partial assignment `ρ`. -/
@[expose] def restrictRel {ι W : Type*} (R : Set ((ι → Bool) × W)) (ρ : PartialAssignment ι) :
    Set ((ι → Bool) × W) :=
  {p | (ρ.fill p.1, p.2) ∈ R}

/-- Restricting an `X`-complete relation by `ρ` preserves `X`-completeness. -/
theorem IsCompleteRel.restrict {ι W : Type*} {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R)
    (ρ : PartialAssignment ι) : IsCompleteRel (restrictRel R ρ) :=
  fun x ↦ hR (ρ.fill x)

/-- At `PartialAssignment.empty`, `restrictRel R empty = R`. -/
@[simp] theorem restrictRel_empty {ι W : Type*} (R : Set ((ι → Bool) × W)) :
    restrictRel R PartialAssignment.empty = R := by
  ext ⟨x, w⟩
  simp [restrictRel]

/-- If `R` is `X`-complete and not yet determined under `ρ`, then `ρ` has at least one free
coordinate (`ρ i = none`). -/
theorem exists_free_of_not_relDetermined {ι W : Type*} {R : Set ((ι → Bool) × W)}
    (hR : IsCompleteRel R) {ρ : PartialAssignment ι} (hnd : ¬ RelDetermined R ρ) :
    ∃ i : ι, ρ i = none := by
  by_contra! hall
  let x₀ : ι → Bool := fun i ↦ (ρ i).getD false
  obtain ⟨w, hw⟩ := hR x₀
  refine hnd ⟨w, fun x hx ↦ ?_⟩
  have hxeq : x = x₀ := by
    ext i
    cases hρ : ρ i with
    | none => exact (hall i hρ).elim
    | some b =>
      have hfill := PartialAssignment.agrees_iff_fill_eq.mp hx
      have hxi : x i = b := by rw [← hfill, PartialAssignment.fill_of_eq_some hρ]
      simp [x₀, hρ, hxi]
  rwa [hxeq]

/-- Chronological play history of `(queried_variable, assigned_bit)` rounds. -/
abbrev PlayHistory (ι : Type*) : Type _ :=
  List (ι × Bool)

/-- Reconstructs the partial assignment induced by a chronological play history `hist`. -/
def historyToAssign {ι : Type*} [DecidableEq ι] (hist : PlayHistory ι) : PartialAssignment ι :=
  hist.foldl (fun ρ p ↦ Function.update ρ p.1 (some p.2)) PartialAssignment.empty

@[simp] theorem historyToAssign_nil {ι : Type*} [DecidableEq ι] :
    historyToAssign ([] : PlayHistory ι) = PartialAssignment.empty := by rfl

@[simp] theorem historyToAssign_append_singleton {ι : Type*} [DecidableEq ι]
    (hist : PlayHistory ι) (i : ι) (b : Bool) :
    historyToAssign (hist ++ [(i, b)]) = Function.update (historyToAssign hist) i (some b) := by
  simp [historyToAssign]

theorem card_free_update_some {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : PartialAssignment ι} {i : ι} (hi : ρ i = none) (b : Bool) :
    (PartialAssignment.free (Function.update ρ i (some b))).card + 1 = ρ.free.card := by
  have himem : i ∈ ρ.free := PartialAssignment.mem_free.mpr hi
  have heq : PartialAssignment.free (Function.update ρ i (some b)) = ρ.free.erase i := by
    ext j
    simp only [PartialAssignment.mem_free, Finset.mem_erase]
    rcases eq_or_ne j i with rfl | hne <;> simp [*]
  rw [heq]
  exact Finset.card_erase_add_one himem

/-! ## Symmetric Prover–Delayer Game (Theorem 3.1, Lemmas 3.2 & 3.3) -/

/-- Move of the Delayer in the symmetric Prover–Delayer game: either commit to a bit `b` (`0`
points) or defer the choice to the Prover (`1` point). -/
inductive DelayerMove where
  /-- Delayer chooses the bit value `b` (`0` points). -/
  | choose (b : Bool) : DelayerMove
  /-- Delayer defers the choice to the Prover (`1` point). -/
  | defer : DelayerMove
  deriving DecidableEq

/-- Symmetric Delayer strategy: maps current partial assignment `ρ` and queried variable `i` to a
`DelayerMove`. -/
abbrev DelayerStrategy (ι : Type*) : Type _ :=
  PartialAssignment ι → ι → DelayerMove

/-- Adaptive Prover strategy in the symmetric game: given the chronological play history `hist`,
returns `some (queriedVar, bitChosenIfDeferred)` at active states (or `none` when finished). -/
abbrev ProverStrategy (ι : Type*) : Type _ :=
  PlayHistory ι → Option (ι × Bool)

/-- A Prover strategy `P` is valid for `R` if, at every non-terminal history `hist`, `P hist`
queries a currently unassigned variable (`historyToAssign hist i = none`). -/
@[expose] def ValidProverStrategy {ι W : Type*} [DecidableEq ι] (R : Set ((ι → Bool) × W))
    (P : ProverStrategy ι) : Prop :=
  ∀ hist : PlayHistory ι, ¬ RelDetermined R (historyToAssign hist) →
    ∃ i bP, P hist = some (i, bP) ∧ historyToAssign hist i = none

/-- Every `X`-complete relation admits a valid Prover strategy. -/
theorem exists_validProverStrategy {ι W : Type*} [DecidableEq ι] {R : Set ((ι → Bool) × W)}
    (hR : IsCompleteRel R) : ∃ P : ProverStrategy ι, ValidProverStrategy R P := by
  classical
  refine ⟨fun hist ↦
    if h : ∃ i : ι, historyToAssign hist i = none then some (Classical.choose h, false)
    else none, fun hist hnd ↦ ?_⟩
  have hex := exists_free_of_not_relDetermined hR hnd
  exact ⟨Classical.choose hex, false, dite_eq_left hex, Classical.choose_spec hex⟩

/-- Auxiliary round-by-round execution of the symmetric Prover–Delayer game with explicit fuel. -/
noncomputable def gameScoreAux {ι W : Type*} [DecidableEq ι] (R : Set ((ι → Bool) × W))
    (P : ProverStrategy ι) (D : DelayerStrategy ι) : ℕ → PlayHistory ι → ℕ
  | 0, _ => 0
  | fuel + 1, hist =>
    let ρ := historyToAssign hist
    @ite _ (RelDetermined R ρ) (Classical.propDecidable _) 0
      (match P hist with
        | none => 0
        | some (i, bP) =>
          if ρ i = none then
            match D ρ i with
            | .choose b => gameScoreAux R P D fuel (hist ++ [(i, b)])
            | .defer => 1 + gameScoreAux R P D fuel (hist ++ [(i, bP)])
          else 0)

/-- `gameScoreAux` with `0` fuel evaluates to `0`. -/
@[simp] theorem gameScoreAux_zero {ι W : Type*} [DecidableEq ι] (R : Set ((ι → Bool) × W))
    (P : ProverStrategy ι) (D : DelayerStrategy ι) (hist : PlayHistory ι) :
    gameScoreAux R P D 0 hist = 0 := by rfl

/-- One-step recursion equation for `gameScoreAux` on `fuel + 1`. -/
theorem gameScoreAux_succ {ι W : Type*} [DecidableEq ι] (R : Set ((ι → Bool) × W))
    (P : ProverStrategy ι) (D : DelayerStrategy ι) (fuel : ℕ) (hist : PlayHistory ι) :
    gameScoreAux R P D (fuel + 1) hist =
      @ite _ (RelDetermined R (historyToAssign hist)) (Classical.propDecidable _) 0
        (match P hist with
          | none => 0
          | some (i, bP) =>
            if historyToAssign hist i = none then
              match D (historyToAssign hist) i with
              | .choose b => gameScoreAux R P D fuel (hist ++ [(i, b)])
              | .defer => 1 + gameScoreAux R P D fuel (hist ++ [(i, bP)])
            else 0) := by rfl

/-- One-step recursion equation for `gameScoreAux` when `R` is not yet determined. -/
theorem gameScoreAux_succ_of_not_determined {ι W : Type*} [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (P : ProverStrategy ι) (D : DelayerStrategy ι) (fuel : ℕ)
    {hist : PlayHistory ι} (hnd : ¬ RelDetermined R (historyToAssign hist)) :
    gameScoreAux R P D (fuel + 1) hist =
      match P hist with
      | none => 0
      | some (i, bP) =>
        if historyToAssign hist i = none then
          match D (historyToAssign hist) i with
          | .choose b => gameScoreAux R P D fuel (hist ++ [(i, b)])
          | .defer => 1 + gameScoreAux R P D fuel (hist ++ [(i, bP)])
        else 0 := by
  rw [gameScoreAux_succ, ite_eq_right hnd]

/-- When `R` is already determined at `historyToAssign hist`, `gameScoreAux` is `0` for any
fuel. -/
theorem gameScoreAux_of_determined {ι W : Type*} [DecidableEq ι] {R : Set ((ι → Bool) × W)}
    (P : ProverStrategy ι) (D : DelayerStrategy ι) (fuel : ℕ) {hist : PlayHistory ι}
    (hdet : RelDetermined R (historyToAssign hist)) :
    gameScoreAux R P D fuel hist = 0 := by
  cases fuel with
  | zero => rfl
  | succ f => rw [gameScoreAux_succ, ite_eq_left hdet]

/-- Total Delayer score in the symmetric Prover–Delayer game on `R` when Prover plays `P` and
Delayer plays `D`. -/
noncomputable def gameScore {ι W : Type*} [Fintype ι] [DecidableEq ι]
    (R : Set ((ι → Bool) × W)) (P : ProverStrategy ι) (D : DelayerStrategy ι) : ℕ :=
  gameScoreAux R P D (Fintype.card ι) []

/-- `gameScore R P D` equals `gameScoreAux R P D (Fintype.card ι) []`. -/
theorem gameScore_eq_aux {ι W : Type*} [Fintype ι] [DecidableEq ι]
    (R : Set ((ι → Bool) × W)) (P : ProverStrategy ι) (D : DelayerStrategy ι) :
    gameScore R P D = gameScoreAux R P D (Fintype.card ι) [] := by rfl

/-- Delayer strategy `D` guarantees at least `k` points against every valid Prover strategy. -/
@[expose] def DelayerGuarantees {ι W : Type*} [Fintype ι] [DecidableEq ι] (R : Set ((ι → Bool) × W))
    (D : DelayerStrategy ι) (k : ℕ) : Prop :=
  ∀ P : ProverStrategy ι, ValidProverStrategy R P → k ≤ gameScore R P D

/-- Value `Value(R)` of the symmetric Prover–Delayer game: maximum `k` that the Delayer can always
score regardless of how the Prover plays. -/
noncomputable def gameValue {ι W : Type*} [Fintype ι] [DecidableEq ι]
    (R : Set ((ι → Bool) × W)) : ℕ :=
  sSup {k : ℕ | ∃ D : DelayerStrategy ι, DelayerGuarantees R D k}

theorem gameScoreAux_eq_of_card_free_le {ι W : Type*} [Fintype ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) (P : ProverStrategy ι)
    (D : DelayerStrategy ι) (hist : PlayHistory ι) {fuel₁ fuel₂ : ℕ}
    (hf₁ : (historyToAssign hist).free.card ≤ fuel₁)
    (hf₂ : (historyToAssign hist).free.card ≤ fuel₂) :
    gameScoreAux R P D fuel₁ hist = gameScoreAux R P D fuel₂ hist := by
  induction fuel₁ generalizing fuel₂ hist with
  | zero =>
    have h0 : (historyToAssign hist).free = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hf₁)
    have hdet : RelDetermined R (historyToAssign hist) := by
      by_contra hnd
      obtain ⟨i, hi⟩ := exists_free_of_not_relDetermined hR hnd
      exact Finset.notMem_empty i (h0 ▸ PartialAssignment.mem_free.mpr hi)
    cases fuel₂ with
    | zero => rfl
    | succ f₂ =>
      dsimp [gameScoreAux]
      rw [ite_eq_left hdet]
  | succ f₁ ih =>
    cases fuel₂ with
    | zero =>
      have h0 : (historyToAssign hist).free = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hf₂)
      have hdet : RelDetermined R (historyToAssign hist) := by
        by_contra hnd
        obtain ⟨i, hi⟩ := exists_free_of_not_relDetermined hR hnd
        exact Finset.notMem_empty i (h0 ▸ PartialAssignment.mem_free.mpr hi)
      dsimp [gameScoreAux]
      rw [ite_eq_left hdet]
    | succ f₂ =>
      dsimp [gameScoreAux]
      split_ifs with hdet
      · rfl
      · cases P hist with
        | none => rfl
        | some p =>
          obtain ⟨i, bP⟩ := p
          dsimp
          split_ifs with hnone
          · cases D (historyToAssign hist) i with
            | choose b =>
              have hcard := card_free_update_some hnone b
              exact ih (hist ++ [(i, b)])
                (by rw [historyToAssign_append_singleton]; omega)
                (by rw [historyToAssign_append_singleton]; omega)
            | defer =>
              dsimp only
              have hcard := card_free_update_some hnone bP
              rw [ih (hist ++ [(i, bP)]) (fuel₂ := f₂)
                (by rw [historyToAssign_append_singleton]; omega)
                (by rw [historyToAssign_append_singleton]; omega)]
          · rfl

private lemma gameScoreAux_le_fuel {ι W : Type*} [DecidableEq ι] (R : Set ((ι → Bool) × W))
    (P : ProverStrategy ι) (D : DelayerStrategy ι) (fuel : ℕ) (hist : PlayHistory ι) :
    gameScoreAux R P D fuel hist ≤ fuel := by
  induction fuel generalizing hist with
  | zero => simp [gameScoreAux]
  | succ fuel ih =>
    dsimp [gameScoreAux]
    split_ifs with hdet
    · exact Nat.zero_le _
    · cases P hist with
      | none => exact Nat.zero_le _
      | some p =>
        obtain ⟨i, bP⟩ := p
        dsimp
        split_ifs with hnone
        · cases D (historyToAssign hist) i with
          | choose b => exact (ih _).trans (Nat.le_succ fuel)
          | defer =>
            dsimp only
            have := ih (hist ++ [(i, bP)])
            omega
        · exact Nat.zero_le _

/-- `gameScore R P D` never exceeds `Fintype.card ι`. -/
theorem gameScore_le_card {ι W : Type*} [Fintype ι] [DecidableEq ι] (R : Set ((ι → Bool) × W))
    (P : ProverStrategy ι) (D : DelayerStrategy ι) : gameScore R P D ≤ Fintype.card ι :=
  gameScoreAux_le_fuel R P D (Fintype.card ι) []

private lemma bddAbove_delayerGuarantees {ι W : Type*} [Fintype ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) :
    BddAbove {k : ℕ | ∃ D : DelayerStrategy ι, DelayerGuarantees R D k} := by
  obtain ⟨P₀, hP₀⟩ := exists_validProverStrategy hR
  refine ⟨Fintype.card ι, fun k ⟨D, hD⟩ ↦ (hD P₀ hP₀).trans (gameScore_le_card R P₀ D)⟩

/-- Any Delayer guarantee `k` bounds `gameValue R` from below. -/
theorem le_gameValue_of_delayerGuarantees {ι W : Type*} [Fintype ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) {D : DelayerStrategy ι} {k : ℕ}
    (hD : DelayerGuarantees R D k) : k ≤ gameValue R :=
  le_csSup (bddAbove_delayerGuarantees hR) ⟨D, hD⟩

/-- Any valid Prover strategy `P` restricting every Delayer to at most `k` points bounds
`gameValue R` from above by `k`. -/
theorem gameValue_le_of_proverStrategy {ι W : Type*} [Fintype ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} {P : ProverStrategy ι} (hP : ValidProverStrategy R P) {k : ℕ}
    (hub : ∀ D : DelayerStrategy ι, gameScore R P D ≤ k) : gameValue R ≤ k := by
  have hne : {m : ℕ | ∃ D : DelayerStrategy ι, DelayerGuarantees R D m}.Nonempty :=
    ⟨0, fun _ _ ↦ .defer, fun _ _ ↦ Nat.zero_le _⟩
  exact csSup_le hne fun m ⟨D, hD⟩ ↦ (hD P hP).trans (hub D)

/-! ### Tree Restriction Helpers for Game Strategies -/

private lemma rank_restrict_le {ι W : Type*} (ρ : PartialAssignment ι)
    (t : Cslib.DecisionTree ι W) : (t.restrict ρ).rank ≤ t.rank := by
  induction t with
  | leaf _ => simp [Cslib.DecisionTree.restrict]
  | node i l r ihl ihr =>
    simp only [Cslib.DecisionTree.restrict]
    cases ρ i with
    | none => exact Cslib.DecisionTree.rank_node_le_rank_node ihl ihr
    | some b =>
      cases b
      · exact ihl.trans (Cslib.DecisionTree.rank_left_le_rank_node i l r)
      · exact ihr.trans (Cslib.DecisionTree.rank_right_le_rank_node i l r)

private lemma leafCount_restrict_le {ι W : Type*} (ρ : PartialAssignment ι)
    (t : Cslib.DecisionTree ι W) : (t.restrict ρ).leafCount ≤ t.leafCount := by
  induction t with
  | leaf _ => simp [Cslib.DecisionTree.restrict]
  | node i l r ihl ihr =>
    simp only [Cslib.DecisionTree.restrict, Cslib.DecisionTree.leafCount]
    cases ρ i with
    | none => exact Nat.add_le_add ihl ihr
    | some b => cases b <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

private lemma restrict_root_none {ι W : Type*} (ρ : PartialAssignment ι)
    (t : Cslib.DecisionTree ι W) {i : ι} {l r : Cslib.DecisionTree ι W}
    (h : t.restrict ρ = .node i l r) : ρ i = none := by
  induction t with
  | leaf _ => simp [Cslib.DecisionTree.restrict] at h
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [Cslib.DecisionTree.restrict] at h
    cases hρ : ρ j with
    | none =>
      rw [hρ] at h
      obtain ⟨rfl, _, _⟩ := Cslib.DecisionTree.node.inj h
      exact hρ
    | some b =>
      rw [hρ] at h
      cases b
      · exact ih₀ h
      · exact ih₁ h

private lemma restrict_update_eq {ι W : Type*} [DecidableEq ι] (ρ : PartialAssignment ι)
    {i : ι} (hi : ρ i = none) (b : Bool) (t : Cslib.DecisionTree ι W) :
    t.restrict (Function.update ρ i (some b)) =
      (t.restrict ρ).restrict (Function.update PartialAssignment.empty i (some b)) := by
  induction t with
  | leaf _ => rfl
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [Cslib.DecisionTree.restrict]
    rcases eq_or_ne j i with rfl | hne
    · simp only [hi, Function.update_self, Cslib.DecisionTree.restrict]
      cases b <;> simp [ih₀, ih₁]
    · simp only [Function.update_of_ne hne]
      cases ρ j with
      | none => simp [Cslib.DecisionTree.restrict, Function.update_of_ne hne, ih₀, ih₁]
      | some c => cases c <;> simp [ih₀, ih₁]

private lemma relDetermined_of_restrict_leaf {ι W : Type*} {R : Set ((ι → Bool) × W)}
    {t : Cslib.DecisionTree ι W} (ht : SolvesSearch t R) (ρ : PartialAssignment ι) {w : W}
    (hleaf : t.restrict ρ = .leaf w) : RelDetermined R ρ := by
  refine ⟨w, fun x hx ↦ ?_⟩
  have hfill := PartialAssignment.agrees_iff_fill_eq.mp hx
  have heval := Cslib.DecisionTree.eval_restrict ρ t x
  rw [hleaf, Cslib.DecisionTree.eval_leaf, hfill] at heval
  rw [heval]
  exact ht x

/-- Tree-based symmetric Prover strategy induced by `t : DecisionTree ι W`: evaluates `t.restrict`
at the current partial assignment `ρ`, queries its root variable `i`, and chooses the child of
smaller Strahler rank if the Delayer defers. -/
def treeProverStrategy {ι W : Type*} [DecidableEq ι] (t : Cslib.DecisionTree ι W) :
    ProverStrategy ι :=
  fun hist ↦
    match t.restrict (historyToAssign hist) with
    | .leaf _ => none
    | .node i l r => some (i, if l.rank ≤ r.rank then false else true)

/-- If `t` solves `SearchR` for `R`, then `treeProverStrategy t` is a valid Prover strategy. -/
theorem validProverStrategy_treeProverStrategy {ι W : Type*} [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} {t : Cslib.DecisionTree ι W} (ht : SolvesSearch t R) :
    ValidProverStrategy R (treeProverStrategy t) := fun hist hnd ↦ by
  dsimp [treeProverStrategy]
  cases hrest : t.restrict (historyToAssign hist) with
  | leaf w => exact (hnd (relDetermined_of_restrict_leaf ht _ hrest)).elim
  | node i l r => exact ⟨i, _, rfl, restrict_root_none _ t hrest⟩

private lemma gameScoreAux_treeProverStrategy_le {ι W : Type*} [DecidableEq ι]
    (R : Set ((ι → Bool) × W)) (t : Cslib.DecisionTree ι W)
    (D : DelayerStrategy ι) (fuel : ℕ) (hist : PlayHistory ι) :
    gameScoreAux R (treeProverStrategy t) D fuel hist ≤
      (t.restrict (historyToAssign hist)).rank := by
  induction fuel generalizing hist with
  | zero => simp [gameScoreAux]
  | succ fuel ih =>
    dsimp [gameScoreAux]
    split_ifs with hdet
    · exact Nat.zero_le _
    · dsimp [treeProverStrategy]
      cases hrest : t.restrict (historyToAssign hist) with
      | leaf w => exact Nat.zero_le _
      | node i l r =>
        dsimp
        have hnone : historyToAssign hist i = none := restrict_root_none _ t hrest
        rw [ite_eq_left hnone]
        have hbranch_le : ∀ b : Bool,
            (t.restrict (historyToAssign (hist ++ [(i, b)]))).rank ≤ (cond b r l).rank := fun b ↦ by
          rw [historyToAssign_append_singleton, restrict_update_eq _ hnone b t, hrest]
          simp only [Cslib.DecisionTree.restrict, Function.update_self]
          cases b <;> exact rank_restrict_le _ _
        cases D (historyToAssign hist) i with
        | choose b =>
          refine (ih (hist ++ [(i, b)])).trans ((hbranch_le b).trans ?_)
          cases b
          · exact Cslib.DecisionTree.rank_left_le_rank_node i l r
          · exact Cslib.DecisionTree.rank_right_le_rank_node i l r
        | defer =>
          dsimp only
          set bP := if l.rank ≤ r.rank then false else true
          have hsub := (ih (hist ++ [(i, bP)])).trans (hbranch_le bP)
          have hmin : (cond bP r l).rank = min l.rank r.rank := by
            dsimp [bP]
            split_ifs with hlr
            · simp [hlr]
            · simp [Nat.le_of_not_le hlr]
          have hnode := PaperLib.DecisionTree.one_add_min_rank_le_rank_node i l r
          omega

/-- **Lemma 3.2** (, Kullmann):
For every `X`-complete relation `R ⊆ {0, 1}^ι × W`, the Prover has a valid strategy restricting
every Delayer's score to at most `Rank(R)` points. -/
theorem lem_game_rank_ub {ι W : Type*} [Fintype ι] [DecidableEq ι] {R : Set ((ι → Bool) × W)}
    (hR : IsCompleteRel R) :
    ∃ P : ProverStrategy ι, ValidProverStrategy R P ∧
      ∀ D : DelayerStrategy ι, gameScore R P D ≤ relRank R := by
  obtain ⟨t, _, ht, hr⟩ := exists_solvesSearch_rank_eq_relRank hR
  refine ⟨treeProverStrategy t, validProverStrategy_treeProverStrategy ht, fun D ↦ ?_⟩
  refine (gameScoreAux_treeProverStrategy_le R t D (Fintype.card ι) []).trans ?_
  exact (rank_restrict_le _ t).trans_eq hr

/-- Rank-guided Delayer strategy from Lemma 3.3: chooses `b` if `Rank(R_{i, b}) > Rank(R_{i, ¬b})`
and defers when the two restricted ranks are equal. -/
noncomputable def rankDelayerStrategy {ι W : Type*} [DecidableEq ι] (R : Set ((ι → Bool) × W)) :
    DelayerStrategy ι :=
  fun ρ i ↦
    let r₀ := relRank (restrictRel R (Function.update ρ i (some false)))
    let r₁ := relRank (restrictRel R (Function.update ρ i (some true)))
    if r₁ < r₀ then .choose false
    else if r₀ < r₁ then .choose true
    else .defer

private lemma fill_update_eq_of_val {ι : Type*} [DecidableEq ι] (ρ : PartialAssignment ι)
    {i : ι} (hi : ρ i = none) {x : ι → Bool} {b : Bool} (hx : x i = b) :
    PartialAssignment.fill (Function.update ρ i (some b)) x = ρ.fill x := by
  ext j
  dsimp [PartialAssignment.fill]
  rcases eq_or_ne j i with rfl | hne
  · rw [Function.update_self, hi, hx]
    rfl
  · rw [Function.update_of_ne hne]

private lemma relRank_restrictRel_le_node {ι W : Type*} [Finite ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) (ρ : PartialAssignment ι) {i : ι}
    (hi : ρ i = none) :
    let r₀ := relRank (restrictRel R (Function.update ρ i (some false)))
    let r₁ := relRank (restrictRel R (Function.update ρ i (some true)))
    relRank (restrictRel R ρ) ≤ if r₀ = r₁ then r₀ + 1 else max r₀ r₁ := by
  obtain ⟨t₀, _, ht₀, hr₀⟩ :=
    exists_solvesSearch_rank_eq_relRank (hR.restrict (Function.update ρ i (some false)))
  obtain ⟨t₁, _, ht₁, hr₁⟩ :=
    exists_solvesSearch_rank_eq_relRank (hR.restrict (Function.update ρ i (some true)))
  have hsol : SolvesSearch (.node i t₀ t₁) (restrictRel R ρ) := fun x ↦ by
    dsimp [restrictRel]
    cases hxi : x i
    · simp only [Bool.cond_false, ← fill_update_eq_of_val ρ hi hxi]
      exact ht₀ x
    · simp only [Bool.cond_true, ← fill_update_eq_of_val ρ hi hxi]
      exact ht₁ x
  refine (relRank_le_rank hsol).trans_eq ?_
  rw [Cslib.DecisionTree.rank_node, hr₀, hr₁]

private lemma relRank_restrictRel_eq_zero_of_determined {ι W : Type*} {R : Set ((ι → Bool) × W)}
    {ρ : PartialAssignment ι} (hdet : RelDetermined R ρ) :
    relRank (restrictRel R ρ) = 0 := by
  obtain ⟨w, hw⟩ := hdet
  have hsol : SolvesSearch (.leaf w) (restrictRel R ρ) := fun x ↦
    hw (ρ.fill x) (PartialAssignment.agrees_fill ρ x)
  exact Nat.eq_zero_of_le_zero ((relRank_le_rank hsol).trans_eq (Cslib.DecisionTree.rank_leaf w))

private lemma le_gameScoreAux_rankDelayerStrategy {ι W : Type*} [Fintype ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) {P : ProverStrategy ι}
    (hP : ValidProverStrategy R P) :
    ∀ (k : ℕ) (hist : PlayHistory ι), (historyToAssign hist).free.card = k →
      relRank (restrictRel R (historyToAssign hist)) ≤
        gameScoreAux R P (rankDelayerStrategy R) k hist := by
  intro k
  induction k with
  | zero =>
    intro hist hcard
    have h0 : (historyToAssign hist).free = ∅ := Finset.card_eq_zero.mp hcard
    have hdet : RelDetermined R (historyToAssign hist) := by
      by_contra hnd
      obtain ⟨i, hi⟩ := exists_free_of_not_relDetermined hR hnd
      exact Finset.notMem_empty i (h0 ▸ PartialAssignment.mem_free.mpr hi)
    rw [relRank_restrictRel_eq_zero_of_determined hdet]
    exact Nat.zero_le _
  | succ k ih =>
    intro hist hcard
    dsimp [gameScoreAux]
    split_ifs with hdet
    · rw [relRank_restrictRel_eq_zero_of_determined hdet]
    · obtain ⟨i, bP, hPhist, hnone⟩ := hP hist hdet
      rw [hPhist]
      dsimp
      rw [ite_eq_left hnone]
      have hcard_b : ∀ b : Bool, (historyToAssign (hist ++ [(i, b)])).free.card = k := fun b ↦ by
        have hc := card_free_update_some hnone b
        rw [historyToAssign_append_singleton]
        omega
      have hnode := relRank_restrictRel_le_node hR (historyToAssign hist) hnone
      set r₀ := relRank (restrictRel R (Function.update (historyToAssign hist) i (some false)))
      set r₁ := relRank (restrictRel R (Function.update (historyToAssign hist) i (some true)))
      dsimp only at hnode
      dsimp [rankDelayerStrategy]
      change _ ≤ (match if r₁ < r₀ then DelayerMove.choose false
        else if r₀ < r₁ then DelayerMove.choose true else DelayerMove.defer with
        | .choose b => gameScoreAux R P (rankDelayerStrategy R) k (hist ++ [(i, b)])
        | .defer => 1 + gameScoreAux R P (rankDelayerStrategy R) k (hist ++ [(i, bP)]))
      split_ifs with h10 h01
      · have ih₀ := ih (hist ++ [(i, false)]) (hcard_b false)
        rw [historyToAssign_append_singleton] at ih₀
        have hr_le : relRank (restrictRel R (historyToAssign hist)) ≤ r₀ := by
          split_ifs at hnode <;> omega
        exact hr_le.trans ih₀
      · have ih₁ := ih (hist ++ [(i, true)]) (hcard_b true)
        rw [historyToAssign_append_singleton] at ih₁
        have hr_le : relRank (restrictRel R (historyToAssign hist)) ≤ r₁ := by
          split_ifs at hnode <;> omega
        exact hr_le.trans ih₁
      · dsimp only
        have heq : r₀ = r₁ := by omega
        have ihP := ih (hist ++ [(i, bP)]) (hcard_b bP)
        rw [historyToAssign_append_singleton] at ihP
        have hrP : relRank (restrictRel R (Function.update (historyToAssign hist) i (some bP))) =
            r₀ := by cases bP <;> [rfl; exact heq.symm]
        rw [hrP] at ihP
        rw [ite_eq_left heq] at hnode
        exact hnode.trans ((Nat.add_le_add_right ihP 1).trans_eq (Nat.add_comm _ 1))

/-- `rankDelayerStrategy R` guarantees at least `Rank(R)` points against every valid Prover
strategy. -/
theorem rankDelayerStrategy_guarantees {ι W : Type*} [Fintype ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) :
    DelayerGuarantees R (rankDelayerStrategy R) (relRank R) := by
  intro P hP
  have hcard : (historyToAssign ([] : PlayHistory ι)).free.card ≤ Fintype.card ι :=
    Finset.card_le_univ _
  have heq := gameScoreAux_eq_of_card_free_le hR P (rankDelayerStrategy R) []
    le_rfl hcard
  dsimp [gameScore]
  rw [← heq]
  simpa using le_gameScoreAux_rankDelayerStrategy hR hP _ [] rfl

/-- **Lemma 3.3** (, Esteban–Torán):
For every `X`-complete relation `R ⊆ {0, 1}^ι × W`, the Delayer has a strategy guaranteeing at
least `Rank(R)` points against every valid Prover strategy. -/
theorem lem_game_rank_lb {ι W : Type*} [Fintype ι] [DecidableEq ι] {R : Set ((ι → Bool) × W)}
    (hR : IsCompleteRel R) :
    ∃ D : DelayerStrategy ι, DelayerGuarantees R D (relRank R) :=
  ⟨rankDelayerStrategy R, rankDelayerStrategy_guarantees hR⟩

/-- **Theorem 3.1** (, Pudlák–Impagliazzo / Kullmann / Esteban–Torán):
For every `X`-complete relation `R ⊆ {0, 1}^ι × W`, `Rank(R) = Value(R)`; in particular, for every
Boolean function `f : {0, 1}^ι → Bool`, `Rank(f) = Value(R_f)`. -/
theorem thm_game_rank {ι W : Type*} [Fintype ι] [DecidableEq ι] {R : Set ((ι → Bool) × W)}
    (hR : IsCompleteRel R) : relRank R = gameValue R := by
  obtain ⟨P, hP, hub⟩ := lem_game_rank_ub hR
  obtain ⟨D, hlb⟩ := lem_game_rank_lb hR
  exact le_antisymm (le_gameValue_of_delayerGuarantees hR hlb)
    (gameValue_le_of_proverStrategy hP hub)

/-- Boolean-function specialization of Theorem 3.1 (`Rank(f) = Value(R_f)`). -/
theorem thm_game_rank_fn {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    dtRank f = gameValue (graphRel f) :=
  (dtRank_eq_relRank_graphRel f).trans (thm_game_rank (isCompleteRel_graphRel f))

/-! ## Asymmetric Prover–Delayer Game (Proposition 3.4) -/

/-- Probability distribution `(p_0, p_1)` on `Bool` specified by the Delayer in one round of the
asymmetric Prover–Delayer game. -/
structure AsymDelayerDist where
  /-- Probability mass assigned to `false` (`0`). -/
  p0 : ℝ
  /-- Probability mass assigned to `true` (`1`). -/
  p1 : ℝ
  /-- Nonnegativity of `p_0`. -/
  hp0 : 0 ≤ p0
  /-- Nonnegativity of `p_1`. -/
  hp1 : 0 ≤ p1
  /-- Normalization `p_0 + p_1 = 1`. -/
  hsum : p0 + p1 = 1

/-- Selects `p_0` for `false` and `p_1` for `true`. -/
@[expose] def AsymDelayerDist.prob (d : AsymDelayerDist) (b : Bool) : ℝ :=
  cond b d.p1 d.p0

/-- `0 ≤ d.prob b` for every `b : Bool`. -/
theorem AsymDelayerDist.prob_nonneg (d : AsymDelayerDist) (b : Bool) : 0 ≤ d.prob b := by
  cases b <;> [exact d.hp0; exact d.hp1]

/-- `d.prob b ≤ 1` for every `b : Bool`. -/
theorem AsymDelayerDist.prob_le_one (d : AsymDelayerDist) (b : Bool) : d.prob b ≤ 1 := by
  have h0 := d.hp0
  have h1 := d.hp1
  have hs := d.hsum
  cases b <;> simp only [AsymDelayerDist.prob, Bool.cond_false, Bool.cond_true] <;> linarith

/-- Round score `log₂(1 / p_b) ∈ WithTop ℝ` in the asymmetric game, taking the exact value `⊤`
(`+∞`) when `p_b = 0` (matching Section 8, Case 1). -/
noncomputable def asymRoundScore (p : ℝ) : WithTop ℝ :=
  if p ≤ 0 then ⊤ else ↑(Real.logb 2 (1 / p))

/-- When `p ≤ 0`, `asymRoundScore p = ⊤`. -/
theorem asymRoundScore_of_nonpos {p : ℝ} (hp : p ≤ 0) : asymRoundScore p = ⊤ :=
  ite_eq_left hp

/-- When `0 < p`, `asymRoundScore p = ↑(log₂(1 / p))`. -/
theorem asymRoundScore_of_pos {p : ℝ} (hp : 0 < p) :
    asymRoundScore p = ↑(Real.logb 2 (1 / p)) :=
  ite_eq_right (not_le.mpr hp)

/-- For `p ∈ [0, 1]`, `0 ≤ asymRoundScore p`. -/
theorem asymRoundScore_nonneg {p : ℝ} (hp1 : p ≤ 1) : (0 : WithTop ℝ) ≤ asymRoundScore p := by
  dsimp [asymRoundScore]
  split_ifs with hp0
  · exact le_top
  · push Not at hp0
    have hge1 : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1
    have hlog : 0 ≤ Real.logb 2 (1 / p) := Real.logb_nonneg (by norm_num) hge1
    exact_mod_cast hlog

/-- Asymmetric Delayer strategy: maps current partial assignment `ρ` and queried variable `i` to a
probability distribution `(p_0, p_1)` on `Bool`. -/
abbrev AsymDelayerStrategy (ι : Type*) : Type _ :=
  PartialAssignment ι → ι → AsymDelayerDist

/-- Adaptive Prover strategy in the asymmetric game: given `hist`, queries `i` and chooses
`b : Bool` after observing the Delayer's distribution `d : AsymDelayerDist`. -/
abbrev AsymProverStrategy (ι : Type*) : Type _ :=
  PlayHistory ι → Option (ι × (AsymDelayerDist → Bool))

/-- Validity of an asymmetric Prover strategy `P`: every non-terminal history queries a free
variable. -/
@[expose] def ValidAsymProverStrategy {ι W : Type*} [DecidableEq ι] (R : Set ((ι → Bool) × W))
    (P : AsymProverStrategy ι) : Prop :=
  ∀ hist : PlayHistory ι, ¬ RelDetermined R (historyToAssign hist) →
    ∃ i chooseBit, P hist = some (i, chooseBit) ∧ historyToAssign hist i = none

/-- Auxiliary round-by-round execution of the asymmetric Prover–Delayer game in `WithTop ℝ`. -/
noncomputable def asymGameScoreAux {ι W : Type*} [DecidableEq ι] (R : Set ((ι → Bool) × W))
    (P : AsymProverStrategy ι) (D : AsymDelayerStrategy ι) : ℕ → PlayHistory ι → WithTop ℝ
  | 0, _ => 0
  | fuel + 1, hist =>
    let ρ := historyToAssign hist
    @ite _ (RelDetermined R ρ) (Classical.propDecidable _) 0
      (match P hist with
        | none => 0
        | some (i, chooseBit) =>
          if ρ i = none then
            let d := D ρ i
            let b := chooseBit d
            asymRoundScore (d.prob b) + asymGameScoreAux R P D fuel (hist ++ [(i, b)])
          else 0)

/-- `asymGameScoreAux` with `0` fuel evaluates to `0`. -/
@[simp] theorem asymGameScoreAux_zero {ι W : Type*} [DecidableEq ι] (R : Set ((ι → Bool) × W))
    (P : AsymProverStrategy ι) (D : AsymDelayerStrategy ι) (hist : PlayHistory ι) :
    asymGameScoreAux R P D 0 hist = 0 := by rfl

/-- One-step recursion equation for `asymGameScoreAux` on `fuel + 1`. -/
theorem asymGameScoreAux_succ {ι W : Type*} [DecidableEq ι] (R : Set ((ι → Bool) × W))
    (P : AsymProverStrategy ι) (D : AsymDelayerStrategy ι) (fuel : ℕ) (hist : PlayHistory ι) :
    asymGameScoreAux R P D (fuel + 1) hist =
      @ite _ (RelDetermined R (historyToAssign hist)) (Classical.propDecidable _) 0
        (match P hist with
          | none => 0
          | some (i, chooseBit) =>
            if historyToAssign hist i = none then
              let d := D (historyToAssign hist) i
              let b := chooseBit d
              asymRoundScore (d.prob b) + asymGameScoreAux R P D fuel (hist ++ [(i, b)])
            else 0) := by rfl

/-- Total Delayer score `∈ WithTop ℝ` in the asymmetric Prover–Delayer game on `R`. -/
noncomputable def asymGameScore {ι W : Type*} [Fintype ι] [DecidableEq ι]
    (R : Set ((ι → Bool) × W)) (P : AsymProverStrategy ι) (D : AsymDelayerStrategy ι) :
    WithTop ℝ :=
  asymGameScoreAux R P D (Fintype.card ι) []

/-- `asymGameScore R P D` equals `asymGameScoreAux R P D (Fintype.card ι) []`. -/
theorem asymGameScore_eq_aux {ι W : Type*} [Fintype ι] [DecidableEq ι]
    (R : Set ((ι → Bool) × W)) (P : AsymProverStrategy ι) (D : AsymDelayerStrategy ι) :
    asymGameScore R P D = asymGameScoreAux R P D (Fintype.card ι) [] := by rfl

/-- Asymmetric Delayer strategy `D` guarantees score at least `v : WithTop ℝ` against every valid
asymmetric Prover strategy. -/
@[expose] def AsymDelayerGuarantees {ι W : Type*} [Fintype ι] [DecidableEq ι]
    (R : Set ((ι → Bool) × W)) (D : AsymDelayerStrategy ι) (v : WithTop ℝ) : Prop :=
  ∀ P : AsymProverStrategy ι, ValidAsymProverStrategy R P → v ≤ asymGameScore R P D

/-- Value `ASym-Value(R)` of the asymmetric Prover–Delayer game. -/
noncomputable def asymGameValue {ι W : Type*} [Fintype ι] [DecidableEq ι]
    (R : Set ((ι → Bool) × W)) : ℝ :=
  sSup {v : ℝ | ∃ D : AsymDelayerStrategy ι, AsymDelayerGuarantees R D (v : WithTop ℝ)}

theorem asymGameScoreAux_eq_of_card_free_le {ι W : Type*} [Fintype ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) (P : AsymProverStrategy ι)
    (D : AsymDelayerStrategy ι) (hist : PlayHistory ι) {fuel₁ fuel₂ : ℕ}
    (hf₁ : (historyToAssign hist).free.card ≤ fuel₁)
    (hf₂ : (historyToAssign hist).free.card ≤ fuel₂) :
    asymGameScoreAux R P D fuel₁ hist = asymGameScoreAux R P D fuel₂ hist := by
  induction fuel₁ generalizing fuel₂ hist with
  | zero =>
    have h0 : (historyToAssign hist).free = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hf₁)
    have hdet : RelDetermined R (historyToAssign hist) := by
      by_contra hnd
      obtain ⟨i, hi⟩ := exists_free_of_not_relDetermined hR hnd
      exact Finset.notMem_empty i (h0 ▸ PartialAssignment.mem_free.mpr hi)
    cases fuel₂ with
    | zero => rfl
    | succ f₂ => dsimp [asymGameScoreAux]; rw [ite_eq_left hdet]
  | succ f₁ ih =>
    cases fuel₂ with
    | zero =>
      have h0 : (historyToAssign hist).free = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hf₂)
      have hdet : RelDetermined R (historyToAssign hist) := by
        by_contra hnd
        obtain ⟨i, hi⟩ := exists_free_of_not_relDetermined hR hnd
        exact Finset.notMem_empty i (h0 ▸ PartialAssignment.mem_free.mpr hi)
      dsimp [asymGameScoreAux]; rw [ite_eq_left hdet]
    | succ f₂ =>
      dsimp [asymGameScoreAux]
      split_ifs with hdet
      · rfl
      · cases P hist with
        | none => rfl
        | some p =>
          obtain ⟨i, chooseBit⟩ := p
          dsimp
          split_ifs with hnone
          · set b := chooseBit (D (historyToAssign hist) i)
            have hcard := card_free_update_some hnone b
            rw [ih (hist ++ [(i, b)]) (fuel₂ := f₂)
              (by rw [historyToAssign_append_singleton]; omega)
              (by rw [historyToAssign_append_singleton]; omega)]
          · rfl

private lemma asymGameScoreAux_nonneg {ι W : Type*} [DecidableEq ι] (R : Set ((ι → Bool) × W))
    (P : AsymProverStrategy ι) (D : AsymDelayerStrategy ι) (fuel : ℕ) (hist : PlayHistory ι) :
    (0 : WithTop ℝ) ≤ asymGameScoreAux R P D fuel hist := by
  induction fuel generalizing hist with
  | zero => simp [asymGameScoreAux]
  | succ fuel ih =>
    dsimp [asymGameScoreAux]
    split_ifs with hdet
    · exact le_rfl
    · cases P hist with
      | none => exact le_rfl
      | some p =>
        obtain ⟨i, chooseBit⟩ := p
        dsimp
        split_ifs with hnone
        · exact add_nonneg (asymRoundScore_nonneg ((D _ i).prob_le_one _)) (ih _)
        · exact le_rfl

/-- Uniform `(1/2, 1/2)` distribution on `Bool`. -/
noncomputable def uniformAsymDist : AsymDelayerDist where
  p0 := 1 / 2
  p1 := 1 / 2
  hp0 := by norm_num
  hp1 := by norm_num
  hsum := by norm_num

/-- Tree-based asymmetric Prover strategy induced by `t : DecisionTree ι W`: at `.node i l r`,
queries `i` and chooses `false` when `p_0 ≥ |l| / (|l| + |r|)` and `true` otherwise. -/
noncomputable def asymTreeProverStrategy {ι W : Type*} [DecidableEq ι]
    (t : Cslib.DecisionTree ι W) : AsymProverStrategy ι :=
  fun hist ↦
    match t.restrict (historyToAssign hist) with
    | .leaf _ => none
    | .node i l r =>
      some (i, fun d ↦
        if (l.leafCount : ℝ) / ((l.leafCount : ℝ) + (r.leafCount : ℝ)) ≤ d.p0
        then false else true)

/-- If `t` solves `SearchR` for `R`, `asymTreeProverStrategy t` is a valid asymmetric Prover
strategy. -/
theorem validAsymProverStrategy_tree {ι W : Type*} [DecidableEq ι] {R : Set ((ι → Bool) × W)}
    {t : Cslib.DecisionTree ι W} (ht : SolvesSearch t R) :
    ValidAsymProverStrategy R (asymTreeProverStrategy t) := fun hist hnd ↦ by
  dsimp [asymTreeProverStrategy]
  cases hrest : t.restrict (historyToAssign hist) with
  | leaf w => exact (hnd (relDetermined_of_restrict_leaf ht _ hrest)).elim
  | node i l r => exact ⟨i, _, rfl, restrict_root_none _ t hrest⟩

private lemma asymGameScoreAux_tree_le {ι W : Type*} [DecidableEq ι]
    (R : Set ((ι → Bool) × W)) (t : Cslib.DecisionTree ι W)
    (D : AsymDelayerStrategy ι) (fuel : ℕ) (hist : PlayHistory ι) :
    asymGameScoreAux R (asymTreeProverStrategy t) D fuel hist ≤
      ↑(Real.logb 2 ((t.restrict (historyToAssign hist)).leafCount : ℝ)) := by
  induction fuel generalizing hist with
  | zero =>
    simp only [asymGameScoreAux]
    have hge1 : (1 : ℝ) ≤ ((t.restrict (historyToAssign hist)).leafCount : ℝ) :=
      Nat.one_le_cast.mpr (t.restrict _).leafCount_pos
    have hlog : 0 ≤ Real.logb 2 ((t.restrict (historyToAssign hist)).leafCount : ℝ) :=
      Real.logb_nonneg (by norm_num) hge1
    exact_mod_cast hlog
  | succ fuel ih =>
    have hge1 : (1 : ℝ) ≤ ((t.restrict (historyToAssign hist)).leafCount : ℝ) :=
      Nat.one_le_cast.mpr (t.restrict _).leafCount_pos
    have hlog_nonneg : 0 ≤ Real.logb 2 ((t.restrict (historyToAssign hist)).leafCount : ℝ) :=
      Real.logb_nonneg (by norm_num) hge1
    dsimp [asymGameScoreAux]
    split_ifs with hdet
    · exact_mod_cast hlog_nonneg
    · dsimp [asymTreeProverStrategy]
      cases hrest : t.restrict (historyToAssign hist) with
      | leaf w =>
        rw [hrest] at hlog_nonneg
        dsimp only
        exact_mod_cast hlog_nonneg
      | node i l r =>
        dsimp
        have hnone : historyToAssign hist i = none := restrict_root_none _ t hrest
        rw [ite_eq_left hnone]
        set d := D (historyToAssign hist) i
        set s₀ : ℝ := (l.leafCount : ℝ)
        set s₁ : ℝ := (r.leafCount : ℝ)
        have hs₀_pos : 0 < s₀ := Nat.cast_pos.mpr l.leafCount_pos
        have hs₁_pos : 0 < s₁ := Nat.cast_pos.mpr r.leafCount_pos
        have hs_pos : 0 < s₀ + s₁ := by linarith
        have hleaf_node : ((Cslib.DecisionTree.node i l r).leafCount : ℝ) = s₀ + s₁ := by
          simp [Cslib.DecisionTree.leafCount, s₀, s₁]
        rw [hleaf_node]
        have hbranch_le : ∀ b : Bool,
            ((t.restrict (historyToAssign (hist ++ [(i, b)]))).leafCount : ℝ) ≤
              ((cond b r l).leafCount : ℝ) := fun b ↦ by
          rw [historyToAssign_append_singleton, restrict_update_eq _ hnone b t, hrest]
          simp only [Cslib.DecisionTree.restrict, Function.update_self]
          cases b <;> exact_mod_cast leafCount_restrict_le _ _
        by_cases hcmp : s₀ / (s₀ + s₁) ≤ d.p0
        · simp only [ite_eq_left hcmp]
          have hp0_pos : 0 < d.p0 := lt_of_lt_of_le (div_pos hs₀_pos hs_pos) hcmp
          have hrnd : asymRoundScore (d.prob false) = ↑(Real.logb 2 (1 / d.p0)) := by
            simp only [asymRoundScore, AsymDelayerDist.prob, Bool.cond_false]
            exact ite_eq_right (not_le.mpr hp0_pos)
          rw [hrnd]
          have ih₀ := ih (hist ++ [(i, false)])
          let lc₀ : ℝ :=
            ((t.restrict (historyToAssign (hist ++ [(i, false)]))).leafCount : ℝ)
          have hsub_pos : (0 : ℝ) < lc₀ :=
            Nat.cast_pos.mpr (t.restrict _).leafCount_pos
          have hlog_sub : Real.logb 2 lc₀ ≤ Real.logb 2 s₀ :=
            Real.logb_le_logb_of_le (by norm_num) hsub_pos (hbranch_le false)
          have hinv_le : 1 / d.p0 ≤ (s₀ + s₁) / s₀ := by
            rw [one_div_le (hp0_pos) (div_pos hs_pos hs₀_pos), one_div_div]
            exact hcmp
          have hlog_inv : Real.logb 2 (1 / d.p0) ≤ Real.logb 2 ((s₀ + s₁) / s₀) :=
            Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hp0_pos) hinv_le
          have hsum_log : Real.logb 2 ((s₀ + s₁) / s₀) + Real.logb 2 s₀ =
              Real.logb 2 (s₀ + s₁) := by
            rw [← Real.logb_mul (div_ne_zero hs_pos.ne' hs₀_pos.ne') hs₀_pos.ne',
              div_mul_cancel₀ _ hs₀_pos.ne']
          refine (add_le_add_right ih₀ _).trans ?_
          rw [← WithTop.coe_add]
          exact WithTop.coe_le_coe.mpr (by linarith)
        · simp only [ite_eq_right hcmp]
          have hcmp1 : s₁ / (s₀ + s₁) ≤ d.p1 := by
            have hsum_d := d.hsum
            have hsum_s : s₀ / (s₀ + s₁) + s₁ / (s₀ + s₁) = 1 := by
              rw [← add_div, div_self hs_pos.ne']
            linarith
          have hp1_pos : 0 < d.p1 := lt_of_lt_of_le (div_pos hs₁_pos hs_pos) hcmp1
          have hrnd : asymRoundScore (d.prob true) = ↑(Real.logb 2 (1 / d.p1)) := by
            simp only [asymRoundScore, AsymDelayerDist.prob, Bool.cond_true]
            exact ite_eq_right (not_le.mpr hp1_pos)
          rw [hrnd]
          have ih₁ := ih (hist ++ [(i, true)])
          let lc₁ : ℝ :=
            ((t.restrict (historyToAssign (hist ++ [(i, true)]))).leafCount : ℝ)
          have hsub_pos : (0 : ℝ) < lc₁ :=
            Nat.cast_pos.mpr (t.restrict _).leafCount_pos
          have hlog_sub : Real.logb 2 lc₁ ≤ Real.logb 2 s₁ :=
            Real.logb_le_logb_of_le (by norm_num) hsub_pos (hbranch_le true)
          have hinv_le : 1 / d.p1 ≤ (s₀ + s₁) / s₁ := by
            rw [one_div_le hp1_pos (div_pos hs_pos hs₁_pos), one_div_div]
            exact hcmp1
          have hlog_inv : Real.logb 2 (1 / d.p1) ≤ Real.logb 2 ((s₀ + s₁) / s₁) :=
            Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hp1_pos) hinv_le
          have hsum_log : Real.logb 2 ((s₀ + s₁) / s₁) + Real.logb 2 s₁ =
              Real.logb 2 (s₀ + s₁) := by
            rw [← Real.logb_mul (div_ne_zero hs_pos.ne' hs₁_pos.ne') hs₁_pos.ne',
              div_mul_cancel₀ _ hs₁_pos.ne']
          refine (add_le_add_right ih₁ _).trans ?_
          rw [← WithTop.coe_add]
          exact WithTop.coe_le_coe.mpr (by linarith)

/-- Asymmetric Prover upper bound: the Prover has a valid strategy restricting every asymmetric
Delayer to at most `log₂ DTSize(R)`. -/
theorem asymGameScore_prover_ub {ι W : Type*} [Fintype ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) :
    ∃ P : AsymProverStrategy ι, ValidAsymProverStrategy R P ∧
      ∀ D : AsymDelayerStrategy ι, asymGameScore R P D ≤ ↑(Real.logb 2 (relSize R : ℝ)) := by
  obtain ⟨t, _, ht, hs⟩ := exists_solvesSearch_leafCount_eq_relSize hR
  refine ⟨asymTreeProverStrategy t, validAsymProverStrategy_tree ht, fun D ↦ ?_⟩
  refine (asymGameScoreAux_tree_le R t D (Fintype.card ι) []).trans ?_
  have hpos : (0 : ℝ) < ((t.restrict PartialAssignment.empty).leafCount : ℝ) :=
    Nat.cast_pos.mpr (t.restrict _).leafCount_pos
  have hle : ((t.restrict PartialAssignment.empty).leafCount : ℝ) ≤ (relSize R : ℝ) := by
    rw [← hs]
    exact_mod_cast leafCount_restrict_le _ t
  exact WithTop.coe_le_coe.mpr (Real.logb_le_logb_of_le (by norm_num) hpos hle)

private lemma bddAbove_asymGuarantees {ι W : Type*} [Fintype ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) :
    BddAbove {v : ℝ | ∃ D : AsymDelayerStrategy ι, AsymDelayerGuarantees R D (v : WithTop ℝ)} := by
  obtain ⟨P, hP, hub⟩ := asymGameScore_prover_ub hR
  exact ⟨Real.logb 2 (relSize R : ℝ), fun v ⟨D, hD⟩ ↦
    WithTop.coe_le_coe.mp ((hD P hP).trans (hub D))⟩

private lemma nonempty_asymGuarantees {ι W : Type*} [Fintype ι] [DecidableEq ι]
    (R : Set ((ι → Bool) × W)) :
    {v : ℝ | ∃ D : AsymDelayerStrategy ι, AsymDelayerGuarantees R D (v : WithTop ℝ)}.Nonempty :=
  ⟨0, fun _ _ ↦ uniformAsymDist, fun P _ ↦ asymGameScoreAux_nonneg R P _ (Fintype.card ι) []⟩

/-- Any asymmetric Delayer guarantee `v : ℝ` bounds `asymGameValue R` from below. -/
theorem le_asymGameValue_of_guarantees {ι W : Type*} [Fintype ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) {D : AsymDelayerStrategy ι} {v : ℝ}
    (hD : AsymDelayerGuarantees R D (v : WithTop ℝ)) : v ≤ asymGameValue R :=
  le_csSup (bddAbove_asymGuarantees hR) ⟨D, hD⟩

/-- Size-proportional asymmetric Delayer strategy: responds with
`p_b = DTSize(R_{i, b}) / (DTSize(R_{i, 0}) + DTSize(R_{i, 1}))`. -/
noncomputable def sizeAsymDelayerStrategy {ι W : Type*} [Finite ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) : AsymDelayerStrategy ι :=
  fun ρ i ↦
    let s₀ : ℕ := relSize (restrictRel R (Function.update ρ i (some false)))
    let s₁ : ℕ := relSize (restrictRel R (Function.update ρ i (some true)))
    have hs₀ : 1 ≤ s₀ := one_le_relSize (hR.restrict _)
    have hs₁ : 1 ≤ s₁ := one_le_relSize (hR.restrict _)
    have hpos : (0 : ℝ) < (s₀ : ℝ) + (s₁ : ℝ) := by positivity
    { p0 := (s₀ : ℝ) / ((s₀ : ℝ) + (s₁ : ℝ))
      p1 := (s₁ : ℝ) / ((s₀ : ℝ) + (s₁ : ℝ))
      hp0 := by positivity
      hp1 := by positivity
      hsum := by rw [← add_div, div_self hpos.ne'] }

private lemma relSize_restrictRel_le_add {ι W : Type*} [Finite ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) (ρ : PartialAssignment ι) {i : ι}
    (hi : ρ i = none) :
    relSize (restrictRel R ρ) ≤
      relSize (restrictRel R (Function.update ρ i (some false))) +
        relSize (restrictRel R (Function.update ρ i (some true))) := by
  obtain ⟨t₀, _, ht₀, hs₀⟩ :=
    exists_solvesSearch_leafCount_eq_relSize (hR.restrict (Function.update ρ i (some false)))
  obtain ⟨t₁, _, ht₁, hs₁⟩ :=
    exists_solvesSearch_leafCount_eq_relSize (hR.restrict (Function.update ρ i (some true)))
  have hsol : SolvesSearch (.node i t₀ t₁) (restrictRel R ρ) := fun x ↦ by
    dsimp [restrictRel]
    cases hxi : x i
    · simp only [Bool.cond_false, ← fill_update_eq_of_val ρ hi hxi]
      exact ht₀ x
    · simp only [Bool.cond_true, ← fill_update_eq_of_val ρ hi hxi]
      exact ht₁ x
  exact (relSize_le_leafCount hsol).trans_eq (by simp [Cslib.DecisionTree.leafCount, hs₀, hs₁])

private lemma relSize_restrictRel_eq_one_of_determined {ι W : Type*} [Finite ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) {ρ : PartialAssignment ι}
    (hdet : RelDetermined R ρ) : relSize (restrictRel R ρ) = 1 := by
  obtain ⟨w, hw⟩ := hdet
  have hsol : SolvesSearch (.leaf w) (restrictRel R ρ) := fun x ↦
    hw (ρ.fill x) (PartialAssignment.agrees_fill ρ x)
  exact le_antisymm ((relSize_le_leafCount hsol).trans_eq rfl) (one_le_relSize (hR.restrict ρ))

private lemma le_asymGameScoreAux_sizeDelayer {ι W : Type*} [Fintype ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) {P : AsymProverStrategy ι}
    (hP : ValidAsymProverStrategy R P) :
    ∀ (k : ℕ) (hist : PlayHistory ι), (historyToAssign hist).free.card = k →
      ↑(Real.logb 2 (relSize (restrictRel R (historyToAssign hist)) : ℝ)) ≤
        asymGameScoreAux R P (sizeAsymDelayerStrategy hR) k hist := by
  intro k
  induction k with
  | zero =>
    intro hist hcard
    have h0 : (historyToAssign hist).free = ∅ := Finset.card_eq_zero.mp hcard
    have hdet : RelDetermined R (historyToAssign hist) := by
      by_contra hnd
      obtain ⟨i, hi⟩ := exists_free_of_not_relDetermined hR hnd
      exact Finset.notMem_empty i (h0 ▸ PartialAssignment.mem_free.mpr hi)
    rw [relSize_restrictRel_eq_one_of_determined hR hdet, Nat.cast_one, Real.logb_one]
    simp [asymGameScoreAux]
  | succ k ih =>
    intro hist hcard
    dsimp [asymGameScoreAux]
    split_ifs with hdet
    · rw [relSize_restrictRel_eq_one_of_determined hR hdet, Nat.cast_one, Real.logb_one]
      rfl
    · obtain ⟨i, chooseBit, hPhist, hnone⟩ := hP hist hdet
      rw [hPhist]
      dsimp
      rw [ite_eq_left hnone]
      let s₀ := relSize (restrictRel R (Function.update (historyToAssign hist) i (some false)))
      let s₁ := relSize (restrictRel R (Function.update (historyToAssign hist) i (some true)))
      have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := Nat.cast_pos.mpr (one_le_relSize (hR.restrict _))
      have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr (one_le_relSize (hR.restrict _))
      have hsum_pos : (0 : ℝ) < (s₀ : ℝ) + (s₁ : ℝ) := by linarith
      have hs_curr_pos : (0 : ℝ) < (relSize (restrictRel R (historyToAssign hist)) : ℝ) :=
        Nat.cast_pos.mpr (one_le_relSize (hR.restrict _))
      have hs_add : (relSize (restrictRel R (historyToAssign hist)) : ℝ) ≤ (s₀ : ℝ) + (s₁ : ℝ) := by
        exact_mod_cast relSize_restrictRel_le_add hR (historyToAssign hist) hnone
      have hlog_add : Real.logb 2 (relSize (restrictRel R (historyToAssign hist)) : ℝ) ≤
          Real.logb 2 ((s₀ : ℝ) + (s₁ : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) hs_curr_pos hs_add
      set d := sizeAsymDelayerStrategy hR (historyToAssign hist) i
      have hcard_b : ∀ b : Bool, (historyToAssign (hist ++ [(i, b)])).free.card = k := fun b ↦ by
        have hc := card_free_update_some hnone b
        rw [historyToAssign_append_singleton]
        omega
      cases hb : chooseBit d
      · have ih_0 := ih (hist ++ [(i, false)]) (hcard_b false)
        rw [historyToAssign_append_singleton] at ih_0
        have hd0 : d.prob false = (s₀ : ℝ) / ((s₀ : ℝ) + (s₁ : ℝ)) := rfl
        have hp_pos : 0 < d.prob false := by rw [hd0]; exact div_pos hs₀_pos hsum_pos
        have hrnd : asymRoundScore (d.prob false) =
            ↑(Real.logb 2 (((s₀ : ℝ) + (s₁ : ℝ)) / (s₀ : ℝ))) := by
          rw [asymRoundScore_of_pos hp_pos, hd0, one_div_div]
        rw [hrnd]
        refine le_trans ?_ (add_le_add_right ih_0 _)
        rw [← WithTop.coe_add]
        have hmul : Real.logb 2 (((s₀ : ℝ) + (s₁ : ℝ)) / (s₀ : ℝ)) + Real.logb 2 (s₀ : ℝ) =
            Real.logb 2 ((s₀ : ℝ) + (s₁ : ℝ)) := by
          rw [← Real.logb_mul (div_ne_zero hsum_pos.ne' hs₀_pos.ne') hs₀_pos.ne',
            div_mul_cancel₀ _ hs₀_pos.ne']
        exact WithTop.coe_le_coe.mpr (by linarith)
      · have ih_1 := ih (hist ++ [(i, true)]) (hcard_b true)
        rw [historyToAssign_append_singleton] at ih_1
        have hd1 : d.prob true = (s₁ : ℝ) / ((s₀ : ℝ) + (s₁ : ℝ)) := rfl
        have hp_pos : 0 < d.prob true := by rw [hd1]; exact div_pos hs₁_pos hsum_pos
        have hrnd : asymRoundScore (d.prob true) =
            ↑(Real.logb 2 (((s₀ : ℝ) + (s₁ : ℝ)) / (s₁ : ℝ))) := by
          rw [asymRoundScore_of_pos hp_pos, hd1, one_div_div]
        rw [hrnd]
        refine le_trans ?_ (add_le_add_right ih_1 _)
        rw [← WithTop.coe_add]
        have hmul : Real.logb 2 (((s₀ : ℝ) + (s₁ : ℝ)) / (s₁ : ℝ)) + Real.logb 2 (s₁ : ℝ) =
            Real.logb 2 ((s₀ : ℝ) + (s₁ : ℝ)) := by
          rw [← Real.logb_mul (div_ne_zero hsum_pos.ne' hs₁_pos.ne') hs₁_pos.ne',
            div_mul_cancel₀ _ hs₁_pos.ne']
        exact WithTop.coe_le_coe.mpr (by linarith)

/-- **Proposition 3.4** (, Beyersdorff–Galesi–Lauria):
For every `X`-complete relation `R ⊆ {0, 1}^ι × W`, `log₂ DTSize(R) = ASym-Value(R)`. -/
theorem prop_game_size {ι W : Type*} [Fintype ι] [DecidableEq ι] {R : Set ((ι → Bool) × W)}
    (hR : IsCompleteRel R) : Real.logb 2 (relSize R : ℝ) = asymGameValue R := by
  refine le_antisymm ?_ ?_
  · refine le_asymGameValue_of_guarantees (D := sizeAsymDelayerStrategy hR) hR fun P hP ↦ ?_
    have hcard : (historyToAssign ([] : PlayHistory ι)).free.card ≤ Fintype.card ι :=
      Finset.card_le_univ _
    have heq := asymGameScoreAux_eq_of_card_free_le hR P (sizeAsymDelayerStrategy hR) []
      le_rfl hcard
    dsimp [asymGameScore]
    rw [← heq]
    simpa using le_asymGameScoreAux_sizeDelayer hR hP _ [] rfl
  · obtain ⟨P, hP, hub⟩ := asymGameScore_prover_ub hR
    exact csSup_le (nonempty_asymGuarantees R) fun v ⟨D, hD⟩ ↦
      WithTop.coe_le_coe.mp ((hD P hP).trans (hub D))

/-- Boolean-function specialization of Proposition 3.4 (`log₂ DTSize(f) = ASym-Value(R_f)`). -/
theorem prop_game_size_fn {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    Real.logb 2 (dtSize f : ℝ) = asymGameValue (graphRel f) := by
  rw [dtSize_eq_relSize_graphRel f]
  exact prop_game_size (isCompleteRel_graphRel f)

/-- Mimicry of a symmetric Delayer strategy inside the asymmetric game (`p_b = 1` on `.choose b`
and `(1/2, 1/2)` on `.defer`). -/
noncomputable def mimicAsymDelayer {ι : Type*} (D : DelayerStrategy ι) : AsymDelayerStrategy ι :=
  fun ρ i ↦
    match D ρ i with
    | .choose false => ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
    | .choose true => ⟨0, 1, by norm_num, by norm_num, by norm_num⟩
    | .defer => uniformAsymDist

/-- Symmetric game value never exceeds asymmetric game value (`Value(R) ≤ ASym-Value(R)`). -/
theorem gameValue_le_asymGameValue {ι W : Type*} [Fintype ι] [DecidableEq ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) :
    (gameValue R : ℝ) ≤ asymGameValue R := by
  rw [← thm_game_rank hR, ← prop_game_size hR]
  obtain ⟨t, _, ht, hs⟩ := exists_solvesSearch_leafCount_eq_relSize hR
  exact (Nat.cast_le.mpr (relRank_le_rank ht)).trans
    ((PaperLib.DecisionTree.rank_le_logb_leafCount_le_depth t).1.trans_eq (by rw [hs]))

end Papers.arxiv_2209_12877
