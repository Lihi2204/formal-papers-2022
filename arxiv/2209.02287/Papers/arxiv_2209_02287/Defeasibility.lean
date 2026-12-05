module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kees van Berkel, Tim S. Lyon, Matteo
   Pascucci, "A logical analysis of instrumentality judgments: means-end relations in the
   context of experience and expectations", arXiv:2209.02287 (v1),
   https://arxiv.org/abs/2209.02287.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02287.Closure
public import Papers.arxiv_2209_02287.SyntacticInstrumentality

/-!
# Defeasibility of Instrumentality Judgments and Boundary Counterexamples

Formalizes the three dimensions of defeasibility of instrumentality judgments in
$\mathcal{L}_{\mathsf{TLAE}}$ (sensitivity to past-interval shortening and extension, temporal
persistence of candidate instruments versus future revision of proper and excellent instruments,
and discrepancy between expectations and actual continuations), learning of available instruments
from unexpected transitions, and boundary counterexamples for literal frame functionality and
empty-agent independence from `arXiv:2209.02287v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_02287.QuasiFrame.HasLiteralPA3`,
  `Papers.arxiv_2209_02287.relActBox_empty_of_hasLiteralPA3`,
  `Papers.arxiv_2209_02287.not_provable_empty_a5`: boundary counterexamples for literal `w = v`
  in `p(A3)` and the empty agent list in `A5`.
- `Papers.arxiv_2209_02287.not_provable_candInstr_shorten`,
  `Papers.arxiv_2209_02287.not_provable_exInstr_shorten`,
  `Papers.arxiv_2209_02287.provable_exCandInstr_extend_iff`,
  `Papers.arxiv_2209_02287.provable_exInstr_extend_iff`: sensitivity of instrumentality to
  shortening and extending past intervals.
- `Papers.arxiv_2209_02287.provable_candInstr_imp_box_candInstr_succ`,
  `Papers.arxiv_2209_02287.not_provable_instr_persist_actBox`,
  `Papers.arxiv_2209_02287.not_provable_exCandInstr_persist_actBox`,
  `Papers.arxiv_2209_02287.not_provable_exInstr_persist_actBox`: persistence of candidate
  instruments versus defeasibility of proper and excellent instruments across transitions.
- `Papers.arxiv_2209_02287.fig3Model`, `Papers.arxiv_2209_02287.fig3Model_isTLAEModel`,
  `Papers.arxiv_2209_02287.not_provable_exInstr_imp_actBox_outcome`,
  `Papers.arxiv_2209_02287.satisfies_candInstr_of_unexpected_step`,
  `Papers.arxiv_2209_02287.unexpectedLearnModel_availInstr_of_unexpected`: branching-time model
  of expectations versus actual continuation and learning from unexpected events.

## Source correspondence

- `Resubmission2022.tex` (`arXiv:2209.02287v1`), Section 2.5
  (, lines 551–579), Section 3.3, and Section 5.3
  (, lines 1723–1756).

## Formalization Notes

- Provides compiling counterexamples (`relActBox_empty_of_hasLiteralPA3`,
  `not_hasLiteralPA3_natChainFrame`) for the typographical `w = v` clause in `p(A3)` of
   (line 827); documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2209_02287

universe u v w

/-! ## Frame Functionality and Empty-List Independence Counterexamples -/

section BoundaryCounterexamples

variable {Act : Type u} {Agent : Type v} {W : Type w}

/-- Literal transcription of the functionality condition on $R_{[\mathsf{A}]}$ equating the
evaluating state $w$ with its successor $v$. -/
def QuasiFrame.HasLiteralPA3 (F : QuasiFrame Act Agent W) : Prop :=
  ∀ w u v, F.relActBox w u → F.relActBox w v → w = v

theorem QuasiFrame.hasLiteralPA3_def (F : QuasiFrame Act Agent W) :
    F.HasLiteralPA3 = ∀ w u v, F.relActBox w u → F.relActBox w v → w = v :=
  QuasiFrame.HasLiteralPA3.eq_1 F

@[simp] theorem QuasiFrame.hasLiteralPA3_iff (F : QuasiFrame Act Agent W) :
    F.HasLiteralPA3 ↔ ∀ w u v, F.relActBox w u → F.relActBox w v → w = v := by
  simp [QuasiFrame.HasLiteralPA3]

/-- Under the temporal-past frame axioms and $R_{[\mathsf{A}]} \subseteq R_{\Box}$, the literal
condition `w = v` forces $R_{[\mathsf{A}]}$ to be empty by irreflexivity. -/
theorem relActBox_empty_of_hasLiteralPA3 {F : QuasiFrame Act Agent W}
    (hpA4 : ∀ w u, F.relActBox w u → F.relBox w u)
    (hpA10_11 : ∀ w v, F.relBox w v ↔ F.relPastBox v w)
    (hpA12 : ∀ w u v, F.relPastBox w u → F.relPastBox w v → u = v)
    (hpA9_14 : ∀ w v, F.relHist w v ↔ Relation.TransGen F.relPastBox w v)
    (hpA13 : ∀ w, (∀ v, ¬ F.relHist w v) ∨ (∃ u, F.relHist w u ∧ ∀ z, ¬ F.relHist u z))
    (hlit : F.HasLiteralPA3) : ∀ w u, ¬ F.relActBox w u := by
  let F' : QuasiFrame Empty Empty W :=
    { actSet := Empty.elim, expSet := Empty.elim, relBox := F.relBox,
      relActBox := fun _ _ ↦ False, relPastBox := F.relPastBox, relHist := F.relHist }
  have hF' : F'.IsTLAEFrame :=
    { pA3 := fun _ _ _ h _ ↦ False.elim h, pA4 := fun _ _ h ↦ False.elim h
      pA5 := fun _ l hne _ _ ↦ Empty.elim (l.head hne).1, pA6 := fun _ α ↦ Empty.elim α
      pA10_11 := hpA10_11, pA12 := hpA12, pA9_14 := hpA9_14, pA13 := hpA13 }
  intro w u hwu
  cases (F.hasLiteralPA3_iff.mp hlit) w u u hwu hwu
  exact hF'.irrefl_relPastBox w ((hpA10_11 w w).mp (hpA4 w w hwu))

/-- Any $\mathcal{L}_{\mathsf{TLAE}}$-frame satisfying `HasLiteralPA3` has an empty actual-next
relation $R_{[\mathsf{A}]}$. -/
theorem QuasiFrame.IsTLAEFrame.not_relActBox_of_hasLiteralPA3 {F : QuasiFrame Act Agent W}
    (hF : F.IsTLAEFrame) (hlit : F.HasLiteralPA3) (w u : W) : ¬ F.relActBox w u :=
  relActBox_empty_of_hasLiteralPA3 hF.pA4 hF.pA10_11 hF.pA12 hF.pA9_14 hF.pA13 hlit w u

/-- The canonical $\mathbb{N}$-chain $\mathcal{L}_{\mathsf{TLAE}}$-frame refutes
`HasLiteralPA3` while satisfying functional determinism `u = v`. -/
theorem not_hasLiteralPA3_natChainFrame (Act : Type u) (Agent : Type v) :
    ¬ (natChainFrame Act Agent).HasLiteralPA3 := fun h ↦ by
  have h01 := ((natChainFrame Act Agent).hasLiteralPA3_iff.mp h) 0 1 1 (by simp) (by simp); omega

/-- Single-world root model with empty accessibility relations, action sets, expectations, and
propositional valuation. -/
def singleRootModel (Act : Type u) (Agent : Type v) : QuasiModel Act Agent Unit where
  actSet := fun _ _ ↦ ∅
  expSet := fun _ ↦ ∅
  relBox := fun _ _ ↦ False
  relActBox := fun _ _ ↦ False
  relPastBox := fun _ _ ↦ False
  relHist := fun _ _ ↦ False
  val := fun _ ↦ ∅

/-- The single-world root model satisfies all $\mathcal{L}_{\mathsf{TLAE}}$-model conditions. -/
theorem singleRootModel_isTLAEModel (Act : Type u) (Agent : Type v) :
    (singleRootModel Act Agent).IsTLAEModel := by
  rw [QuasiModel.isTLAEModel_iff]
  refine { pA3 := fun _ _ _ h _ ↦ False.elim h, pA4 := fun _ _ h ↦ False.elim h
           pA5 := fun _ l hne _ hall ↦ ?_, pA6 := fun _ _ ⟨_, h, _⟩ ↦ False.elim h
           pA10_11 := fun _ _ ↦ Iff.rfl, pA12 := fun _ _ _ h _ ↦ False.elim h
           pA9_14 := fun _ _ ↦ ⟨False.elim, fun h ↦ by
             induction h with | single h1 => exact h1 | tail _ h2 _ => exact h2⟩
           pA13 := fun _ ↦ Or.inl fun _ h ↦ h }
  obtain ⟨_, h, _⟩ := hall (l.head hne) (List.head_mem hne); exact False.elim h

/-- The degenerate empty-list instance $\top \to \Diamond \top$ of independence of agents is
falsified at the root world of `singleRootModel`. -/
theorem not_satisfies_empty_a5_singleRootModel (Act : Type u) (Agent : Type v) :
    ¬ (singleRootModel Act Agent).Satisfies () (.imp .top (.dia .top)) := by
  simp [singleRootModel]

/-- The degenerate empty-list instance $\top \to \Diamond \top$ of independence of agents is not
provable in $\mathcal{L}_{\mathsf{TLAE}}$. -/
theorem not_provable_empty_a5 {Act : Type u} {Agent : Type v} :
    ¬ Provable (Formula.imp .top (.dia .top) : Formula Act Agent) := fun hp ↦
  not_satisfies_empty_a5_singleRootModel Act Agent
    (hp.satisfies (singleRootModel_isTLAEModel Act Agent) ())

end BoundaryCounterexamples

/-! ## Shared Parent-Tree Countermodel Infrastructure -/

section ParentTreeModels

variable {Act : Type u} {Agent : Type v} {W : Type w}

private theorem Provable.satisfies_imp {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {φ ψ : Formula Act Agent} (hp : Provable (.imp φ ψ)) (x : W)
    (hφ : M.Satisfies x φ) : M.Satisfies x ψ :=
  (M.satisfies_imp x φ ψ).mp (hp.satisfies hM x) hφ

private theorem pA5_of_subsingleton [Subsingleton Agent] (F : QuasiFrame Act Agent W)
    (w : W) (l : List (Agent × ActionType Act)) (hne : l ≠ [])
    (hnodup : (l.map Prod.fst).Nodup)
    (hall : ∀ p ∈ l, ∃ u, F.relBox w u ∧ u ∈ F.actTypeSet p.1 p.2) :
    ∃ v, F.relBox w v ∧ ∀ p ∈ l, v ∈ F.actTypeSet p.1 p.2 := by
  match l with
  | [p] =>
    obtain ⟨v, hwv, hv⟩ := hall p (by simp)
    exact ⟨v, hwv, fun q hq ↦ (List.mem_singleton.mp hq) ▸ hv⟩
  | p :: q :: _ =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnodup
    exact False.elim (hnodup.1 (Or.inl (Subsingleton.elim p.1 q.1)))

private def treeQuasiFrame {W : Type w} (parent actNext : W → Option W)
    (actS expS : Set W) : QuasiFrame Unit Unit W where
  actSet := fun _ _ ↦ actS
  expSet := fun _ ↦ expS
  relBox := fun w v ↦ parent v = some w
  relActBox := fun w v ↦ actNext w = some v
  relPastBox := fun w u ↦ parent w = some u
  relHist := Relation.TransGen (fun w u ↦ parent w = some u)

private def treeQuasiModel {W : Type w} (parent actNext : W → Option W)
    (actS expS val0 : Set W) : QuasiModel Unit Unit W where
  toQuasiFrame := treeQuasiFrame parent actNext actS expS
  val := fun _ ↦ val0

private theorem not_transGen_of_parent_none {W : Type w} {parent : W → Option W} {r z : W}
    (hr : parent r = none) (h : Relation.TransGen (fun w u ↦ parent w = some u) r z) : False := by
  induction h with | single h1 => rw [hr] at h1; nomatch h1 | tail _ _ ih => exact ih

private theorem tree_pA13 {W : Type w} {parent : W → Option W} (depth : W → ℕ)
    (hdepth : ∀ w u, parent w = some u → depth u < depth w) (w : W) :
    (∀ v, ¬ Relation.TransGen (fun x y ↦ parent x = some y) w v) ∨
      ∃ u, Relation.TransGen (fun x y ↦ parent x = some y) w u ∧
        ∀ z, ¬ Relation.TransGen (fun x y ↦ parent x = some y) u z := by
  suffices ∀ d (x : W), depth x = d →
      (∀ v, ¬ Relation.TransGen (fun a b ↦ parent a = some b) x v) ∨
        ∃ u, Relation.TransGen (fun a b ↦ parent a = some b) x u ∧
          ∀ z, ¬ Relation.TransGen (fun a b ↦ parent a = some b) u z from this (depth w) w rfl
  intro d; refine Nat.strongRecOn d fun n ih x hxn ↦ ?_
  cases hp : parent x with
  | none => exact Or.inl fun _ hv ↦ not_transGen_of_parent_none hp hv
  | some u =>
    rcases ih (depth u) (hxn ▸ hdepth x u hp) u rfl with hno | ⟨r, hur, hr⟩
    · exact Or.inr ⟨u, .single hp, hno⟩
    · exact Or.inr ⟨r, .head hp hur, hr⟩

private theorem treeQuasiModel_isTLAEModel {W : Type w} {parent actNext : W → Option W}
    {actS expS val0 : Set W} (depth : W → ℕ)
    (hdepth : ∀ w u, parent w = some u → depth u < depth w)
    (hact : ∀ w v, actNext w = some v → parent v = some w)
    (hexp : ∀ w, (∃ v, parent v = some w ∧ v ∈ expS) → ∃ u, parent u = some w ∧ u ∉ expS) :
    (treeQuasiModel parent actNext actS expS val0).IsTLAEModel := by
  rw [QuasiModel.isTLAEModel_iff]
  exact { pA3 := fun _ _ _ hu hv ↦ Option.some.inj (hu.symm.trans hv), pA4 := hact
          pA5 := pA5_of_subsingleton _, pA6 := fun w _ h ↦ hexp w h
          pA10_11 := fun _ _ ↦ Iff.rfl, pA12 := fun _ _ _ hu hv ↦ Option.some.inj (hu.symm.trans hv)
          pA9_14 := fun _ _ ↦ Iff.rfl, pA13 := tree_pA13 depth hdepth }

private theorem treeQuasiFrame_depth_le_of_relPastIter {W : Type w} {parent actNext : W → Option W}
    {actS expS : Set W} (depth : W → ℕ) (hdepth : ∀ w u, parent w = some u → depth u < depth w) :
    ∀ k {x u : W}, (treeQuasiFrame parent actNext actS expS).relPastIter k x u →
      depth u + k ≤ depth x
  | 0, _, _, h => by rw [QuasiFrame.relPastIter_zero] at h; subst h; omega
  | k + 1, x, u, h => by
    rcases (QuasiFrame.relPastIter_succ _ k x u).mp h with ⟨z, hxz, hzu⟩
    have h1 := hdepth x z hxz
    have h2 := treeQuasiFrame_depth_le_of_relPastIter depth hdepth k hzu
    omega

end ParentTreeModels

/-! ## Defeasibility I: Past-Interval Length Sensitivity -/

section PastIntervalSensitivity

variable {Act : Type u} {Agent : Type v}

/-- Candidate instrumentality is monotonic in the past-interval length in
$\mathcal{L}_{\mathsf{TLAE}}$. -/
theorem provable_candInstr_mono_interval (α : Agent) (Δ : ActionType Act) {m n : ℕ}
    (hmn : m ≤ n) (φ : Formula Act Agent) :
    Provable (.imp (.candInstr α Δ m φ) (.candInstr α Δ n φ)) := by
  rw [Formula.candInstr_def, Formula.candInstr_def]
  refine (provable_disjList_imp_iff _ _).mpr fun ψ hψ ↦ ?_
  rcases List.mem_map.mp hψ with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
  exact provable_mem_imp_disjList (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)

/-- Proper instrumentality is monotonic in the past-interval length in
$\mathcal{L}_{\mathsf{TLAE}}$. -/
theorem provable_instr_mono_interval (α : Agent) (Δ : ActionType Act) {m n : ℕ}
    (hmn : m ≤ n) (φ : Formula Act Agent) :
    Provable (.imp (.instr α Δ m φ) (.instr α Δ n φ)) := by
  rw [Formula.instr_def, Formula.instr_def]
  exact provable_and_intro
    (provable_imp_trans (provable_and_left _ _) (provable_candInstr_mono_interval α Δ hmn φ))
    (provable_and_right _ _)

/-- The universal past-excellence conjunct is antitonic when shortening the past interval from
$n$ to $m \le n$. -/
theorem provable_exCandInstr_anti_conj (α : Agent) (Δ : ActionType Act) {m n : ℕ}
    (hmn : m ≤ n) (φ : Formula Act Agent) :
    Provable (.imp
      (.conjList ((List.range n).map fun j ↦ .pastBoxIter (j + 1) (.would α Δ φ)))
      (.conjList ((List.range m).map fun j ↦ .pastBoxIter (j + 1) (.would α Δ φ)))) := by
  refine provable_conjList_subset fun ψ hψ ↦ ?_
  rcases List.mem_map.mp hψ with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩

/-- Extending from $n = 0$ to $m = 1$ preserves excellent candidate instrumentality via `A12`. -/
theorem provable_exCandInstr_zero_imp_one (α : Agent) (Δ : ActionType Act)
    (φ : Formula Act Agent) :
    Provable (.imp (.exCandInstr α Δ 0 φ) (.exCandInstr α Δ 1 φ)) := by
  rw [Formula.exCandInstr_def α Δ 1 φ]
  refine provable_and_intro
    (provable_imp_trans (provable_exCandInstr_imp_candInstr α Δ 0 φ)
      (provable_candInstr_mono_interval α Δ (Nat.zero_le 1) φ)) ?_
  have hcand0 : Provable (.imp (.candInstr α Δ 0 φ) (.pastBox (.would α Δ φ))) := by
    rw [Formula.candInstr_def]
    refine (provable_disjList_imp_iff _ _).mpr fun ψ hψ ↦ ?_
    rcases List.mem_map.mp hψ with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    have hi0 : i = 0 := by omega
    subst hi0; simp only [Formula.pastDiaIter_zero]
    exact provable_imp_trans (provable_and_right _ _) (.ax (.a12 (.would α Δ φ)))
  refine (provable_imp_conjList_iff _ _).mpr fun ψ hψ ↦ ?_
  rcases List.mem_map.mp hψ with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
  have hj0 : j = 0 := by omega
  subst hj0; simp only [Formula.pastBoxIter_succ, Formula.pastBoxIter_zero]
  exact provable_imp_trans (provable_exCandInstr_imp_candInstr α Δ 0 φ) hcand0

/-- Extending from $n = 0$ to $m = 1$ preserves excellent proper instrumentality via `A12`. -/
theorem provable_exInstr_zero_imp_one (α : Agent) (Δ : ActionType Act)
    (φ : Formula Act Agent) :
    Provable (.imp (.exInstr α Δ 0 φ) (.exInstr α Δ 1 φ)) := by
  have hex := provable_imp_trans (provable_exInstr_imp_exCandInstr α Δ 0 φ)
    (provable_exCandInstr_zero_imp_one α Δ φ)
  rw [Formula.exInstr_def α Δ 1 φ]
  refine provable_and_intro (provable_imp_trans (provable_exInstr_imp_instr α Δ 0 φ)
    (provable_instr_mono_interval α Δ (Nat.zero_le 1) φ)) ?_
  rw [Formula.exCandInstr_def α Δ 1 φ] at hex
  exact provable_imp_trans hex (provable_and_right _ _)

private def natParent : ℕ → Option ℕ | 0 => none | k + 1 => some k

private theorem natParent_eq_some_iff {w u : ℕ} : natParent w = some u ↔ w = u + 1 := by
  cases w <;> simp [natParent]

private def natChainCustomModel (actS val0 : Set ℕ) : QuasiModel Unit Unit ℕ :=
  treeQuasiModel natParent (fun w ↦ some (w + 1)) actS ∅ val0

private theorem natChainCustomModel_isTLAEModel (actS val0 : Set ℕ) :
    (natChainCustomModel actS val0).IsTLAEModel := by
  refine treeQuasiModel_isTLAEModel (fun x ↦ x) (fun w u h ↦ ?_) (fun w v h ↦ ?_)
    (fun _ ⟨_, _, hv⟩ ↦ False.elim hv)
  · rw [natParent_eq_some_iff] at h; omega
  · injection h with h'; subst h'; rfl

private theorem natChainCustomModel_relPastIter (actS val0 : Set ℕ) (i w v : ℕ) :
    (natChainCustomModel actS val0).relPastIter i w v ↔ w = v + i := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    rw [QuasiFrame.relPastIter_succ]
    change (∃ u, natParent w = some u ∧ (natChainCustomModel actS val0).relPastIter i u v) ↔ _
    simp only [natParent_eq_some_iff, ih]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ by omega, fun h ↦ ⟨v + i, by omega, rfl⟩⟩

private theorem natChainCustomModel_satisfies_would (actS val0 : Set ℕ) (u : ℕ) :
    (natChainCustomModel actS val0).Satisfies u (.would () (.atom ()) (.var 0)) ↔
      (u + 1 ∈ actS → u + 1 ∈ val0) := by
  rw [QuasiModel.satisfies_would_iff]
  simp only [QuasiFrame.actTypeSet_atom, QuasiModel.satisfies_var]
  change (∀ v, natParent v = some u → v ∈ actS → v ∈ val0) ↔ _
  simp only [natParent_eq_some_iff]
  exact ⟨fun h ha ↦ h (u + 1) rfl ha, fun h v hv ha ↦ hv ▸ h (hv ▸ ha)⟩

private theorem natChainCustomModel_satisfies_achiev_step (actS val0 : Set ℕ) (w i : ℕ) :
    (natChainCustomModel actS val0).Satisfies w
        (.pastDiaIter i (.and (translateAct () (.atom ()))
          (.pastDia (.would () (.atom ()) (.var 0))))) ↔
      ∃ v, w = v + i ∧ 1 ≤ v ∧ v ∈ actS ∧ v ∈ val0 := by
  rw [QuasiModel.satisfies_pastDiaIter_iff]
  simp only [natChainCustomModel_relPastIter, QuasiModel.satisfies_and,
    QuasiModel.satisfies_translateAct_iff, QuasiFrame.actTypeSet_atom,
    QuasiModel.satisfies_pastDia, natChainCustomModel_satisfies_would]
  change (∃ v, w = v + i ∧ v ∈ actS ∧ ∃ u, natParent v = some u ∧ (u + 1 ∈ actS → u + 1 ∈ val0)) ↔ _
  simp only [natParent_eq_some_iff]
  refine ⟨fun ⟨v, hwv, hva, u, hvu, huw⟩ ↦ ⟨v, hwv, by omega, hva, hvu ▸ huw (hvu ▸ hva)⟩, ?_⟩
  rintro ⟨v, hwv, hv1, hva, hv0⟩
  refine ⟨v, hwv, hva, v - 1, by omega, fun _ ↦ ?_⟩
  have hsub : v - 1 + 1 = v := by omega
  rwa [hsub]

private theorem natChainCustomModel_satisfies_expWould (actS val0 : Set ℕ) (w : ℕ) :
    (natChainCustomModel actS val0).Satisfies w (.expWould () (.atom ()) (.var 0)) := by
  rw [QuasiModel.satisfies_expWould_iff]; intro _ _ _ hexp; exact False.elim hexp

private theorem natChainCustomModel_satisfies_pastBoxIter_would (actS val0 : Set ℕ) (w k : ℕ) :
    (natChainCustomModel actS val0).Satisfies w
        (.pastBoxIter k (.would () (.atom ()) (.var 0))) ↔
      ∀ u, w = u + k → u + 1 ∈ actS → u + 1 ∈ val0 := by
  rw [QuasiModel.satisfies_pastBoxIter_iff]
  simp only [natChainCustomModel_relPastIter, natChainCustomModel_satisfies_would]

private theorem shorten_countermodel_sep {m n : ℕ} (hmn : m < n) :
    (natChainCustomModel {1} Set.univ).Satisfies (n + 1) (.exInstr () (.atom ()) n (.var 0)) ∧
      ¬ (natChainCustomModel {1} Set.univ).Satisfies (n + 1)
          (.candInstr () (.atom ()) m (.var 0)) := by
  refine ⟨?_, ?_⟩
  · rw [QuasiModel.satisfies_exInstr_iff, QuasiModel.satisfies_instr_iff]
    refine ⟨⟨(QuasiModel.satisfies_candInstr_iff _ _ _ _ _ _).mpr ⟨n, le_rfl,
      (natChainCustomModel_satisfies_achiev_step {1} Set.univ (n + 1) n).mpr
        ⟨1, by omega, le_rfl, rfl, trivial⟩⟩,
      natChainCustomModel_satisfies_expWould {1} Set.univ (n + 1)⟩, fun k _ _ ↦ ?_⟩
    rw [natChainCustomModel_satisfies_pastBoxIter_would]; intro _ _ _; trivial
  · rw [QuasiModel.satisfies_candInstr_iff]; rintro ⟨i, him, hi⟩
    rcases (natChainCustomModel_satisfies_achiev_step {1} Set.univ (n + 1) i).mp hi with
      ⟨v, hwv, _, hv1, _⟩
    rw [Set.mem_singleton_iff] at hv1; omega

/-- Shortening the past interval from $n$ to $m < n$ fails to preserve candidate
instrumentality. -/
theorem not_provable_candInstr_shorten {m n : ℕ} (hmn : m < n) :
    ¬ Provable (Act := Unit) (Agent := Unit)
      (.imp (.candInstr () (.atom ()) n (.var 0)) (.candInstr () (.atom ()) m (.var 0))) := by
  intro hp; obtain ⟨hex, hnot⟩ := shorten_countermodel_sep hmn
  exact hnot ((provable_imp_trans (provable_exInstr_imp_instr () (.atom ()) n (.var 0))
    (provable_imp_trans (provable_instr_imp_candInstr () (.atom ()) n (.var 0)) hp)).satisfies_imp
    (natChainCustomModel_isTLAEModel {1} Set.univ) (n + 1) hex)

/-- Shortening the past interval from $n$ to $m < n$ fails to preserve excellent candidate
instrumentality. -/
theorem not_provable_exCandInstr_shorten {m n : ℕ} (hmn : m < n) :
    ¬ Provable (Act := Unit) (Agent := Unit)
      (.imp (.exCandInstr () (.atom ()) n (.var 0)) (.exCandInstr () (.atom ()) m (.var 0))) := by
  intro hp; obtain ⟨hex, hnot⟩ := shorten_countermodel_sep hmn
  exact hnot ((provable_imp_trans (provable_exInstr_imp_exCandInstr () (.atom ()) n (.var 0))
    (provable_imp_trans hp (provable_exCandInstr_imp_candInstr () (.atom ()) m
      (.var 0)))).satisfies_imp (natChainCustomModel_isTLAEModel {1} Set.univ) (n + 1) hex)

/-- Shortening the past interval from $n$ to $m < n$ fails to preserve proper instrumentality. -/
theorem not_provable_instr_shorten {m n : ℕ} (hmn : m < n) :
    ¬ Provable (Act := Unit) (Agent := Unit)
      (.imp (.instr () (.atom ()) n (.var 0)) (.instr () (.atom ()) m (.var 0))) := by
  intro hp; obtain ⟨hex, hnot⟩ := shorten_countermodel_sep hmn
  exact hnot ((provable_imp_trans (provable_exInstr_imp_instr () (.atom ()) n (.var 0))
    (provable_imp_trans hp (provable_instr_imp_candInstr () (.atom ()) m (.var 0)))).satisfies_imp
    (natChainCustomModel_isTLAEModel {1} Set.univ) (n + 1) hex)

/-- Shortening the past interval from $n$ to $m < n$ fails to preserve excellent proper
instrumentality. -/
theorem not_provable_exInstr_shorten {m n : ℕ} (hmn : m < n) :
    ¬ Provable (Act := Unit) (Agent := Unit)
      (.imp (.exInstr () (.atom ()) n (.var 0)) (.exInstr () (.atom ()) m (.var 0))) := by
  intro hp; obtain ⟨hex, hnot⟩ := shorten_countermodel_sep hmn
  exact hnot ((provable_imp_trans hp (provable_imp_trans
    (provable_exInstr_imp_instr () (.atom ()) m (.var 0))
    (provable_instr_imp_candInstr () (.atom ()) m (.var 0)))).satisfies_imp
    (natChainCustomModel_isTLAEModel {1} Set.univ) (n + 1) hex)

private theorem extend_countermodel_sep {n m : ℕ} (hnm : n < m) (hm : 2 ≤ m) :
    let d := max n 1
    let M := natChainCustomModel {1, d + 1} {d + 1}
    M.Satisfies (d + 1) (.exInstr () (.atom ()) n (.var 0)) ∧
      ¬ M.Satisfies (d + 1) (.exCandInstr () (.atom ()) m (.var 0)) := by
  intro d M; refine ⟨?_, ?_⟩
  · rw [QuasiModel.satisfies_exInstr_iff, QuasiModel.satisfies_instr_iff]
    refine ⟨⟨(QuasiModel.satisfies_candInstr_iff _ _ _ _ _ _).mpr ⟨0, Nat.zero_le n,
      (natChainCustomModel_satisfies_achiev_step _ _ (d + 1) 0).mpr
        ⟨d + 1, by omega, by omega, Or.inr rfl, rfl⟩⟩,
      natChainCustomModel_satisfies_expWould _ _ (d + 1)⟩, fun k _ hkn ↦ ?_⟩
    rw [natChainCustomModel_satisfies_pastBoxIter_would]
    rintro u hu (h1 | hd1); · omega
    · exact hd1
  · rw [QuasiModel.satisfies_exCandInstr_iff]; rintro ⟨_, hall⟩
    have hm_all := hall (d + 1) (by omega) (by omega)
    rw [natChainCustomModel_satisfies_pastBoxIter_would] at hm_all
    have hfail : 1 ∈ ({d + 1} : Set ℕ) := hm_all 0 (by omega) (Or.inl rfl)
    rw [Set.mem_singleton_iff] at hfail; omega

/-- Extending the past interval from $n$ to $m > n$ with $2 \le m$ fails to preserve excellent
candidate instrumentality. -/
theorem not_provable_exCandInstr_extend {n m : ℕ} (hnm : n < m) (hm : 2 ≤ m) :
    ¬ Provable (Act := Unit) (Agent := Unit)
      (.imp (.exCandInstr () (.atom ()) n (.var 0)) (.exCandInstr () (.atom ()) m (.var 0))) := by
  intro hp; obtain ⟨hex, hnot⟩ := extend_countermodel_sep hnm hm
  exact hnot ((provable_imp_trans (provable_exInstr_imp_exCandInstr () (.atom ()) n (.var 0))
    hp).satisfies_imp (natChainCustomModel_isTLAEModel {1, max n 1 + 1} {max n 1 + 1})
    (max n 1 + 1) hex)

/-- Extending the past interval from $n$ to $m > n$ with $2 \le m$ fails to preserve excellent
proper instrumentality. -/
theorem not_provable_exInstr_extend {n m : ℕ} (hnm : n < m) (hm : 2 ≤ m) :
    ¬ Provable (Act := Unit) (Agent := Unit)
      (.imp (.exInstr () (.atom ()) n (.var 0)) (.exInstr () (.atom ()) m (.var 0))) := by
  intro hp; obtain ⟨hex, hnot⟩ := extend_countermodel_sep hnm hm
  exact hnot ((provable_imp_trans hp (provable_exInstr_imp_exCandInstr () (.atom ()) m
    (.var 0))).satisfies_imp (natChainCustomModel_isTLAEModel {1, max n 1 + 1} {max n 1 + 1})
    (max n 1 + 1) hex)

/-- Exact characterization of interval extension for excellent candidate instruments when
$n < m$: theoremhood holds strictly in the degenerate case $n = 0, m = 1$. -/
theorem provable_exCandInstr_extend_iff {n m : ℕ} (hnm : n < m) :
    Provable (Act := Unit) (Agent := Unit)
        (.imp (.exCandInstr () (.atom ()) n (.var 0)) (.exCandInstr () (.atom ()) m (.var 0))) ↔
      n = 0 ∧ m = 1 := by
  refine ⟨fun hp ↦ ?_, fun ⟨hn, hm⟩ ↦ by
    subst hn; subst hm; exact provable_exCandInstr_zero_imp_one () (.atom ()) (.var 0)⟩
  by_cases hm : 2 ≤ m
  · exact False.elim (not_provable_exCandInstr_extend hnm hm hp)
  · omega

/-- Exact characterization of interval extension for excellent proper instruments when
$n < m$: theoremhood holds strictly in the degenerate case $n = 0, m = 1$. -/
theorem provable_exInstr_extend_iff {n m : ℕ} (hnm : n < m) :
    Provable (Act := Unit) (Agent := Unit)
        (.imp (.exInstr () (.atom ()) n (.var 0)) (.exInstr () (.atom ()) m (.var 0))) ↔
      n = 0 ∧ m = 1 := by
  refine ⟨fun hp ↦ ?_, fun ⟨hn, hm⟩ ↦ by
    subst hn; subst hm; exact provable_exInstr_zero_imp_one () (.atom ()) (.var 0)⟩
  by_cases hm : 2 ≤ m
  · exact False.elim (not_provable_exInstr_extend hnm hm hp)
  · omega

end PastIntervalSensitivity

/-! ## Defeasibility II: Temporal Persistence vs. Revision in the Future -/

section TemporalPersistence

variable {Act : Type u} {Agent : Type v} {W : Type w}

/-- Syntactic persistence of candidate instrumentality across immediate successors via `A10`. -/
theorem provable_candInstr_imp_box_candInstr_succ (α : Agent) (Δ : ActionType Act)
    (n : ℕ) (φ : Formula Act Agent) :
    Provable (.imp (.candInstr α Δ n φ) (.box (.candInstr α Δ (n + 1) φ))) := by
  let θ : Formula Act Agent := .and (translateAct α Δ) (.pastDia (.would α Δ φ))
  rw [Formula.candInstr_def α Δ n φ]
  refine (provable_disjList_imp_iff _ _).mpr fun ψ hψ ↦ ?_
  rcases List.mem_map.mp hψ with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
  have ha10 : Provable (.imp (.pastDiaIter i θ) (.box (.pastDiaIter (i + 1) θ))) := by
    rw [Formula.pastDiaIter_succ]; exact .ax (.a10 (.pastDiaIter i θ))
  have hmem : Provable (.imp (.pastDiaIter (i + 1) θ) (.candInstr α Δ (n + 1) φ)) := by
    rw [Formula.candInstr_def α Δ (n + 1) φ]
    exact provable_mem_imp_disjList (List.mem_map.mpr ⟨i + 1, List.mem_range.mpr (by omega), rfl⟩)
  exact provable_imp_trans ha10 (provable_box_imp hmem)

/-- Syntactic persistence of candidate instrumentality across actual successors via `A10`, `A4`. -/
theorem provable_candInstr_imp_actBox_candInstr_succ (α : Agent) (Δ : ActionType Act)
    (n : ℕ) (φ : Formula Act Agent) :
    Provable (.imp (.candInstr α Δ n φ) (.actBox (.candInstr α Δ (n + 1) φ))) :=
  provable_imp_trans (provable_candInstr_imp_box_candInstr_succ α Δ n φ)
    (.ax (.a4 (.candInstr α Δ (n + 1) φ)))

/-- Entire-past candidate instrumentality persists along $R_{\Box}$ in every
$\mathcal{L}_{\mathsf{TLAE}}$-model. -/
theorem QuasiModel.SatisfiesCandInstrAllPast.mono_relBox {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {w v : W} {α : Agent} {Δ : ActionType Act}
    {φ : Formula Act Agent} (hcand : M.SatisfiesCandInstrAllPast w α Δ φ)
    (hwv : M.relBox w v) : M.SatisfiesCandInstrAllPast v α Δ φ := by
  rcases (M.satisfiesCandInstrAllPast_iff w α Δ φ).mp hcand with ⟨i, hi⟩
  refine (M.satisfiesCandInstrAllPast_iff v α Δ φ).mpr ⟨i + 1, ?_⟩
  rw [Formula.pastDiaIter_succ, M.satisfies_pastDia]
  exact ⟨w, ((M.isTLAEModel_iff.mp hM).pA10_11 w v).mp hwv, hi⟩

/-- Entire-past candidate instrumentality persists along $R_{[\mathsf{A}]}$ in every
$\mathcal{L}_{\mathsf{TLAE}}$-model. -/
theorem QuasiModel.SatisfiesCandInstrAllPast.mono_relActBox {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {w v : W} {α : Agent} {Δ : ActionType Act}
    {φ : Formula Act Agent} (hcand : M.SatisfiesCandInstrAllPast w α Δ φ)
    (hwv : M.relActBox w v) : M.SatisfiesCandInstrAllPast v α Δ φ :=
  hcand.mono_relBox hM ((M.isTLAEModel_iff.mp hM).pA4 w v hwv)

private inductive ExpShiftWorld : Type | s0 | s1 | s2 | s3 | s4 deriving DecidableEq, Repr

private def expShiftParent : ExpShiftWorld → Option ExpShiftWorld
  | .s0 => none | .s1 => some .s0 | .s2 => some .s1 | .s3 | .s4 => some .s2

private def expShiftActNext : ExpShiftWorld → Option ExpShiftWorld
  | .s0 => some .s1 | .s1 => some .s2 | _ => none

private def expShiftDepth : ExpShiftWorld → ℕ
  | .s0 => 0 | .s1 => 1 | .s2 => 2 | .s3 | .s4 => 3

private def expShiftModel : QuasiModel Unit Unit ExpShiftWorld :=
  treeQuasiModel expShiftParent expShiftActNext {.s1, .s3} {.s3} {.s1}

private theorem expShiftModel_isTLAEModel : expShiftModel.IsTLAEModel := by
  refine treeQuasiModel_isTLAEModel expShiftDepth ?_ ?_ ?_
  · intro w u h; cases w <;> cases u <;> simp [expShiftParent, expShiftDepth] at h ⊢
  · intro w v h; cases w <;> cases v <;> simp [expShiftActNext, expShiftParent] at h ⊢
  · rintro w ⟨v, hpv, hv⟩
    cases w <;> cases v <;> simp [expShiftParent] at hpv hv
    exact ⟨.s4, rfl, by simp⟩

private theorem expShiftModel_satisfies_s1 (n : ℕ) :
    expShiftModel.Satisfies .s1 (.instr () (.atom ()) n (.var 0)) ∧
      expShiftModel.Satisfies .s1 (.dia .top) := by
  refine ⟨(QuasiModel.satisfies_instr_iff _ _ _ _ _ _).mpr ⟨?_, ?_⟩,
    (QuasiModel.satisfies_dia _ _ _).mpr ⟨.s2, rfl, (QuasiModel.satisfies_top _ _).mpr trivial⟩⟩
  · rw [QuasiModel.satisfies_candInstr_iff]; refine ⟨0, Nat.zero_le n, ?_⟩
    simp only [Formula.pastDiaIter_zero, QuasiModel.satisfies_and,
      QuasiModel.satisfies_translateAct_iff, QuasiFrame.actTypeSet_atom,
      QuasiModel.satisfies_pastDia, QuasiModel.satisfies_would_iff]
    refine ⟨by simp [expShiftModel, treeQuasiModel, treeQuasiFrame], .s0, rfl, fun v hpv _ ↦ ?_⟩
    cases v <;> simp [expShiftModel, treeQuasiModel, treeQuasiFrame, expShiftParent] at hpv ⊢
  · rw [QuasiModel.satisfies_expWould_iff]; intro v hpv _ hexp
    cases v <;> simp [expShiftModel, treeQuasiModel, treeQuasiFrame, expShiftParent] at hpv hexp

private theorem expShiftModel_not_satisfies_s2 (m : ℕ) :
    ¬ expShiftModel.Satisfies .s2 (.instr () (.atom ()) m (.var 0)) := by
  rw [QuasiModel.satisfies_instr_iff]; rintro ⟨_, hexp⟩
  rw [QuasiModel.satisfies_expWould_iff, QuasiFrame.actTypeSet_atom] at hexp
  have hs3 := hexp .s3 rfl (by simp [expShiftModel, treeQuasiModel, treeQuasiFrame]) rfl
  simp [expShiftModel, treeQuasiModel] at hs3

/-- Proper instrumentality can fail to persist at the actual successor even when time continues
($\Diamond \top$), because the agent may revise expectations. -/
theorem not_provable_instr_persist_actBox (n : ℕ) :
    ¬ Provable (Act := Unit) (Agent := Unit)
      (.imp (.and (.instr () (.atom ()) n (.var 0)) (.dia .top))
        (.actBox (.instr () (.atom ()) (n + 1) (.var 0)))) := by
  intro hp; have hsat := hp.satisfies expShiftModel_isTLAEModel .s1
  rw [QuasiModel.satisfies_imp, QuasiModel.satisfies_and, QuasiModel.satisfies_actBox] at hsat
  exact expShiftModel_not_satisfies_s2 (n + 1) (hsat (expShiftModel_satisfies_s1 n) .s2 rfl)

/-- Proper instrumentality can fail to persist across all immediate successors even when time
continues ($\Diamond \top$). -/
theorem not_provable_instr_persist_box (n : ℕ) :
    ¬ Provable (Act := Unit) (Agent := Unit)
      (.imp (.and (.instr () (.atom ()) n (.var 0)) (.dia .top))
        (.box (.instr () (.atom ()) (n + 1) (.var 0)))) := fun hp ↦
  not_provable_instr_persist_actBox n
    (provable_imp_trans hp (.ax (.a4 (.instr () (.atom ()) (n + 1) (.var 0)))))

private theorem persist_fail_countermodel_sep (n : ℕ) :
    (natChainCustomModel {1, 2} {1}).Satisfies 1 (.exInstr () (.atom ()) n (.var 0)) ∧
      (natChainCustomModel {1, 2} {1}).Satisfies 1 (.dia .top) ∧
      ¬ (natChainCustomModel {1, 2} {1}).Satisfies 2
          (.exCandInstr () (.atom ()) (n + 1) (.var 0)) := by
  refine ⟨?_, (QuasiModel.satisfies_dia _ _ _).mpr
    ⟨2, rfl, (QuasiModel.satisfies_top _ _).mpr trivial⟩, ?_⟩
  · rw [QuasiModel.satisfies_exInstr_iff, QuasiModel.satisfies_instr_iff]
    refine ⟨⟨(QuasiModel.satisfies_candInstr_iff _ _ _ _ _ _).mpr ⟨0, Nat.zero_le n,
      (natChainCustomModel_satisfies_achiev_step {1, 2} {1} 1 0).mpr
        ⟨1, rfl, le_rfl, Or.inl rfl, rfl⟩⟩,
      natChainCustomModel_satisfies_expWould {1, 2} {1} 1⟩, fun k hk1 _ ↦ ?_⟩
    rw [natChainCustomModel_satisfies_pastBoxIter_would]
    intro u hu _; have hu0 : u = 0 := by omega
    subst hu0; rfl
  · rw [QuasiModel.satisfies_exCandInstr_iff]; rintro ⟨_, hall⟩
    have h2 := hall 1 le_rfl (by omega)
    rw [natChainCustomModel_satisfies_pastBoxIter_would] at h2
    have hbad : (2 : ℕ) ∈ ({1} : Set ℕ) := h2 1 rfl (Or.inr rfl); simp at hbad

/-- Excellent candidate instrumentality can fail to persist at the actual successor even when
time continues ($\Diamond \top$), because the instrument may fail during the transition. -/
theorem not_provable_exCandInstr_persist_actBox (n : ℕ) :
    ¬ Provable (Act := Unit) (Agent := Unit)
      (.imp (.and (.exCandInstr () (.atom ()) n (.var 0)) (.dia .top))
        (.actBox (.exCandInstr () (.atom ()) (n + 1) (.var 0)))) := by
  intro hp; have hM := natChainCustomModel_isTLAEModel {1, 2} {1}
  obtain ⟨hex, hdia, hnot⟩ := persist_fail_countermodel_sep n
  have hexc := (provable_exInstr_imp_exCandInstr () (.atom ()) n (.var 0)).satisfies_imp hM 1 hex
  have hsat := hp.satisfies hM 1
  rw [QuasiModel.satisfies_imp, QuasiModel.satisfies_and, QuasiModel.satisfies_actBox] at hsat
  exact hnot (hsat ⟨hexc, hdia⟩ 2 rfl)

/-- Excellent candidate instrumentality can fail to persist across all immediate successors even
when time continues ($\Diamond \top$). -/
theorem not_provable_exCandInstr_persist_box (n : ℕ) :
    ¬ Provable (Act := Unit) (Agent := Unit)
      (.imp (.and (.exCandInstr () (.atom ()) n (.var 0)) (.dia .top))
        (.box (.exCandInstr () (.atom ()) (n + 1) (.var 0)))) := fun hp ↦
  not_provable_exCandInstr_persist_actBox n
    (provable_imp_trans hp (.ax (.a4 (.exCandInstr () (.atom ()) (n + 1) (.var 0)))))

/-- Excellent proper instrumentality can fail to persist at the actual successor even when time
continues ($\Diamond \top$). -/
theorem not_provable_exInstr_persist_actBox (n : ℕ) :
    ¬ Provable (Act := Unit) (Agent := Unit)
      (.imp (.and (.exInstr () (.atom ()) n (.var 0)) (.dia .top))
        (.actBox (.exInstr () (.atom ()) (n + 1) (.var 0)))) := by
  intro hp; have hM := natChainCustomModel_isTLAEModel {1, 2} {1}
  obtain ⟨hex, hdia, hnot⟩ := persist_fail_countermodel_sep n
  have h := provable_imp_trans hp
    (provable_actBox_imp (provable_exInstr_imp_exCandInstr () (.atom ()) (n + 1) (.var 0)))
  have hsat := h.satisfies hM 1
  rw [QuasiModel.satisfies_imp, QuasiModel.satisfies_and, QuasiModel.satisfies_actBox] at hsat
  exact hnot (hsat ⟨hex, hdia⟩ 2 rfl)

/-- Excellent proper instrumentality can fail to persist across all immediate successors even
when time continues ($\Diamond \top$). -/
theorem not_provable_exInstr_persist_box (n : ℕ) :
    ¬ Provable (Act := Unit) (Agent := Unit)
      (.imp (.and (.exInstr () (.atom ()) n (.var 0)) (.dia .top))
        (.box (.exInstr () (.atom ()) (n + 1) (.var 0)))) := fun hp ↦
  not_provable_exInstr_persist_actBox n
    (provable_imp_trans hp (.ax (.a4 (.exInstr () (.atom ()) (n + 1) (.var 0)))))

end TemporalPersistence

/-! ## Defeasibility III: Expectations vs. Actual Future -/

section ExpectationsVsActualFuture

/-- States of the eight-world branching model contrasting expected continuations (`w5`, `w6`)
with the actual continuation (`w7`) after accumulated past experience (`w0` through `w4`). -/
inductive Fig3World : Type | w0 | w1 | w2 | w3 | w4 | w5 | w6 | w7 deriving DecidableEq, Repr

private def fig3Parent : Fig3World → Option Fig3World
  | .w0 => none | .w1 => some .w0 | .w2 => some .w1 | .w3 => some .w2
  | .w4 => some .w3 | .w5 | .w6 | .w7 => some .w4

private def fig3ActNext : Fig3World → Option Fig3World
  | .w0 => some .w1 | .w1 => some .w2 | .w2 => some .w3
  | .w3 => some .w4 | .w4 => some .w7 | .w5 | .w6 | .w7 => none

private def fig3Depth : Fig3World → ℕ
  | .w0 => 0 | .w1 => 1 | .w2 => 2 | .w3 => 3 | .w4 => 4 | .w5 | .w6 | .w7 => 5

/-- Underlying frame of the eight-world branching model with action transitions at
`w1`, `w4`, `w5`, `w7` and expected continuations `w5`, `w6`. -/
def fig3Frame : QuasiFrame Unit Unit Fig3World :=
  treeQuasiFrame fig3Parent fig3ActNext {.w1, .w4, .w5, .w7} {.w5, .w6}

/-- Eight-world branching $\mathcal{L}_{\mathsf{TLAE}}$-model where $\phi$ holds at
`w1`, `w3`, `w4`, `w5` and fails at `w0`, `w2`, `w6`, `w7`. -/
def fig3Model : QuasiModel Unit Unit Fig3World :=
  treeQuasiModel fig3Parent fig3ActNext {.w1, .w4, .w5, .w7} {.w5, .w6} {.w1, .w3, .w4, .w5}

@[simp] theorem fig3Model_toQuasiFrame : fig3Model.toQuasiFrame = fig3Frame := by
  simp [fig3Model, fig3Frame, treeQuasiModel]

private theorem fig3Parent_depth {w u : Fig3World} (h : fig3Parent w = some u) :
    fig3Depth u < fig3Depth w := by cases w <;> cases u <;> simp [fig3Parent, fig3Depth] at h ⊢

/-- `fig3Model` satisfies all $\mathcal{L}_{\mathsf{TLAE}}$-model conditions. -/
theorem fig3Model_isTLAEModel : fig3Model.IsTLAEModel := by
  refine treeQuasiModel_isTLAEModel fig3Depth (fun _ _ ↦ fig3Parent_depth) ?_ ?_
  · intro w v h; cases w <;> cases v <;> simp [fig3ActNext, fig3Parent] at h ⊢
  · rintro w ⟨v, hpv, hv⟩
    cases w <;> cases v <;> simp [fig3Parent] at hpv hv <;> exact ⟨.w7, rfl, by simp⟩

private theorem fig3Model_satisfies_would_of_depth_lt (u : Fig3World) (hu : fig3Depth u < 4) :
    fig3Model.Satisfies u (.would () (.atom ()) (.var 0)) := by
  rw [QuasiModel.satisfies_would_iff]
  cases u <;> simp [fig3Depth] at hu <;>
    · intro v hpv ha
      cases v <;> simp [fig3Model, treeQuasiModel, treeQuasiFrame, fig3Parent] at hpv ha ⊢

/-- Both past performances (`i = 0` at `w4` and `i = 3` at `w1`) are recorded in the
achievement index set at `w4` in `fig3Model`. -/
theorem fig3Model_achievIndices_w4 :
    0 ∈ fig3Model.achievIndices .w4 () (.var 0) (.atom ()) ∧
      3 ∈ fig3Model.achievIndices .w4 () (.var 0) (.atom ()) := by
  constructor
  · rw [QuasiModel.mem_achievIndices_iff, Formula.pastDiaIter_zero, QuasiModel.satisfies_and,
      QuasiModel.satisfies_translateAct_iff, QuasiFrame.actTypeSet_atom,
      QuasiModel.satisfies_pastDia]
    exact ⟨by simp [fig3Model, treeQuasiModel, treeQuasiFrame],
      .w3, rfl, fig3Model_satisfies_would_of_depth_lt .w3 (by decide)⟩
  · rw [QuasiModel.mem_achievIndices_iff, QuasiModel.satisfies_pastDiaIter_iff]
    refine ⟨.w1, ?_, ?_⟩
    · rw [fig3Model_toQuasiFrame, fig3Frame.relPastIter_succ]
      refine ⟨.w3, rfl, (fig3Frame.relPastIter_succ 1 .w3 .w1).mpr ⟨.w2, rfl, ?_⟩⟩
      exact (fig3Frame.relPastIter_succ 0 .w2 .w1).mpr
        ⟨.w1, rfl, (fig3Frame.relPastIter_zero .w1 .w1).mpr rfl⟩
    · simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_translateAct_iff,
        QuasiFrame.actTypeSet_atom, QuasiModel.satisfies_pastDia]
      exact ⟨by simp [fig3Model, treeQuasiModel, treeQuasiFrame],
        .w0, rfl, fig3Model_satisfies_would_of_depth_lt .w0 (by decide)⟩

/-- At `w4` in `fig3Model`, the atomic action is an excellent proper $\phi$-instrument across
every past-interval length $n$. -/
theorem fig3Model_satisfies_exInstr_w4 (n : ℕ) :
    fig3Model.Satisfies .w4 (.exInstr () (.atom ()) n (.var 0)) := by
  rw [QuasiModel.satisfies_exInstr_iff, QuasiModel.satisfies_instr_iff]
  refine ⟨⟨(QuasiModel.satisfies_candInstr_iff _ _ _ _ _ _).mpr ⟨0, Nat.zero_le n,
    (fig3Model.mem_achievIndices_iff .w4 () (.var 0) (.atom ()) 0).mp
      fig3Model_achievIndices_w4.1⟩, ?_⟩, fun k hk1 _ ↦ ?_⟩
  · rw [QuasiModel.satisfies_expWould_iff]; intro v hpv ha hexp
    cases v <;> simp [fig3Model, treeQuasiModel, treeQuasiFrame, fig3Parent] at hpv ha hexp ⊢
  · rw [QuasiModel.satisfies_pastBoxIter_iff]; intro u hku
    have hle := treeQuasiFrame_depth_le_of_relPastIter fig3Depth (fun _ _ ↦ fig3Parent_depth) k hku
    have hw4 : fig3Depth .w4 = 4 := rfl
    exact fig3Model_satisfies_would_of_depth_lt u (by omega)

/-- At `w4` in `fig3Model`, the atomic action satisfies entire-past excellent proper
instrumentality. -/
theorem fig3Model_satisfiesExInstrAllPast_w4 :
    fig3Model.SatisfiesExInstrAllPast .w4 () (.atom ()) (.var 0) := by
  rw [QuasiModel.satisfiesExInstrAllPast_iff, QuasiModel.satisfiesInstrAllPast_iff,
    QuasiModel.satisfiesCandInstrAllPast_iff]
  have hex0 := (fig3Model.satisfies_exInstr_iff .w4 () (.atom ()) 0 (.var 0)).mp
    (fig3Model_satisfies_exInstr_w4 0)
  have hinstr0 := (fig3Model.satisfies_instr_iff .w4 () (.atom ()) 0 (.var 0)).mp hex0.1
  refine ⟨⟨⟨0, (fig3Model.mem_achievIndices_iff .w4 () (.var 0) (.atom ()) 0).mp
      fig3Model_achievIndices_w4.1⟩, hinstr0.2⟩, fun k hk1 ↦ ?_⟩
  exact ((fig3Model.satisfies_exInstr_iff .w4 () (.atom ()) k (.var 0)).mp
    (fig3Model_satisfies_exInstr_w4 k)).2 k hk1 le_rfl

/-- At `w4` in `fig3Model`, the actual continuation `w7` performs the action while falsifying
$\phi$, refuting $[\mathsf{A}](t(\Delta^{\alpha}) \to \phi)$. -/
theorem fig3Model_not_satisfies_actBox_outcome_w4 :
    ¬ fig3Model.Satisfies .w4 (.actBox (.imp (translateAct () (.atom ())) (.var 0))) := by
  rw [QuasiModel.satisfies_actBox]; intro h
  have hw7 := h .w7 rfl
  rw [QuasiModel.satisfies_imp, QuasiModel.satisfies_translateAct_iff,
    QuasiFrame.actTypeSet_atom, QuasiModel.satisfies_var] at hw7
  have hbad := hw7 (by simp [fig3Model, treeQuasiModel, treeQuasiFrame])
  simp [fig3Model, treeQuasiModel] at hbad

/-- Excellent proper instrumentality does not entail guaranteed success in the actual immediate
future: $[\Delta^{\alpha}]^{\mathrm{ex\text{-}instr}}_n \phi \to
[\mathsf{A}](t(\Delta^{\alpha}) \to \phi)$ is not a theorem of $\mathcal{L}_{\mathsf{TLAE}}$
for any $n \in \mathbb{N}$. -/
theorem not_provable_exInstr_imp_actBox_outcome (n : ℕ) :
    ¬ Provable (Act := Unit) (Agent := Unit)
      (.imp (.exInstr () (.atom ()) n (.var 0))
        (.actBox (.imp (translateAct () (.atom ())) (.var 0)))) := fun hp ↦
  fig3Model_not_satisfies_actBox_outcome_w4
    (hp.satisfies_imp fig3Model_isTLAEModel .w4 (fig3Model_satisfies_exInstr_w4 n))

/-- Plain proper instrumentality likewise does not entail $[\mathsf{A}](t(\Delta^{\alpha}) \to
\phi)$ for any $n \in \mathbb{N}$. -/
theorem not_provable_instr_imp_actBox_outcome (n : ℕ) :
    ¬ Provable (Act := Unit) (Agent := Unit)
      (.imp (.instr () (.atom ()) n (.var 0))
        (.actBox (.imp (translateAct () (.atom ())) (.var 0)))) := fun hp ↦
  not_provable_exInstr_imp_actBox_outcome n
    (provable_imp_trans (provable_exInstr_imp_instr () (.atom ()) n (.var 0)) hp)

end ExpectationsVsActualFuture

/-! ## Learning Instruments from Unexpected Past Events -/

section UnexpectedLearning

variable {Act : Type u} {Agent : Type v} {W : Type w}

/-- Any immediate transition $R_{\Box} w' w$ witnessing $\Delta$ from a predecessor $w'$ where
$[\Delta^{\alpha}]^{\mathrm{would}} \phi$ holds records a distance-$0$ achievement and establishes
candidate instrumentality at $w$, irrespective of whether $w$ was expected. -/
theorem satisfies_candInstr_of_step {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel)
    {w' w : W} {α : Agent} {Δ : ActionType Act} {φ : Formula Act Agent}
    (hw'w : M.relBox w' w) (hwΔ : w ∈ M.actTypeSet α Δ)
    (hwould : M.Satisfies w' (.would α Δ φ)) :
    0 ∈ M.achievIndices w α φ Δ ∧ ∀ n : ℕ, M.Satisfies w (.candInstr α Δ n φ) := by
  have h0 : 0 ∈ M.achievIndices w α φ Δ := by
    rw [M.mem_achievIndices_iff, Formula.pastDiaIter_zero, M.satisfies_and,
      M.satisfies_translateAct_iff, M.satisfies_pastDia]
    exact ⟨hwΔ, w', ((M.isTLAEModel_iff.mp hM).pA10_11 w' w).mp hw'w, hwould⟩
  exact ⟨h0, fun n ↦ (M.satisfies_candInstr_iff w α Δ n φ).mpr
    ⟨0, Nat.zero_le n, (M.mem_achievIndices_iff w α φ Δ 0).mp h0⟩⟩

/-- An unexpected transition ($w \notin W_{\mathfrak{e}^{\alpha}}$) performing $\Delta$ from a
predecessor satisfying $[\Delta^{\alpha}]^{\mathrm{would}} \phi$ records $0 \in
\mathit{Achiev}^w_{\alpha}(\phi, \Delta)$ and witnesses $\Diamond(\neg \mathfrak{e}^{\alpha}
\land [\Delta^{\alpha}]^{\mathrm{c\text{-}instr}}_n \phi)$ at $w'$. -/
theorem satisfies_candInstr_of_unexpected_step {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel)
    {w' w : W} {α : Agent} {Δ : ActionType Act} {φ : Formula Act Agent}
    (hw'w : M.relBox w' w) (hunexp : w ∉ M.expSet α) (hwΔ : w ∈ M.actTypeSet α Δ)
    (hwould : M.Satisfies w' (.would α Δ φ)) :
    0 ∈ M.achievIndices w α φ Δ ∧
      (∀ n : ℕ, M.Satisfies w (.candInstr α Δ n φ)) ∧
      (∀ n : ℕ, M.Satisfies w' (.dia (.and (.neg (.expWitness α)) (.candInstr α Δ n φ)))) := by
  obtain ⟨h0, hcand⟩ := satisfies_candInstr_of_step hM hw'w hwΔ hwould
  refine ⟨h0, hcand, fun n ↦ (M.satisfies_dia w' _).mpr ⟨w, hw'w, ?_⟩⟩
  rw [M.satisfies_and, M.satisfies_neg, M.satisfies_expWitness]
  exact ⟨hunexp, hcand n⟩

/-- Three-state branching world type witnessing learning of an available instrument via an
unexpected actual transition. -/
inductive UnexpectedLearnWorld : Type | u0 | u1 | u2 deriving DecidableEq, Repr

private def unexpParent : UnexpectedLearnWorld → Option UnexpectedLearnWorld
  | .u0 => none | .u1 | .u2 => some .u0

private def unexpActNext : UnexpectedLearnWorld → Option UnexpectedLearnWorld
  | .u0 => some .u2 | .u1 | .u2 => none

private def unexpDepth : UnexpectedLearnWorld → ℕ
  | .u0 => 0 | .u1 | .u2 => 1

/-- Three-state $\mathcal{L}_{\mathsf{TLAE}}$-model where the agent at `u0` expects `u1`, yet
the unexpected actual continuation `u2` witnesses $\Delta$ securing $\phi$. -/
def unexpectedLearnModel : QuasiModel Unit Unit UnexpectedLearnWorld :=
  treeQuasiModel unexpParent unexpActNext {.u2} {.u1} {.u2}

/-- `unexpectedLearnModel` satisfies all $\mathcal{L}_{\mathsf{TLAE}}$-model conditions. -/
theorem unexpectedLearnModel_isTLAEModel : unexpectedLearnModel.IsTLAEModel := by
  refine treeQuasiModel_isTLAEModel unexpDepth ?_ ?_ ?_
  · intro w u h; cases w <;> cases u <;> simp [unexpParent, unexpDepth] at h ⊢
  · intro w v h; cases w <;> cases v <;> simp [unexpActNext, unexpParent] at h ⊢
  · rintro w ⟨v, hpv, hv⟩
    cases w <;> cases v <;> simp [unexpParent] at hpv hv
    exact ⟨.u2, rfl, by simp⟩

/-- In `unexpectedLearnModel`, the agent at `u0` holds non-empty expectations excluding the
actual successor `u2` and has not yet observed $\Delta$ as a candidate instrument, yet upon
reaching `u2` the action $\Delta$ enters $\mathit{Instr}^{u_2}_{\alpha}(\phi)$. -/
theorem unexpectedLearnModel_availInstr_of_unexpected :
    unexpectedLearnModel.relActBox .u0 .u2 ∧
      (∃ v, unexpectedLearnModel.relBox .u0 v ∧ v ∈ unexpectedLearnModel.expSet ()) ∧
      .u2 ∉ unexpectedLearnModel.expSet () ∧
      ¬ unexpectedLearnModel.SatisfiesCandInstrAllPast .u0 () (.atom ()) (.var 0) ∧
      ActionType.atom () ∈ unexpectedLearnModel.availInstr .u2 () (.var 0) := by
  refine ⟨rfl, ⟨.u1, rfl, rfl⟩, by simp [unexpectedLearnModel, treeQuasiModel, treeQuasiFrame],
    ?_, ?_⟩
  · rw [QuasiModel.satisfiesCandInstrAllPast_iff]; rintro ⟨i, hi⟩
    rcases (QuasiModel.satisfies_pastDiaIter_iff _ _ _ _).mp hi with ⟨v, hvi, hv⟩
    have hle := treeQuasiFrame_depth_le_of_relPastIter unexpDepth
      (fun w u h ↦ by cases w <;> cases u <;> simp [unexpParent, unexpDepth] at h ⊢) i hvi
    have hi0 : i = 0 := by change unexpDepth v + i ≤ 0 at hle; omega
    subst hi0; rw [QuasiFrame.relPastIter_zero] at hvi; subst hvi
    simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_pastDia] at hv
    rcases hv.2 with ⟨z, hz, _⟩
    cases z <;> simp [unexpectedLearnModel, treeQuasiModel, treeQuasiFrame, unexpParent] at hz
  · rw [QuasiModel.mem_availInstr_iff, QuasiModel.satisfiesInstrAllPast_iff,
      QuasiModel.satisfiesCandInstrAllPast_iff]
    have hw0 : unexpectedLearnModel.Satisfies .u0 (.would () (.atom ()) (.var 0)) := by
      rw [QuasiModel.satisfies_would_iff]; intro v hpv ha
      cases v <;>
        simp [unexpectedLearnModel, treeQuasiModel, treeQuasiFrame, unexpParent] at hpv ha ⊢
    obtain ⟨h0, _⟩ := satisfies_candInstr_of_step unexpectedLearnModel_isTLAEModel
      (w' := .u0) (w := .u2) rfl (by simp [unexpectedLearnModel, treeQuasiModel, treeQuasiFrame])
      hw0
    refine ⟨⟨0, (unexpectedLearnModel.mem_achievIndices_iff .u2 () (.var 0) (.atom ()) 0).mp h0⟩,
      ?_⟩
    rw [QuasiModel.satisfies_expWould_iff]; intro v hpv _ _
    cases v <;> simp [unexpectedLearnModel, treeQuasiModel, treeQuasiFrame, unexpParent] at hpv

end UnexpectedLearning

end Papers.arxiv_2209_02287
