module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Lyon, Jonas Karge, "Uniform and Modular
   Sequent Systems for Description Logics", arXiv:2206.09020 (v1),
   https://arxiv.org/abs/2206.09020v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09020.Syntax
public import Papers.arxiv_2206_09020.Calculus
public import Papers.arxiv_2206_09020.ProofSearchCore
public import Papers.arxiv_2206_09020.ProofSearchRulesBase
public import Papers.arxiv_2206_09020.ProofSearchRulesBool
public import Papers.arxiv_2206_09020.ProofSearchRulesQuant
public import Papers.arxiv_2206_09020.ProofSearchRulesRel
public import Papers.arxiv_2206_09020.ProofSearchRulesNomInv
public import Papers.arxiv_2206_09020.ProofSearchRulesNum
public import Papers.arxiv_2206_09020.ProofSearchRulesEq
public import Papers.arxiv_2206_09020.ProofSearchRulesMod

import Mathlib.Order.KonigLemma

/-!
# Cyclic Proof-Search Tree, König's Lemma Branch Extraction, and Saturation for `G3ALC*`

Unifies the 46 deterministic proof-search phase functions `stepPhase0`..`stepPhase45` into a
cyclic `phaseStep`, extracts an infinite open search branch `SearchBranch` via König's lemma
whenever a well-formed sequent is underivable, establishes closure contradictions against
`IsClosedNode`, and proves branch-level saturation lemmas for every calculus rule.

## Main declarations

- `phaseStep`, `validStep_phaseStep`: 46-phase round-robin proof-search step and soundness.
- `OpenBranchNode`, `SearchBranch`, `exists_searchBranch`: finitely branching open-branch tree
  and infinite branch extraction via `exists_seq_forall_proj_of_forall_finite`.
- `SearchBranch.InInd`, `SearchBranch.InAntEF`, `SearchBranch.InAntIF`, `SearchBranch.InConIF`,
  `SearchBranch.InConEF`: branch membership predicates, monotonicity, closure contradictions, and
  all 46 rule saturation lemmas `sat_*`.

## Source correspondence

- `appendix.tex` (lines 73–90): fair proof-search tree,
  König's lemma application, and branch saturation properties.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

/-! ### Cyclic 46-Phase Dispatch -/

section CyclicPhaseDispatch

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]
variable [Infinite Ind]

private noncomputable def phaseStepAt (cfg : CalcSpec RelSym) (p : ℕ)
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  match p with
  | 0 => stepPhase0 cfg n | 1 => stepPhase1 cfg n | 2 => stepPhase2 cfg n | 3 => stepPhase3 cfg n
  | 4 => stepPhase4 cfg n | 5 => stepPhase5 cfg n | 6 => stepPhase6 cfg n | 7 => stepPhase7 cfg n
  | 8 => stepPhase8 cfg n | 9 => stepPhase9 cfg n | 10 => stepPhase10 cfg n
  | 11 => stepPhase11 cfg n | 12 => stepPhase12 cfg n | 13 => stepPhase13 cfg n
  | 14 => stepPhase14 cfg n | 15 => stepPhase15 cfg n | 16 => stepPhase16 cfg n
  | 17 => stepPhase17 cfg n | 18 => stepPhase18 cfg n | 19 => stepPhase19 cfg n
  | 20 => stepPhase20 cfg n | 21 => stepPhase21 cfg n | 22 => stepPhase22 cfg n
  | 23 => stepPhase23 cfg n | 24 => stepPhase24 cfg n | 25 => stepPhase25 cfg n
  | 26 => stepPhase26 cfg n | 27 => stepPhase27 cfg n | 28 => stepPhase28 cfg n
  | 29 => stepPhase29 cfg n | 30 => stepPhase30 cfg n | 31 => stepPhase31 cfg n
  | 32 => stepPhase32 cfg n | 33 => stepPhase33 cfg n | 34 => stepPhase34 cfg n
  | 35 => stepPhase35 cfg n | 36 => stepPhase36 cfg n | 37 => stepPhase37 cfg n
  | 38 => stepPhase38 cfg n | 39 => stepPhase39 cfg n | 40 => stepPhase40 cfg n
  | 41 => stepPhase41 cfg n | 42 => stepPhase42 cfg n | 43 => stepPhase43 cfg n
  | 44 => stepPhase44 cfg n | 45 => stepPhase45 cfg n | _ => [n]

/-- Cyclic 46-phase proof-search step dispatching on `k % 46`. -/
noncomputable def phaseStep (cfg : CalcSpec RelSym) (k : ℕ)
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  phaseStepAt cfg (k % 46) n

private lemma phaseStep_mod {cfg : CalcSpec RelSym} {k p : ℕ}
    {n : SearchNode CName RName Ind RelSym} (h : k % 46 = p) :
    phaseStep cfg k n = phaseStepAt cfg p n := by
  unfold phaseStep; rw [h]

private lemma validStep_phaseStepAt (cfg : CalcSpec RelSym) :
    ∀ p < 46, ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg p (phaseStepAt cfg p)
  | 0, _ => validStep_stepPhase0 cfg | 1, _ => validStep_stepPhase1 cfg
  | 2, _ => validStep_stepPhase2 cfg | 3, _ => validStep_stepPhase3 cfg
  | 4, _ => validStep_stepPhase4 cfg | 5, _ => validStep_stepPhase5 cfg
  | 6, _ => validStep_stepPhase6 cfg | 7, _ => validStep_stepPhase7 cfg
  | 8, _ => validStep_stepPhase8 cfg | 9, _ => validStep_stepPhase9 cfg
  | 10, _ => validStep_stepPhase10 cfg | 11, _ => validStep_stepPhase11 cfg
  | 12, _ => validStep_stepPhase12 cfg | 13, _ => validStep_stepPhase13 cfg
  | 14, _ => validStep_stepPhase14 cfg | 15, _ => validStep_stepPhase15 cfg
  | 16, _ => validStep_stepPhase16 cfg | 17, _ => validStep_stepPhase17 cfg
  | 18, _ => validStep_stepPhase18 cfg | 19, _ => validStep_stepPhase19 cfg
  | 20, _ => validStep_stepPhase20 cfg | 21, _ => validStep_stepPhase21 cfg
  | 22, _ => validStep_stepPhase22 cfg | 23, _ => validStep_stepPhase23 cfg
  | 24, _ => validStep_stepPhase24 cfg | 25, _ => validStep_stepPhase25 cfg
  | 26, _ => validStep_stepPhase26 cfg | 27, _ => validStep_stepPhase27 cfg
  | 28, _ => validStep_stepPhase28 cfg | 29, _ => validStep_stepPhase29 cfg
  | 30, _ => validStep_stepPhase30 cfg | 31, _ => validStep_stepPhase31 cfg
  | 32, _ => validStep_stepPhase32 cfg | 33, _ => validStep_stepPhase33 cfg
  | 34, _ => validStep_stepPhase34 cfg | 35, _ => validStep_stepPhase35 cfg
  | 36, _ => validStep_stepPhase36 cfg | 37, _ => validStep_stepPhase37 cfg
  | 38, _ => validStep_stepPhase38 cfg | 39, _ => validStep_stepPhase39 cfg
  | 40, _ => validStep_stepPhase40 cfg | 41, _ => validStep_stepPhase41 cfg
  | 42, _ => validStep_stepPhase42 cfg | 43, _ => validStep_stepPhase43 cfg
  | 44, _ => validStep_stepPhase44 cfg | 45, _ => validStep_stepPhase45 cfg
  | _ + 46, hp => by omega

/-- Every cyclic `phaseStep cfg k` satisfies the soundness and preservation contract for
`k % 46`. -/
lemma validStep_phaseStep (cfg : CalcSpec RelSym) (k : ℕ) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg (k % 46)
      (phaseStep cfg k) := by
  unfold phaseStep; exact validStep_phaseStepAt cfg (k % 46) (Nat.mod_lt k (by decide))

end CyclicPhaseDispatch

/-! ### Finite Open-Branch Prefixes and König's Lemma Extraction -/

section OpenBranches

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

/-- Finite prefix of length `k + 1` in the open proof-search tree rooted at `s₀`, recording only
open, underivable, language-restricted nodes whose occurring individuals are tracked in `seen`. -/
@[ext]
structure OpenBranchNode [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] [Infinite Ind] (cfg : CalcSpec RelSym)
    (s₀ : ListSequent CName RName Ind RelSym) (k : ℕ) : Type (max u₁ u₂ u₃ u₄) where
  /-- Path of search nodes from step `0` to step `k`. -/
  path : Fin (k + 1) → SearchNode CName RName Ind RelSym
  /-- The path starts at `rootSearchNode s₀`. -/
  root : path 0 = rootSearchNode s₀
  /-- Each transition uses the cyclic step `phaseStep cfg i.1`. -/
  step : ∀ i : Fin k, path i.succ ∈ phaseStep cfg i.1 (path i.castSucc)
  /-- Every node on the prefix fails the initial axiom check `IsClosedNode`. -/
  nonClosed : ∀ i : Fin (k + 1), IsClosedNode cfg (path i) = false
  /-- Every node on the prefix is underivable in `cfg`. -/
  nonDeriv : ∀ i : Fin (k + 1), ¬ Derivable cfg (path i).seq.toSequent
  /-- Every node sequent remains allowed in `cfg`. -/
  allowed : ∀ i : Fin (k + 1), (path i).seq.toSequent.AllowedIn cfg
  /-- Every occurring individual is tracked in `seen`. -/
  inds : ∀ i : Fin (k + 1), indsSequent (path i).seq.toSequent ⊆ (path i).seen

section OpenBranchHelpers

variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]
variable [Infinite Ind]

/-- Truncate an `OpenBranchNode` of length `j + 1` to length `i + 1` when `i ≤ j`. -/
def OpenBranchNode.proj {cfg : CalcSpec RelSym} {s₀ : ListSequent CName RName Ind RelSym}
    {i j : ℕ} (hij : i ≤ j) (a : OpenBranchNode cfg s₀ j) : OpenBranchNode cfg s₀ i where
  path m := a.path (m.castLE (Nat.succ_le_succ hij))
  root := a.root
  step m := by
    rw [show m.succ.castLE (Nat.succ_le_succ hij) = (m.castLE hij).succ from Fin.ext rfl,
      show m.castSucc.castLE (Nat.succ_le_succ hij) = (m.castLE hij).castSucc from Fin.ext rfl]
    exact a.step (m.castLE hij)
  nonClosed m := a.nonClosed _
  nonDeriv m := a.nonDeriv _
  allowed m := a.allowed _
  inds m := a.inds _

private lemma openBranchNode_proj_refl {cfg : CalcSpec RelSym}
    {s₀ : ListSequent CName RName Ind RelSym} ⦃i : ℕ⦄ (a : OpenBranchNode cfg s₀ i) :
    OpenBranchNode.proj (le_refl i) a = a := OpenBranchNode.ext rfl
private lemma openBranchNode_proj_trans {cfg : CalcSpec RelSym}
    {s₀ : ListSequent CName RName Ind RelSym} ⦃i j k : ℕ⦄ (hij : i ≤ j) (hjk : j ≤ k)
    (a : OpenBranchNode cfg s₀ k) :
    OpenBranchNode.proj hij (OpenBranchNode.proj hjk a) =
      OpenBranchNode.proj (hij.trans hjk) a := OpenBranchNode.ext rfl

private lemma finite_openBranchNode_zero (cfg : CalcSpec RelSym)
    (s₀ : ListSequent CName RName Ind RelSym) : Finite (OpenBranchNode cfg s₀ 0) :=
  have : Subsingleton (OpenBranchNode cfg s₀ 0) := ⟨fun a b => OpenBranchNode.ext (funext fun m =>
    by rw [show m = 0 from Fin.ext (Nat.lt_one_iff.mp m.2)]; exact a.root.trans b.root.symm)⟩
  Finite.of_subsingleton

private lemma nonempty_openBranchNode {cfg : CalcSpec RelSym} (hwf : cfg.IsWellFormed)
    {s₀ : ListSequent CName RName Ind RelSym} (hallow : s₀.toSequent.AllowedIn cfg)
    (hnd : ¬ Derivable cfg s₀.toSequent) : ∀ k, Nonempty (OpenBranchNode cfg s₀ k)
  | 0 => ⟨{
      path := fun _ => rootSearchNode s₀, root := rfl, step := fun i => Fin.elim0 i
      nonClosed := fun _ =>
        Bool.eq_false_iff.mpr fun h => hnd (rootSearchNode_derivable (IsClosedNode_derivable h))
      nonDeriv := fun _ h => hnd (rootSearchNode_derivable h)
      allowed := fun _ => rootSearchNode_allowedIn hallow
      inds := fun _ => rootSearchNode_inds_sub s₀ }⟩
  | k + 1 => by
    obtain ⟨a⟩ := nonempty_openBranchNode hwf hallow hnd k
    let n := a.path (Fin.last k)
    have hv := validStep_phaseStep (CName := CName) (RName := RName) (Ind := Ind) cfg k
    obtain ⟨c, hcm, hc_nd⟩ : ∃ c ∈ phaseStep cfg k n, ¬ Derivable cfg c.seq.toSequent := by
      by_contra hall; push Not at hall
      exact a.nonDeriv (Fin.last k) (hv.derivable n (a.inds (Fin.last k)) hall)
    refine ⟨{
      path := Fin.snoc a.path c
      root := by
        rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
        exact a.root
      step := fun i => by
        by_cases hi : i.1 < k
        · let i' : Fin k := ⟨i.1, hi⟩
          rw [show i.succ = i'.succ.castSucc from Fin.ext rfl,
            show i.castSucc = i'.castSucc.castSucc from Fin.ext rfl,
            Fin.snoc_castSucc, Fin.snoc_castSucc]; exact a.step i'
        · have hik : i.1 = k := by omega
          rw [show i.succ = Fin.last (k + 1) from Fin.ext (by simp [hik]),
            show i.castSucc = (Fin.last k).castSucc from Fin.ext (by simp [hik]),
            Fin.snoc_last, Fin.snoc_castSucc, hik]; exact hcm
      nonClosed := Fin.lastCases
        (by simpa using Bool.eq_false_iff.mpr fun h => hc_nd (IsClosedNode_derivable h))
        (by simpa using a.nonClosed ·)
      nonDeriv := Fin.lastCases (by simpa using hc_nd) (by simpa using a.nonDeriv ·)
      allowed := Fin.lastCases (by simpa using hv.allowed n hwf (a.allowed _) c hcm)
        (by simpa using a.allowed ·)
      inds := Fin.lastCases (by simpa using hv.inds n (a.inds _) c hcm)
        (by simpa using a.inds ·) }⟩

private lemma finite_openBranchNode_fibers {cfg : CalcSpec RelSym}
    {s₀ : ListSequent CName RName Ind RelSym} (i : ℕ) (a : OpenBranchNode cfg s₀ i) :
    {b : OpenBranchNode cfg s₀ (i + 1) |
      OpenBranchNode.proj (Nat.le_add_right i 1) b = a}.Finite := by
  let f : {b : OpenBranchNode cfg s₀ (i + 1) //
      OpenBranchNode.proj (Nat.le_add_right i 1) b = a} →
      (phaseStep cfg i (a.path (Fin.last i))).toFinset := fun b =>
    ⟨b.1.path (Fin.last (i + 1)), List.mem_toFinset.mpr (by
      have hprev : b.1.path (Fin.last i).castSucc = a.path (Fin.last i) :=
        congrArg (fun x => x.path (Fin.last i)) b.2
      rw [show Fin.last (i + 1) = (Fin.last i).succ from Fin.ext rfl, ← hprev]
      exact b.1.step (Fin.last i))⟩
  have := Finite.of_injective f fun b₁ b₂ h => Subtype.ext (OpenBranchNode.ext (funext <|
    Fin.lastCases (congrArg Subtype.val h) fun j =>
      congrArg (fun x => x.path j) (b₁.2.trans b₂.2.symm)))
  exact Set.toFinite _

end OpenBranchHelpers

/-- Infinite open branch through the deterministic fair proof-search tree rooted at `s₀`. -/
structure SearchBranch [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] [Infinite Ind] (cfg : CalcSpec RelSym)
    (s₀ : ListSequent CName RName Ind RelSym) : Type (max u₁ u₂ u₃ u₄) where
  /-- Search node at step `k`. -/
  node : ℕ → SearchNode CName RName Ind RelSym
  /-- The branch starts at `rootSearchNode s₀`. -/
  root : node 0 = rootSearchNode s₀
  /-- Consecutive nodes follow `phaseStep cfg k`. -/
  step : ∀ k, node (k + 1) ∈ phaseStep cfg k (node k)
  /-- No node on the branch satisfies the initial axiom check `IsClosedNode`. -/
  nonClosed : ∀ k, IsClosedNode cfg (node k) = false
  /-- Every node sequent remains allowed in `cfg`. -/
  allowed : ∀ k, (node k).seq.toSequent.AllowedIn cfg
  /-- Every occurring individual is tracked in `seen`. -/
  inds : ∀ k, indsSequent (node k).seq.toSequent ⊆ (node k).seen

/-- Extract an infinite open branch via König's lemma whenever `s₀` is well-formed and
underivable in `cfg`. -/
theorem exists_searchBranch [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] [Infinite Ind] {cfg : CalcSpec RelSym} (hwf : cfg.IsWellFormed)
    {s₀ : ListSequent CName RName Ind RelSym} (hallow : s₀.toSequent.AllowedIn cfg)
    (hnd : ¬ Derivable cfg s₀.toSequent) : Nonempty (SearchBranch cfg s₀) := by
  have := finite_openBranchNode_zero (CName := CName) (RName := RName) (Ind := Ind) cfg s₀
  have := nonempty_openBranchNode hwf hallow hnd
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite
    (α := OpenBranchNode cfg s₀) (OpenBranchNode.proj (cfg := cfg) (s₀ := s₀))
    openBranchNode_proj_refl openBranchNode_proj_trans finite_openBranchNode_fibers
  refine ⟨⟨fun k => (f k).path (Fin.last k), (f 0).root, fun k => ?_,
    fun k => (f k).nonClosed _, fun k => (f k).allowed _, fun k => (f k).inds _⟩⟩
  have hstep := (f (k + 1)).step (Fin.last k)
  have hp : (f (k + 1)).path (Fin.last k).castSucc = (f k).path (Fin.last k) :=
    congrArg (fun a => a.path (Fin.last k)) (hf (Nat.le_add_right k 1))
  rw [hp] at hstep; exact hstep

end OpenBranches

/-! ### Branch Membership, Monotonicity, Closure Contradictions, and Saturation -/

section SearchBranchSaturation

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]
variable [Infinite Ind] {cfg : CalcSpec RelSym} {s₀ : ListSequent CName RName Ind RelSym}

namespace SearchBranch

/-- Individual `a` occurs on the open branch `B`. -/
def InInd (B : SearchBranch cfg s₀) (a : Ind) : Prop := ∃ k, a ∈ (B.node k).seen
/-- Antecedent EF `F` appears at some node along `B`. -/
def InAntEF (B : SearchBranch cfg s₀) (F : ExtFormula CName RName Ind RelSym) : Prop :=
  ∃ k, F ∈ (B.node k).seq.antEF
/-- Antecedent IF `X` appears at some node along `B`. -/
def InAntIF (B : SearchBranch cfg s₀) (X : IntFormula CName RName Ind) : Prop :=
  ∃ k, X ∈ (B.node k).seq.antIF
/-- Consequent IF `X` appears at some node along `B`. -/
def InConIF (B : SearchBranch cfg s₀) (X : IntFormula CName RName Ind) : Prop :=
  ∃ k, X ∈ (B.node k).seq.conIF
/-- Consequent EF `F` appears at some node along `B`. -/
def InConEF (B : SearchBranch cfg s₀) (F : ExtFormula CName RName Ind RelSym) : Prop :=
  ∃ k, F ∈ (B.node k).seq.conEF

lemma inInd_nonempty (B : SearchBranch cfg s₀) : ∃ a, B.InInd a :=
  let ⟨a, ha⟩ := rootSearchNode_seen_nonempty s₀; ⟨a, 0, B.root ▸ ha⟩

private lemma step_pres (B : SearchBranch cfg s₀) (m : ℕ) :
    StepPres cfg (m % 46) (B.node m) (B.node (m + 1)) :=
  (validStep_phaseStep (CName := CName) (RName := RName) (Ind := Ind) cfg m).pres _ _ (B.step m)

lemma seen_mono (B : SearchBranch cfg s₀) {i j : ℕ} (hij : i ≤ j) :
    (B.node i).seen ⊆ (B.node j).seen :=
  Nat.le_induction Finset.Subset.rfl (fun _ _ ih => ih.trans (B.step_pres _).seen_sub) j hij

private lemma pres_until (B : SearchBranch cfg s₀)
    (P : SearchNode CName RName Ind RelSym → Prop) {k₀ k₁ : ℕ} (hle : k₀ ≤ k₁)
    (hstep : ∀ m, k₀ ≤ m → m < k₁ → P (B.node m) → P (B.node (m + 1)))
    (h : P (B.node k₀)) : P (B.node k₁) := by
  induction hle with
  | refl => exact h
  | @step m hm ih =>
    exact hstep m hm (Nat.lt_succ_self m) (ih fun j h1 h2 => hstep j h1 (Nat.lt_succ_of_lt h2))

private lemma antEF_mono_of_none (B : SearchBranch cfg s₀) {F : ExtFormula CName RName Ind RelSym}
    (hn : delPhaseAntEF F = none) {i j : ℕ} (hij : i ≤ j) (h : F ∈ (B.node i).seq.antEF) :
    F ∈ (B.node j).seq.antEF :=
  B.pres_until (fun n => F ∈ n.seq.antEF) hij
    (fun m _ _ => (B.step_pres m).antEF_pres F (by simp [hn])) h
private lemma antIF_mono_of_none (B : SearchBranch cfg s₀) {X : IntFormula CName RName Ind}
    (hn : delPhaseAntIF cfg X = none) {i j : ℕ} (hij : i ≤ j) (h : X ∈ (B.node i).seq.antIF) :
    X ∈ (B.node j).seq.antIF :=
  B.pres_until (fun n => X ∈ n.seq.antIF) hij
    (fun m _ _ => (B.step_pres m).antIF_pres X (by simp [hn])) h
private lemma conIF_mono_of_none (B : SearchBranch cfg s₀) {X : IntFormula CName RName Ind}
    (hn : delPhaseConIF cfg X = none) {i j : ℕ} (hij : i ≤ j) (h : X ∈ (B.node i).seq.conIF) :
    X ∈ (B.node j).seq.conIF :=
  B.pres_until (fun n => X ∈ n.seq.conIF) hij
    (fun m _ _ => (B.step_pres m).conIF_pres X (by simp [hn])) h
private lemma conEF_mono_of_none (B : SearchBranch cfg s₀) {F : ExtFormula CName RName Ind RelSym}
    (hn : delPhaseConEF F = none) {i j : ℕ} (hij : i ≤ j) (h : F ∈ (B.node i).seq.conEF) :
    F ∈ (B.node j).seq.conEF :=
  B.pres_until (fun n => F ∈ n.seq.conEF) hij
    (fun m _ _ => (B.step_pres m).conEF_pres F (by simp [hn])) h

private lemma nextPhase_spec (k₀ p : ℕ) (hp : p < 46) :
    ∃ k₁, k₀ ≤ k₁ ∧ k₁ % 46 = p ∧ ∀ j, k₀ ≤ j → j < k₁ → j % 46 ≠ p :=
  ⟨k₀ + (p + 46 - k₀ % 46) % 46, Nat.le_add_right _ _, by omega, fun j _ _ => by omega⟩

private lemma ne_some_of_del {α : Option ℕ} {p m : ℕ}
    (h : α = some p ∨ α = none) (hne : m % 46 ≠ p) : α ≠ some (m % 46) := fun hd =>
  h.elim (fun d => hne (Option.some.inj (d ▸ hd)).symm) (fun d => by simp [d] at hd)

private lemma fire_one (B : SearchBranch cfg s₀) (p : ℕ) {P : ℕ → Prop} (hP : ∃ k, P k)
    (hpres : ∀ {k₀ k₁}, k₀ ≤ k₁ → (∀ j, k₀ ≤ j → j < k₁ → j % 46 ≠ p) → P k₀ → P k₁)
    (hp : p < 46 := by decide) :
    ∃ k, P k ∧ B.node (k + 1) ∈ phaseStepAt cfg p (B.node k) := by
  rcases hP with ⟨k₀, hk₀⟩; obtain ⟨k₁, hle, hmod, hne⟩ := nextPhase_spec k₀ p hp
  have hst := B.step k₁; rw [phaseStep_mod hmod] at hst; exact ⟨k₁, hpres hle hne hk₀, hst⟩

private lemma fire_antEF (B : SearchBranch cfg s₀) (p : ℕ) {F : ExtFormula CName RName Ind RelSym}
    (hd : delPhaseAntEF F = some p ∨ delPhaseAntEF F = none) (hF : B.InAntEF F)
    (hp : p < 46 := by decide) :
    ∃ k, F ∈ (B.node k).seq.antEF ∧ B.node (k + 1) ∈ phaseStepAt cfg p (B.node k) :=
  B.fire_one p hF (fun hle hne => B.pres_until (fun n => F ∈ n.seq.antEF) hle
    fun m h1 h2 => (B.step_pres m).antEF_pres F (ne_some_of_del hd (hne m h1 h2))) hp
private lemma fire_antIF (B : SearchBranch cfg s₀) (p : ℕ) {X : IntFormula CName RName Ind}
    (hd : delPhaseAntIF cfg X = some p ∨ delPhaseAntIF cfg X = none) (hX : B.InAntIF X)
    (hp : p < 46 := by decide) :
    ∃ k, X ∈ (B.node k).seq.antIF ∧ B.node (k + 1) ∈ phaseStepAt cfg p (B.node k) :=
  B.fire_one p hX (fun hle hne => B.pres_until (fun n => X ∈ n.seq.antIF) hle
    fun m h1 h2 => (B.step_pres m).antIF_pres X (ne_some_of_del hd (hne m h1 h2))) hp
private lemma fire_conIF (B : SearchBranch cfg s₀) (p : ℕ) {X : IntFormula CName RName Ind}
    (hd : delPhaseConIF cfg X = some p ∨ delPhaseConIF cfg X = none) (hX : B.InConIF X)
    (hp : p < 46 := by decide) :
    ∃ k, X ∈ (B.node k).seq.conIF ∧ B.node (k + 1) ∈ phaseStepAt cfg p (B.node k) :=
  B.fire_one p hX (fun hle hne => B.pres_until (fun n => X ∈ n.seq.conIF) hle
    fun m h1 h2 => (B.step_pres m).conIF_pres X (ne_some_of_del hd (hne m h1 h2))) hp
private lemma fire_conEF (B : SearchBranch cfg s₀) (p : ℕ) {F : ExtFormula CName RName Ind RelSym}
    (hd : delPhaseConEF F = some p ∨ delPhaseConEF F = none) (hF : B.InConEF F)
    (hp : p < 46 := by decide) :
    ∃ k, F ∈ (B.node k).seq.conEF ∧ B.node (k + 1) ∈ phaseStepAt cfg p (B.node k) :=
  B.fire_one p hF (fun hle hne => B.pres_until (fun n => F ∈ n.seq.conEF) hle
    fun m h1 h2 => (B.step_pres m).conEF_pres F (ne_some_of_del hd (hne m h1 h2))) hp
private lemma fire_seen (B : SearchBranch cfg s₀) (p : ℕ) {a : Ind} (ha : B.InInd a)
    (hp : p < 46 := by decide) :
    ∃ k, a ∈ (B.node k).seen ∧ B.node (k + 1) ∈ phaseStepAt cfg p (B.node k) :=
  B.fire_one p ha (fun hle _ h => B.seen_mono hle h) hp

private lemma fire_pair (B : SearchBranch cfg s₀) (p : ℕ) {P₁ P₂ : ℕ → Prop}
    (h₁ : ∃ k, P₁ k) (h₂ : ∃ k, P₂ k)
    (hm₁ : ∀ {i j}, i ≤ j → P₁ i → P₁ j) (hm₂ : ∀ {i j}, i ≤ j → P₂ i → P₂ j)
    (hp : p < 46 := by decide) :
    ∃ k, P₁ k ∧ P₂ k ∧ B.node (k + 1) ∈ phaseStepAt cfg p (B.node k) := by
  rcases h₁ with ⟨k₁, hk₁⟩; rcases h₂ with ⟨k₂, hk₂⟩
  obtain ⟨k, hle, hmod, _⟩ := nextPhase_spec (max k₁ k₂) p hp
  have hst := B.step k; rw [phaseStep_mod hmod] at hst
  exact ⟨k, hm₁ ((le_max_left _ _).trans hle) hk₁, hm₂ ((le_max_right _ _).trans hle) hk₂, hst⟩

private lemma exists_common_seen_fin (B : SearchBranch cfg s₀) :
    ∀ {m : ℕ} (f : Fin m → Ind), (∀ i, B.InInd (f i)) → ∃ k, ∀ i, f i ∈ (B.node k).seen
  | 0, _, _ => ⟨0, fun i => Fin.elim0 i⟩
  | _ + 1, f, hf =>
    let ⟨k₀, hk₀⟩ := hf 0
    let ⟨k₁, hk₁⟩ := B.exists_common_seen_fin (fun j => f j.succ) (fun j => hf j.succ)
    ⟨max k₀ k₁, Fin.cases (B.seen_mono (le_max_left _ _) hk₀)
      (fun j => B.seen_mono (le_max_right _ _) (hk₁ j))⟩
private lemma exists_common_antEF_fin (B : SearchBranch cfg s₀) :
    ∀ {m : ℕ} (g : Fin m → ExtFormula CName RName Ind RelSym),
      (∀ i, delPhaseAntEF (g i) = none) → (∀ i, B.InAntEF (g i)) →
      ∃ k, ∀ i, g i ∈ (B.node k).seq.antEF
  | 0, _, _, _ => ⟨0, fun i => Fin.elim0 i⟩
  | _ + 1, g, hn, hg =>
    let ⟨k₀, hk₀⟩ := hg 0
    let ⟨k₁, hk₁⟩ := B.exists_common_antEF_fin (fun j => g j.succ)
      (fun j => hn j.succ) (fun j => hg j.succ)
    ⟨max k₀ k₁, Fin.cases (B.antEF_mono_of_none (hn 0) (le_max_left _ _) hk₀)
      (fun j => B.antEF_mono_of_none (hn j.succ) (le_max_right _ _) (hk₁ j))⟩
private lemma exists_common_antEF_list {α : Type*} (B : SearchBranch cfg s₀)
    (l : List α) (g : α → ExtFormula CName RName Ind RelSym)
    (hn : ∀ x ∈ l, delPhaseAntEF (g x) = none) (hg : ∀ x ∈ l, B.InAntEF (g x)) :
    ∃ k, ∀ x ∈ l, g x ∈ (B.node k).seq.antEF :=
  match l with
  | [] => ⟨0, fun _ h => by simp at h⟩
  | x :: xs =>
    let ⟨kx, hkx⟩ := hg x (.head _)
    let ⟨kxs, hkxs⟩ := B.exists_common_antEF_list xs g
      (fun y hy => hn y (.tail _ hy)) (fun y hy => hg y (.tail _ hy))
    ⟨max kx kxs, fun y hy => (List.mem_cons.mp hy).elim
      (fun he => he ▸ B.antEF_mono_of_none (hn x (.head _)) (le_max_left _ _) hkx)
      (fun h => B.antEF_mono_of_none (hn y (.tail _ h)) (le_max_right _ _) (hkxs y h))⟩

private lemma fire_antIF_roles (B : SearchBranch cfg s₀) (p : ℕ) {m : ℕ}
    {X : IntFormula CName RName Ind} {r : Role RName} {a : Ind} {bs : Fin m → Ind}
    (hdel : delPhaseAntIF cfg X = none) (hx : B.InAntIF X)
    (hr : ∀ i, B.InAntEF (.role r a (bs i))) (hp : p < 46 := by decide) :
    ∃ k, X ∈ (B.node k).seq.antIF ∧ (∀ i, ExtFormula.role r a (bs i) ∈ (B.node k).seq.antEF) ∧
      B.node (k + 1) ∈ phaseStepAt cfg p (B.node k) :=
  let ⟨kr, hkr⟩ := B.exists_common_antEF_fin (fun i => .role r a (bs i)) (fun _ => rfl) hr
  B.fire_pair p hx (⟨kr, hkr⟩ : ∃ k, ∀ i, ExtFormula.role r a (bs i) ∈ (B.node k).seq.antEF)
    (B.antIF_mono_of_none hdel) (fun hle h i => B.antEF_mono_of_none rfl hle (h i)) hp

private lemma fire_conIF_roles (B : SearchBranch cfg s₀) (p : ℕ) {m : ℕ}
    {X : IntFormula CName RName Ind} {r : Role RName} {a : Ind} {bs : Fin m → Ind}
    (hdel : delPhaseConIF cfg X = none) (hx : B.InConIF X)
    (hr : ∀ i, B.InAntEF (.role r a (bs i))) (hp : p < 46 := by decide) :
    ∃ k, X ∈ (B.node k).seq.conIF ∧ (∀ i, ExtFormula.role r a (bs i) ∈ (B.node k).seq.antEF) ∧
      B.node (k + 1) ∈ phaseStepAt cfg p (B.node k) :=
  let ⟨kr, hkr⟩ := B.exists_common_antEF_fin (fun i => .role r a (bs i)) (fun _ => rfl) hr
  B.fire_pair p hx (⟨kr, hkr⟩ : ∃ k, ∀ i, ExtFormula.role r a (bs i) ∈ (B.node k).seq.antEF)
    (B.conIF_mono_of_none hdel) (fun hle h i => B.antEF_mono_of_none rfl hle (h i)) hp

lemma inAntEF_of_mem_root (B : SearchBranch cfg s₀) {F : ExtFormula CName RName Ind RelSym}
    (hF : F ∈ s₀.antEF) : B.InAntEF F := ⟨0, by rw [B.root, rootSearchNode_antEF]; exact hF⟩
lemma inAntIF_of_mem_root (B : SearchBranch cfg s₀) {X : IntFormula CName RName Ind}
    (hX : X ∈ s₀.antIF) : B.InAntIF X :=
  ⟨0, by rw [B.root]; exact rootSearchNode_mem_antIF_of_mem hX⟩
lemma inConIF_of_mem_root (B : SearchBranch cfg s₀) {X : IntFormula CName RName Ind}
    (hX : X ∈ s₀.conIF) : B.InConIF X := ⟨0, by rw [B.root, rootSearchNode_conIF]; exact hX⟩
lemma inConEF_of_mem_root (B : SearchBranch cfg s₀) {F : ExtFormula CName RName Ind RelSym}
    (hF : F ∈ s₀.conEF) : B.InConEF F := ⟨0, by rw [B.root, rootSearchNode_conEF]; exact hF⟩

lemma inInd_of_inAntEF (B : SearchBranch cfg s₀) {F : ExtFormula CName RName Ind RelSym}
    (hF : B.InAntEF F) {x : Ind} (hx : x ∈ indsEF F) : B.InInd x :=
  let ⟨k, hk⟩ := hF
  ⟨k, B.inds k (mem_indsSequent_iff.mpr (.inl ⟨F, by simp [toSequent_eq, hk], hx⟩))⟩
lemma inInd_of_inAntIF (B : SearchBranch cfg s₀) {X : IntFormula CName RName Ind}
    (hX : B.InAntIF X) {x : Ind} (hx : x ∈ indsIF X) : B.InInd x :=
  let ⟨k, hk⟩ := hX
  ⟨k, B.inds k (mem_indsSequent_iff.mpr (.inr (.inl ⟨X, by simp [toSequent_eq, hk], hx⟩)))⟩
lemma inInd_of_inConIF (B : SearchBranch cfg s₀) {X : IntFormula CName RName Ind}
    (hX : B.InConIF X) {x : Ind} (hx : x ∈ indsIF X) : B.InInd x :=
  let ⟨k, hk⟩ := hX
  ⟨k, B.inds k (mem_indsSequent_iff.mpr (.inr (.inr (.inl ⟨X, by simp [toSequent_eq, hk], hx⟩))))⟩
lemma inInd_of_inConEF (B : SearchBranch cfg s₀) {F : ExtFormula CName RName Ind RelSym}
    (hF : B.InConEF F) {x : Ind} (hx : x ∈ indsEF F) : B.InInd x :=
  let ⟨k, hk⟩ := hF
  ⟨k, B.inds k (mem_indsSequent_iff.mpr (.inr (.inr (.inr ⟨F, by simp [toSequent_eq, hk], hx⟩))))⟩

lemma allowedIn_of_inAntEF (B : SearchBranch cfg s₀) {F : ExtFormula CName RName Ind RelSym}
    (hF : B.InAntEF F) : F.AllowedIn cfg :=
  let ⟨k, hk⟩ := hF; ((allowedIn_iff (B.node k).seq).mp (B.allowed k)).1 F hk
lemma allowedIn_of_inAntIF (B : SearchBranch cfg s₀) {X : IntFormula CName RName Ind}
    (hX : B.InAntIF X) : X.AllowedIn cfg :=
  let ⟨k, hk⟩ := hX; ((allowedIn_iff (B.node k).seq).mp (B.allowed k)).2.1 X hk
lemma allowedIn_of_inConIF (B : SearchBranch cfg s₀) {X : IntFormula CName RName Ind}
    (hX : B.InConIF X) : X.AllowedIn cfg :=
  let ⟨k, hk⟩ := hX; ((allowedIn_iff (B.node k).seq).mp (B.allowed k)).2.2.1 X hk
lemma allowedIn_of_inConEF (B : SearchBranch cfg s₀) {F : ExtFormula CName RName Ind RelSym}
    (hF : B.InConEF F) : F.AllowedIn cfg :=
  let ⟨k, hk⟩ := hF; ((allowedIn_iff (B.node k).seq).mp (B.allowed k)).2.2.2 F hk

/-! #### Closure Contradictions -/

private lemma nonClosed_parts (B : SearchBranch cfg s₀) (k : ℕ) :
    (∀ x ∈ (B.node k).seq.antIF, (match x with
      | ⟨a, .atom C⟩ => decide (⟨a, .atom C⟩ ∈ (B.node k).seq.conIF)
      | ⟨_, .bot⟩ => true | _ => false) ≠ true) ∧
    (∀ x ∈ (B.node k).seq.conIF, (match x with
      | ⟨_, .top⟩ => true | ⟨b, .nominal b'⟩ => cfg.hasNom && b == b'
      | _ => false) ≠ true) ∧
    (∀ f ∈ (B.node k).seq.antEF, (match f with
      | .role r a b => decide (.role r a b ∈ (B.node k).seq.conEF)
      | .eq a b => cfg.hasEq && decide (.eq a b ∈ (B.node k).seq.conEF)
      | _ => false) ≠ true) ∧
    (∀ f ∈ (B.node k).seq.conEF, (match f with
      | .eq a b => cfg.hasEq && (a == b) | .role .univ _ _ => cfg.hasUniv
      | _ => false) ≠ true) := by
  have hnc := B.nonClosed k; rw [IsClosedNode_def] at hnc
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hnc
  exact ⟨hnc.1.1.1, hnc.1.1.2, hnc.1.2, hnc.2⟩

lemma not_both_atom (B : SearchBranch cfg s₀) {a : Ind} {C : CName}
    (h1 : B.InAntIF ⟨a, .atom C⟩) (h2 : B.InConIF ⟨a, .atom C⟩) : False :=
  let ⟨k₁, hk₁⟩ := h1; let ⟨k₂, hk₂⟩ := h2
  (B.nonClosed_parts (max k₁ k₂)).1 ⟨a, .atom C⟩ (B.antIF_mono_of_none rfl (le_max_left _ _) hk₁)
    (by simpa using B.conIF_mono_of_none rfl (le_max_right _ _) hk₂)
lemma not_inAntIF_bot (B : SearchBranch cfg s₀) {a : Ind} (h : B.InAntIF ⟨a, .bot⟩) : False :=
  let ⟨k, hk⟩ := h; (B.nonClosed_parts k).1 ⟨a, .bot⟩ hk rfl
lemma not_inConIF_top (B : SearchBranch cfg s₀) {a : Ind} (h : B.InConIF ⟨a, .top⟩) : False :=
  let ⟨k, hk⟩ := h; (B.nonClosed_parts k).2.1 ⟨a, .top⟩ hk rfl
lemma not_inConIF_nominal_self (B : SearchBranch cfg s₀) (hnom : cfg.hasNom = true) {b : Ind}
    (h : B.InConIF ⟨b, .nominal b⟩) : False :=
  let ⟨k, hk⟩ := h; (B.nonClosed_parts k).2.1 ⟨b, .nominal b⟩ hk (by simp [hnom])
lemma not_both_role (B : SearchBranch cfg s₀) {r : Role RName} {a b : Ind}
    (h1 : B.InAntEF (.role r a b)) (h2 : B.InConEF (.role r a b)) : False :=
  let ⟨k₁, hk₁⟩ := h1; let ⟨k₂, hk₂⟩ := h2
  (B.nonClosed_parts (max k₁ k₂)).2.2.1 (.role r a b)
    (B.antEF_mono_of_none rfl (le_max_left _ _) hk₁)
    (by simpa using B.conEF_mono_of_none rfl (le_max_right _ _) hk₂)
lemma not_both_eq (B : SearchBranch cfg s₀) (heq : cfg.hasEq = true) {a b : Ind}
    (h1 : B.InAntEF (.eq a b)) (h2 : B.InConEF (.eq a b)) : False :=
  let ⟨k₁, hk₁⟩ := h1; let ⟨k₂, hk₂⟩ := h2
  (B.nonClosed_parts (max k₁ k₂)).2.2.1 (.eq a b)
    (B.antEF_mono_of_none rfl (le_max_left _ _) hk₁)
    (by simp [heq, B.conEF_mono_of_none rfl (le_max_right _ _) hk₂])
lemma not_inConEF_eq_self (B : SearchBranch cfg s₀) (heq : cfg.hasEq = true) {a : Ind}
    (h : B.InConEF (.eq a a)) : False :=
  let ⟨k, hk⟩ := h; (B.nonClosed_parts k).2.2.2 (.eq a a) hk (by simp [heq])
lemma not_inConEF_univ (B : SearchBranch cfg s₀) (huniv : cfg.hasUniv = true) {a b : Ind}
    (h : B.InConEF (.role .univ a b)) : False :=
  let ⟨k, hk⟩ := h; (B.nonClosed_parts k).2.2.2 (.role .univ a b) hk huniv

/-! #### Saturation Lemmas (Phases 0–45) -/

lemma sat_negl (B : SearchBranch cfg s₀) {a : Ind} {P : Concept CName RName Ind}
    (hx : B.InAntIF ⟨a, .neg P⟩) : B.InConIF ⟨a, P⟩ :=
  let ⟨_, hk, hst⟩ := B.fire_antIF 0 (.inl rfl) hx; ⟨_, stepPhase0_negl hst hk⟩
lemma sat_negr (B : SearchBranch cfg s₀) {a : Ind} {P : Concept CName RName Ind}
    (hx : B.InConIF ⟨a, .neg P⟩) : B.InAntIF ⟨a, P⟩ :=
  let ⟨_, hk, hst⟩ := B.fire_conIF 1 (.inl rfl) hx; ⟨_, stepPhase1_negr hst hk⟩
lemma sat_disl (B : SearchBranch cfg s₀) {a : Ind} {P Q : Concept CName RName Ind}
    (hx : B.InAntIF ⟨a, .dis P Q⟩) : B.InAntIF ⟨a, P⟩ ∨ B.InAntIF ⟨a, Q⟩ :=
  let ⟨_, hk, hst⟩ := B.fire_antIF 2 (.inl rfl) hx
  (stepPhase2_disl hst hk).elim (fun h => .inl ⟨_, h⟩) (fun h => .inr ⟨_, h⟩)
lemma sat_disr (B : SearchBranch cfg s₀) {a : Ind} {P Q : Concept CName RName Ind}
    (hx : B.InConIF ⟨a, .dis P Q⟩) : B.InConIF ⟨a, P⟩ ∧ B.InConIF ⟨a, Q⟩ :=
  let ⟨_, hk, hst⟩ := B.fire_conIF 3 (.inl rfl) hx
  let ⟨h1, h2⟩ := stepPhase3_disr hst hk; ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
lemma sat_conl (B : SearchBranch cfg s₀) {a : Ind} {P Q : Concept CName RName Ind}
    (hx : B.InAntIF ⟨a, .con P Q⟩) : B.InAntIF ⟨a, P⟩ ∧ B.InAntIF ⟨a, Q⟩ :=
  let ⟨_, hk, hst⟩ := B.fire_antIF 4 (.inl rfl) hx
  let ⟨h1, h2⟩ := stepPhase4_conl hst hk; ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
lemma sat_conr (B : SearchBranch cfg s₀) {a : Ind} {P Q : Concept CName RName Ind}
    (hx : B.InConIF ⟨a, .con P Q⟩) : B.InConIF ⟨a, P⟩ ∨ B.InConIF ⟨a, Q⟩ :=
  let ⟨_, hk, hst⟩ := B.fire_conIF 5 (.inl rfl) hx
  (stepPhase5_conr hst hk).elim (fun h => .inl ⟨_, h⟩) (fun h => .inr ⟨_, h⟩)
lemma sat_gcil (B : SearchBranch cfg s₀) {P Q : Concept CName RName Ind} {a : Ind}
    (hgci : B.InAntEF (.gci P Q)) (ha : B.InInd a) : B.InConIF ⟨a, P⟩ ∨ B.InAntIF ⟨a, Q⟩ :=
  let ⟨_, h1, h2, hst⟩ := B.fire_pair 6 hgci ha (B.antEF_mono_of_none rfl)
    (fun hle h => B.seen_mono hle h)
  (stepPhase6_gcil hst h1 h2).elim (fun h => .inl ⟨_, h⟩) (fun h => .inr ⟨_, h⟩)
lemma sat_gcir (B : SearchBranch cfg s₀) {P Q : Concept CName RName Ind}
    (hgci : B.InConEF (.gci P Q)) : ∃ b, B.InInd b ∧ B.InAntIF ⟨b, P⟩ ∧ B.InConIF ⟨b, Q⟩ :=
  let ⟨_, hk, hst⟩ := B.fire_conEF 7 (.inl rfl) hgci
  let ⟨b, hb, hp, hq⟩ := stepPhase7_gcir hst hk; ⟨b, ⟨_, hb⟩, ⟨_, hp⟩, ⟨_, hq⟩⟩
lemma sat_exl (B : SearchBranch cfg s₀) {r : Role RName} {a : Ind} {P : Concept CName RName Ind}
    (hx : B.InAntIF ⟨a, .ex r P⟩) :
    ∃ b, B.InInd b ∧ B.InAntEF (.role r a b) ∧ B.InAntIF ⟨b, P⟩ :=
  let ⟨_, hk, hst⟩ := B.fire_antIF 8 (.inl rfl) hx
  let ⟨b, hb, hr, hp⟩ := stepPhase8_exl hst hk; ⟨b, ⟨_, hb⟩, ⟨_, hr⟩, ⟨_, hp⟩⟩
lemma sat_exr (B : SearchBranch cfg s₀) {r : Role RName} {a b : Ind}
    {P : Concept CName RName Ind} (hx : B.InConIF ⟨a, .ex r P⟩)
    (hr : B.InAntEF (.role r a b)) : B.InConIF ⟨b, P⟩ :=
  let ⟨_, h1, h2, hst⟩ := B.fire_pair 9 hx hr (B.conIF_mono_of_none rfl) (B.antEF_mono_of_none rfl)
  ⟨_, stepPhase9_exr hst h1 h2⟩
lemma sat_alll (B : SearchBranch cfg s₀) {r : Role RName} {a b : Ind}
    {P : Concept CName RName Ind} (hx : B.InAntIF ⟨a, .all r P⟩)
    (hr : B.InAntEF (.role r a b)) : B.InAntIF ⟨b, P⟩ :=
  let ⟨_, h1, h2, hst⟩ := B.fire_pair 10 hx hr (B.antIF_mono_of_none rfl) (B.antEF_mono_of_none rfl)
  ⟨_, stepPhase10_alll hst h1 h2⟩
lemma sat_allr (B : SearchBranch cfg s₀) {r : Role RName} {a : Ind} {P : Concept CName RName Ind}
    (hx : B.InConIF ⟨a, .all r P⟩) :
    ∃ b, B.InInd b ∧ B.InAntEF (.role r a b) ∧ B.InConIF ⟨b, P⟩ :=
  let ⟨_, hk, hst⟩ := B.fire_conIF 11 (.inl rfl) hx
  let ⟨b, hb, hr, hp⟩ := stepPhase11_allr hst hk; ⟨b, ⟨_, hb⟩, ⟨_, hr⟩, ⟨_, hp⟩⟩
lemma sat_ddrl (B : SearchBranch cfg s₀) {rel : RelSym} {roles : List (Role RName)}
    {sch : DDRSchema} (f : Fin sch.varCount → Ind) (hsch : cfg.ddrSchema rel = some sch)
    (hlen : roles.length = sch.roleArity) (hrra : B.InAntEF (.rra rel roles))
    (hf : ∀ i, B.InInd (f i)) (hant : ∀ x ∈ sch.ant, B.InAntEF (x.evalSyntax roles f)) :
    ∃ x ∈ sch.con, B.InAntEF (x.evalSyntax roles f) :=
  let hn (x : DDAtom sch.roleArity sch.varCount) :
      delPhaseAntEF (x.evalSyntax (CName := CName) (RelSym := RelSym) roles f) = none := by
    cases x <;> simp [delPhaseAntEF_def]
  let ⟨kf, hkf⟩ := B.exists_common_seen_fin f hf
  let ⟨ka, hka⟩ := B.exists_common_antEF_list sch.ant (fun x => x.evalSyntax roles f)
    (fun x _ => hn x) hant
  let ⟨_, h1, ⟨h2, h3⟩, hst⟩ := B.fire_pair 12 hrra
    (⟨max kf ka, fun i => B.seen_mono (le_max_left _ _) (hkf i),
      fun x hx => B.antEF_mono_of_none (hn x) (le_max_right _ _) (hka x hx)⟩ : ∃ k,
      (∀ i, f i ∈ (B.node k).seen) ∧ (∀ x ∈ sch.ant, x.evalSyntax roles f ∈ (B.node k).seq.antEF))
    (B.antEF_mono_of_none rfl) (fun hle h => ⟨fun i => B.seen_mono hle (h.1 i),
      fun x hx => B.antEF_mono_of_none (hn x) hle (h.2 x hx)⟩)
  let ⟨x, hx, hm⟩ := stepPhase12_ddrl hst f hsch hlen h1 h2 h3; ⟨x, hx, _, hm⟩
lemma sat_ddrr (B : SearchBranch cfg s₀) {rel : RelSym} {roles : List (Role RName)}
    {sch : DDRSchema} (hsch : cfg.ddrSchema rel = some sch) (hlen : roles.length = sch.roleArity)
    (hrra : B.InConEF (.rra rel roles)) :
    ∃ f : Fin sch.varCount → Ind,
      (∀ i, B.InInd (f i)) ∧ (∀ x ∈ sch.ant, B.InAntEF (x.evalSyntax roles f)) ∧
      (∀ x ∈ sch.con, B.InConEF (x.evalSyntax roles f)) :=
  let ⟨_, hk, hst⟩ := B.fire_conEF 13 (.inl rfl) hrra
  let ⟨f, hf, ha, hc⟩ := stepPhase13_ddrr hst hsch hlen hk
  ⟨f, fun i => ⟨_, hf i⟩, fun x hx => ⟨_, ha x hx⟩, fun x hx => ⟨_, hc x hx⟩⟩
lemma sat_compl (B : SearchBranch cfg s₀) (hcomp : cfg.hasComp = true)
    {r s : RoleExpr RName} {a x : Ind} (hmem : B.InAntEF (.comp r s a x)) :
    ∃ b, B.InInd b ∧ B.InAntEF (mkRoleAtom r a b) ∧ B.InAntEF (mkRoleAtom s b x) :=
  let ⟨_, hk, hst⟩ := B.fire_antEF 14 (.inl rfl) hmem
  let ⟨b, hb, hr, hs⟩ := stepPhase14_compl hcomp hst hk; ⟨b, ⟨_, hb⟩, ⟨_, hr⟩, ⟨_, hs⟩⟩
lemma sat_compr (B : SearchBranch cfg s₀) (hcomp : cfg.hasComp = true)
    {r s : RoleExpr RName} {a x b : Ind} (hmem : B.InConEF (.comp r s a x))
    (hb : B.InInd b) : B.InConEF (mkRoleAtom r a b) ∨ B.InConEF (mkRoleAtom s b x) :=
  let ⟨_, h1, h2, hst⟩ := B.fire_pair 15 hmem hb (B.conEF_mono_of_none rfl)
    (fun hle h => B.seen_mono hle h)
  (stepPhase15_compr hcomp hst h1 h2).elim (fun h => .inl ⟨_, h⟩) (fun h => .inr ⟨_, h⟩)
lemma sat_crial (B : SearchBranch cfg s₀) (hcria : cfg.hasCRIA = true)
    {lhs : RoleExpr RName} {rhs : Role RName} {a b : Ind} (hmem : B.InAntEF (.cria lhs rhs))
    (ha : B.InInd a) (hb : B.InInd b) :
    B.InConEF (mkRoleAtom lhs a b) ∨ B.InAntEF (.role rhs a b) :=
  let ⟨ka, hka⟩ := ha; let ⟨kb, hkb⟩ := hb
  let ⟨_, h1, ⟨h2a, h2b⟩, hst⟩ := B.fire_pair 16 hmem
    (⟨max ka kb, B.seen_mono (le_max_left _ _) hka, B.seen_mono (le_max_right _ _) hkb⟩ :
      ∃ k, a ∈ (B.node k).seen ∧ b ∈ (B.node k).seen)
    (B.antEF_mono_of_none rfl) (fun hle h => ⟨B.seen_mono hle h.1, B.seen_mono hle h.2⟩)
  (stepPhase16_crial hcria hst h1 h2a h2b).elim (fun h => .inl ⟨_, h⟩) (fun h => .inr ⟨_, h⟩)
lemma sat_criar (B : SearchBranch cfg s₀) (hcria : cfg.hasCRIA = true)
    {lhs : RoleExpr RName} {rhs : Role RName} (hmem : B.InConEF (.cria lhs rhs)) :
    ∃ a b, B.InInd a ∧ B.InInd b ∧ B.InAntEF (mkRoleAtom lhs a b) ∧
      B.InConEF (.role rhs a b) :=
  let ⟨_, hk, hst⟩ := B.fire_conEF 17 (.inl rfl) hmem
  let ⟨a, b, ha, hb, hlhs, hrhs⟩ := stepPhase17_criar hcria hst hk
  ⟨a, b, ⟨_, ha⟩, ⟨_, hb⟩, ⟨_, hlhs⟩, ⟨_, hrhs⟩⟩

lemma sat_noml (B : SearchBranch cfg s₀) (hnom : cfg.hasNom = true) {a b : Ind}
    (hx : B.InAntIF ⟨a, .nominal b⟩) : B.InAntEF (.eq a b) :=
  let ⟨_, hk, hst⟩ := B.fire_antIF 18 (.inr rfl) hx; ⟨_, stepPhase18_noml hnom hst hk⟩
lemma sat_nomr (B : SearchBranch cfg s₀) (hnom : cfg.hasNom = true) {a b : Ind}
    (hx : B.InConIF ⟨a, .nominal b⟩) : B.InConEF (.eq a b) :=
  let ⟨_, hk, hst⟩ := B.fire_conIF 19 (.inr rfl) hx; ⟨_, stepPhase19_nomr hnom hst hk⟩
lemma sat_invi (B : SearchBranch cfg s₀) (hinv : cfg.hasInv = true) {r : Role RName} {a b : Ind}
    (hf : B.InAntEF (.role r a b)) : B.InAntEF (.role (.inv r) b a) :=
  let ⟨_, hk, hst⟩ := B.fire_antEF 20 (.inr rfl) hf; ⟨_, stepPhase20_invi hinv hst hk⟩
lemma sat_invii (B : SearchBranch cfg s₀) (hinv : cfg.hasInv = true) {r : Role RName}
    {a b : Ind} (hf : B.InAntEF (.role (.inv r) a b)) : B.InAntEF (.role r b a) :=
  let ⟨_, hk, hst⟩ := B.fire_antEF 21 (.inr rfl) hf; ⟨_, stepPhase21_invii hinv hst hk⟩
lemma sat_inviii (B : SearchBranch cfg s₀) (hinv : cfg.hasInv = true) {r : Role RName}
    {a b : Ind} (hf : B.InConEF (.role r a b)) : B.InConEF (.role (.inv r) b a) :=
  let ⟨_, hk, hst⟩ := B.fire_conEF 22 (.inr rfl) hf; ⟨_, stepPhase22_inviii hinv hst hk⟩
lemma sat_inviv (B : SearchBranch cfg s₀) (hinv : cfg.hasInv = true) {r : Role RName}
    {a b : Ind} (hf : B.InConEF (.role (.inv r) a b)) : B.InConEF (.role r b a) :=
  let ⟨_, hk, hst⟩ := B.fire_conEF 23 (.inr rfl) hf; ⟨_, stepPhase23_inviv hinv hst hk⟩

lemma sat_qAtMostL (B : SearchBranch cfg s₀) (hqual : cfg.hasQualNum = true) {a : Ind} {m : ℕ}
    {r : Role RName} {P : Concept CName RName Ind} {bs : Fin (m + 1) → Ind}
    (hx : B.InAntIF ⟨a, .atMost m r P⟩) (hr : ∀ i, B.InAntEF (.role r a (bs i))) :
    (∃ i, B.InConIF ⟨bs i, P⟩) ∨ (∃ i j, i < j ∧ B.InAntEF (.eq (bs i) (bs j))) :=
  let ⟨_, h1, h2, hst⟩ := B.fire_antIF_roles 24 rfl hx hr
  (stepPhase24_qAtMostL hqual hst h1 h2).elim
    (fun ⟨i, hi⟩ => .inl ⟨i, _, hi⟩) (fun ⟨i, j, hij, he⟩ => .inr ⟨i, j, hij, _, he⟩)
lemma sat_qAtLeastR (B : SearchBranch cfg s₀) (hqual : cfg.hasQualNum = true) {a : Ind} {m : ℕ}
    {r : Role RName} {P : Concept CName RName Ind} {bs : Fin m → Ind}
    (hx : B.InConIF ⟨a, .atLeast m r P⟩) (hr : ∀ i, B.InAntEF (.role r a (bs i))) :
    (∃ i, B.InConIF ⟨bs i, P⟩) ∨ (∃ i j, i < j ∧ B.InAntEF (.eq (bs i) (bs j))) :=
  let ⟨_, h1, h2, hst⟩ := B.fire_conIF_roles 25 rfl hx hr
  (stepPhase25_qAtLeastR hqual hst h1 h2).elim
    (fun ⟨i, hi⟩ => .inl ⟨i, _, hi⟩) (fun ⟨i, j, hij, he⟩ => .inr ⟨i, j, hij, _, he⟩)
lemma sat_qAtMostR (B : SearchBranch cfg s₀) (hqual : cfg.hasQualNum = true) {a : Ind} {m : ℕ}
    {r : Role RName} {P : Concept CName RName Ind} (hx : B.InConIF ⟨a, .atMost m r P⟩) :
    ∃ b : Fin (m + 1) → Ind,
      (∀ i, B.InInd (b i) ∧ B.InAntEF (.role r a (b i)) ∧ B.InAntIF ⟨b i, P⟩) ∧
      (∀ i j, i < j → B.InConEF (.eq (b i) (b j))) :=
  let ⟨_, hk, hst⟩ := B.fire_conIF 26 (.inl (by simp [delPhaseConIF_def, hqual])) hx
  let ⟨b, hb1, hb2⟩ := stepPhase26_qAtMostR hqual hst hk
  ⟨b, fun i => ⟨⟨_, (hb1 i).1⟩, ⟨_, (hb1 i).2.1⟩, ⟨_, (hb1 i).2.2⟩⟩, fun i j h => ⟨_, hb2 i j h⟩⟩
lemma sat_qAtLeastL (B : SearchBranch cfg s₀) (hqual : cfg.hasQualNum = true) {a : Ind} {m : ℕ}
    {r : Role RName} {P : Concept CName RName Ind} (hx : B.InAntIF ⟨a, .atLeast m r P⟩) :
    ∃ b : Fin m → Ind,
      (∀ i, B.InInd (b i) ∧ B.InAntEF (.role r a (b i)) ∧ B.InAntIF ⟨b i, P⟩) ∧
      (∀ i j, i < j → B.InConEF (.eq (b i) (b j))) :=
  let ⟨_, hk, hst⟩ := B.fire_antIF 27 (.inl (by simp [delPhaseAntIF_def, hqual])) hx
  let ⟨b, hb1, hb2⟩ := stepPhase27_qAtLeastL hqual hst hk
  ⟨b, fun i => ⟨⟨_, (hb1 i).1⟩, ⟨_, (hb1 i).2.1⟩, ⟨_, (hb1 i).2.2⟩⟩, fun i j h => ⟨_, hb2 i j h⟩⟩
lemma sat_uAtMostL (B : SearchBranch cfg s₀) (hunqual : cfg.hasUnqualNum = true) {a : Ind}
    {m : ℕ} {r : Role RName} {bs : Fin (m + 1) → Ind}
    (hx : B.InAntIF ⟨a, .atMost m r .top⟩) (hr : ∀ i, B.InAntEF (.role r a (bs i))) :
    ∃ i j, i < j ∧ B.InAntEF (.eq (bs i) (bs j)) :=
  let ⟨_, h1, h2, hst⟩ := B.fire_antIF_roles 28 rfl hx hr
  let ⟨i, j, hij, heq⟩ := stepPhase28_uAtMostL hunqual hst h1 h2; ⟨i, j, hij, _, heq⟩
lemma sat_uAtLeastR (B : SearchBranch cfg s₀) (hunqual : cfg.hasUnqualNum = true) {a : Ind}
    {m : ℕ} {r : Role RName} {bs : Fin m → Ind}
    (hx : B.InConIF ⟨a, .atLeast m r .top⟩) (hr : ∀ i, B.InAntEF (.role r a (bs i))) :
    ∃ i j, i < j ∧ B.InAntEF (.eq (bs i) (bs j)) :=
  let ⟨_, h1, h2, hst⟩ := B.fire_conIF_roles 29 rfl hx hr
  let ⟨i, j, hij, heq⟩ := stepPhase29_uAtLeastR hunqual hst h1 h2; ⟨i, j, hij, _, heq⟩
lemma sat_uAtMostR (B : SearchBranch cfg s₀) (hunqual : cfg.hasUnqualNum = true)
    (hnoq : cfg.hasQualNum = false) {a : Ind} {m : ℕ} {r : Role RName}
    (hx : B.InConIF ⟨a, .atMost m r .top⟩) :
    ∃ b : Fin (m + 1) → Ind,
      (∀ i, B.InInd (b i) ∧ B.InAntEF (.role r a (b i))) ∧
      (∀ i j, i < j → B.InConEF (.eq (b i) (b j))) :=
  let ⟨_, hk, hst⟩ := B.fire_conIF 30 (.inl (by simp [delPhaseConIF_def, hnoq])) hx
  let ⟨b, hb1, hb2⟩ := stepPhase30_uAtMostR hunqual hnoq hst hk
  ⟨b, fun i => ⟨⟨_, (hb1 i).1⟩, ⟨_, (hb1 i).2⟩⟩, fun i j hij => ⟨_, hb2 i j hij⟩⟩
lemma sat_uAtLeastL (B : SearchBranch cfg s₀) (hunqual : cfg.hasUnqualNum = true)
    (hnoq : cfg.hasQualNum = false) {a : Ind} {m : ℕ} {r : Role RName}
    (hx : B.InAntIF ⟨a, .atLeast m r .top⟩) :
    ∃ b : Fin m → Ind,
      (∀ i, B.InInd (b i) ∧ B.InAntEF (.role r a (b i))) ∧
      (∀ i j, i < j → B.InConEF (.eq (b i) (b j))) :=
  let ⟨_, hk, hst⟩ := B.fire_antIF 31 (.inl (by simp [delPhaseAntIF_def, hnoq])) hx
  let ⟨b, hb1, hb2⟩ := stepPhase31_uAtLeastL hunqual hnoq hst hk
  ⟨b, fun i => ⟨⟨_, (hb1 i).1⟩, ⟨_, (hb1 i).2⟩⟩, fun i j hij => ⟨_, hb2 i j hij⟩⟩

lemma sat_eql (B : SearchBranch cfg s₀) (heq : cfg.hasEq = true) {a : Ind} (ha : B.InInd a) :
    B.InAntEF (.eq a a) :=
  let ⟨_, hk, hst⟩ := B.fire_seen 32 ha; ⟨_, stepPhase32_eql heq hst hk⟩
lemma sat_eqeucl (B : SearchBranch cfg s₀) (heq : cfg.hasEq = true) {a b d : Ind}
    (hab : B.InAntEF (.eq a b)) (had : B.InAntEF (.eq a d)) : B.InAntEF (.eq b d) :=
  let ⟨_, h1, h2, hst⟩ := B.fire_pair 33 hab had (B.antEF_mono_of_none rfl)
    (B.antEF_mono_of_none rfl)
  ⟨_, stepPhase33_eqeucl heq hst h1 h2⟩
lemma sat_eqrepli (B : SearchBranch cfg s₀) (heq : cfg.hasEq = true) {a b : Ind} {C : CName}
    (hab : B.InAntEF (.eq a b)) (ha : B.InAntIF ⟨a, .atom C⟩) : B.InAntIF ⟨b, .atom C⟩ :=
  let ⟨_, h1, h2, hst⟩ := B.fire_pair 34 hab ha (B.antEF_mono_of_none rfl)
    (B.antIF_mono_of_none rfl)
  ⟨_, stepPhase34_eqrepli heq hst h1 h2⟩
lemma sat_eqreplii (B : SearchBranch cfg s₀) (heq : cfg.hasEq = true) {a b : Ind}
    {F F' : ExtFormula CName RName Ind RelSym} (hab : B.InAntEF (.eq a b)) (hF : B.InAntEF F)
    (hrep : ReplaceAtomicEF a b F F') : B.InAntEF F' :=
  have hdel : delPhaseAntEF F = none := by cases hrep <;> rfl
  let ⟨_, h1, h2, hst⟩ := B.fire_pair 35 hab hF (B.antEF_mono_of_none rfl)
    (B.antEF_mono_of_none hdel)
  ⟨_, stepPhase35_eqreplii heq hst h1 h2 hrep⟩

lemma sat_nomlii (B : SearchBranch cfg s₀) (hnom : cfg.hasNom = true) {b : Ind}
    (hb : B.InInd b) : B.InAntIF ⟨b, .nominal b⟩ :=
  let ⟨_, hk, hst⟩ := B.fire_seen 36 hb; ⟨_, stepPhase36_nomlii hnom hst hk⟩
lemma sat_ineql (B : SearchBranch cfg s₀) (hineq : cfg.hasIneq = true) {a b : Ind}
    (hf : B.InAntEF (.ineq a b)) : B.InConEF (.eq a b) :=
  let ⟨_, hk, hst⟩ := B.fire_antEF 37 (.inl rfl) hf; ⟨_, stepPhase37_ineql hineq hst hk⟩
lemma sat_ineqr (B : SearchBranch cfg s₀) (hineq : cfg.hasIneq = true) {a b : Ind}
    (hf : B.InConEF (.ineq a b)) : B.InAntEF (.eq a b) :=
  let ⟨_, hk, hst⟩ := B.fire_conEF 38 (.inl rfl) hf; ⟨_, stepPhase38_ineqr hineq hst hk⟩
lemma sat_rnegl (B : SearchBranch cfg s₀) (hneg : cfg.hasNegRole = true) {r : Role RName}
    {a b : Ind} (hf : B.InAntEF (.negRole r a b)) : B.InConEF (.role r a b) :=
  let ⟨_, hk, hst⟩ := B.fire_antEF 39 (.inl rfl) hf; ⟨_, stepPhase39_rnegl hneg hst hk⟩
lemma sat_rnegr (B : SearchBranch cfg s₀) (hneg : cfg.hasNegRole = true) {r : Role RName}
    {a b : Ind} (hf : B.InConEF (.negRole r a b)) : B.InAntEF (.role r a b) :=
  let ⟨_, hk, hst⟩ := B.fire_conEF 40 (.inl rfl) hf; ⟨_, stepPhase40_rnegr hneg hst hk⟩
lemma sat_univl (B : SearchBranch cfg s₀) (huniv : cfg.hasUniv = true) {a b : Ind}
    (ha : B.InInd a) (hb : B.InInd b) : B.InAntEF (.role .univ a b) :=
  let ⟨_, h1, h2, hst⟩ := B.fire_pair 41 ha hb (fun hle h => B.seen_mono hle h)
    (fun hle h => B.seen_mono hle h)
  ⟨_, stepPhase41_univl huniv hst h1 h2⟩
lemma sat_selfl (B : SearchBranch cfg s₀) (hself : cfg.hasSelf = true) {r : Role RName}
    {a : Ind} (hx : B.InAntIF ⟨a, .self r⟩) : B.InAntEF (.role r a a) :=
  let ⟨_, hk, hst⟩ := B.fire_antIF 42 (.inl rfl) hx; ⟨_, stepPhase42_selfl hself hst hk⟩
lemma sat_selfr (B : SearchBranch cfg s₀) (hself : cfg.hasSelf = true) {r : Role RName}
    {a : Ind} (hx : B.InConIF ⟨a, .self r⟩) : B.InConEF (.role r a a) :=
  let ⟨_, hk, hst⟩ := B.fire_conIF 43 (.inl rfl) hx; ⟨_, stepPhase43_selfr hself hst hk⟩
lemma sat_botr (B : SearchBranch cfg s₀) {a : Ind} (ha : B.InInd a) : B.InConIF ⟨a, .bot⟩ :=
  let ⟨_, hk, hst⟩ := B.fire_seen 44 ha; ⟨_, stepPhase44_botr hst hk⟩
lemma sat_topl (B : SearchBranch cfg s₀) {a : Ind} (ha : B.InInd a) : B.InAntIF ⟨a, .top⟩ :=
  let ⟨_, hk, hst⟩ := B.fire_seen 45 ha; ⟨_, stepPhase45_topl hst hk⟩

end SearchBranch

end SearchBranchSaturation

end

end Papers.arxiv_2206_09020
