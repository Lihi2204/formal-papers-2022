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

public import Papers.arxiv_2203_09361.HornALCHOIQ
public import Papers.arxiv_2203_09361.HornALCHOIQAPI
public import Papers.arxiv_2203_09361.Planning

/-!
# Horn-SROIQ TBoxes, Regularity, Simplicity, and eKAB Planning

This module formalizes normal-form Horn-$\mathcal{SROIQ}$ TBoxes (Section 5 of Borgwardt et al.,
`arXiv:2203.09361`), which extend normal-form Horn-$\mathcal{ALCHOIQ}$ with regular complex role
inclusions `r₁ ∘ r₂ ⊑ s` subject to the standard $\mathcal{SROIQ}$ regularity and simple-role
restrictions, together with the 1-step Horn-$\mathcal{SROIQ}$ eKAB planning problem
`oneStepHornSROIQPlan` and the finite-automaton RBox representation `RoleNFA`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Normal-Form Horn-SROIQ Syntax and FO Semantics -/

/-- First-order translation of a complex role inclusion `r₁ ∘ r₂ ⊑ s`:
`∀ x, y, z. r₁(x, y) ∧ r₂(y, z) → s(x, z)`. -/
@[expose]
def roleChainFO (r₁ r₂ s : ℕ) : FOFormula :=
  .all 0 (.all 1 (.all 2 (.imp
    (.and (.atom ⟨rolePred r₁, [.var 0, .var 1]⟩)
      (.atom ⟨rolePred r₂, [.var 1, .var 2]⟩))
    (.atom ⟨rolePred s, [.var 0, .var 2]⟩))))

/-- A normal-form Horn-$\mathcal{SROIQ}$ TBox extends a normal-form Horn-$\mathcal{ALCHOIQ}$ TBox
with complex role inclusion axioms `(r₁, r₂, s)` denoting `r₁ ∘ r₂ ⊑ s`. -/
structure HornSROIQTBox where
  /-- Underlying normal-form Horn-$\mathcal{ALCHOIQ}$ TBox. -/
  base : HornALCHOIQTBox
  /-- Complex role inclusions `(r₁, r₂, s)` denoting `r₁ ∘ r₂ ⊑ s`. -/
  roleChains : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr

/-- First-order `TBox` corresponding to a `HornSROIQTBox`. -/
@[expose]
def HornSROIQTBox.toTBox (T : HornSROIQTBox) : TBox :=
  T.base.toTBox ++ T.roleChains.map fun c => roleChainFO c.1 c.2.1 c.2.2

/-- Non-simple roles of a `HornSROIQTBox`: the closure of all right-hand sides of complex role
inclusions under inverses and simple role inclusions. -/
inductive HornSROIQTBox.IsNonSimple (T : HornSROIQTBox) : ℕ → Prop
  | chain {r₁ r₂ s : ℕ} : (r₁, r₂, s) ∈ T.roleChains → T.IsNonSimple s
  | inv {r : ℕ} : T.IsNonSimple r → T.IsNonSimple (invRole r)
  | sub {r s : ℕ} : T.IsNonSimple r → HornALCHOIQAxiom.roleSub r s ∈ T.base.axioms →
      T.IsNonSimple s

/-- Standard $\mathcal{SROIQ}$ regularity condition on the role hierarchy and complex role
inclusions: there exist a role rank `rank : ℕ → ℕ` (invariant under `invRole`) and a direction
assignment `dir : ℕ → Bool` (flipped by `invRole`) such that:
1. every simple role inclusion `r ⊑ s` has `rank r ≤ rank s`, with `rank r = rank s` only when
   `r = s` or `r = invRole s`;
2. every complex role inclusion `r₁ ∘ r₂ ⊑ s` is either strictly rank-increasing
   (`rank r₁ < rank s ∧ rank r₂ < rank s`), transitive (`r₁ = s ∧ r₂ = s`), or one-sided regular
   according to `dir s` (only for non-symmetric `s`). -/
@[expose]
def HornSROIQTBox.IsRegular (T : HornSROIQTBox) : Prop :=
  ∃ (rank : ℕ → ℕ) (dir : ℕ → Bool), (∀ r, rank (invRole r) = rank r) ∧
    (∀ r, dir (invRole r) = !dir r) ∧
    (∀ r s, HornALCHOIQAxiom.roleSub r s ∈ T.base.axioms →
      rank r ≤ rank s ∧ (rank r = rank s → r = s ∨ r = invRole s)) ∧
    (∀ r₁ r₂ s, (r₁, r₂, s) ∈ T.roleChains →
      (rank r₁ < rank s ∧ rank r₂ < rank s) ∨
      (r₁ = s ∧ r₂ = s) ∨
      (HornALCHOIQAxiom.roleSub (invRole s) s ∉ T.base.axioms ∧
       HornALCHOIQAxiom.roleSub s (invRole s) ∉ T.base.axioms ∧
       ((dir s = true ∧ r₁ = s ∧ rank r₂ < rank s) ∨
        (dir s = false ∧ rank r₁ < rank s ∧ r₂ = s))))

/-- Well-formedness of a `HornSROIQTBox`: well-formed base Horn-$\mathcal{ALCHOIQ}$ TBox, all
roles in `roleChains` belong to `base.roles`, regularity holds, and only simple roles appear in
functionality axioms `C ⊑ ≤ 1 r. D`. -/
@[expose]
def HornSROIQTBox.WellFormed (T : HornSROIQTBox) : Prop :=
  T.base.WellFormed ∧
  (∀ c ∈ T.roleChains, c.1 ∈ T.base.roles ∧ c.2.1 ∈ T.base.roles ∧ c.2.2 ∈ T.base.roles) ∧
  T.IsRegular ∧
  (∀ c r d, HornALCHOIQAxiom.func c r d ∈ T.base.axioms → ¬ T.IsNonSimple r)

/-- Class of eKAB domain descriptions whose TBox is a well-formed Horn-$\mathcal{SROIQ}$ TBox. -/
@[expose]
def HornSROIQDomains : Set EKABDomain :=
  { Δ | ∃ T : HornSROIQTBox, T.WellFormed ∧ Δ.tbox = T.toTBox }

/-- **1-Step Horn-$\mathcal{SROIQ}$ Planning Problem** (`no-compilation.tex:25`):
well-formed eKAB tasks over Horn-$\mathcal{SROIQ}$ domains admitting a plan of length at most 1. -/
@[expose]
def oneStepHornSROIQPlan : Set EKABTask :=
  { task | task.WellFormed ∧ task.domain ∈ HornSROIQDomains ∧
    ∃ π, task.IsPlan π ∧ π.length ≤ 1 }

/-! ### First-Order Semantics of Complex Role Inclusions -/

theorem roleChainFO_evalOW_iff {Δ : Type*} (I : Interpretation Δ) (r₁ r₂ s : ℕ) (ν : ℕ → Δ) :
    (roleChainFO r₁ r₂ s).evalOW I ν ↔
      ∀ x y z : Δ, I.interp (rolePred r₁) [x, y] → I.interp (rolePred r₂) [y, z] →
        I.interp (rolePred s) [x, z] := by
  simp only [roleChainFO, FOFormula.evalOW_eq3,
    FOFormula.evalOW_eq5, FOFormula.evalOW_eq6, FOFormula.evalOW_eq7,
    FOFormula.evalOW_eq9, FOFormula.imp_def, Term.evalOW_eq1, List.map_cons,
    List.map_nil, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
  constructor
  · intro h x y z h1 h2
    rcases h x y z with hn | hs
    · exact absurd ⟨h1, h2⟩ hn
    · exact hs
  · intro h x y z
    by_cases h12 : I.interp (rolePred r₁) [x, y] ∧ I.interp (rolePred r₂) [y, z]
    · exact Or.inr (h x y z h12.1 h12.2)
    · exact Or.inl h12

theorem HornSROIQTBox.satisfiesTBox_iff {Δ : Type*} (I : Interpretation Δ) (T : HornSROIQTBox) :
    I.satisfiesTBox T.toTBox ↔
      I.satisfiesTBox T.base.toTBox ∧
      ∀ c ∈ T.roleChains, ∀ x y z : Δ,
        I.interp (rolePred c.1) [x, y] → I.interp (rolePred c.2.1) [y, z] →
        I.interp (rolePred c.2.2) [x, z] := by
  dsimp only [Interpretation.satisfiesTBox_def, HornSROIQTBox.toTBox]
  simp only [List.mem_append, List.mem_map]
  constructor
  · intro h
    refine ⟨fun φ hφ => h φ (Or.inl hφ), fun c hc => ?_⟩
    have hch := h (roleChainFO c.1 c.2.1 c.2.2) (Or.inr ⟨c, hc, rfl⟩)
    intro x y z h1 h2
    exact (roleChainFO_evalOW_iff I c.1 c.2.1 c.2.2 (fun _ => x)).mp (hch (fun _ => x)) x y z h1 h2
  · rintro ⟨hbase, hchains⟩ φ (hφ | ⟨c, hc, rfl⟩)
    · exact hbase φ hφ
    · intro ν
      exact (roleChainFO_evalOW_iff I c.1 c.2.1 c.2.2 ν).mpr (hchains c hc)

/-- A strictly acyclic `HornSROIQTBox` (where `rank` strictly increases on every `roleSub` and
every `roleChain`, and there are no `func` axioms) is automatically well-formed. -/
theorem HornSROIQTBox.wellFormed_of_acyclic (T : HornSROIQTBox)
    (hbase : T.base.WellFormed)
    (hchains : ∀ c ∈ T.roleChains, c.1 ∈ T.base.roles ∧ c.2.1 ∈ T.base.roles ∧ c.2.2 ∈ T.base.roles)
    (hnoFunc : ∀ c r d, HornALCHOIQAxiom.func c r d ∉ T.base.axioms)
    (rank : ℕ → ℕ)
    (hinv : ∀ r, rank (invRole r) = rank r)
    (hsub : ∀ r s, HornALCHOIQAxiom.roleSub r s ∈ T.base.axioms →
      rank r < rank s ∨ r = s ∨ r = invRole s)
    (hchain : ∀ r₁ r₂ s, (r₁, r₂, s) ∈ T.roleChains → rank r₁ < rank s ∧ rank r₂ < rank s) :
    T.WellFormed := by
  refine ⟨hbase, hchains, ?_, fun c r d hmem => absurd hmem (hnoFunc c r d)⟩
  refine ⟨rank, fun r => r % 2 == 0, hinv, fun r => ?_, fun r s hrs => ?_,
    fun r₁ r₂ s hmem => Or.inl (hchain r₁ r₂ s hmem)⟩
  · dsimp only [invRole_def]
    split_ifs with h
    · have : (r + 1) % 2 ≠ 0 := by omega
      simp [h, this]
    · have h1 : r % 2 = 1 := by omega
      have h2 : (r - 1) % 2 = 0 := by omega
      simp [h, h2]
  · rcases hsub r s hrs with hlt | rfl | rfl
    · exact ⟨le_of_lt hlt, fun heq => by omega⟩
    · exact ⟨le_rfl, fun _ => Or.inl rfl⟩
    · exact ⟨by rw [hinv], fun _ => Or.inr rfl⟩

/-! ### Role Path Semantics and Regular Role NFAs -/

/-- A role-labeled walk in an interpretation `I` from `x` to `y` labeled by a word `w` of roles. -/
inductive RoleWalk {Δ : Type*} (I : Interpretation Δ) : Δ → List ℕ → Δ → Prop
  | nil (x : Δ) : RoleWalk I x [] x
  | cons {x y z : Δ} {r : ℕ} {w : List ℕ} :
      I.interp (rolePred r) [x, y] → RoleWalk I y w z → RoleWalk I x (r :: w) z

theorem RoleWalk.append {Δ : Type*} {I : Interpretation Δ} {x y z : Δ} {w₁ w₂ : List ℕ}
    (h₁ : RoleWalk I x w₁ y) (h₂ : RoleWalk I y w₂ z) : RoleWalk I x (w₁ ++ w₂) z := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact RoleWalk.cons hr (ih h₂)

/-- Inverse of a role word: reverses the word and applies `invRole` to every role. -/
@[expose]
def invWord (w : List ℕ) : List ℕ :=
  (w.map invRole).reverse

theorem invWord_invWord (w : List ℕ) : invWord (invWord w) = w := by
  unfold invWord
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have hcomp : invRole ∘ invRole = id := funext invRole_invRole
  simp [hcomp]

theorem RoleWalk.inv {Δ : Type*} {I : Interpretation Δ}
    (hinv : ∀ r x y, I.interp (rolePred r) [x, y] → I.interp (rolePred (invRole r)) [y, x])
    {x y : Δ} {w : List ℕ} (hw : RoleWalk I x w y) : RoleWalk I y (invWord w) x := by
  induction hw with
  | nil => exact RoleWalk.nil _
  | cons hr _ ih =>
    simp only [invWord, List.map_cons, List.reverse_cons]
    exact ih.append (RoleWalk.cons (hinv _ _ _ hr) (RoleWalk.nil _))

/-- A Thompson-style NFA recognizing role-implication words for a role, with fixed initial state
`0` and accepting state `1`. -/
structure RoleNFA where
  /-- Number of states (`≥ 2`; states `0` and `1` are initial and accepting). -/
  numStates : ℕ
  /-- Transitions `(src, label?, dst)` where `none` is an `ε`-transition and `some r` reads `r`. -/
  edges : List (ℕ × Option ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Multi-step transition relation of a `RoleNFA`. -/
inductive RoleNFA.Steps (edges : List (ℕ × Option ℕ × ℕ)) : ℕ → List ℕ → ℕ → Prop
  | refl (q : ℕ) : RoleNFA.Steps edges q [] q
  | eps {q₁ q₂ q₃ : ℕ} {w : List ℕ} :
      (q₁, none, q₂) ∈ edges → RoleNFA.Steps edges q₂ w q₃ → RoleNFA.Steps edges q₁ w q₃
  | role {q₁ q₂ q₃ r : ℕ} {w : List ℕ} :
      (q₁, some r, q₂) ∈ edges → RoleNFA.Steps edges q₂ w q₃ →
      RoleNFA.Steps edges q₁ (r :: w) q₃

theorem RoleNFA.Steps.trans {edges : List (ℕ × Option ℕ × ℕ)} {q₁ q₂ q₃ : ℕ} {w₁ w₂ : List ℕ}
    (h₁ : RoleNFA.Steps edges q₁ w₁ q₂) (h₂ : RoleNFA.Steps edges q₂ w₂ q₃) :
    RoleNFA.Steps edges q₁ (w₁ ++ w₂) q₃ := by
  induction h₁ with
  | refl => exact h₂
  | eps he _ ih => exact RoleNFA.Steps.eps he (ih h₂)
  | role hr _ ih => exact RoleNFA.Steps.role hr (ih h₂)

theorem RoleNFA.Steps.mono {e₁ e₂ : List (ℕ × Option ℕ × ℕ)} (hsub : ∀ x ∈ e₁, x ∈ e₂)
    {q₁ q₂ : ℕ} {w : List ℕ} (h : RoleNFA.Steps e₁ q₁ w q₂) :
    RoleNFA.Steps e₂ q₁ w q₂ := by
  induction h with
  | refl => exact RoleNFA.Steps.refl _
  | eps he _ ih => exact RoleNFA.Steps.eps (hsub _ he) ih
  | role hr _ ih => exact RoleNFA.Steps.role (hsub _ hr) ih

/-- Acceptance of a role word `w` by a `RoleNFA` (from state `0` to state `1`). -/
@[expose]
def RoleNFA.Accepts (A : RoleNFA) (w : List ℕ) : Prop :=
  RoleNFA.Steps A.edges 0 w 1

/-- Well-formedness of a `RoleNFA`: at least 2 states and all edge endpoints in bounds. -/
@[expose]
def RoleNFA.WellFormed (A : RoleNFA) : Prop :=
  2 ≤ A.numStates ∧ ∀ e ∈ A.edges, e.1 < A.numStates ∧ e.2.2 < A.numStates

/-- Shift all state indices in an edge list by `off`. -/
@[expose]
def shiftEdges (off : ℕ) (edges : List (ℕ × Option ℕ × ℕ)) : List (ℕ × Option ℕ × ℕ) :=
  edges.map fun e => (e.1 + off, e.2.1, e.2.2 + off)

theorem steps_shiftEdges {off : ℕ} {edges : List (ℕ × Option ℕ × ℕ)} {q₁ q₂ : ℕ} {w : List ℕ}
    (h : RoleNFA.Steps edges q₁ w q₂) :
    RoleNFA.Steps (shiftEdges off edges) (q₁ + off) w (q₂ + off) := by
  induction h with
  | refl => exact RoleNFA.Steps.refl _
  | eps he _ ih =>
    exact RoleNFA.Steps.eps (List.mem_map.mpr ⟨(_, none, _), he, rfl⟩) ih
  | role hr _ ih =>
    exact RoleNFA.Steps.role (List.mem_map.mpr ⟨(_, some _, _), hr, rfl⟩) ih

/-- Glue a sub-NFA `sub` into an accumulator `acc` between outer states `src` and `dst`. -/
@[expose]
def RoleNFA.glue (acc sub : RoleNFA) (src dst : ℕ) : RoleNFA :=
  let off := acc.numStates
  ⟨off + sub.numStates,
   acc.edges ++ [(src, none, off), (off + 1, none, dst)] ++ shiftEdges off sub.edges⟩

/-- Glue the sequential composition `sub₁ ; sub₂` into `acc` between `src` and `dst`. -/
@[expose]
def RoleNFA.glueSeq (acc sub₁ sub₂ : RoleNFA) (src dst : ℕ) : RoleNFA :=
  let o₁ := acc.numStates
  let o₂ := o₁ + sub₁.numStates
  ⟨o₂ + sub₂.numStates, acc.edges ++ [(src, none, o₁), (o₁ + 1, none, o₂), (o₂ + 1, none, dst)] ++
     shiftEdges o₁ sub₁.edges ++ shiftEdges o₂ sub₂.edges⟩

theorem RoleNFA.glue_wellFormed {acc sub : RoleNFA} {src dst : ℕ}
    (hacc : acc.WellFormed) (hsub : sub.WellFormed)
    (hsrc : src < acc.numStates) (hdst : dst < acc.numStates) :
    (acc.glue sub src dst).WellFormed := by
  have h1 := hacc.1; have h2 := hsub.1
  refine ⟨by dsimp [RoleNFA.glue]; omega, fun e he => ?_⟩
  simp only [RoleNFA.glue, shiftEdges, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at he
  dsimp only [RoleNFA.glue]
  rcases he with (he | (rfl | rfl)) | ⟨e', he', rfl⟩
  · have := hacc.2 e he; omega
  · dsimp; omega
  · dsimp; omega
  · have := hsub.2 e' he'; dsimp; omega

theorem RoleNFA.glueSeq_wellFormed {acc sub₁ sub₂ : RoleNFA} {src dst : ℕ}
    (hacc : acc.WellFormed) (h₁ : sub₁.WellFormed) (h₂ : sub₂.WellFormed)
    (hsrc : src < acc.numStates) (hdst : dst < acc.numStates) :
    (acc.glueSeq sub₁ sub₂ src dst).WellFormed := by
  have ha := hacc.1; have hb := h₁.1; have hc := h₂.1
  refine ⟨by dsimp [RoleNFA.glueSeq]; omega, fun e he => ?_⟩
  simp only [RoleNFA.glueSeq, shiftEdges, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at he
  dsimp only [RoleNFA.glueSeq]
  rcases he with ((he | (rfl | rfl | rfl)) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩
  · have := hacc.2 e he; omega
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · have := h₁.2 e' he'; dsimp; omega
  · have := h₂.2 e' he'; dsimp; omega

/-- RBox-closure of a role relation under all role walks accepted by an NFA family `nfa`. -/
@[expose]
def rboxClosure {Δ : Type*} (I : Interpretation Δ) (nfa : ℕ → RoleNFA) : Interpretation Δ where
  const := I.const
  interp := fun p args =>
    if p.arity = 2 then
      match args with
      | [x, y] => ∃ w, (nfa p.id).Accepts w ∧ RoleWalk I x w y
      | _ => I.interp p args
    else I.interp p args

theorem rboxClosure_concept {Δ : Type*} (I : Interpretation Δ) (nfa : ℕ → RoleNFA)
    (c : ℕ) (x : Δ) :
    (rboxClosure I nfa).interp (conceptPred c) [x] ↔ I.interp (conceptPred c) [x] :=
  (by simp [rboxClosure, conceptPred_def] :
    (rboxClosure I nfa).interp (conceptPred c) [x] ↔ I.interp (conceptPred c) [x])

theorem rboxClosure_role {Δ : Type*} (I : Interpretation Δ) (nfa : ℕ → RoleNFA)
    (r : ℕ) (x y : Δ) :
    (rboxClosure I nfa).interp (rolePred r) [x, y] ↔
      ∃ w, (nfa r).Accepts w ∧ RoleWalk I x w y :=
  (by simp [rboxClosure, rolePred_def] :
    (rboxClosure I nfa).interp (rolePred r) [x, y] ↔
      ∃ w, (nfa r).Accepts w ∧ RoleWalk I x w y)

theorem HornSROIQDomains_def :
    HornSROIQDomains = (
  { Δ | ∃ T : HornSROIQTBox, T.WellFormed ∧ Δ.tbox = T.toTBox }
) := rfl

theorem HornSROIQTBox.toTBox_def (T : HornSROIQTBox) :
    HornSROIQTBox.toTBox T = (
  T.base.toTBox ++ T.roleChains.map fun c => roleChainFO c.1 c.2.1 c.2.2
  ) := rfl

theorem RoleNFA.Accepts_def (A : RoleNFA) (w : List ℕ) :
    RoleNFA.Accepts A w = RoleNFA.Steps A.edges 0 w 1 := rfl

theorem RoleNFA.glue_def (acc sub : RoleNFA) (src dst : ℕ) :
    RoleNFA.glue acc sub src dst = (
  let off := acc.numStates
  ⟨off + sub.numStates,
   acc.edges ++ [(src, none, off), (off + 1, none, dst)] ++ shiftEdges off sub.edges⟩
) := rfl

theorem RoleNFA.glueSeq_def (acc sub₁ sub₂ : RoleNFA) (src dst : ℕ) :
    RoleNFA.glueSeq acc sub₁ sub₂ src dst = (
  let o₁ := acc.numStates
  let o₂ := o₁ + sub₁.numStates
  ⟨o₂ + sub₂.numStates, acc.edges ++ [(src, none, o₁), (o₁ + 1, none, o₂), (o₂ + 1, none, dst)] ++
     shiftEdges o₁ sub₁.edges ++ shiftEdges o₂ sub₂.edges⟩
) := rfl

theorem invWord_def (w : List ℕ) : invWord w = (w.map invRole).reverse := rfl

theorem oneStepHornSROIQPlan_def :
    oneStepHornSROIQPlan = (
  { task | task.WellFormed ∧ task.domain ∈ HornSROIQDomains ∧
    ∃ π, task.IsPlan π ∧ π.length ≤ 1 }
) := rfl

theorem roleChainFO_def (r₁ r₂ s : ℕ) :
    roleChainFO r₁ r₂ s = (
  .all 0 (.all 1 (.all 2 (.imp
    (.and (.atom ⟨rolePred r₁, [.var 0, .var 1]⟩)
      (.atom ⟨rolePred r₂, [.var 1, .var 2]⟩))
    (.atom ⟨rolePred s, [.var 0, .var 2]⟩))))
) := rfl

theorem shiftEdges_def (off : ℕ) (edges : List (ℕ × Option ℕ × ℕ)) :
    shiftEdges off edges = (
  edges.map fun e => (e.1 + off, e.2.1, e.2.2 + off)
) := rfl

end Papers.arxiv_2203_09361
