module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Completeness of Tableau
   Calculi for Two-Dimensional Hybrid Logics", arXiv:2210.09630,
   https://arxiv.org/abs/2210.09630, DOI: https://doi.org/10.1093/logcom/exae018. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09630.Tableau

/-!
# Two-Dimensional Hybrid Product Logic: HPL Non-Termination

This module formalizes the HPL non-termination half of Subsection 7.1 of Nishimura's paper on
two-dimensional hybrid product logic (see `Papers.«arxiv-2210.09630».HdplTermination` for the
corresponding $\mathbf{HdPL}$ finite-termination results):
- The Figure 5 root formula `HplFormula.infRootFormula` over body `HplFormula.infRootBody`.
- Non-branching infinite spine tableaux (`HplFormula.spineTableau`).
- **Proposition 7.1 & Figure 5**: over infinite nominal types `N₁`, `N₂`, the HPL tableau calculus
  admits an explicit infinite open maximal derivation tableau rooted at `infRootFormula`
  (`HplFormula.exists_infinite_hpl_tableau_infRoot`, `HplFormula.exists_root_hpl_infinite_branch`).

## Main declarations

- `Papers.«arxiv-2210.09630».HplFormula.infRootBody`,
  `Papers.«arxiv-2210.09630».HplFormula.infRootFormula`: Figure 5 witness formula.
- `Papers.«arxiv-2210.09630».HplFormula.spineTableau`,
  `Papers.«arxiv-2210.09630».HplFormula.isMaximalTableau_spineTableau`: non-branching infinite
  spine tableaux and maximality/openness criteria.
- `Papers.«arxiv-2210.09630».HplFormula.exists_infinite_hpl_tableau_infRoot`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_root_hpl_infinite_branch`: HPL non-termination
  (Proposition 7.1, Figure 5).

## Source correspondence

- `main.tex` (Subsection 7.1, lines 1076--1116, Proposition 7.1,
  `\label{figinftableau}`): all declarations correspond directly to the HPL non-termination
  construction of Subsection 7.1.

## Formalization notes

None.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section RootFormula

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Body of the HPL non-termination witness formula:
`◇₁ p ∧ □₁ ◇₂ q ∧ □₂ ◇₁ r`. -/
def infRootBody (p q r : P) : HplFormula P N₁ N₂ :=
  .and (.and (.dia1 (.prop p)) (.box1 (.dia2 (.prop q)))) (.box2 (.dia1 (.prop r)))

/-- Definitional expansion of `HplFormula.infRootBody`. -/
lemma infRootBody_def (p q r : P) :
    (infRootBody p q r : HplFormula P N₁ N₂) =
      .and (.and (.dia1 (.prop p)) (.box1 (.dia2 (.prop q)))) (.box2 (.dia1 (.prop r))) := rfl

/-- `infRootBody p q r` contains no first-dimension nominals. -/
@[simp, grind =]
theorem noms1_infRootBody (p q r : P) :
    (infRootBody p q r : HplFormula P N₁ N₂).noms1 = ∅ := by
  simp [infRootBody_def]

/-- `infRootBody p q r` contains no second-dimension nominals. -/
@[simp, grind =]
theorem noms2_infRootBody (p q r : P) :
    (infRootBody p q r : HplFormula P N₁ N₂).noms2 = ∅ := by
  simp [infRootBody_def]

/-- Root witness formula `@_i₀ @_a₀ (◇₁ p ∧ □₁ ◇₂ q ∧ □₂ ◇₁ r)` exhibiting non-termination in HPL
and termination in $\mathbf{HdPL}$. -/
def infRootFormula (i₀ : N₁) (a₀ : N₂) (p q r : P) : HplFormula P N₁ N₂ :=
  .at1 i₀ (.at2 a₀ (infRootBody p q r))

/-- Definitional expansion of `HplFormula.infRootFormula`. -/
lemma infRootFormula_def (i₀ : N₁) (a₀ : N₂) (p q r : P) :
    infRootFormula i₀ a₀ p q r = .at1 i₀ (.at2 a₀ (infRootBody p q r)) := rfl

/-- First-dimension nominals occurring in `infRootFormula i₀ a₀ p q r` are `{i₀}`. -/
@[simp, grind =]
theorem noms1_infRootFormula (i₀ : N₁) (a₀ : N₂) (p q r : P) :
    (infRootFormula i₀ a₀ p q r).noms1 = {i₀} := by
  simp [infRootFormula_def]

/-- Second-dimension nominals occurring in `infRootFormula i₀ a₀ p q r` are `{a₀}`. -/
@[simp, grind =]
theorem noms2_infRootFormula (i₀ : N₁) (a₀ : N₂) (p q r : P) :
    (infRootFormula i₀ a₀ p q r).noms2 = {a₀} := by
  simp [infRootFormula_def]

end RootFormula

section InfiniteSpine

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Non-branching infinite prefix tree constructed from `nodes : ℕ → TableauNode P N₁ N₂` along
the all-`false` spine. -/
def spineTableau (nodes : ℕ → TableauNode P N₁ N₂) (p : List Bool) :
    Option (TableauNode P N₁ N₂) :=
  if p.all (!·) then some (nodes p.length) else none

/-- Definitional expansion of `HplFormula.spineTableau`. -/
lemma spineTableau_def (nodes : ℕ → TableauNode P N₁ N₂) (p : List Bool) :
    spineTableau nodes p = if p.all (!·) then some (nodes p.length) else none := rfl

/-- At the root `[]`, `spineTableau nodes` evaluates to `some (nodes 0)`. -/
@[simp]
theorem spineTableau_nil (nodes : ℕ → TableauNode P N₁ N₂) :
    spineTableau nodes [] = some (nodes 0) := rfl

private lemma all_not_prefixList_false (n : ℕ) :
    (prefixList (fun _ ↦ false) n).all (!·) = true := by
  induction n with | zero => simp | succ _ ih => simp [ih]

/-- Along `prefixList (fun _ ↦ false) n`, `spineTableau nodes` evaluates to `some (nodes n)`. -/
@[simp]
theorem spineTableau_prefixList_false (nodes : ℕ → TableauNode P N₁ N₂) (n : ℕ) :
    spineTableau nodes (prefixList (fun _ ↦ false) n) = some (nodes n) := by
  simp [spineTableau_def, all_not_prefixList_false]

/-- A sequence `nodes` rooted at `r` whose nodes are open and transition via `Step c` induces
a maximal derivation tableau `spineTableau nodes` with an infinite open branch along
`fun _ ↦ false`. -/
theorem isMaximalTableau_spineTableau {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    (nodes : ℕ → TableauNode P N₁ N₂) (hroot : nodes 0 = ⟨[⟨r, false⟩], [], []⟩)
    (hstep : ∀ n, ¬ IsClosedEntries (nodes n).entries ∧ Step c (nodes n) [nodes (n + 1)]) :
    IsMaximalTableau c r (spineTableau nodes) ∧
      IsMaximalBranch (spineTableau nodes) (.infinite (fun _ ↦ false)) ∧
      ¬ IsClosedBranch (spineTableau nodes) (.infinite (fun _ ↦ false)) := by
  have hT : IsDerivationTableau c r (spineTableau nodes) := by
    refine ⟨by simp [hroot], ?_, ?_⟩
    · intro p b hp
      simp only [spineTableau_def] at hp ⊢
      cases hall : p.all (!·)
      · simp [List.all_append, hall]
      · simp [hall] at hp
    · intro p nd hp
      simp only [spineTableau_def] at hp
      cases hall : p.all (!·)
      · simp [hall] at hp
      · simp only [hall, ↓reduceIte, Option.some.injEq] at hp
        subst hp
        right
        refine ⟨(hstep p.length).1, Or.inl ⟨nodes (p.length + 1), (hstep p.length).2, ?_, ?_⟩⟩
        · simp [spineTableau_def, List.all_append, hall]
        · simp [spineTableau_def, List.all_append]
  have hmax : IsMaximalTableau c r (spineTableau nodes) := by
    refine ⟨hT, fun p nd hp hF _ _ _ ↦ ?_⟩
    simp only [spineTableau_def] at hp hF
    cases hall : p.all (!·)
    · simp [hall] at hp
    · simp [List.all_append, hall] at hF
  have hbranch : IsMaximalBranch (spineTableau nodes) (.infinite (fun _ ↦ false)) := by
    rw [isMaximalBranch_infinite]; intro n; simp
  refine ⟨hmax, hbranch, fun hclosed ↦ ?_⟩
  let f : ℕ → Bool := fun _ ↦ false
  have hpair : ∀ {φ₁ φ₂ : HplFormula P N₁ N₂},
      φ₁ ∈ BranchFormulas (spineTableau nodes) (.infinite f) →
      φ₂ ∈ BranchFormulas (spineTableau nodes) (.infinite f) →
      ∃ N, TabEntry.hasFormula (nodes N).entries φ₁ ∧
        TabEntry.hasFormula (nodes N).entries φ₂ := by
    intro φ₁ φ₂ h₁ h₂
    obtain ⟨acc₁, he₁⟩ := (mem_branchFormulas_iff _ _ _).mp h₁
    obtain ⟨acc₂, he₂⟩ := (mem_branchFormulas_iff _ _ _).mp h₂
    obtain ⟨m₁, hm₁⟩ := mem_branchSet_prefix_of_infinite hT hbranch.isBranch he₁
    obtain ⟨m₂, hm₂⟩ := mem_branchSet_prefix_of_infinite hT hbranch.isBranch he₂
    obtain ⟨nd₁, hN₁, mem₁⟩ := hm₁ (max m₁ m₂) (le_max_left m₁ m₂)
    obtain ⟨nd₂, hN₂, mem₂⟩ := hm₂ (max m₁ m₂) (le_max_right m₁ m₂)
    have hsp : spineTableau nodes (prefixList f (max m₁ m₂)) = some (nodes (max m₁ m₂)) :=
      spineTableau_prefixList_false nodes (max m₁ m₂)
    rw [hsp] at hN₁ hN₂; cases hN₁; cases hN₂
    exact ⟨max m₁ m₂, TabEntry.hasFormula_iff.mpr ⟨acc₁, mem₁⟩,
      TabEntry.hasFormula_iff.mpr ⟨acc₂, mem₂⟩⟩
  rcases hclosed with ⟨i, a, φ, h₁, h₂⟩ | ⟨i, φ, h₁, h₂⟩ | ⟨a, φ, h₁, h₂⟩
  · obtain ⟨N, hf₁, hf₂⟩ := hpair h₁ h₂; exact (hstep N).1 (Or.inl ⟨i, a, φ, hf₁, hf₂⟩)
  · obtain ⟨N, hf₁, hf₂⟩ := hpair h₁ h₂; exact (hstep N).1 (Or.inr (Or.inl ⟨i, φ, hf₁, hf₂⟩))
  · obtain ⟨N, hf₁, hf₂⟩ := hpair h₁ h₂; exact (hstep N).1 (Or.inr (Or.inr ⟨a, φ, hf₁, hf₂⟩))

end InfiniteSpine

section HplNonTermination

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

private lemma exists_injective_seq_ne {α : Type*} [Infinite α] (x₀ : α) :
    ∃ f : ℕ → α, Function.Injective f ∧ ∀ n, f n ≠ x₀ := by
  classical
  let e := Infinite.natEmbedding α
  by_cases h : ∃ k, e k = x₀
  · rcases h with ⟨k, rfl⟩
    exact ⟨fun n ↦ e (n + k + 1), fun _ _ hmn ↦ by have := e.injective hmn; omega,
      fun _ hne ↦ by have := e.injective hne; omega⟩
  · push Not at h
    exact ⟨e, e.injective, h⟩

private def infPre0 (i₀ : N₁) (a₀ : N₂) (p q r : P) : TableauNode P N₁ N₂ :=
  ⟨[⟨infRootFormula i₀ a₀ p q r, false⟩], [], []⟩

private def infPre1 (i₀ : N₁) (a₀ : N₂) (p q r : P) : TableauNode P N₁ N₂ :=
  appendNew (infPre0 i₀ a₀ p q r)
    [⟨.at1 i₀ (.at2 a₀ (.and (.dia1 (.prop p)) (.box1 (.dia2 (.prop q))))), false⟩,
     ⟨.at1 i₀ (.at2 a₀ (.box2 (.dia1 (.prop r)))), false⟩]

private def infPre2 (i₀ : N₁) (a₀ : N₂) (p q r : P) : TableauNode P N₁ N₂ :=
  appendNew (infPre1 i₀ a₀ p q r)
    [⟨.at1 i₀ (.at2 a₀ (.dia1 (.prop p))), false⟩,
     ⟨.at1 i₀ (.at2 a₀ (.box1 (.dia2 (.prop q)))), false⟩]

private def infPre3 (iSeq : ℕ → N₁) (i₀ : N₁) (a₀ : N₂) (p q r : P) : TableauNode P N₁ N₂ :=
  ⟨(infPre2 i₀ a₀ p q r).entries ++
      [⟨.at1 i₀ (.dia1 (.nom1 (iSeq 0))), true⟩, ⟨.at1 (iSeq 0) (.at2 a₀ (.prop p)), false⟩],
    [.at1 i₀ (.at2 a₀ (.dia1 (.prop p)))], []⟩

private def infLoopStep0 (iSeq : ℕ → N₁) (a₀ : N₂) (q : P) (n : ℕ)
    (nd : TableauNode P N₁ N₂) : TableauNode P N₁ N₂ :=
  appendNew nd [⟨.at1 (iSeq n) (.at2 a₀ (.neg (.neg (.dia2 (.prop q))))), false⟩]

private def infLoopStep1 (iSeq : ℕ → N₁) (a₀ : N₂) (q : P) (n : ℕ)
    (nd : TableauNode P N₁ N₂) : TableauNode P N₁ N₂ :=
  appendNew nd [⟨.at1 (iSeq n) (.at2 a₀ (.dia2 (.prop q))), false⟩]

private def infLoopStep2 (iSeq : ℕ → N₁) (aSeq : ℕ → N₂) (a₀ : N₂) (q : P) (n : ℕ)
    (nd : TableauNode P N₁ N₂) : TableauNode P N₁ N₂ :=
  ⟨nd.entries ++
      [⟨.at2 a₀ (.dia2 (.nom2 (aSeq n))), false⟩,
       ⟨.at1 (iSeq n) (.at2 (aSeq n) (.prop q)), false⟩],
    nd.expandedDia1, .at1 (iSeq n) (.at2 a₀ (.dia2 (.prop q))) :: nd.expandedDia2⟩

private def infLoopStep3 (aSeq : ℕ → N₂) (i₀ : N₁) (r : P) (n : ℕ)
    (nd : TableauNode P N₁ N₂) : TableauNode P N₁ N₂ :=
  appendNew nd [⟨.at1 i₀ (.at2 (aSeq n) (.neg (.neg (.dia1 (.prop r))))), false⟩]

private def infLoopStep4 (aSeq : ℕ → N₂) (i₀ : N₁) (r : P) (n : ℕ)
    (nd : TableauNode P N₁ N₂) : TableauNode P N₁ N₂ :=
  appendNew nd [⟨.at1 i₀ (.at2 (aSeq n) (.dia1 (.prop r))), false⟩]

private def infLoopStep5 (iSeq : ℕ → N₁) (aSeq : ℕ → N₂) (i₀ : N₁) (r : P) (n : ℕ)
    (nd : TableauNode P N₁ N₂) : TableauNode P N₁ N₂ :=
  ⟨nd.entries ++
      [⟨.at1 i₀ (.dia1 (.nom1 (iSeq (n + 1)))), true⟩,
       ⟨.at1 (iSeq (n + 1)) (.at2 (aSeq n) (.prop r)), false⟩],
    .at1 i₀ (.at2 (aSeq n) (.dia1 (.prop r))) :: nd.expandedDia1, nd.expandedDia2⟩

private def infLoopRound (iSeq : ℕ → N₁) (aSeq : ℕ → N₂) (i₀ : N₁) (a₀ : N₂) (q r : P)
    (n : ℕ) (nd : TableauNode P N₁ N₂) : TableauNode P N₁ N₂ :=
  infLoopStep5 iSeq aSeq i₀ r n (infLoopStep4 aSeq i₀ r n (infLoopStep3 aSeq i₀ r n
    (infLoopStep2 iSeq aSeq a₀ q n (infLoopStep1 iSeq a₀ q n (infLoopStep0 iSeq a₀ q n nd)))))

private def infLoopBase (iSeq : ℕ → N₁) (aSeq : ℕ → N₂) (i₀ : N₁) (a₀ : N₂) (p q r : P) :
    ℕ → TableauNode P N₁ N₂
  | 0 => infPre3 iSeq i₀ a₀ p q r
  | n + 1 => infLoopRound iSeq aSeq i₀ a₀ q r n (infLoopBase iSeq aSeq i₀ a₀ p q r n)

private def infHplNodes (iSeq : ℕ → N₁) (aSeq : ℕ → N₂) (i₀ : N₁) (a₀ : N₂) (p q r : P) :
    ℕ → TableauNode P N₁ N₂
  | 0 => infPre0 i₀ a₀ p q r
  | 1 => infPre1 i₀ a₀ p q r
  | 2 => infPre2 i₀ a₀ p q r
  | k + 3 =>
    let n := k / 6
    let b := infLoopBase iSeq aSeq i₀ a₀ p q r n
    match k % 6 with
    | 0 => b
    | 1 => infLoopStep0 iSeq a₀ q n b
    | 2 => infLoopStep1 iSeq a₀ q n (infLoopStep0 iSeq a₀ q n b)
    | 3 => infLoopStep2 iSeq aSeq a₀ q n (infLoopStep1 iSeq a₀ q n (infLoopStep0 iSeq a₀ q n b))
    | 4 => infLoopStep3 aSeq i₀ r n
        (infLoopStep2 iSeq aSeq a₀ q n (infLoopStep1 iSeq a₀ q n (infLoopStep0 iSeq a₀ q n b)))
    | _ => infLoopStep4 aSeq i₀ r n (infLoopStep3 aSeq i₀ r n
        (infLoopStep2 iSeq aSeq a₀ q n (infLoopStep1 iSeq a₀ q n (infLoopStep0 iSeq a₀ q n b))))

private def HplAllowedEntry (iSeq : ℕ → N₁) (aSeq : ℕ → N₂)
    (i₀ : N₁) (a₀ : N₂) (p q r : P) (n : ℕ) (e : TabEntry P N₁ N₂) : Prop :=
  e = ⟨infRootFormula i₀ a₀ p q r, false⟩ ∨
  e = ⟨.at1 i₀ (.at2 a₀ (.and (.dia1 (.prop p)) (.box1 (.dia2 (.prop q))))), false⟩ ∨
  e = ⟨.at1 i₀ (.at2 a₀ (.box2 (.dia1 (.prop r)))), false⟩ ∨
  e = ⟨.at1 i₀ (.at2 a₀ (.dia1 (.prop p))), false⟩ ∨
  e = ⟨.at1 i₀ (.at2 a₀ (.box1 (.dia2 (.prop q)))), false⟩ ∨
  e = ⟨.at1 i₀ (.dia1 (.nom1 (iSeq 0))), true⟩ ∨
  e = ⟨.at1 (iSeq 0) (.at2 a₀ (.prop p)), false⟩ ∨
  (∃ m < n,
    e = ⟨.at1 (iSeq m) (.at2 a₀ (.neg (.neg (.dia2 (.prop q))))), false⟩ ∨
    e = ⟨.at1 (iSeq m) (.at2 a₀ (.dia2 (.prop q))), false⟩ ∨
    e = ⟨.at2 a₀ (.dia2 (.nom2 (aSeq m))), false⟩ ∨
    e = ⟨.at1 (iSeq m) (.at2 (aSeq m) (.prop q)), false⟩ ∨
    e = ⟨.at1 i₀ (.at2 (aSeq m) (.neg (.neg (.dia1 (.prop r))))), false⟩ ∨
    e = ⟨.at1 i₀ (.at2 (aSeq m) (.dia1 (.prop r))), false⟩ ∨
    e = ⟨.at1 i₀ (.dia1 (.nom1 (iSeq (m + 1)))), true⟩ ∨
    e = ⟨.at1 (iSeq (m + 1)) (.at2 (aSeq m) (.prop r)), false⟩)

private lemma hplAllowedEntry_mono {iSeq : ℕ → N₁} {aSeq : ℕ → N₂}
    {i₀ : N₁} {a₀ : N₂} {p q r : P} {m n : ℕ} (hmn : m ≤ n) {e : TabEntry P N₁ N₂}
    (he : HplAllowedEntry iSeq aSeq i₀ a₀ p q r m e) :
    HplAllowedEntry iSeq aSeq i₀ a₀ p q r n e := by
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨k, hk, h⟩ <;>
    first
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨k, Nat.lt_of_lt_of_le hk hmn, h⟩))))))
    | tauto

private lemma hplAllowedEntry_noms1 {iSeq : ℕ → N₁} {aSeq : ℕ → N₂}
    {i₀ : N₁} {a₀ : N₂} {p q r : P} {n : ℕ} {e : TabEntry P N₁ N₂}
    (he : HplAllowedEntry iSeq aSeq i₀ a₀ p q r n e) {x : N₁} (hx : x ∈ e.formula.noms1) :
    x = i₀ ∨ ∃ k ≤ n, x = iSeq k := by
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨m, hm, h⟩
  · simp only [noms1_infRootFormula, Set.mem_singleton_iff] at hx; exact Or.inl hx
  · simp only [noms1_at1, noms1_at2, noms1_and, noms1_dia1, noms1_box1, noms1_dia2,
      noms1_prop, Set.union_empty, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hx
    exact Or.inl hx
  · simp only [noms1_at1, noms1_at2, noms1_box2, noms1_dia1, noms1_prop,
      Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hx; exact Or.inl hx
  · simp only [noms1_at1, noms1_at2, noms1_dia1, noms1_prop,
      Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hx; exact Or.inl hx
  · simp only [noms1_at1, noms1_at2, noms1_box1, noms1_dia2, noms1_prop,
      Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hx; exact Or.inl hx
  · simp only [noms1_at1, noms1_dia1, noms1_nom1, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨0, Nat.zero_le n, rfl⟩
  · simp only [noms1_at1, noms1_at2, noms1_prop,
      Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hx
    exact Or.inr ⟨0, Nat.zero_le n, hx⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [noms1_at1, noms1_at2, noms1_neg, noms1_dia1, noms1_dia2, noms1_prop,
        noms1_nom1, noms1_nom2, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, or_false] at hx
    · exact Or.inr ⟨m, hm.le, hx⟩
    · exact Or.inr ⟨m, hm.le, hx⟩
    · exact Or.inr ⟨m, hm.le, hx⟩
    · exact Or.inl hx
    · exact Or.inl hx
    · rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨m + 1, hm, rfl⟩
    · exact Or.inr ⟨m + 1, hm, hx⟩

private lemma hplAllowedEntry_noms2 {iSeq : ℕ → N₁} {aSeq : ℕ → N₂}
    {i₀ : N₁} {a₀ : N₂} {p q r : P} {n : ℕ} {e : TabEntry P N₁ N₂}
    (he : HplAllowedEntry iSeq aSeq i₀ a₀ p q r n e) {y : N₂} (hy : y ∈ e.formula.noms2) :
    y = a₀ ∨ ∃ m < n, y = aSeq m := by
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨m, hm, h⟩
  · simp only [noms2_infRootFormula, Set.mem_singleton_iff] at hy; exact Or.inl hy
  · simp only [noms2_at1, noms2_at2, noms2_and, noms2_dia1, noms2_box1, noms2_dia2,
      noms2_prop, Set.union_self, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hy
    exact Or.inl hy
  · simp only [noms2_at1, noms2_at2, noms2_box2, noms2_dia1, noms2_prop,
      Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hy; exact Or.inl hy
  · simp only [noms2_at1, noms2_at2, noms2_dia1, noms2_prop,
      Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hy; exact Or.inl hy
  · simp only [noms2_at1, noms2_at2, noms2_box1, noms2_dia2, noms2_prop,
      Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hy; exact Or.inl hy
  · simp at hy
  · simp only [noms2_at1, noms2_at2, noms2_prop,
      Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hy; exact Or.inl hy
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [noms2_at1, noms2_at2, noms2_neg, noms2_dia1, noms2_dia2, noms2_prop,
        noms2_nom1, noms2_nom2, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, or_false] at hy
    · exact Or.inl hy
    · exact Or.inl hy
    · rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨m, hm, rfl⟩
    · exact Or.inr ⟨m, hm, hy⟩
    · exact Or.inr ⟨m, hm, hy⟩
    · exact Or.inr ⟨m, hm, hy⟩
    · exact Or.inr ⟨m, hm, hy⟩

private lemma hplAllowed_neg_at1_at2_eq {iSeq : ℕ → N₁} {aSeq : ℕ → N₂}
    {i₀ : N₁} {a₀ : N₂} {p q r : P} {N : ℕ} {e : TabEntry P N₁ N₂}
    (he : HplAllowedEntry iSeq aSeq i₀ a₀ p q r N e)
    {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (hform : e.formula = .at1 i (.at2 a (.neg φ))) :
    φ = .dia2 (.neg (.dia1 (.prop r))) ∨
      φ = .dia1 (.neg (.dia2 (.prop q))) ∨
      φ = .neg (.dia2 (.prop q)) ∨
      φ = .neg (.dia1 (.prop r)) := by
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, h⟩
  · simp [infRootFormula_def, infRootBody_def] at hform
  · simp at hform
  · simp only [box2_def, HplFormula.at1.injEq, HplFormula.at2.injEq,
      HplFormula.neg.injEq] at hform
    exact Or.inl hform.2.2.symm
  · simp at hform
  · simp only [box1_def, HplFormula.at1.injEq, HplFormula.at2.injEq,
      HplFormula.neg.injEq] at hform
    exact Or.inr (Or.inl hform.2.2.symm)
  · simp at hform
  · simp at hform
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.neg.injEq,
        reduceCtorEq, and_false] at hform
    · exact Or.inr (Or.inr (Or.inl hform.2.2.symm))
    · exact Or.inr (Or.inr (Or.inr hform.2.2.symm))

private lemma hplAllowed_no_pos_match {iSeq : ℕ → N₁} {aSeq : ℕ → N₂}
    {i₀ : N₁} {a₀ : N₂} {p q r : P} {N : ℕ} {e : TabEntry P N₁ N₂}
    (he : HplAllowedEntry iSeq aSeq i₀ a₀ p q r N e)
    {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (hpos : φ = .dia2 (.neg (.dia1 (.prop r))) ∨
      φ = .dia1 (.neg (.dia2 (.prop q))) ∨
      φ = .neg (.dia2 (.prop q)) ∨
      φ = .neg (.dia1 (.prop r))) :
    e.formula ≠ .at1 i (.at2 a φ) := by
  intro hform
  rcases hpos with rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, h⟩ <;>
    first
    | simp [infRootFormula_def, infRootBody_def, box1_def, box2_def] at hform
    | (rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hform)

private lemma not_isClosedEntries_of_hplAllowed {iSeq : ℕ → N₁} {aSeq : ℕ → N₂}
    {i₀ : N₁} {a₀ : N₂} {p q r : P} {N : ℕ} {l : List (TabEntry P N₁ N₂)}
    (hl : ∀ e ∈ l, HplAllowedEntry iSeq aSeq i₀ a₀ p q r N e) :
    ¬ IsClosedEntries l := by
  rw [isClosedEntries_def]
  rintro (⟨i, a, φ, h₁, h₂⟩ | ⟨i, φ, _, h₂⟩ | ⟨a, φ, _, h₂⟩)
  · rcases h₁ with ⟨e₁, he₁, hf₁⟩; rcases h₂ with ⟨e₂, he₂, hf₂⟩
    exact hplAllowed_no_pos_match (hl e₁ he₁) (hplAllowed_neg_at1_at2_eq (hl e₂ he₂) hf₂) hf₁
  · rcases h₂ with ⟨e₂, he₂, hf₂⟩
    rcases hl e₂ he₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, h⟩ <;>
      solve
      | simp [infRootFormula_def] at hf₂
      | (rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hf₂)
  · rcases h₂ with ⟨e₂, he₂, hf₂⟩
    rcases hl e₂ he₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, h⟩ <;>
      solve
      | simp [infRootFormula_def] at hf₂
      | (rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hf₂)

private def HplLoopInv (iSeq : ℕ → N₁) (aSeq : ℕ → N₂)
    (i₀ : N₁) (a₀ : N₂) (p q r : P) (n : ℕ) (nd : TableauNode P N₁ N₂) : Prop :=
  ⟨.at1 i₀ (.at2 a₀ (.box1 (.dia2 (.prop q)))), false⟩ ∈ nd.entries ∧
  ⟨.at1 i₀ (.at2 a₀ (.box2 (.dia1 (.prop r)))), false⟩ ∈ nd.entries ∧
  ⟨.at1 i₀ (.dia1 (.nom1 (iSeq n))), true⟩ ∈ nd.entries ∧
  (∀ e ∈ nd.entries, HplAllowedEntry iSeq aSeq i₀ a₀ p q r n e) ∧
  (∀ f ∈ nd.expandedDia1,
    f = .at1 i₀ (.at2 a₀ (.dia1 (.prop p))) ∨
    ∃ m < n, f = .at1 i₀ (.at2 (aSeq m) (.dia1 (.prop r)))) ∧
  (∀ f ∈ nd.expandedDia2, ∃ m < n, f = .at1 (iSeq m) (.at2 a₀ (.dia2 (.prop q))))

private lemma infPre3_inv (iSeq : ℕ → N₁) (aSeq : ℕ → N₂) (i₀ : N₁) (a₀ : N₂) (p q r : P) :
    HplLoopInv iSeq aSeq i₀ a₀ p q r 0 (infPre3 iSeq i₀ a₀ p q r) := by
  refine ⟨by simp [infPre3, infPre2, infPre1, infPre0],
    by simp [infPre3, infPre2, infPre1, infPre0], by simp [infPre3], ?_, ?_, ?_⟩
  · intro e he
    simp only [infPre3, infPre2, infPre1, infPre0, appendNew_entries,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  · intro f hf
    simp only [infPre3, List.mem_cons, List.not_mem_nil, or_false] at hf
    exact Or.inl hf
  · intro f hf; simp [infPre3] at hf

private lemma infLoopBase_inv (iSeq : ℕ → N₁) (aSeq : ℕ → N₂)
    (i₀ : N₁) (a₀ : N₂) (p q r : P) (n : ℕ) :
    HplLoopInv iSeq aSeq i₀ a₀ p q r n (infLoopBase iSeq aSeq i₀ a₀ p q r n) := by
  induction n with
  | zero => exact infPre3_inv iSeq aSeq i₀ a₀ p q r
  | succ n ih =>
    rcases ih with ⟨hb1, hb2, hda, hent, hexp1, hexp2⟩
    refine ⟨?_, ?_, by simp [infLoopBase, infLoopRound, infLoopStep5], ?_, ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb1)))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb2)))))
    · intro e he
      simp only [infLoopBase, infLoopRound, infLoopStep5, infLoopStep4, infLoopStep3,
        infLoopStep2, infLoopStep1, infLoopStep0, appendNew_entries, List.append_assoc,
        List.cons_append, List.nil_append, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with he0 | he1
      · exact hplAllowedEntry_mono (Nat.le_succ n) (hent e he0)
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨n, Nat.lt_succ_self n, ?_⟩))))))
        rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    · intro f hf
      simp only [infLoopBase, infLoopRound, infLoopStep5, infLoopStep4, infLoopStep3,
        infLoopStep2, infLoopStep1, infLoopStep0, appendNew_expandedDia1, List.mem_cons] at hf
      rcases hf with rfl | hf0
      · exact Or.inr ⟨n, Nat.lt_succ_self n, rfl⟩
      · rcases hexp1 f hf0 with rfl | ⟨m, hm, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨m, Nat.lt_succ_of_lt hm, rfl⟩
    · intro f hf
      simp only [infLoopBase, infLoopRound, infLoopStep5, infLoopStep4, infLoopStep3,
        infLoopStep2, infLoopStep1, infLoopStep0, appendNew_expandedDia2, List.mem_cons] at hf
      rcases hf with rfl | hf0
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · rcases hexp2 f hf0 with ⟨m, hm, rfl⟩; exact ⟨m, Nat.lt_succ_of_lt hm, rfl⟩

private lemma hplAllowed_ne_loop_entry {iSeq : ℕ → N₁} {aSeq : ℕ → N₂}
    {i₀ : N₁} {a₀ : N₂} {p q r : P}
    (hiInj : Function.Injective iSeq)
    (haInj : Function.Injective aSeq) (haNe : ∀ n, aSeq n ≠ a₀)
    {n : ℕ} {e : TabEntry P N₁ N₂} (he : HplAllowedEntry iSeq aSeq i₀ a₀ p q r n e) :
    e ≠ ⟨.at1 (iSeq n) (.at2 a₀ (.neg (.neg (.dia2 (.prop q))))), false⟩ ∧
    e ≠ ⟨.at1 (iSeq n) (.at2 a₀ (.dia2 (.prop q))), false⟩ ∧
    e ≠ ⟨.at1 i₀ (.at2 (aSeq n) (.neg (.neg (.dia1 (.prop r))))), false⟩ ∧
    e ≠ ⟨.at1 i₀ (.at2 (aSeq n) (.dia1 (.prop r))), false⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hEq <;> subst hEq <;>
    rcases he with h | h | h | h | h | h | h | ⟨m, hm, h⟩ <;>
    first
    | (simp [infRootFormula_def, infRootBody_def, box1_def, box2_def] at h; done)
    | (simp only [TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq,
          HplFormula.dia1.injEq, HplFormula.prop.injEq, and_true, true_and] at h
       exact haNe n h.1)
    | (rcases h with h | h | h | h | h | h | h | h <;>
        simp only [TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq,
          HplFormula.neg.injEq, reduceCtorEq, and_false, true_and, and_true] at h
       first
       | exact Nat.ne_of_gt hm (hiInj h)
       | exact Nat.ne_of_gt hm (haInj h))

private lemma infHplNodes_step_and_open (iSeq : ℕ → N₁) (aSeq : ℕ → N₂)
    (i₀ : N₁) (a₀ : N₂) (p q r : P)
    (hiInj : Function.Injective iSeq) (hiNe : ∀ n, iSeq n ≠ i₀)
    (haInj : Function.Injective aSeq) (haNe : ∀ n, aSeq n ≠ a₀) (k : ℕ) :
    ¬ IsClosedEntries (infHplNodes iSeq aSeq i₀ a₀ p q r k).entries ∧
      Step .hpl (infHplNodes iSeq aSeq i₀ a₀ p q r k)
        [infHplNodes iSeq aSeq i₀ a₀ p q r (k + 1)] := by
  match k with
  | 0 =>
    have hl : ∀ e ∈ (infHplNodes iSeq aSeq i₀ a₀ p q r 0).entries,
        HplAllowedEntry iSeq aSeq i₀ a₀ p q r 0 e := fun e he ↦ by
      simp only [infHplNodes, infPre0, List.mem_cons, List.not_mem_nil, or_false] at he
      exact he ▸ Or.inl rfl
    exact ⟨not_isClosedEntries_of_hplAllowed hl,
      Step.and_of_notMem (c := .hpl) (nd := infPre0 i₀ a₀ p q r) (i := i₀) (a := a₀)
        (φ := .and (.dia1 (.prop p)) (.box1 (.dia2 (.prop q)))) (ψ := .box2 (.dia1 (.prop r)))
        (acc := false) (by simp [infPre0, infRootFormula_def, infRootBody_def])
        (Or.inl (by simp [infPre0, infRootFormula_def, infRootBody_def]))⟩
  | 1 =>
    have hl : ∀ e ∈ (infHplNodes iSeq aSeq i₀ a₀ p q r 1).entries,
        HplAllowedEntry iSeq aSeq i₀ a₀ p q r 0 e := fun e he ↦ by
      simp only [infHplNodes, infPre1, infPre0, appendNew_entries, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> tauto
    exact ⟨not_isClosedEntries_of_hplAllowed hl,
      Step.and_of_notMem (c := .hpl) (nd := infPre1 i₀ a₀ p q r) (i := i₀) (a := a₀)
        (φ := .dia1 (.prop p)) (ψ := .box1 (.dia2 (.prop q))) (acc := false) (by simp [infPre1])
        (Or.inl (by simp [infPre1, infPre0, infRootFormula_def, infRootBody_def, box2_def]))⟩
  | 2 =>
    have hl : ∀ e ∈ (infHplNodes iSeq aSeq i₀ a₀ p q r 2).entries,
        HplAllowedEntry iSeq aSeq i₀ a₀ p q r 0 e := fun e he ↦ by
      simp only [infHplNodes, infPre2, infPre1, infPre0, appendNew_entries, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (rfl | rfl | rfl) | rfl | rfl <;> tauto
    exact ⟨not_isClosedEntries_of_hplAllowed hl,
      Step.dia1 .hpl (infPre2 i₀ a₀ p q r) i₀ (iSeq 0) a₀ (.prop p)
        (by simp [infPre2]) (by simp [infPre2, infPre1, infPre0]) (by
          simp only [mem_branchNoms1, infPre2, infPre1, infPre0, appendNew_entries,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
          rintro ⟨e, rfl | rfl | rfl | rfl | rfl, he⟩ <;>
            exact hiNe 0 (by simpa [infRootFormula_def] using he))⟩
  | m + 3 =>
    let n := m / 6
    obtain ⟨hb1, hb2, hda, hent, hexp1, hexp2⟩ := infLoopBase_inv iSeq aSeq i₀ a₀ p q r n
    let b := infLoopBase iSeq aSeq i₀ a₀ p q r n
    let s0 := infLoopStep0 iSeq a₀ q n b
    let s1 := infLoopStep1 iSeq a₀ q n s0
    let s2 := infLoopStep2 iSeq aSeq a₀ q n s1
    let s3 := infLoopStep3 aSeq i₀ r n s2
    let s4 := infLoopStep4 aSeq i₀ r n s3
    have hallow0 : ∀ e ∈ b.entries, HplAllowedEntry iSeq aSeq i₀ a₀ p q r (n + 1) e :=
      fun e he ↦ hplAllowedEntry_mono (Nat.le_succ n) (hent e he)
    have hallow_add : ∀ {l : List (TabEntry P N₁ N₂)} {e₀ : TabEntry P N₁ N₂},
        (∀ e ∈ l, HplAllowedEntry iSeq aSeq i₀ a₀ p q r (n + 1) e) →
        HplAllowedEntry iSeq aSeq i₀ a₀ p q r (n + 1) e₀ →
        ∀ e ∈ l ++ [e₀], HplAllowedEntry iSeq aSeq i₀ a₀ p q r (n + 1) e := by
      intro l e₀ hl he₀ e he
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with he | rfl
      · exact hl e he
      · exact he₀
    have mk_m : ∀ {e₀ : TabEntry P N₁ N₂},
        (e₀ = ⟨.at1 (iSeq n) (.at2 a₀ (.neg (.neg (.dia2 (.prop q))))), false⟩ ∨
         e₀ = ⟨.at1 (iSeq n) (.at2 a₀ (.dia2 (.prop q))), false⟩ ∨
         e₀ = ⟨.at2 a₀ (.dia2 (.nom2 (aSeq n))), false⟩ ∨
         e₀ = ⟨.at1 (iSeq n) (.at2 (aSeq n) (.prop q)), false⟩ ∨
         e₀ = ⟨.at1 i₀ (.at2 (aSeq n) (.neg (.neg (.dia1 (.prop r))))), false⟩ ∨
         e₀ = ⟨.at1 i₀ (.at2 (aSeq n) (.dia1 (.prop r))), false⟩ ∨
         e₀ = ⟨.at1 i₀ (.dia1 (.nom1 (iSeq (n + 1)))), true⟩ ∨
         e₀ = ⟨.at1 (iSeq (n + 1)) (.at2 (aSeq n) (.prop r)), false⟩) →
        HplAllowedEntry iSeq aSeq i₀ a₀ p q r (n + 1) e₀ :=
      fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨n, Nat.lt_succ_self n, h⟩))))))
    have hallow1 := hallow_add hallow0 (mk_m (Or.inl rfl))
    have hallow2 := hallow_add hallow1 (mk_m (Or.inr (Or.inl rfl)))
    have hallow3 : ∀ e ∈ s2.entries, HplAllowedEntry iSeq aSeq i₀ a₀ p q r (n + 1) e := by
      intro e he
      simp only [s2, infLoopStep2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with he | rfl | rfl
      · exact hallow2 e he
      · exact mk_m (Or.inr (Or.inr (Or.inl rfl)))
      · exact mk_m (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hallow4 := hallow_add hallow3 (mk_m (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hallow5 :=
      hallow_add hallow4 (mk_m (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    have hne := fun e he ↦ hplAllowed_ne_loop_entry hiInj haInj haNe (hent e he)
    have hrem : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by
      omega
    rcases hrem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5
    · simp only [infHplNodes, n, hm0, show (m + 1) / 6 = n by omega,
        show (m + 1) % 6 = 1 by omega]
      refine ⟨not_isClosedEntries_of_hplAllowed hallow0, ?_⟩
      have hbox1 :
          ⟨.at1 i₀ (.at2 a₀ (.neg (.dia1 (.neg (.dia2 (.prop q)))))), false⟩ ∈ b.entries := by
        rw [box1_def] at hb1; exact hb1
      exact Step.negDia1 .hpl b i₀ (iSeq n) a₀ (.neg (.dia2 (.prop q))) false true hbox1 hda
        fun hmem ↦ (hne _ hmem).1 rfl
    · simp only [infHplNodes, n, hm1, show (m + 1) / 6 = n by omega,
        show (m + 1) % 6 = 2 by omega]
      refine ⟨not_isClosedEntries_of_hplAllowed hallow1,
        Step.negNeg .hpl s0 (iSeq n) a₀ (.dia2 (.prop q)) false (by simp [s0, infLoopStep0])
          fun hmem ↦ ?_⟩
      simp only [s0, infLoopStep0, appendNew_entries, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with hmem | hmem
      · exact (hne _ hmem).2.1 rfl
      · simp at hmem
    · simp only [infHplNodes, n, hm2, show (m + 1) / 6 = n by omega,
        show (m + 1) % 6 = 3 by omega]
      refine ⟨not_isClosedEntries_of_hplAllowed hallow2,
        Step.dia2 .hpl s1 (iSeq n) a₀ (aSeq n) (.prop q) rfl
          (by simp [s1, infLoopStep1]) ?_ ?_⟩
      · intro hf
        simp only [s1, s0, infLoopStep1, infLoopStep0, appendNew_expandedDia2] at hf
        rcases hexp2 _ hf with ⟨m', hm', hf'⟩
        simp only [HplFormula.at1.injEq, and_true] at hf'
        exact Nat.ne_of_lt hm' (hiInj hf'.symm)
      · rw [mem_branchNoms2]
        rintro ⟨e, he, hmem⟩
        simp only [s1, s0, infLoopStep1, infLoopStep0, appendNew_entries, List.append_assoc,
          List.cons_append, List.nil_append, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with he | rfl | rfl
        · rcases hplAllowedEntry_noms2 (hent e he) hmem with rfl | ⟨m', hm', hmEq⟩
          · exact haNe n rfl
          · exact Nat.ne_of_lt hm' (haInj hmEq.symm)
        · exact haNe n (by simpa using hmem)
        · exact haNe n (by simpa using hmem)
    · simp only [infHplNodes, n, hm3, show (m + 1) / 6 = n by omega,
        show (m + 1) % 6 = 4 by omega]
      refine ⟨not_isClosedEntries_of_hplAllowed hallow3, ?_⟩
      have hbox2 :
          ⟨.at1 i₀ (.at2 a₀ (.neg (.dia2 (.neg (.dia1 (.prop r)))))), false⟩ ∈ s2.entries := by
        rw [box2_def] at hb2
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb2))
      refine Step.negDia2 .hpl s2 i₀ a₀ (aSeq n) (.neg (.dia1 (.prop r))) false false rfl
        hbox2 (by simp [s2, infLoopStep2]) fun hmem ↦ ?_
      simp only [s2, s1, s0, infLoopStep2, infLoopStep1, infLoopStep0, appendNew_entries,
        List.append_assoc, List.cons_append, List.nil_append, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with hmem | hmem | hmem | hmem | hmem <;>
        solve | exact (hne _ hmem).2.2.1 rfl | simp at hmem
    · simp only [infHplNodes, n, hm4, show (m + 1) / 6 = n by omega,
        show (m + 1) % 6 = 5 by omega]
      refine ⟨not_isClosedEntries_of_hplAllowed hallow4,
        Step.negNeg .hpl s3 i₀ (aSeq n) (.dia1 (.prop r)) false (by simp [s3, infLoopStep3])
          fun hmem ↦ ?_⟩
      simp only [s3, s2, s1, s0, infLoopStep3, infLoopStep2, infLoopStep1, infLoopStep0,
        appendNew_entries, List.append_assoc, List.cons_append, List.nil_append, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hmem | hmem | hmem | hmem | hmem | hmem <;>
        solve | exact (hne _ hmem).2.2.2 rfl | simp at hmem
    · simp only [infHplNodes, n, hm5, show (m + 1) / 6 = n + 1 by omega,
        show (m + 1) % 6 = 0 by omega, infLoopBase, infLoopRound]
      refine ⟨not_isClosedEntries_of_hplAllowed hallow5,
        Step.dia1 .hpl s4 i₀ (iSeq (n + 1)) (aSeq n) (.prop r)
          (by simp [s4, infLoopStep4]) ?_ ?_⟩
      · intro hf
        simp only [s4, s3, s2, s1, s0, infLoopStep4, infLoopStep3, infLoopStep2, infLoopStep1,
          infLoopStep0, appendNew_expandedDia1] at hf
        rcases hexp1 _ hf with hf' | ⟨m', hm', hf'⟩
        · simp only [HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.dia1.injEq,
            HplFormula.prop.injEq] at hf'
          exact haNe n hf'.2.1
        · simp only [HplFormula.at1.injEq, HplFormula.at2.injEq, true_and] at hf'
          exact Nat.ne_of_lt hm' (haInj hf'.1.symm)
      · rw [mem_branchNoms1]
        rintro ⟨e, he, hmem⟩
        simp only [s4, s3, s2, s1, s0, infLoopStep4, infLoopStep3, infLoopStep2, infLoopStep1,
          infLoopStep0, appendNew_entries, List.append_assoc, List.cons_append, List.nil_append,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with he | rfl | rfl | rfl | rfl | rfl | rfl <;>
          solve
          | (rcases hplAllowedEntry_noms1 (hent e he) hmem with rfl | ⟨k', hk', hkEq⟩
             · exact hiNe (n + 1) rfl
             · exact Nat.ne_of_gt (Nat.lt_succ_of_le hk') (hiInj hkEq))
          | simp at hmem
          | exact Nat.succ_ne_self n (hiInj (by simpa using hmem))
          | exact hiNe (n + 1) (by simpa using hmem)

/-- Over infinite nominal types `N₁`, `N₂`, for arbitrary `p q r : P`, `i₀ : N₁`, and `a₀ : N₂`,
there exists a maximal HPL derivation tableau rooted at `infRootFormula i₀ a₀ p q r` containing an
infinite open maximal branch along `fun _ ↦ false`. -/
theorem exists_infinite_hpl_tableau_infRoot [Infinite N₁] [Infinite N₂]
    (p q r : P) (i₀ : N₁) (a₀ : N₂) :
    ∃ T : List Bool → Option (TableauNode P N₁ N₂),
      IsMaximalTableau .hpl (infRootFormula i₀ a₀ p q r) T ∧
      IsMaximalBranch T (.infinite (fun _ ↦ false)) ∧
      ¬ IsClosedBranch T (.infinite (fun _ ↦ false)) := by
  obtain ⟨iSeq, hiInj, hiNe⟩ := exists_injective_seq_ne i₀
  obtain ⟨aSeq, haInj, haNe⟩ := exists_injective_seq_ne a₀
  refine ⟨spineTableau (infHplNodes iSeq aSeq i₀ a₀ p q r), ?_⟩
  exact isMaximalTableau_spineTableau (infHplNodes iSeq aSeq i₀ a₀ p q r) rfl
    (infHplNodes_step_and_open iSeq aSeq i₀ a₀ p q r hiInj hiNe haInj haNe)

/-- Over infinite nominal types `N₁`, `N₂` and nonempty propositional vocabulary `P`, there exists a
root formula whose maximal HPL derivation tableau has an infinite open branch. -/
theorem exists_root_hpl_infinite_branch [Infinite N₁] [Infinite N₂] [Nonempty P] :
    ∃ (r : HplFormula P N₁ N₂) (T : List Bool → Option (TableauNode P N₁ N₂)),
      IsMaximalTableau .hpl r T ∧
      ∃ f : ℕ → Bool, IsMaximalBranch T (.infinite f) ∧ ¬ IsClosedBranch T (.infinite f) := by
  obtain ⟨i₀, _⟩ := exists_fresh_nom1 (∅ : Set N₁) Set.finite_empty
  obtain ⟨a₀, _⟩ := exists_fresh_nom2 (∅ : Set N₂) Set.finite_empty
  let p := Classical.arbitrary P
  obtain ⟨T, hmax, hbr, hopen⟩ := exists_infinite_hpl_tableau_infRoot p p p i₀ a₀
  exact ⟨infRootFormula i₀ a₀ p p p, T, hmax, fun _ ↦ false, hbr, hopen⟩

end HplNonTermination

end HplFormula

end Papers.arxiv_2210_09630

