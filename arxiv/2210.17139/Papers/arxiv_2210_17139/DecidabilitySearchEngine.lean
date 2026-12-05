module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v1),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.DecidabilitySearchCore

/-!
# Computable Bounded Irredundant Proof-Search Engine and Completeness

This module defines the zero-axiom computable bounded irredundant proof-search algorithm
`searchIrredBool` and proves its soundness and completeness relative to `IrredundantDerivUnder`
for Tim S. Lyon, *"Nested Sequents for Intuitionistic Grammar Logics via Structural Refinement"*
(`arXiv:2210.17139v1`), under standard Lean axioms. Top-level decision procedures and Theorems 14
and 15 are assembled in `Papers.arxiv_2210_17139.DecidabilityProofSearch`.

## Main declarations

* `Papers.arxiv_2210_17139.serChars`, `Papers.arxiv_2210_17139.isAxiomBool`: Zero-axiom
  helpers extracting seriality characters and recognizing initial sequents.
* `Papers.arxiv_2210_17139.searchIrredBool`: Zero-axiom computable bounded irredundant proof
  search over `SeqState P α`.
* `Papers.arxiv_2210_17139.searchIrredBool_sound`: Soundness of `searchIrredBool` into
  `RCalcDeriv`.
* `Papers.arxiv_2210_17139.searchIrredBool_complete`: Completeness of `searchIrredBool` for
  every height-bounded irredundant derivation.

## Source correspondence

* Irredundant proof-search algorithm (`app-decid-proof.tex:100`) -> `searchIrredBool`,
  `searchIrredBool_sound`, `searchIrredBool_complete`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Zero-Axiom Computable Bounded Irredundant Proof Search -/

/-- Extract the list of modal characters having a seriality axiom $(D_x)$ in `axList`. -/
def serChars {α : Type*} : List (AxiomSchema α) → List (ModalChar α)
  | [] => []
  | .ser x :: rest => x :: serChars rest
  | .ipa _ _ :: rest => serChars rest

theorem mem_serChars_iff {α : Type*} {axList : List (AxiomSchema α)} {x : ModalChar α} :
    x ∈ serChars axList ↔ AxiomSchema.ser x ∈ axList := by
  induction axList with
  | nil => simp [serChars]
  | cons ax rest ih =>
    cases ax with
    | ser y => simp [serChars, ih]
    | ipa s y => simp [serChars, ih]

/-- Check whether `s` is an instance of the initial rules $(\mathrm{id})$ or $(\bot_l)$. -/
def isAxiomBool {P α : Type*} [DecidableEq P] [DecidableEq α] (s : SeqState P α) : Bool :=
  (match s.conclForm with
    | .atom p => s.ctx.any (fun lf => decide (lf = ⟨s.conclLabel, .atom p⟩))
    | .bot => false
    | .or _ _ => false
    | .and _ _ => false
    | .imp _ _ => false
    | .dia _ _ => false
    | .box _ _ => false) ||
  s.ctx.any (fun lf => decide (lf.form = .bot))

theorem isAxiomBool_sound {P α : Type*} [DecidableEq P] [DecidableEq α]
    {𝒜 : Set (AxiomSchema α)} {s : SeqState P α} (h : isAxiomBool s = true) :
    RCalcDeriv 𝒜 s.toSequent := by
  rcases s with ⟨R, Γ, v₀, A⟩
  simp only [isAxiomBool, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with h1 | ⟨⟨w₀, B⟩, hmem, hbot⟩
  · cases A with
    | atom p =>
      simp only [List.any_eq_true, decide_eq_true_eq] at h1
      rcases h1 with ⟨lf, hmem, rfl⟩
      have hmemM : (⟨v₀, .atom p⟩ : LabeledFormula ℕ P α) ∈ (↑Γ : Multiset _) :=
        Multiset.mem_coe.mpr hmem
      rcases Multiset.exists_cons_of_mem hmemM with ⟨Γ', hΓ'⟩
      refine ⟨0, ?_⟩
      change RCalcDerivAt 𝒜 0 ⟨↑R, ↑Γ, v₀, .atom p⟩
      rw [hΓ']; exact .id _ _ _ _
    | bot | or _ _ | and _ _ | imp _ _ | dia _ _ | box _ _ => cases h1
  · dsimp only at hbot; subst hbot
    have hmemM : (⟨w₀, .bot⟩ : LabeledFormula ℕ P α) ∈ (↑Γ : Multiset _) :=
      Multiset.mem_coe.mpr hmem
    rcases Multiset.exists_cons_of_mem hmemM with ⟨Γ', hΓ'⟩
    refine ⟨0, ?_⟩
    change RCalcDerivAt 𝒜 0 ⟨↑R, ↑Γ, v₀, A⟩
    rw [hΓ']; exact .botL _ _ _ _ _

/-- Zero-axiom computable bounded irredundant proof search in $\mathbf{L}^*_\Sigma(\mathcal{A})$
for a simple intuitionistic grammar logic specified by `axList` over modal alphabet enumeration
`chars`. Tracks the root state `s₀`, active extension labels `act`, extension depth map `dep`,
ancestor list `anc`, remaining height budget `fuel`, and current sequent `s`. -/
def searchIrredBool {P α : Type*} [DecidableEq P] [DecidableEq α]
    (axList : List (AxiomSchema α)) (chars : List (ModalChar α))
    (s₀ : SeqState P α) :
    ℕ → List ℕ → (ℕ → ℕ) → List (SeqState P α) → SeqState P α → Bool
  | 0, _, _, anc, s =>
    !(anc.any (fun a => decideBoundedLeBool s₀ s a)) && isAxiomBool s
  | fuel + 1, act, dep, anc, s =>
    if anc.any (fun a => decideBoundedLeBool s₀ s a) then
      false
    else if isAxiomBool s then
      true
    else
      let d := s₀.modalDepth
      let anc' := s :: anc
      let uFresh := freshLabel act s
      let tryRight : Bool :=
        match s.conclForm with
        | .atom _ => false
        | .bot => false
        | .or A₁ A₂ =>
          searchIrredBool axList chars s₀ fuel act dep anc' ⟨s.rels, s.ctx, s.conclLabel, A₁⟩ ||
          searchIrredBool axList chars s₀ fuel act dep anc' ⟨s.rels, s.ctx, s.conclLabel, A₂⟩
        | .and A₁ A₂ =>
          searchIrredBool axList chars s₀ fuel act dep anc' ⟨s.rels, s.ctx, s.conclLabel, A₁⟩ &&
          searchIrredBool axList chars s₀ fuel act dep anc' ⟨s.rels, s.ctx, s.conclLabel, A₂⟩
        | .imp A₁ A₂ =>
          searchIrredBool axList chars s₀ fuel act dep anc'
            ⟨s.rels, ⟨s.conclLabel, A₁⟩ :: s.ctx, s.conclLabel, A₂⟩
        | .box x A₁ =>
          decide (dep s.conclLabel + 1 ≤ d) &&
          searchIrredBool axList chars s₀ fuel (uFresh :: act)
            (fun z => if z = uFresh then dep s.conclLabel + 1 else dep z) anc'
            ⟨⟨s.conclLabel, x, uFresh⟩ :: s.rels, s.ctx, uFresh, A₁⟩
        | .dia x A₁ =>
          act.any (fun u =>
            hasPropPathBool axList chars s.rels x s.conclLabel u &&
            decide (A₁.modalDepth + dep u ≤ d) &&
            searchIrredBool axList chars s₀ fuel act dep anc' ⟨s.rels, s.ctx, u, A₁⟩)
      let tryLeft : Bool :=
        (listSplits s.ctx).any (fun p =>
          let lf := p.1
          let rest := p.2
          match lf.form with
          | .atom _ => false
          | .bot => false
          | .or A₁ A₂ =>
            searchIrredBool axList chars s₀ fuel act dep anc'
              ⟨s.rels, ⟨lf.label, A₁⟩ :: rest, s.conclLabel, s.conclForm⟩ &&
            searchIrredBool axList chars s₀ fuel act dep anc'
              ⟨s.rels, ⟨lf.label, A₂⟩ :: rest, s.conclLabel, s.conclForm⟩
          | .and A₁ A₂ =>
            searchIrredBool axList chars s₀ fuel act dep anc'
              ⟨s.rels, ⟨lf.label, A₁⟩ :: ⟨lf.label, A₂⟩ :: rest, s.conclLabel, s.conclForm⟩
          | .imp A₁ A₂ =>
            searchIrredBool axList chars s₀ fuel act dep anc'
              ⟨s.rels, ⟨lf.label, A₁.imp A₂⟩ :: rest, lf.label, A₁⟩ &&
            searchIrredBool axList chars s₀ fuel act dep anc'
              ⟨s.rels, ⟨lf.label, A₂⟩ :: rest, s.conclLabel, s.conclForm⟩
          | .dia x A₁ =>
            decide (dep lf.label + 1 ≤ d) &&
            searchIrredBool axList chars s₀ fuel (uFresh :: act)
              (fun z => if z = uFresh then dep lf.label + 1 else dep z) anc'
              ⟨⟨lf.label, x, uFresh⟩ :: s.rels, ⟨uFresh, A₁⟩ :: rest, s.conclLabel, s.conclForm⟩
          | .box x A₁ =>
            act.any (fun u =>
              hasPropPathBool axList chars s.rels x lf.label u &&
              decide (A₁.modalDepth + dep u ≤ d) &&
              searchIrredBool axList chars s₀ fuel act dep anc'
                ⟨s.rels, ⟨lf.label, A₁.box x⟩ :: ⟨u, A₁⟩ :: rest, s.conclLabel, s.conclForm⟩))
      let trySer : Bool :=
        (serChars axList).any (fun x =>
          act.any (fun w₁ =>
            decide (dep w₁ + 1 ≤ d) &&
            searchIrredBool axList chars s₀ fuel (uFresh :: act)
              (fun z => if z = uFresh then dep w₁ + 1 else dep z) anc'
              ⟨⟨w₁, x, uFresh⟩ :: s.rels, s.ctx, s.conclLabel, s.conclForm⟩))
      tryRight || tryLeft || trySer

/-! ### Soundness of `searchIrredBool` -/

/-- Every accepting run of `searchIrredBool` yields a genuine derivation in
$\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem searchIrredBool_sound {P α : Type*} [DecidableEq P] [DecidableEq α]
    {axList : List (AxiomSchema α)} {chars : List (ModalChar α)}
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) (s₀ : SeqState P α) :
    ∀ (fuel : ℕ) (act : List ℕ) (dep : ℕ → ℕ) (anc : List (SeqState P α)) (s : SeqState P α),
      searchIrredBool axList chars s₀ fuel act dep anc s = true →
      RCalcDeriv ({ax | ax ∈ axList} : Set (AxiomSchema α)) s.toSequent := by
  let 𝒜 : Set (AxiomSchema α) := {ax | ax ∈ axList}
  intro fuel
  induction fuel with
  | zero =>
    intro act dep anc s h
    simp only [searchIrredBool, Bool.and_eq_true] at h
    exact isAxiomBool_sound h.2
  | succ fuel ih =>
    intro act dep anc s h
    unfold searchIrredBool at h
    split at h
    · cases h
    · split at h
      · rename_i hax; exact isAxiomBool_sound hax
      · simp only [Bool.or_eq_true] at h
        rcases h with (hR | hL) | hSer
        · cases hform : s.conclForm with
          | atom _ | bot => simp [hform] at hR
          | or A₁ A₂ =>
            simp only [hform, Bool.or_eq_true] at hR
            rcases hR with h1 | h2
            · rcases ih _ _ _ _ h1 with ⟨k, dk⟩
              exact ⟨k + 1, by
                rcases s with ⟨R, Γ, w, _⟩; dsimp only at hform; subst hform
                exact .orR₁ A₂ dk⟩
            · rcases ih _ _ _ _ h2 with ⟨k, dk⟩
              exact ⟨k + 1, by
                rcases s with ⟨R, Γ, w, _⟩; dsimp only at hform; subst hform
                exact .orR₂ A₁ dk⟩
          | and A₁ A₂ =>
            simp only [hform, Bool.and_eq_true] at hR
            rcases ih _ _ _ _ hR.1 with ⟨k₁, d₁⟩
            rcases ih _ _ _ _ hR.2 with ⟨k₂, d₂⟩
            exact ⟨max k₁ k₂ + 1, by
              rcases s with ⟨R, Γ, w, _⟩; dsimp only at hform; subst hform
              exact .andR d₁ d₂⟩
          | imp A₁ A₂ =>
            simp only [hform] at hR
            rcases ih _ _ _ _ hR with ⟨k, dk⟩
            exact ⟨k + 1, by
              rcases s with ⟨R, Γ, w, _⟩; dsimp only at hform; subst hform
              exact .impR dk⟩
          | box x A₁ =>
            simp only [hform, Bool.and_eq_true] at hR
            rcases ih _ _ _ _ hR.2 with ⟨k, dk⟩
            have hfr := freshLabel_notMem_labels act s
            exact ⟨k + 1, by
              rcases s with ⟨R, Γ, w, _⟩; dsimp only at hform; subst hform
              exact .boxR hfr dk⟩
          | dia x A₁ =>
            simp only [hform, List.any_eq_true, Bool.and_eq_true] at hR
            rcases hR with ⟨u, _, ⟨hp, _⟩, hsub⟩
            rcases ih _ _ _ _ hsub with ⟨k, dk⟩
            have hp' := (hasPropPathBool_eq_true_iff hS hchars).mp hp
            exact ⟨k + 1, by
              rcases s with ⟨R, Γ, w, _⟩; dsimp only at hform; subst hform
              exact .propDia hp' dk⟩
        · simp only [List.any_eq_true] at hL
          rcases hL with ⟨⟨⟨w₁, F⟩, rest⟩, hsp, hbody⟩
          have hctx_eq : (↑s.ctx : Multiset (LabeledFormula ℕ P α)) = ⟨w₁, F⟩ ::ₘ ↑rest :=
            (Multiset.coe_eq_coe.mpr (listSplits_perm hsp)).symm
          have hseq_eq : s.toSequent =
              ⟨↑s.rels, ⟨w₁, F⟩ ::ₘ ↑rest, s.conclLabel, s.conclForm⟩ := by
            simp only [SeqState.toSequent_def, hctx_eq]
          rw [hseq_eq]
          cases F with
          | atom _ | bot => cases hbody
          | or A₁ A₂ =>
            simp only [Bool.and_eq_true] at hbody
            rcases ih _ _ _ _ hbody.1 with ⟨k₁, d₁⟩
            rcases ih _ _ _ _ hbody.2 with ⟨k₂, d₂⟩
            exact ⟨max k₁ k₂ + 1, .orL d₁ d₂⟩
          | and A₁ A₂ =>
            rcases ih _ _ _ _ hbody with ⟨k, dk⟩
            exact ⟨k + 1, .andL dk⟩
          | imp A₁ A₂ =>
            simp only [Bool.and_eq_true] at hbody
            rcases ih _ _ _ _ hbody.1 with ⟨k₁, d₁⟩
            rcases ih _ _ _ _ hbody.2 with ⟨k₂, d₂⟩
            exact ⟨max k₁ k₂ + 1, .impL d₁ d₂⟩
          | dia x A₁ =>
            simp only [Bool.and_eq_true] at hbody
            rcases ih _ _ _ _ hbody.2 with ⟨k, dk⟩
            have hfr : freshLabel act s ∉
                (LabeledSequent.mk (↑s.rels) (⟨w₁, A₁.dia x⟩ ::ₘ ↑rest)
                  s.conclLabel s.conclForm).labels := by
              rw [← hseq_eq]; exact freshLabel_notMem_labels act s
            exact ⟨k + 1, .diaL hfr dk⟩
          | box x A₁ =>
            simp only [List.any_eq_true, Bool.and_eq_true] at hbody
            rcases hbody with ⟨u, _, ⟨hp, _⟩, hsub⟩
            rcases ih _ _ _ _ hsub with ⟨k, dk⟩
            have hp' := (hasPropPathBool_eq_true_iff hS hchars).mp hp
            exact ⟨k + 1, .propBox hp' dk⟩
        · simp only [List.any_eq_true, Bool.and_eq_true] at hSer
          rcases hSer with ⟨x, hx, w₁, _, _, hsub⟩
          rcases ih _ _ _ _ hsub with ⟨k, dk⟩
          have hser : AxiomSchema.ser x ∈ 𝒜 := mem_serChars_iff.mp hx
          have hfr := freshLabel_notMem_labels act s
          exact ⟨k + 1, .serD hser hfr dk⟩

/-! ### Completeness of `searchIrredBool` with Respect to `IrredundantDerivUnder` -/

private theorem isAxiomBool_of_id {P α : Type*} [DecidableEq P] [DecidableEq α]
    {s : SeqState P α} {p : P} (hA : s.conclForm = .atom p)
    (hmem : (⟨s.conclLabel, .atom p⟩ : LabeledFormula ℕ P α) ∈ (↑s.ctx : Multiset _)) :
    isAxiomBool s = true := by
  simp only [isAxiomBool, hA, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  exact Or.inl ⟨⟨s.conclLabel, .atom p⟩, Multiset.mem_coe.mp hmem, rfl⟩

private theorem isAxiomBool_of_botL {P α : Type*} [DecidableEq P] [DecidableEq α]
    {s : SeqState P α} {w₀ : ℕ}
    (hmem : (⟨w₀, .bot⟩ : LabeledFormula ℕ P α) ∈ (↑s.ctx : Multiset _)) :
    isAxiomBool s = true := by
  simp only [isAxiomBool, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨⟨w₀, .bot⟩, Multiset.mem_coe.mp hmem, rfl⟩

private theorem list_map_eq_self_of_mem {β : Type*} {f : β → β} {l : List β}
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem swap_fresh_toSequent {P α : Type*} {s₀ s : SeqState P α}
    {E : RelExt s₀.toSequent} (hlbl : s.toSequent.labels ⊆ E.labels)
    {act : List ℕ} (hact : ∀ z, z ∈ act ↔ z ∈ E.labels)
    {u₀ : ℕ} (hu₀ : u₀ ∉ E.labels) :
    let uF := freshLabel act s
    let σ : Equiv.Perm ℕ := Equiv.swap u₀ uF
    u₀ ∉ s₀.toSequent.labels ∧ uF ∉ s₀.toSequent.labels ∧
      uF ∉ E.labels ∧ (∀ z ∈ E.labels, σ z = z) ∧
      s.rels.map (RelAtom.mapLabel σ) = s.rels ∧
      s.ctx.map (LabeledFormula.mapLabel σ) = s.ctx ∧
      σ s.conclLabel = s.conclLabel ∧
      σ u₀ = uF := by
  intro uF σ
  have huF_notE : uF ∉ E.labels := fun h => freshLabel_notMem_act act s ((hact uF).mpr h)
  have hu₀_not0 : u₀ ∉ s₀.toSequent.labels := fun h => hu₀ (E.base_labels_subset h)
  have huF_not0 : uF ∉ s₀.toSequent.labels := fun h => huF_notE (E.base_labels_subset h)
  have hfixE : ∀ z ∈ E.labels, σ z = z := fun z hz =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hu₀ (h ▸ hz)) (fun h => huF_notE (h ▸ hz))
  have hfix_r : s.rels.map (RelAtom.mapLabel σ) = s.rels := by
    apply list_map_eq_self_of_mem
    intro r hr
    have hs : r.src ∈ E.labels := hlbl (Or.inl (Or.inl ⟨r, Multiset.mem_coe.mpr hr, Or.inl rfl⟩))
    have ht : r.tgt ∈ E.labels := hlbl (Or.inl (Or.inl ⟨r, Multiset.mem_coe.mpr hr, Or.inr rfl⟩))
    cases r; simp [relAtom_mapLabel_def, hfixE _ hs, hfixE _ ht]
  have hfix_lf : s.ctx.map (LabeledFormula.mapLabel σ) = s.ctx := by
    apply list_map_eq_self_of_mem
    intro lf hlf
    have hl : lf.label ∈ E.labels := hlbl (Or.inl (Or.inr ⟨lf, Multiset.mem_coe.mpr hlf, rfl⟩))
    cases lf; simp [labeledFormula_mapLabel_def, hfixE _ hl]
  have hfix_c : σ s.conclLabel = s.conclLabel := hfixE _ (hlbl (Or.inr rfl))
  exact ⟨hu₀_not0, huF_not0, huF_notE, hfixE, hfix_r, hfix_lf, hfix_c, Equiv.swap_apply_left _ _⟩

private theorem multiset_split_of_cons_eq {β : Type*} {l : List β} {a : β} {Γ : Multiset β}
    (h : (↑l : Multiset β) = a ::ₘ Γ) :
    ∃ rest : List β, (a, rest) ∈ listSplits l ∧ (↑rest : Multiset β) = Γ := by
  rcases Quotient.exists_rep Γ with ⟨Γl, rfl⟩
  have hperm : (a :: Γl).Perm l := Multiset.coe_eq_coe.mp h.symm
  rcases mem_listSplits_of_perm hperm with ⟨rest, hsp, hrest_perm⟩
  exact ⟨rest, hsp, Multiset.coe_eq_coe.mpr hrest_perm⟩

private theorem isBoundedSeq_of_irredundantDerivUnder {L P α : Type*} [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} {Λ₀ : LabeledSequent L P α} {anc : List (LabeledSequent L P α)}
    {h : ℕ} {Λ : LabeledSequent L P α} (hd : IrredundantDerivUnder 𝒜 Λ₀ anc h Λ) :
    IsBoundedSeq Λ₀ Λ := by
  cases hd <;> assumption

private theorem multiset_coe_cons_eq {β : Type*} {a : β} {l : List β} {m : Multiset β}
    (h : (↑l : Multiset β) = m) : (↑(a :: l) : Multiset β) = a ::ₘ m := by
  rw [← h]; rfl

/-- Completeness of `searchIrredBool`: whenever `s.toSequent` has an irredundant derivation of
height `h ≤ fuel` under `anc.map SeqState.toSequent`, and `(act, dep)` faithfully track the
underlying $\mathcal{R}$-extension of `s`, `searchIrredBool` returns `true`. -/
theorem searchIrredBool_complete {P α : Type*} [DecidableEq P] [DecidableEq α]
    {axList : List (AxiomSchema α)} {chars : List (ModalChar α)}
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) (s₀ : SeqState P α) :
    ∀ {h : ℕ} {anc : List (SeqState P α)} {s : SeqState P α},
      IrredundantDerivUnder ({ax | ax ∈ axList} : Set (AxiomSchema α))
        s₀.toSequent (anc.map SeqState.toSequent) h s.toSequent →
      ∀ (fuel : ℕ), h ≤ fuel →
      ∀ (act : List ℕ) (dep : ℕ → ℕ) (E : RelExt s₀.toSequent),
        E.rels = s.toSequent.rels →
        (∀ z, z ∈ act ↔ z ∈ E.labels) →
        (∀ z ∈ E.labels, dep z = E.depth z) →
        searchIrredBool axList chars s₀ fuel act dep anc s = true := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro anc s hd fuel hfuel act dep E hErels hEact hEdep
    have hno_anc_of : ∀ {Λ : LabeledSequent ℕ P α}, s.toSequent = Λ →
        (∀ Λ' ∈ anc.map SeqState.toSequent, ¬ BoundedLe s₀.toSequent Λ Λ') →
        anc.any (fun a => decideBoundedLeBool s₀ s a) = false := by
      intro Λ hΛ hirr
      rw [List.any_eq_false]
      intro a ha
      have hnot : ¬ BoundedLe s₀.toSequent s.toSequent a.toSequent :=
        hΛ.symm ▸ hirr a.toSequent (List.mem_map_of_mem ha)
      cases hdec : decideBoundedLeBool s₀ s a with
      | false => simp
      | true => exact False.elim (hnot (decideBoundedLeBool_eq_true_iff.mp hdec))
    have hsplit_fuel : ∀ {k : ℕ}, 1 ≤ k → ∃ k', k = k' + 1 := fun {k} hk =>
      ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    generalize hanc_eq : anc.map SeqState.toSequent = ancM at hd
    generalize hseq_eq : s.toSequent = Λ at hd
    cases hd with
    | id R Γ w₀ p hb hirr =>
      have hno_anc := hno_anc_of hseq_eq (hanc_eq ▸ hirr)
      have hinj := LabeledSequent.mk.inj hseq_eq
      have hax : isAxiomBool s = true :=
        isAxiomBool_of_id hinj.2.2.2 (hinj.2.1 ▸ hinj.2.2.1 ▸ Multiset.mem_cons_self _ _)
      cases fuel with
      | zero => simp [searchIrredBool, hno_anc, hax]
      | succ fuel' => unfold searchIrredBool; simp [hno_anc, hax]
    | botL R Γ w₀ u₀ A hb hirr =>
      have hno_anc := hno_anc_of hseq_eq (hanc_eq ▸ hirr)
      have hinj := LabeledSequent.mk.inj hseq_eq
      have hax : isAxiomBool s = true :=
        isAxiomBool_of_botL (hinj.2.1 ▸ Multiset.mem_cons_self _ _)
      cases fuel with
      | zero => simp [searchIrredBool, hno_anc, hax]
      | succ fuel' => unfold searchIrredBool; simp [hno_anc, hax]
    | @serD _ h' R Γ w₁ u₀ v₁ x A hb hirr hser hfresh d' =>
      have hno_anc := hno_anc_of hseq_eq (hanc_eq ▸ hirr)
      rcases hsplit_fuel (by omega : 1 ≤ fuel) with ⟨fuel', rfl⟩
      unfold searchIrredBool
      simp only [hno_anc, Bool.false_eq_true, ↓reduceIte]
      by_cases hax : isAxiomBool s = true
      · simp [hax]
      · simp only [hax, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        right
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        rcases LabeledSequent.mk.inj hseq_eq with ⟨hR, hΓ, hv, hA⟩
        have hb' := isBoundedSeq_of_irredundantDerivUnder d'
        rcases hb' with ⟨E', hE'rels, hE'dep, _, _⟩
        have hsnoc := bounded_snoc_facts (E := E) (E' := E') (hErels.trans hR) hE'rels hE'dep hfresh
        rcases hsnoc with ⟨hu₀E, _, hw₁E, _, hdw₁⟩
        rcases hb with ⟨E₀, hE₀rels, _, hE₀lbl, _⟩
        have hlbl_sub : s.toSequent.labels ⊆ E.labels := by
          rw [E.labels_eq, hErels]; rw [E₀.labels_eq, hE₀rels, ← hseq_eq] at hE₀lbl; exact hE₀lbl
        rcases swap_fresh_toSequent hlbl_sub hEact hu₀E with
          ⟨hu₀0, huF0, huFE, hfixE, hfix_r, hfix_lf, hfix_c, hσu₀⟩
        let uF := freshLabel act s
        let σ : Equiv.Perm ℕ := Equiv.swap u₀ uF
        have hσw₁ : σ w₁ = w₁ := hfixE w₁ hw₁E
        have d'_sw := irredundantDerivUnder_swap_nonbase hu₀0 huF0 d'
        let s' : SeqState P α := ⟨⟨w₁, x, uF⟩ :: s.rels, s.ctx, s.conclLabel, s.conclForm⟩
        have hs'_eq : s'.toSequent =
            (LabeledSequent.mk (⟨w₁, x, u₀⟩ ::ₘ R) Γ v₁ A).mapLabel σ := by
          simp only [s', SeqState.toSequent_def, labeledSequent_mapLabel_def, Multiset.map_cons,
            ← hR, ← hΓ, ← hv, ← hA, Multiset.map_coe, relAtom_mapLabel_def]
          rw [hσw₁, hσu₀, hfix_r, hfix_lf, hfix_c]; rfl
        have hanc'_eq : (s :: anc).map SeqState.toSequent = ⟨R, Γ, v₁, A⟩ :: ancM := by
          simp [hseq_eq, hanc_eq]
        rw [← hs'_eq, ← hanc'_eq] at d'_sw
        let E_new := E.snoc w₁ x uF hw₁E huFE
        refine ⟨x, mem_serChars_iff.mpr hser, w₁, (hEact w₁).mpr hw₁E,
          by rw [hEdep w₁ hw₁E, s₀.modalDepth_eq]; exact hdw₁, ?_⟩
        refine ih h' (by omega) d'_sw fuel' (by omega) (uF :: act)
          (fun z => if z = uF then dep w₁ + 1 else dep z) E_new ?_ ?_ ?_
        · change ⟨w₁, x, uF⟩ ::ₘ E.rels = ⟨w₁, x, uF⟩ ::ₘ ↑s.rels
          rw [hErels]; rfl
        · intro z
          change z ∈ uF :: act ↔ z ∈ insert uF E.labels
          simp only [List.mem_cons, Set.mem_insert_iff, hEact z]
        · intro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hzE
          · simp [E_new, E.depth_snoc_self, hEdep w₁ hw₁E]
          · have hne : z ≠ uF := fun h => by subst h; exact huFE hzE
            simp [E_new, hne, E.depth_snoc_of_ne _ _ _ _ _ hne, hEdep z hzE]
    | @orL _ h₁ h₂ R Γ w₁ u₁ A B C hb hirr d₁ d₂ =>
      have hno_anc := hno_anc_of hseq_eq (hanc_eq ▸ hirr)
      rcases hsplit_fuel (by omega : 1 ≤ fuel) with ⟨fuel', rfl⟩
      unfold searchIrredBool
      simp only [hno_anc, Bool.false_eq_true, ↓reduceIte]
      by_cases hax : isAxiomBool s = true
      · simp [hax]
      · simp only [hax, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        left; right
        rcases LabeledSequent.mk.inj hseq_eq with ⟨hR, hΓ, hu, hC⟩
        rcases multiset_split_of_cons_eq hΓ with ⟨rest, hsp, hrest_eq⟩
        have hanc'_eq : (s :: anc).map SeqState.toSequent =
            ⟨R, ⟨w₁, A.or B⟩ ::ₘ Γ, u₁, C⟩ :: ancM := by simp [hseq_eq, hanc_eq]
        simp only [List.any_eq_true]
        refine ⟨(⟨w₁, A.or B⟩, rest), hsp, ?_⟩
        simp only [Bool.and_eq_true]
        have hs1_eq : (SeqState.mk s.rels (⟨w₁, A⟩ :: rest) s.conclLabel s.conclForm).toSequent =
            ⟨R, ⟨w₁, A⟩ ::ₘ Γ, u₁, C⟩ := by
          simp only [SeqState.toSequent_def, hR, hu, hC, multiset_coe_cons_eq hrest_eq]
        have hs2_eq : (SeqState.mk s.rels (⟨w₁, B⟩ :: rest) s.conclLabel s.conclForm).toSequent =
            ⟨R, ⟨w₁, B⟩ ::ₘ Γ, u₁, C⟩ := by
          simp only [SeqState.toSequent_def, hR, hu, hC, multiset_coe_cons_eq hrest_eq]
        rw [← hanc'_eq] at d₁ d₂
        rw [← hs1_eq] at d₁; rw [← hs2_eq] at d₂
        exact ⟨ih h₁ (by omega) d₁ fuel' (by omega) act dep E hErels hEact hEdep,
          ih h₂ (by omega) d₂ fuel' (by omega) act dep E hErels hEact hEdep⟩
    | @orR₁ _ h' R Γ w₁ A₁ A₂ hb hirr d' =>
      have hno_anc := hno_anc_of hseq_eq (hanc_eq ▸ hirr)
      rcases hsplit_fuel (by omega : 1 ≤ fuel) with ⟨fuel', rfl⟩
      unfold searchIrredBool
      simp only [hno_anc, Bool.false_eq_true, ↓reduceIte]
      by_cases hax : isAxiomBool s = true
      · simp [hax]
      · simp only [hax, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        left; left
        rcases LabeledSequent.mk.inj hseq_eq with ⟨hR, hΓ, hw, hA⟩
        rw [hA]; simp only [Bool.or_eq_true]; left
        have hs1 : (SeqState.mk s.rels s.ctx s.conclLabel A₁).toSequent = ⟨R, Γ, w₁, A₁⟩ := by
          simp [SeqState.toSequent_def, hR, hΓ, hw]
        have hanc'_eq : (s :: anc).map SeqState.toSequent = ⟨R, Γ, w₁, A₁.or A₂⟩ :: ancM := by
          simp [hseq_eq, hanc_eq]
        rw [← hs1, ← hanc'_eq] at d'
        exact ih h' (by omega) d' fuel' (by omega) act dep E hErels hEact hEdep
    | @orR₂ _ h' R Γ w₁ A₁ A₂ hb hirr d' =>
      have hno_anc := hno_anc_of hseq_eq (hanc_eq ▸ hirr)
      rcases hsplit_fuel (by omega : 1 ≤ fuel) with ⟨fuel', rfl⟩
      unfold searchIrredBool
      simp only [hno_anc, Bool.false_eq_true, ↓reduceIte]
      by_cases hax : isAxiomBool s = true
      · simp [hax]
      · simp only [hax, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        left; left
        rcases LabeledSequent.mk.inj hseq_eq with ⟨hR, hΓ, hw, hA⟩
        rw [hA]; simp only [Bool.or_eq_true]; right
        have hs2 : (SeqState.mk s.rels s.ctx s.conclLabel A₂).toSequent = ⟨R, Γ, w₁, A₂⟩ := by
          simp [SeqState.toSequent_def, hR, hΓ, hw]
        have hanc'_eq : (s :: anc).map SeqState.toSequent = ⟨R, Γ, w₁, A₁.or A₂⟩ :: ancM := by
          simp [hseq_eq, hanc_eq]
        rw [← hs2, ← hanc'_eq] at d'
        exact ih h' (by omega) d' fuel' (by omega) act dep E hErels hEact hEdep
    | @andL _ h' R Γ w₁ u₁ A B C hb hirr d' =>
      have hno_anc := hno_anc_of hseq_eq (hanc_eq ▸ hirr)
      rcases hsplit_fuel (by omega : 1 ≤ fuel) with ⟨fuel', rfl⟩
      unfold searchIrredBool
      simp only [hno_anc, Bool.false_eq_true, ↓reduceIte]
      by_cases hax : isAxiomBool s = true
      · simp [hax]
      · simp only [hax, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        left; right
        rcases LabeledSequent.mk.inj hseq_eq with ⟨hR, hΓ, hu, hC⟩
        rcases multiset_split_of_cons_eq hΓ with ⟨rest, hsp, hrest_eq⟩
        have hanc'_eq : (s :: anc).map SeqState.toSequent =
            ⟨R, ⟨w₁, A.and B⟩ ::ₘ Γ, u₁, C⟩ :: ancM := by simp [hseq_eq, hanc_eq]
        simp only [List.any_eq_true]
        refine ⟨(⟨w₁, A.and B⟩, rest), hsp, ?_⟩
        have hs1 : (SeqState.mk s.rels (⟨w₁, A⟩ :: ⟨w₁, B⟩ :: rest) s.conclLabel
            s.conclForm).toSequent = ⟨R, ⟨w₁, A⟩ ::ₘ ⟨w₁, B⟩ ::ₘ Γ, u₁, C⟩ := by
          simp only [SeqState.toSequent_def, hR, hu, hC,
            multiset_coe_cons_eq (multiset_coe_cons_eq hrest_eq)]
        rw [← hs1, ← hanc'_eq] at d'
        exact ih h' (by omega) d' fuel' (by omega) act dep E hErels hEact hEdep
    | @andR _ h₁ h₂ R Γ w₁ A B hb hirr d₁ d₂ =>
      have hno_anc := hno_anc_of hseq_eq (hanc_eq ▸ hirr)
      rcases hsplit_fuel (by omega : 1 ≤ fuel) with ⟨fuel', rfl⟩
      unfold searchIrredBool
      simp only [hno_anc, Bool.false_eq_true, ↓reduceIte]
      by_cases hax : isAxiomBool s = true
      · simp [hax]
      · simp only [hax, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        left; left
        rcases LabeledSequent.mk.inj hseq_eq with ⟨hR, hΓ, hw, hA⟩
        rw [hA]; simp only [Bool.and_eq_true]
        have hs1 : (SeqState.mk s.rels s.ctx s.conclLabel A).toSequent = ⟨R, Γ, w₁, A⟩ := by
          simp [SeqState.toSequent_def, hR, hΓ, hw]
        have hs2 : (SeqState.mk s.rels s.ctx s.conclLabel B).toSequent = ⟨R, Γ, w₁, B⟩ := by
          simp [SeqState.toSequent_def, hR, hΓ, hw]
        have hanc'_eq : (s :: anc).map SeqState.toSequent = ⟨R, Γ, w₁, A.and B⟩ :: ancM := by
          simp [hseq_eq, hanc_eq]
        rw [← hanc'_eq] at d₁ d₂; rw [← hs1] at d₁; rw [← hs2] at d₂
        exact ⟨ih h₁ (by omega) d₁ fuel' (by omega) act dep E hErels hEact hEdep,
          ih h₂ (by omega) d₂ fuel' (by omega) act dep E hErels hEact hEdep⟩
    | @impL _ h₁ h₂ R Γ w₁ u₁ A B C hb hirr d₁ d₂ =>
      have hno_anc := hno_anc_of hseq_eq (hanc_eq ▸ hirr)
      rcases hsplit_fuel (by omega : 1 ≤ fuel) with ⟨fuel', rfl⟩
      unfold searchIrredBool
      simp only [hno_anc, Bool.false_eq_true, ↓reduceIte]
      by_cases hax : isAxiomBool s = true
      · simp [hax]
      · simp only [hax, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        left; right
        rcases LabeledSequent.mk.inj hseq_eq with ⟨hR, hΓ, hu, hC⟩
        rcases multiset_split_of_cons_eq hΓ with ⟨rest, hsp, hrest_eq⟩
        have hanc'_eq : (s :: anc).map SeqState.toSequent =
            ⟨R, ⟨w₁, A.imp B⟩ ::ₘ Γ, u₁, C⟩ :: ancM := by simp [hseq_eq, hanc_eq]
        simp only [List.any_eq_true]
        refine ⟨(⟨w₁, A.imp B⟩, rest), hsp, ?_⟩
        simp only [Bool.and_eq_true]
        have hs1 : (SeqState.mk s.rels (⟨w₁, A.imp B⟩ :: rest) w₁ A).toSequent =
            ⟨R, ⟨w₁, A.imp B⟩ ::ₘ Γ, w₁, A⟩ := by
          simp only [SeqState.toSequent_def, hR, multiset_coe_cons_eq hrest_eq]
        have hs2 : (SeqState.mk s.rels (⟨w₁, B⟩ :: rest) s.conclLabel s.conclForm).toSequent =
            ⟨R, ⟨w₁, B⟩ ::ₘ Γ, u₁, C⟩ := by
          simp only [SeqState.toSequent_def, hR, hu, hC, multiset_coe_cons_eq hrest_eq]
        rw [← hanc'_eq] at d₁ d₂; rw [← hs1] at d₁; rw [← hs2] at d₂
        exact ⟨ih h₁ (by omega) d₁ fuel' (by omega) act dep E hErels hEact hEdep,
          ih h₂ (by omega) d₂ fuel' (by omega) act dep E hErels hEact hEdep⟩
    | @impR _ h' R Γ w₁ A B hb hirr d' =>
      have hno_anc := hno_anc_of hseq_eq (hanc_eq ▸ hirr)
      rcases hsplit_fuel (by omega : 1 ≤ fuel) with ⟨fuel', rfl⟩
      unfold searchIrredBool
      simp only [hno_anc, Bool.false_eq_true, ↓reduceIte]
      by_cases hax : isAxiomBool s = true
      · simp [hax]
      · simp only [hax, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        left; left
        rcases LabeledSequent.mk.inj hseq_eq with ⟨hR, hΓ, hw, hA⟩
        rw [hA]
        have hs1 : (SeqState.mk s.rels (⟨s.conclLabel, A⟩ :: s.ctx) s.conclLabel B).toSequent =
            ⟨R, ⟨w₁, A⟩ ::ₘ Γ, w₁, B⟩ := by
          simp only [SeqState.toSequent_def, hR, hw, multiset_coe_cons_eq hΓ]
        have hanc'_eq : (s :: anc).map SeqState.toSequent = ⟨R, Γ, w₁, A.imp B⟩ :: ancM := by
          simp [hseq_eq, hanc_eq]
        rw [← hs1, ← hanc'_eq] at d'
        exact ih h' (by omega) d' fuel' (by omega) act dep E hErels hEact hEdep
    | @diaL _ h' R Γ w₁ u₀ v₁ x A B hb hirr hfresh d' =>
      have hno_anc := hno_anc_of hseq_eq (hanc_eq ▸ hirr)
      rcases hsplit_fuel (by omega : 1 ≤ fuel) with ⟨fuel', rfl⟩
      unfold searchIrredBool
      simp only [hno_anc, Bool.false_eq_true, ↓reduceIte]
      by_cases hax : isAxiomBool s = true
      · simp [hax]
      · simp only [hax, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        left; right
        rcases LabeledSequent.mk.inj hseq_eq with ⟨hR, hΓ, hv, hB⟩
        rcases multiset_split_of_cons_eq hΓ with ⟨rest, hsp, hrest_eq⟩
        have hb' := isBoundedSeq_of_irredundantDerivUnder d'
        rcases hb' with ⟨E', hE'rels, hE'dep, _, _⟩
        have hsnoc := bounded_snoc_facts (E := E) (E' := E') (hErels.trans hR) hE'rels hE'dep hfresh
        rcases hsnoc with ⟨hu₀E, _, hw₁E, _, hdw₁⟩
        rcases hb with ⟨E₀, hE₀rels, _, hE₀lbl, _⟩
        have hlbl_sub : s.toSequent.labels ⊆ E.labels := by
          rw [E.labels_eq, hErels]; rw [E₀.labels_eq, hE₀rels, ← hseq_eq] at hE₀lbl; exact hE₀lbl
        rcases swap_fresh_toSequent hlbl_sub hEact hu₀E with
          ⟨hu₀0, huF0, huFE, hfixE, hfix_r, _, hfix_c, hσu₀⟩
        let uF := freshLabel act s
        let σ : Equiv.Perm ℕ := Equiv.swap u₀ uF
        have hσw₁ : σ w₁ = w₁ := hfixE w₁ hw₁E
        have d'_sw := irredundantDerivUnder_swap_nonbase hu₀0 huF0 d'
        let s' : SeqState P α :=
          ⟨⟨w₁, x, uF⟩ :: s.rels, ⟨uF, A⟩ :: rest, s.conclLabel, s.conclForm⟩
        have hfix_rest : rest.map (LabeledFormula.mapLabel σ) = rest := by
          apply list_map_eq_self_of_mem
          intro lf hlf
          have hmem : lf ∈ s.ctx := (listSplits_perm hsp).subset (List.mem_cons_of_mem _ hlf)
          have hl : lf.label ∈ E.labels :=
            hlbl_sub (Or.inl (Or.inr ⟨lf, Multiset.mem_coe.mpr hmem, rfl⟩))
          have hfix_l : σ lf.label = lf.label := hfixE lf.label hl
          cases lf; simp only [labeledFormula_mapLabel_def, hfix_l]
        have hs'_eq : s'.toSequent =
            (LabeledSequent.mk (⟨w₁, x, u₀⟩ ::ₘ R) (⟨u₀, A⟩ ::ₘ Γ) v₁ B).mapLabel σ := by
          simp only [s', SeqState.toSequent_def, labeledSequent_mapLabel_def, Multiset.map_cons,
            ← hR, ← hrest_eq, ← hv, ← hB, Multiset.map_coe, relAtom_mapLabel_def,
            labeledFormula_mapLabel_def]
          rw [hσw₁, hσu₀, hfix_r, hfix_rest, hfix_c]; rfl
        have hanc'_eq : (s :: anc).map SeqState.toSequent =
            ⟨R, ⟨w₁, A.dia x⟩ ::ₘ Γ, v₁, B⟩ :: ancM := by simp [hseq_eq, hanc_eq]
        rw [← hs'_eq, ← hanc'_eq] at d'_sw
        let E_new := E.snoc w₁ x uF hw₁E huFE
        simp only [List.any_eq_true]
        refine ⟨(⟨w₁, A.dia x⟩, rest), hsp, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by rw [hEdep w₁ hw₁E, s₀.modalDepth_eq]; exact hdw₁, ?_⟩
        refine ih h' (by omega) d'_sw fuel' (by omega) (uF :: act)
          (fun z => if z = uF then dep w₁ + 1 else dep z) E_new ?_ ?_ ?_
        · change ⟨w₁, x, uF⟩ ::ₘ E.rels = ⟨w₁, x, uF⟩ ::ₘ ↑s.rels
          rw [hErels]; rfl
        · intro z
          change z ∈ uF :: act ↔ z ∈ insert uF E.labels
          simp only [List.mem_cons, Set.mem_insert_iff, hEact z]
        · intro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hzE
          · simp [E_new, E.depth_snoc_self, hEdep w₁ hw₁E]
          · have hne : z ≠ uF := fun h => by subst h; exact huFE hzE
            simp [E_new, hne, E.depth_snoc_of_ne _ _ _ _ _ hne, hEdep z hzE]
    | @boxR _ h' R Γ w₁ u₀ x A hb hirr hfresh d' =>
      have hno_anc := hno_anc_of hseq_eq (hanc_eq ▸ hirr)
      rcases hsplit_fuel (by omega : 1 ≤ fuel) with ⟨fuel', rfl⟩
      unfold searchIrredBool
      simp only [hno_anc, Bool.false_eq_true, ↓reduceIte]
      by_cases hax : isAxiomBool s = true
      · simp [hax]
      · simp only [hax, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        left; left
        rcases LabeledSequent.mk.inj hseq_eq with ⟨hR, hΓ, hw, hA⟩
        rw [hA]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        have hb' := isBoundedSeq_of_irredundantDerivUnder d'
        rcases hb' with ⟨E', hE'rels, hE'dep, _, _⟩
        have hsnoc := bounded_snoc_facts (E := E) (E' := E') (hErels.trans hR) hE'rels hE'dep hfresh
        rcases hsnoc with ⟨hu₀E, _, hw₁E, _, hdw₁⟩
        rcases hb with ⟨E₀, hE₀rels, _, hE₀lbl, _⟩
        have hlbl_sub : s.toSequent.labels ⊆ E.labels := by
          rw [E.labels_eq, hErels]; rw [E₀.labels_eq, hE₀rels, ← hseq_eq] at hE₀lbl; exact hE₀lbl
        rcases swap_fresh_toSequent hlbl_sub hEact hu₀E with
          ⟨hu₀0, huF0, huFE, hfixE, hfix_r, hfix_lf, _, hσu₀⟩
        let uF := freshLabel act s
        let σ : Equiv.Perm ℕ := Equiv.swap u₀ uF
        have hσw₁ : σ w₁ = w₁ := hfixE w₁ hw₁E
        have d'_sw := irredundantDerivUnder_swap_nonbase hu₀0 huF0 d'
        let s' : SeqState P α := ⟨⟨s.conclLabel, x, uF⟩ :: s.rels, s.ctx, uF, A⟩
        have hs'_eq : s'.toSequent =
            (LabeledSequent.mk (⟨w₁, x, u₀⟩ ::ₘ R) Γ u₀ A).mapLabel σ := by
          simp only [s', SeqState.toSequent_def, labeledSequent_mapLabel_def, Multiset.map_cons,
            ← hR, ← hΓ, hw, Multiset.map_coe, relAtom_mapLabel_def]
          rw [hσw₁, hσu₀, hfix_r, hfix_lf]; rfl
        have hanc'_eq : (s :: anc).map SeqState.toSequent = ⟨R, Γ, w₁, A.box x⟩ :: ancM := by
          simp [hseq_eq, hanc_eq]
        rw [← hs'_eq, ← hanc'_eq] at d'_sw
        let E_new := E.snoc w₁ x uF hw₁E huFE
        refine ⟨by rw [hw, hEdep w₁ hw₁E, s₀.modalDepth_eq]; exact hdw₁, ?_⟩
        refine ih h' (by omega) d'_sw fuel' (by omega) (uF :: act)
          (fun z => if z = uF then dep s.conclLabel + 1 else dep z) E_new ?_ ?_ ?_
        · change ⟨w₁, x, uF⟩ ::ₘ E.rels = ⟨s.conclLabel, x, uF⟩ ::ₘ ↑s.rels
          rw [hw, hErels]; rfl
        · intro z
          change z ∈ uF :: act ↔ z ∈ insert uF E.labels
          simp only [List.mem_cons, Set.mem_insert_iff, hEact z]
        · intro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hzE
          · simp [E_new, E.depth_snoc_self, hw, hEdep w₁ hw₁E]
          · have hne : z ≠ uF := fun h => by subst h; exact huFE hzE
            simp [E_new, hne, E.depth_snoc_of_ne _ _ _ _ _ hne, hEdep z hzE]
    | @propDia _ h' R Γ w₁ u₁ x A hb hirr hpath d' =>
      have hno_anc := hno_anc_of hseq_eq (hanc_eq ▸ hirr)
      rcases hsplit_fuel (by omega : 1 ≤ fuel) with ⟨fuel', rfl⟩
      unfold searchIrredBool
      simp only [hno_anc, Bool.false_eq_true, ↓reduceIte]
      by_cases hax : isAxiomBool s = true
      · simp [hax]
      · simp only [hax, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        left; left
        rcases LabeledSequent.mk.inj hseq_eq with ⟨hR, hΓ, hw, hA⟩
        rw [hA]
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        have hb' := isBoundedSeq_of_irredundantDerivUnder d'
        rcases hb' with ⟨E', hE'rels, _, hE'lbl, hE'forms⟩
        have hEE' : E.rels = E'.rels := (hErels.trans hR).trans hE'rels.symm
        rcases E.depth_eq_of_rels_eq E' hEE' with ⟨hElbl_eq, hEdep_eq⟩
        have hu₁E : u₁ ∈ E.labels := hElbl_eq ▸ hE'lbl (Or.inr rfl)
        have hmdA : A.modalDepth + dep u₁ ≤ s₀.modalDepth := by
          rw [hEdep u₁ hu₁E, hEdep_eq u₁, s₀.modalDepth_eq]
          exact (hE'forms ⟨u₁, A⟩ (Multiset.mem_cons_self _ _)).2
        have hpB : hasPropPathBool axList chars s.rels x s.conclLabel u₁ = true := by
          rw [hasPropPathBool_eq_true_iff hS hchars, hw, hR]; exact hpath
        have hs1 : (SeqState.mk s.rels s.ctx u₁ A).toSequent = ⟨R, Γ, u₁, A⟩ := by
          simp [SeqState.toSequent_def, hR, hΓ]
        have hanc'_eq : (s :: anc).map SeqState.toSequent = ⟨R, Γ, w₁, A.dia x⟩ :: ancM := by
          simp [hseq_eq, hanc_eq]
        rw [← hs1, ← hanc'_eq] at d'
        exact ⟨u₁, (hEact u₁).mpr hu₁E, ⟨hpB, hmdA⟩,
          ih h' (by omega) d' fuel' (by omega) act dep E hErels hEact hEdep⟩
    | @propBox _ h' R Γ w₁ u₁ v₁ x A B hb hirr hpath d' =>
      have hno_anc := hno_anc_of hseq_eq (hanc_eq ▸ hirr)
      rcases hsplit_fuel (by omega : 1 ≤ fuel) with ⟨fuel', rfl⟩
      unfold searchIrredBool
      simp only [hno_anc, Bool.false_eq_true, ↓reduceIte]
      by_cases hax : isAxiomBool s = true
      · simp [hax]
      · simp only [hax, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        left; right
        rcases LabeledSequent.mk.inj hseq_eq with ⟨hR, hΓ, hv, hB⟩
        rcases multiset_split_of_cons_eq hΓ with ⟨rest, hsp, hrest_eq⟩
        have hb' := isBoundedSeq_of_irredundantDerivUnder d'
        rcases hb' with ⟨E', hE'rels, _, hE'lbl, hE'forms⟩
        have hEE' : E.rels = E'.rels := (hErels.trans hR).trans hE'rels.symm
        rcases E.depth_eq_of_rels_eq E' hEE' with ⟨hElbl_eq, hEdep_eq⟩
        have hu₁E : u₁ ∈ E.labels := hElbl_eq ▸ hE'lbl (Or.inl (Or.inr ⟨⟨u₁, A⟩,
          Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), rfl⟩))
        have hmdA : A.modalDepth + dep u₁ ≤ s₀.modalDepth := by
          rw [hEdep u₁ hu₁E, hEdep_eq u₁, s₀.modalDepth_eq]
          exact (hE'forms ⟨u₁, A⟩ (Multiset.mem_cons_of_mem
            (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))).2
        have hpB : hasPropPathBool axList chars s.rels x w₁ u₁ = true := by
          rw [hasPropPathBool_eq_true_iff hS hchars, hR]; exact hpath
        have hs1 : (SeqState.mk s.rels (⟨w₁, A.box x⟩ :: ⟨u₁, A⟩ :: rest) s.conclLabel
            s.conclForm).toSequent = ⟨R, ⟨w₁, A.box x⟩ ::ₘ ⟨u₁, A⟩ ::ₘ Γ, v₁, B⟩ := by
          simp only [SeqState.toSequent_def, hR, hv, hB,
            multiset_coe_cons_eq (multiset_coe_cons_eq hrest_eq)]
        have hanc'_eq : (s :: anc).map SeqState.toSequent =
            ⟨R, ⟨w₁, A.box x⟩ ::ₘ Γ, v₁, B⟩ :: ancM := by simp [hseq_eq, hanc_eq]
        rw [← hs1, ← hanc'_eq] at d'
        simp only [List.any_eq_true]
        refine ⟨(⟨w₁, A.box x⟩, rest), hsp, ?_⟩
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨u₁, (hEact u₁).mpr hu₁E, ⟨hpB, hmdA⟩,
          ih h' (by omega) d' fuel' (by omega) act dep E hErels hEact hEdep⟩

end Papers.arxiv_2210_17139
