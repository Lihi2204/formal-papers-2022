module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fausto Barbero and Fan Yang, "Characterizing counterfactuals and dependencies over causal and
generalized causal teams", arXiv:2201.08750v1 (2022-01-21), https://arxiv.org/abs/2201.08750.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2201_08750.DeductionCO

/-!
# Completeness of the Natural Deduction System for `CO`

Formalizes the completeness theorem for `ProvableCO` (`Theorem completeness_co`) over both
generalized causal teams and causal teams for arbitrary premise sets `Γ : Set (FormulaCO sig)`
via a canonical recursive causal state built from maximal consistent sets.

## Main declarations

- `Papers.arxiv_2201_08750.ProvableCO.Consistent`,
  `Papers.arxiv_2201_08750.ProvableCO.MaxConsistent`,
  `Papers.arxiv_2201_08750.ProvableCO.exists_maxConsistent_superset`
- `Papers.arxiv_2201_08750.canonAssign`, `Papers.arxiv_2201_08750.canonCFVal`,
  `Papers.arxiv_2201_08750.canonPa`, `Papers.arxiv_2201_08750.canonEndo`,
  `Papers.arxiv_2201_08750.canonEqns`, `Papers.arxiv_2201_08750.canonState`
- `Papers.arxiv_2201_08750.truthLemma_cf`, `Papers.arxiv_2201_08750.truthLemma`
- `Papers.arxiv_2201_08750.ProvableCO.completenessGCT`,
  `Papers.arxiv_2201_08750.ProvableCO.completenessCT`,
  `Papers.arxiv_2201_08750.completeness_co`

## Source correspondence

- `BarberoYang.tex` (`arXiv:2201.08750v1`):
  - Section 4.2: Theorem  (proved directly via the
    canonical recursive causal state for `ProvableCO`).

## Formalization Notes

None in Theorem  (see `DeductionCO` for the distinctness side condition in
`Recur`).
-/

@[expose] public section

namespace Papers.arxiv_2201_08750

open Relation

universe u v

section CompletenessCO
variable {sig : CausalSignature.{u, v}}

/-! ### Consistency, Maximal Consistent Sets, and Lindenbaum Extension -/

/-- A set of `CO` formulas `Γ` is consistent if `⊥` is not provable from `Γ`. -/
def ProvableCO.Consistent (Γ : Set (FormulaCO sig)) : Prop :=
  ¬ ProvableCO Γ (FormulaCO.bot sig)

lemma ProvableCO.consistent_def (Γ : Set (FormulaCO sig)) :
    ProvableCO.Consistent Γ = ¬ ProvableCO Γ (FormulaCO.bot sig) := rfl

/-- A set `M` of `CO` formulas is maximal consistent if it is consistent and contains either `α`
or `¬α` for every formula `α`. -/
def ProvableCO.MaxConsistent (M : Set (FormulaCO sig)) : Prop :=
  ProvableCO.Consistent M ∧ ∀ α : FormulaCO sig, α ∈ M ∨ α.neg ∈ M

lemma ProvableCO.maxConsistent_def (M : Set (FormulaCO sig)) :
    ProvableCO.MaxConsistent M =
      (ProvableCO.Consistent M ∧ ∀ α : FormulaCO sig, α ∈ M ∨ α.neg ∈ M) := rfl

private lemma finset_subset_mem_of_isChain {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (s : Finset α)
    (hs : (s : Set α) ⊆ ⋃₀ c) : ∃ Δ ∈ c, (s : Set α) ⊆ Δ := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨Δ, hΔ⟩ := hne; exact ⟨Δ, hΔ, by simp⟩
  | @insert a s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    obtain ⟨Δ₁, hΔ₁, ha⟩ := hs.1; obtain ⟨Δ₂, hΔ₂, hs₂⟩ := ih hs.2
    rcases hc.total hΔ₁ hΔ₂ with hsub | hsub
    · exact ⟨Δ₂, hΔ₂, Finset.coe_insert a s ▸ Set.insert_subset_iff.mpr ⟨hsub ha, hs₂⟩⟩
    · exact ⟨Δ₁, hΔ₁, Finset.coe_insert a s ▸ Set.insert_subset_iff.mpr ⟨ha, hs₂.trans hsub⟩⟩

/-- Lindenbaum's lemma: every consistent set of `CO` formulas extends to a maximal consistent set.
-/
theorem ProvableCO.exists_maxConsistent_superset {Γ : Set (FormulaCO sig)}
    (hΓ : ProvableCO.Consistent Γ) :
    ∃ M : Set (FormulaCO sig), Γ ⊆ M ∧ ProvableCO.MaxConsistent M := by
  let S : Set (Set (FormulaCO sig)) := {Δ | Γ ⊆ Δ ∧ ProvableCO.Consistent Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨Δ, hΔ⟩ := hne; exact (hcS hΔ).1.trans (Set.subset_sUnion_of_mem hΔ)
    · intro hbot; obtain ⟨s, hsSub, hsBot⟩ := hbot.compact
      obtain ⟨Δ, hΔ, hsΔ⟩ := finset_subset_mem_of_isChain hc hne s hsSub
      exact (hcS hΔ).2 (hsBot.mono hsΔ)
  obtain ⟨M, hΓM, hmax⟩ := zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, hΓ⟩
  refine ⟨M, hΓM, hmax.prop.2, fun α ↦ ?_⟩
  by_cases hα : α ∈ M; · exact Or.inl hα
  right
  have hneg : ProvableCO M α.neg := ProvableCO.negI <| by
    by_contra hcons
    exact hα (hmax.le_of_ge ⟨hΓM.trans (Set.subset_insert α M), hcons⟩
      (Set.subset_insert α M) (Set.mem_insert α M))
  exact hmax.le_of_ge ⟨hΓM.trans (Set.subset_insert α.neg M),
    fun hb ↦ hmax.prop.2 (ProvableCO.cut hneg hb)⟩
    (Set.subset_insert α.neg M) (Set.mem_insert α.neg M)

/-! ### Closure Properties of Maximal Consistent Sets -/

namespace ProvableCO.MaxConsistent

/-- Membership in a maximal consistent set `M` coincides with provability from `M`. -/
theorem mem_iff_provable {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {α : FormulaCO sig} : α ∈ M ↔ ProvableCO M α := ⟨ProvableCO.ax, fun h ↦
  (hM.2 α).elim id fun hn ↦ (hM.1 (ProvableCO.negE h (ProvableCO.ax hn))).elim⟩

/-- Negation membership in a maximal consistent set `M`. -/
theorem neg_mem_iff {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {α : FormulaCO sig} : α.neg ∈ M ↔ α ∉ M :=
  ⟨fun hneg hα ↦ hM.1 (ProvableCO.negE (ProvableCO.ax hα) (ProvableCO.ax hneg)),
    fun hnα ↦ (hM.2 α).resolve_left hnα⟩

/-- Conjunction membership in a maximal consistent set `M`. -/
theorem and_mem_iff {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {α β : FormulaCO sig} : FormulaCO.and α β ∈ M ↔ α ∈ M ∧ β ∈ M := by
  simp only [mem_iff_provable hM]
  exact ⟨fun h ↦ ⟨.andEL h, .andER h⟩, fun ⟨h1, h2⟩ ↦ .andI h1 h2⟩

/-- Disjunction membership in a maximal consistent set `M`. -/
theorem or_mem_iff {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {α β : FormulaCO sig} : FormulaCO.or α β ∈ M ↔ α ∈ M ∨ β ∈ M :=
  ⟨fun hor ↦ by_contra fun hnot ↦ by
    rw [not_or, ← neg_mem_iff hM, ← neg_mem_iff hM] at hnot
    exact hM.1 (ProvableCO.orE (.ax hor)
      (.negE (.ax (Set.mem_insert α M)) (.ax (Set.mem_insert_of_mem α hnot.1)))
      (.negE (.ax (Set.mem_insert β M)) (.ax (Set.mem_insert_of_mem β hnot.2)))),
    fun h ↦ h.elim (fun hα ↦ (mem_iff_provable hM).mpr (.orIL (.ax hα)))
      (fun hβ ↦ (mem_iff_provable hM).mpr (.orIR (.ax hβ)))⟩

/-- Finite conjunction membership in a maximal consistent set `M`. -/
theorem bigAnd_mem_iff {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {l : List (FormulaCO sig)} : FormulaCO.bigAnd sig l ∈ M ↔ ∀ α ∈ l, α ∈ M := by
  simp only [mem_iff_provable hM, ProvableCO.bigAnd_iff]

/-- Finite disjunction membership in a maximal consistent set `M`. -/
theorem bigOr_mem_iff {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {l : List (FormulaCO sig)} : FormulaCO.bigOr sig l ∈ M ↔ ∃ α ∈ l, α ∈ M :=
  ⟨fun hor ↦ by_contra fun hnot ↦ by
    push Not at hnot
    exact hM.1 (ProvableCO.bigOrE (.ax hor) fun φ hφ ↦ .negE (.ax (Set.mem_insert φ M))
      (.ax (Set.mem_insert_of_mem φ ((neg_mem_iff hM).mpr (hnot φ hφ))))),
    fun ⟨_, hmem, hα⟩ ↦ (mem_iff_provable hM).mpr (ProvableCO.bigOrI hmem (.ax hα))⟩

/-- Counterfactual negation membership in `M` for a consistent antecedent `ant`. -/
theorem cf_neg_mem_iff {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {ant : List (Σ w : sig.Dom, sig.Ran w)} (hcons : IsConsistentAnt ant)
    {α : FormulaCO sig} : FormulaCO.cf ant α.neg ∈ M ↔ FormulaCO.cf ant α ∉ M :=
  ⟨fun hn hα ↦ hM.1 (.negE (.ax hα) (ProvableCO.cfExtrNeg hcons (.ax hn))),
    fun hnα ↦ (mem_iff_provable hM).mpr (ProvableCO.negCfE (.ax ((neg_mem_iff hM).mpr hnα)))⟩

/-- Counterfactual conjunction membership in `M`. -/
theorem cf_and_mem_iff {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {ant : List (Σ w : sig.Dom, sig.Ran w)} {α β : FormulaCO sig} :
    FormulaCO.cf ant (.and α β) ∈ M ↔ FormulaCO.cf ant α ∈ M ∧ FormulaCO.cf ant β ∈ M := by
  simp only [mem_iff_provable hM]
  exact ⟨fun h ↦ ⟨.cfExtrConjL h, .cfExtrConjR h⟩, fun ⟨h1, h2⟩ ↦ .cfAndI h1 h2⟩

/-- Counterfactual disjunction membership in `M`. -/
theorem cf_or_mem_iff {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {ant : List (Σ w : sig.Dom, sig.Ran w)} {α β : FormulaCO sig} :
    FormulaCO.cf ant (.or α β) ∈ M ↔ FormulaCO.cf ant α ∈ M ∨ FormulaCO.cf ant β ∈ M := by
  rw [mem_iff_provable hM, ProvableCO.cfOrDst_iff, ← mem_iff_provable hM, or_mem_iff hM]

end ProvableCO.MaxConsistent

private lemma existsUnique_eq {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    (w : sig.Dom) : ∃! x : sig.Ran w, FormulaCO.eq w x ∈ M := by
  obtain ⟨φ, hφ, hmem⟩ :=
    (hM.bigOr_mem_iff).mp ((hM.mem_iff_provable).mpr (ProvableCO.valDef M w))
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hφ
  exact ⟨x, hmem, fun x' hx' ↦ by_contra fun hne ↦ ((hM.neg_mem_iff).mp
    ((hM.mem_iff_provable).mpr (ProvableCO.valUnq (Ne.symm hne) (ProvableCO.ax hmem)))) hx'⟩

private lemma existsUnique_cf_eq {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {ant : List (Σ w : sig.Dom, sig.Ran w)} (hcons : IsConsistentAnt ant) (w : sig.Dom) :
    ∃! y : sig.Ran w, FormulaCO.cf ant (.eq w y) ∈ M := by
  obtain ⟨φ, hφ, hmem⟩ :=
    (hM.bigOr_mem_iff).mp ((hM.mem_iff_provable).mpr (ProvableCO.cfValDef M ant w))
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hφ
  exact ⟨y, hmem, fun y' hy' ↦ by_contra fun hne ↦ ((hM.cf_neg_mem_iff hcons).mp
    ((hM.mem_iff_provable).mpr (ProvableCO.cfUnq (Ne.symm hne) (ProvableCO.ax hmem)))) hy'⟩

/-! ### Canonical Assignment, Structural Functions, and Causal Graph -/

/-- The canonical assignment determined by a maximal consistent set `M`, mapping each `w` to the
unique value `x` with `w = x ∈ M`. -/
noncomputable def canonAssign (M : Set (FormulaCO sig)) (w : sig.Dom) : sig.Ran w := by
  classical exact if h : ∃ x : sig.Ran w, FormulaCO.eq w x ∈ M then h.choose
    else Classical.arbitrary (sig.Ran w)

theorem canonAssign_mem {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    (w : sig.Dom) : FormulaCO.eq w (canonAssign M w) ∈ M := by
  classical obtain ⟨x, hx, _⟩ := existsUnique_eq hM w
  have hex : ∃ x : sig.Ran w, FormulaCO.eq w x ∈ M := ⟨x, hx⟩
  rw [canonAssign, dite_eq_left hex]; exact hex.choose_spec

theorem canonAssign_eq_iff {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {w : sig.Dom} {x : sig.Ran w} : canonAssign M w = x ↔ FormulaCO.eq w x ∈ M := by
  refine ⟨fun heq ↦ heq ▸ canonAssign_mem hM w, fun hx ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_eq hM w
  exact (huniq _ (canonAssign_mem hM w)).trans (huniq _ hx).symm

/-- The canonical counterfactual structural value of `V` given values `u` on `Dom \ {V}`: the
unique `y` with `(antOfFinset (domEraseFinset sig V) u □→ V = y) ∈ M`. -/
noncomputable def canonCFVal (M : Set (FormulaCO sig)) (V : sig.Dom) (u : Assignment sig) :
    sig.Ran V := by
  classical exact if h : ∃ y : sig.Ran V,
      FormulaCO.cf (antOfFinset (domEraseFinset sig V) u) (.eq V y) ∈ M
    then h.choose else Classical.arbitrary (sig.Ran V)

theorem canonCFVal_mem {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    (V : sig.Dom) (u : Assignment sig) :
    FormulaCO.cf (antOfFinset (domEraseFinset sig V) u) (.eq V (canonCFVal M V u)) ∈ M := by
  classical obtain ⟨y, hy, _⟩ := existsUnique_cf_eq hM (isConsistentAnt_antOfFinset _ _) V
  have hex : ∃ y : sig.Ran V,
      FormulaCO.cf (antOfFinset (domEraseFinset sig V) u) (.eq V y) ∈ M := ⟨y, hy⟩
  rw [canonCFVal, dite_eq_left hex]; exact hex.choose_spec

theorem canonCFVal_eq_iff {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {V : sig.Dom} {u : Assignment sig} {y : sig.Ran V} :
    canonCFVal M V u = y ↔
      FormulaCO.cf (antOfFinset (domEraseFinset sig V) u) (.eq V y) ∈ M := by
  refine ⟨fun heq ↦ heq ▸ canonCFVal_mem hM V u, fun hy ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_cf_eq hM (isConsistentAnt_antOfFinset _ _) V
  exact (huniq _ (canonCFVal_mem hM V u)).trans (huniq _ hy).symm

/-- On `canonAssign M`, `canonCFVal` recovers `canonAssign M V`. -/
theorem canonCFVal_self {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    (V : sig.Dom) : canonCFVal M V (canonAssign M) = canonAssign M V := by
  refine (canonCFVal_eq_iff hM).mpr ((hM.mem_iff_provable).mpr ?_)
  refine ProvableCO.cfI (FormulaCO.isCfFree_eq V _) ?_ (ProvableCO.ax (canonAssign_mem hM V))
  refine ProvableCO.eqSeq_of_forall_mem fun p hp ↦ ?_
  obtain ⟨w, _, rfl⟩ := mem_antOfFinset_iff.mp hp; exact ProvableCO.ax (canonAssign_mem hM w)

/-- The canonical parent set of `V`: variables `X ≠ V` on whose coordinate `canonCFVal M V`
genuinely depends. -/
def canonPa (M : Set (FormulaCO sig)) (V : sig.Dom) : Set sig.Dom :=
  {X | X ≠ V ∧ ∃ u u' : Assignment sig,
    (∀ W ≠ X, u W = u' W) ∧ canonCFVal M V u ≠ canonCFVal M V u'}

/-- Membership characterization for `canonPa`. -/
theorem mem_canonPa_iff (M : Set (FormulaCO sig)) (V X : sig.Dom) :
    X ∈ canonPa M V ↔ X ≠ V ∧ ∃ u u' : Assignment sig,
      (∀ W ≠ X, u W = u' W) ∧ canonCFVal M V u ≠ canonCFVal M V u' := .rfl

/-- The canonical endogenous variable set: variables with nonempty canonical parent set. -/
def canonEndo (M : Set (FormulaCO sig)) : Set sig.Dom :=
  {V | (canonPa M V).Nonempty}

/-- Membership characterization for `canonEndo`. -/
theorem mem_canonEndo_iff (M : Set (FormulaCO sig)) (V : sig.Dom) :
    V ∈ canonEndo M ↔ (canonPa M V).Nonempty := .rfl

private lemma canonCFVal_eq_of_agree_erase {M : Set (FormulaCO sig)}
    (hM : ProvableCO.MaxConsistent M) (V : sig.Dom) {u u' : Assignment sig}
    (hagree : ∀ w ∈ domEraseFinset sig V, u w = u' w) :
    canonCFVal M V u = canonCFVal M V u' := by
  symm; refine (canonCFVal_eq_iff hM).mpr ((hM.mem_iff_provable).mpr
    ((ProvableCO.cfRplA_subset_iff (Γ := M) (ant₁ := antOfFinset (domEraseFinset sig V) u)
      (ant₂ := antOfFinset (domEraseFinset sig V) u') ?_ ?_).mp
      (ProvableCO.ax (canonCFVal_mem hM V u)))) <;>
    intro p hp <;> obtain ⟨w, hw, rfl⟩ := mem_antOfFinset_iff.mp hp <;>
    exact mem_antOfFinset_iff.mpr ⟨w, hw, by rw [hagree w hw]⟩

private lemma canonCFVal_eq_of_diff_finset {M : Set (FormulaCO sig)}
    (hM : ProvableCO.MaxConsistent M) (V : sig.Dom) :
    ∀ (S : Finset sig.Dom) (u u' : Assignment sig),
      (∀ X ∈ S, X ∈ domEraseFinset sig V ∧ X ∉ canonPa M V) →
      (∀ W ∈ domEraseFinset sig V, W ∉ S → u W = u' W) →
      canonCFVal M V u = canonCFVal M V u' := by
  classical
  intro S; induction S using Finset.induction_on with
  | empty =>
    exact fun _ _ _ h ↦ canonCFVal_eq_of_agree_erase hM V fun w hw ↦
      h w hw (Finset.notMem_empty w)
  | @insert X S _ ih =>
    intro u u' hS hagree
    let v : Assignment sig := Function.update u X (u' X)
    have hX := hS X (Finset.mem_insert_self X S)
    have huv : canonCFVal M V u = canonCFVal M V v := by_contra fun hne ↦
      hX.2 ⟨mem_domEraseFinset.mp hX.1, u, v,
        fun W hWX ↦ (Function.update_of_ne hWX (u' X) u).symm, hne⟩
    refine huv.trans (ih v u' (fun Y hY ↦ hS Y (Finset.mem_insert_of_mem hY)) fun W hWV hWS ↦ ?_)
    by_cases hWX : W = X; · subst hWX; simp [v]
    · simp [v, Function.update_of_ne hWX,
        hagree W hWV fun hm ↦ (Finset.mem_insert.mp hm).elim hWX hWS]

/-- `canonCFVal M V` depends only on coordinates in `canonPa M V`. -/
theorem canonCFVal_eq_of_agree_pa {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    (V : sig.Dom) {u u' : Assignment sig} (hagree : ∀ p ∈ canonPa M V, u p = u' p) :
    canonCFVal M V u = canonCFVal M V u' := by
  classical
  let S : Finset sig.Dom := (domEraseFinset sig V).filter (fun X ↦ u X ≠ u' X)
  exact canonCFVal_eq_of_diff_finset hM V S u u'
    (fun X hX ↦ let h := Finset.mem_filter.mp hX; ⟨h.1, fun hp ↦ h.2 (hagree X hp)⟩)
    (fun W hWV hWS ↦ not_not.mp fun hne ↦ hWS (Finset.mem_filter.mpr ⟨hWV, hne⟩))

/-- Variables outside `canonEndo M` evaluate identically to `canonAssign M V`. -/
theorem canonCFVal_eq_canonAssign_of_not_mem_canonEndo {M : Set (FormulaCO sig)}
    (hM : ProvableCO.MaxConsistent M) {V : sig.Dom} (hV : V ∉ canonEndo M) (u : Assignment sig) :
    canonCFVal M V u = canonAssign M V := by
  have hpa : canonPa M V = ∅ := Set.not_nonempty_iff_eq_empty.mp hV
  exact (canonCFVal_eq_of_agree_pa hM V fun p hp ↦ (hpa ▸ hp).elim).trans (canonCFVal_self hM V)

private lemma mem_affectsDisjuncts_of {X Y : sig.Dom} {Z : Finset sig.Dom} {s : Assignment sig}
    {x x' : sig.Ran X} {y y' : sig.Ran Y} (hX : X ∉ Z) (hY : Y ∉ Z) (hxx' : x ≠ x')
    (hyy' : y ≠ y') :
    FormulaCO.cf (antOfFinset Z s)
        (.and (.cf [⟨X, x⟩] (.eq Y y)) (.cf [⟨X, x'⟩] (.eq Y y'))) ∈
      affectsDisjuncts sig X Y := by
  classical
  have hsub : Z ⊆ (Finset.univ.erase X).erase Y := fun w hw ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ hY (h ▸ hw), Finset.mem_erase.mpr ⟨fun h ↦ hX (h ▸ hw), Finset.mem_univ w⟩⟩
  change FormulaCO.cf (antOfFinset Z s)
      (.and (.cf [⟨X, x⟩] (.eq Y y)) (.cf [⟨X, x'⟩] (.eq Y y'))) ∈
    ((Finset.univ.erase X).erase Y).powerset.toList.flatMap fun Z₀ ↦
      (allAssignmentsList sig).flatMap fun s₀ ↦
        (Finset.univ : Finset (sig.Ran X)).toList.flatMap fun x₀ ↦
          ((Finset.univ : Finset (sig.Ran X)).erase x₀).toList.flatMap fun x₁ ↦
            (Finset.univ : Finset (sig.Ran Y)).toList.flatMap fun y₀ ↦
              ((Finset.univ : Finset (sig.Ran Y)).erase y₀).toList.map fun y₁ ↦
                .cf (antOfFinset Z₀ s₀) (.and (.cf [⟨X, x₀⟩] (.eq Y y₀)) (.cf [⟨X, x₁⟩] (.eq Y y₁)))
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_powerset,
    Finset.mem_erase, Finset.mem_univ, and_true, mem_allAssignmentsList, true_and]
  exact ⟨Z, hsub, s, x, x', hxx'.symm, y, y', hyy'.symm, rfl⟩

/-- Every canonical parent relation `X ∈ canonPa M V` yields `(affects sig X V) ∈ M`. -/
theorem mem_affects_of_mem_canonPa {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {X V : sig.Dom} (hX : X ∈ canonPa M V) : affects sig X V ∈ M := by
  classical
  obtain ⟨hne, u, u', hagree, hval⟩ := hX
  let Z : Finset sig.Dom := (domEraseFinset sig V).erase X
  have hXZ : X ∉ Z := Finset.notMem_erase X _
  have hVZ : V ∉ Z := fun h ↦ (mem_domEraseFinset.mp (Finset.mem_of_mem_erase h)) rfl
  have hxx' : u X ≠ u' X := fun hux ↦ hval (canonCFVal_eq_of_agree_erase hM V fun w hw ↦
    if hwx : w = X then hwx ▸ hux else hagree w hwx)
  have hrpl (s : Assignment sig) (hs : ∀ w ∈ Z, u w = s w) :
      ProvableCO M (.cf (antOfFinset Z u ++ [⟨X, s X⟩]) (.eq V (canonCFVal M V s))) := by
    refine (ProvableCO.cfRplA_subset_iff (Γ := M) ?_ ?_).mp (ProvableCO.ax (canonCFVal_mem hM V s))
    · intro p hp; rcases List.mem_append.mp hp with hpZ | hpX
      · obtain ⟨w, hw, rfl⟩ := mem_antOfFinset_iff.mp hpZ
        exact mem_antOfFinset_iff.mpr ⟨w, Finset.mem_of_mem_erase hw, by rw [hs w hw]⟩
      · rw [List.mem_singleton.mp hpX]
        exact mem_antOfFinset_iff.mpr ⟨X, mem_domEraseFinset.mpr hne, rfl⟩
    · intro p hp; obtain ⟨w, hw, rfl⟩ := mem_antOfFinset_iff.mp hp
      by_cases hwx : w = X; · subst hwx; exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ (mem_antOfFinset_iff.mpr
          ⟨w, Finset.mem_erase.mpr ⟨hwx, hw⟩, by rw [hs w (Finset.mem_erase.mpr ⟨hwx, hw⟩)]⟩)
  have hdisj (x : sig.Ran X) : Disjoint (antVars (antOfFinset Z u)) (antVars [⟨X, x⟩]) := by
    rw [antVars_antOfFinset, Set.disjoint_left]; intro w hwZ hwX
    obtain ⟨_, hwmem⟩ := mem_antVars_iff.mp hwX
    cases List.mem_singleton.mp hwmem; exact hXZ (Finset.mem_coe.mp hwZ)
  exact (hM.mem_iff_provable).mpr (affects_def sig X V ▸ ProvableCO.bigOrI
    (mem_affectsDisjuncts_of hXZ hVZ hxx' hval) (ProvableCO.cfAndI
      (ProvableCO.cfExp (hdisj (u X)) (hrpl u fun _ _ ↦ rfl))
      (ProvableCO.cfExp (hdisj (u' X))
        (hrpl u' fun w hw ↦ hagree w (Finset.ne_of_mem_erase hw)))))

private lemma extract_cycle_list_aux {V : Type*} {adj : V → V → Prop} (hlf : ∀ y, ¬ adj y y) :
    ∀ n : ℕ, ∀ xs : List V, xs.length = n → ∀ hpos : 0 < xs.length,
      (∀ (i : ℕ) (hi : i + 1 < xs.length), adj xs[i] xs[i + 1]) →
      adj (xs[xs.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)) (xs[0]'hpos) →
      ∃ ys : List V, ys.Nodup ∧ 2 ≤ ys.length ∧
        (∀ (i : ℕ) (hi : i + 1 < ys.length), adj ys[i] ys[i + 1]) ∧
        ∀ h0 : 0 < ys.length,
          adj (ys[ys.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)) (ys[0]'h0) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hlen hpos hchain hclose
    by_cases hnd : xs.Nodup
    · refine ⟨xs, hnd, ?_, hchain, fun _ ↦ hclose⟩
      by_contra hlt; have hlen1 : xs.length = 1 := by omega
      exact hlf (xs[0]'hpos) (by simpa [hlen1] using hclose)
    · have hinj : ¬ Function.Injective (fun i : Fin xs.length ↦ xs[i]) :=
        mt List.nodup_iff_injective_getElem.mpr hnd
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨a, b, heq, hne⟩ := hinj
      obtain ⟨i, j, hij, heqij⟩ : ∃ i j : Fin xs.length, i.1 < j.1 ∧ xs[i] = xs[j] :=
        (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
          (fun h ↦ ⟨a, b, h, heq⟩) (fun h ↦ ⟨b, a, h, heq.symm⟩)
      let ys : List V := (xs.drop i.1).take (j.1 - i.1)
      have hyslen : ys.length = j.1 - i.1 := by
        simp only [ys, List.length_take, List.length_drop]; have := j.isLt; omega
      have hysget (k : ℕ) (hk : k < ys.length) : ys[k]'hk = xs[i.1 + k]'(by omega) := by
        simp [ys, List.getElem_take, List.getElem_drop]
      refine ih ys.length (by have := j.isLt; omega) ys rfl (by omega) (fun k hk ↦ ?_) ?_
      · rw [hysget k (by omega), hysget (k + 1) hk]; exact hchain (i.1 + k) (by omega)
      · rw [hysget (ys.length - 1) (Nat.sub_lt (by omega) Nat.zero_lt_one), hysget 0 (by omega)]
        have hstep := hchain (j.1 - 1) (by have := j.isLt; omega)
        have hjj : j.1 - 1 + 1 = j.1 := by omega
        have hidx1 : i.1 + (ys.length - 1) = j.1 - 1 := by omega
        have heqij' : xs[i.1] = xs[j.1] := heqij
        simp only [hidx1, Nat.add_zero]; rw [heqij']; simpa [hjj] using hstep

private lemma extract_nodup_cycle_of_transGen {V : Type*} {adj : V → V → Prop}
    (hlf : ∀ y, ¬ adj y y) {x : V} (hxx : TransGen adj x x) :
    ∃ ys : List V, ys.Nodup ∧ 2 ≤ ys.length ∧
      (∀ (i : ℕ) (hi : i + 1 < ys.length), adj ys[i] ys[i + 1]) ∧
      ∀ h0 : 0 < ys.length, adj (ys[ys.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)) (ys[0]'h0) := by
  have hlist : ∀ {a b : V}, TransGen adj a b → ∃ (xs : List V) (hpos : 0 < xs.length),
      xs[0]'hpos = a ∧ (∀ (i : ℕ) (hi : i + 1 < xs.length), adj xs[i] xs[i + 1]) ∧
      adj (xs[xs.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)) b := by
    intro a b hab; induction hab with
    | single hac => exact ⟨[a], by simp, rfl, fun _ hi ↦ by simp at hi, hac⟩
    | @tail b c _ hbc ih =>
      obtain ⟨xs, hpos, hhead, hchain, hclose⟩ := ih
      refine ⟨xs ++ [b], by simp, ?_, fun i hi ↦ ?_, ?_⟩
      · rw [List.getElem_append_left hpos, hhead]
      · simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < xs.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact hchain i hlt
        · obtain rfl : i = xs.length - 1 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simpa [show xs.length - 1 + 1 - xs.length = 0 by omega] using hclose
      · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
          List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]; exact hbc
  obtain ⟨xs, hpos, hhead, hchain, hclose⟩ := hlist hxx
  exact extract_cycle_list_aux hlf xs.length xs rfl hpos hchain (hhead ▸ hclose)

/-- The canonical structural equation system determined by a maximal consistent set `M`. -/
noncomputable def canonEqns (M : Set (FormulaCO sig)) (hM : ProvableCO.MaxConsistent M) :
    CausalEqns sig where
  endo := canonEndo M
  pa := canonPa M
  self_not_mem_pa _ h := h.1 rfl
  pa_exo _ hV := Set.not_nonempty_iff_eq_empty.mp hV
  fn V u := by
    classical exact if V ∈ canonEndo M then canonCFVal M V u else Classical.arbitrary (sig.Ran V)
  fn_dep V u u' hagree := by
    classical split_ifs; exacts [canonCFVal_eq_of_agree_pa hM V hagree, rfl]
  fn_exo V hV u := by classical simp [hV]

@[simp] theorem canonEqns_endo (M : Set (FormulaCO sig)) (hM : ProvableCO.MaxConsistent M) :
    (canonEqns M hM).endo = canonEndo M := rfl

@[simp] theorem canonEqns_pa (M : Set (FormulaCO sig)) (hM : ProvableCO.MaxConsistent M) :
    (canonEqns M hM).pa = canonPa M := rfl

@[simp] theorem canonEqns_fn_of_mem {M : Set (FormulaCO sig)}
    {hM : ProvableCO.MaxConsistent M} {V : sig.Dom} (hV : V ∈ canonEndo M) (u : Assignment sig) :
    (canonEqns M hM).fn V u = canonCFVal M V u := by classical simp [canonEqns, hV]

/-- Recursiveness of `canonEqns M hM`, proved via `ProvableCO.recur` on a minimal cycle. -/
theorem canonEqns_isRecursive (M : Set (FormulaCO sig)) (hM : ProvableCO.MaxConsistent M) :
    (canonEqns M hM).IsRecursive := by
  rw [CausalEqns.isRecursive_iff]; intro x hxx
  obtain ⟨xs, hnd, hlen, hchain, hclose⟩ := extract_nodup_cycle_of_transGen
    (fun y hy ↦ (canonEqns M hM).self_not_mem_pa y ((CausalEqns.causalDigraph_adj _ y y).mp hy)) hxx
  exact hM.1 (ProvableCO.negE (ProvableCO.ax (mem_affects_of_mem_canonPa hM
    ((CausalEqns.causalDigraph_adj _ _ _).mp (hclose (by omega)))))
    (ProvableCO.recur xs hnd hlen fun i hi ↦ ProvableCO.ax (mem_affects_of_mem_canonPa hM
      ((CausalEqns.causalDigraph_adj _ _ _).mp (hchain i hi)))))

/-- Compatibility of `canonAssign M` with `canonEqns M hM`. -/
theorem canonEqns_compatible (M : Set (FormulaCO sig)) (hM : ProvableCO.MaxConsistent M) :
    (canonEqns M hM).Compatible (canonAssign M) := fun V hV ↦ by
  rw [canonEqns_endo] at hV; rw [canonEqns_fn_of_mem hV, canonCFVal_self hM V]

/-- The canonical recursive causal state `(canonAssign M, canonEqns M hM)` associated with a
maximal consistent set `M`. -/
noncomputable def canonState (M : Set (FormulaCO sig)) (hM : ProvableCO.MaxConsistent M) :
    RecCausalState sig where
  assign := canonAssign M
  eqns := canonEqns M hM
  isRec := canonEqns_isRecursive M hM
  compat := canonEqns_compatible M hM

@[simp] theorem canonState_assign (M : Set (FormulaCO sig)) (hM : ProvableCO.MaxConsistent M) :
    (canonState M hM).assign = canonAssign M := rfl

@[simp] theorem canonState_eqns (M : Set (FormulaCO sig)) (hM : ProvableCO.MaxConsistent M) :
    (canonState M hM).eqns = canonEqns M hM := rfl

/-! ### Truth Lemma and Completeness (`completeness_co`) -/

private lemma isConsistentAnt_antDiff_append {ant₁ ant₂ : List (Σ w : sig.Dom, sig.Ran w)}
    (h₁ : IsConsistentAnt ant₁) (h₂ : IsConsistentAnt ant₂) :
    IsConsistentAnt (antDiff ant₁ ant₂ ++ ant₂) := fun p hp q hq hpq ↦ by
  rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_append.mp hq with hq | hq
  exacts [h₁ p (mem_antDiff_iff.mp hp).1 q (mem_antDiff_iff.mp hq).1 hpq,
    ((mem_antDiff_iff.mp hp).2 (hpq ▸ List.mem_map_of_mem hq)).elim,
    ((mem_antDiff_iff.mp hq).2 (hpq ▸ List.mem_map_of_mem hp)).elim, h₂ p hp q hq hpq]

private lemma cfRplA_antOfFinset_insert [DecidableEq sig.Dom] {Γ : Set (FormulaCO sig)}
    {ant : List (Σ w : sig.Dom, sig.Ran w)} {q : sig.Dom} {S : Finset sig.Dom}
    (hqS : q ∉ S) {u u' : Assignment sig} {x : sig.Ran q}
    (huq : u q = x) (huS : ∀ w ∈ S, u w = u' w) {φ : FormulaCO sig}
    (h : ProvableCO Γ (.cf ((ant ++ antOfFinset S u') ++ [⟨q, x⟩]) φ)) :
    ProvableCO Γ (.cf (ant ++ antOfFinset (insert q S) u) φ) := by
  refine (ProvableCO.cfRplA_subset_iff ?_ ?_).mp h
  · intro p hp; rcases List.mem_append.mp hp with hpa | hpin
    · exact List.mem_append_left _ (List.mem_append_left _ hpa)
    · obtain ⟨w, hw, rfl⟩ := mem_antOfFinset_iff.mp hpin
      rcases Finset.mem_insert.mp hw with rfl | hwS
      exacts [List.mem_append_right _ (by rw [huq]; exact List.mem_cons_self),
        List.mem_append_left _ (List.mem_append_right _
          (mem_antOfFinset_iff.mpr ⟨w, hwS, by rw [huS w hwS]⟩))]
  · intro p hp; rcases List.mem_append.mp hp with hp' | hpq
    · rcases List.mem_append.mp hp' with hpa | hpS
      · exact List.mem_append_left _ hpa
      · obtain ⟨w, hw, rfl⟩ := mem_antOfFinset_iff.mp hpS
        exact List.mem_append_right _ (mem_antOfFinset_iff.mpr
          ⟨w, Finset.mem_insert_of_mem hw, by rw [huS w hw]⟩)
    · rw [List.mem_singleton.mp hpq]; exact List.mem_append_right _
        (mem_antOfFinset_iff.mpr ⟨q, Finset.mem_insert_self q S, by rw [huq]⟩)

private lemma cf_extend_eqs {M : Set (FormulaCO sig)} {ant : List (Σ w : sig.Dom, sig.Ran w)}
    (P : Finset sig.Dom) (u₀ : Assignment sig)
    (hp : ∀ p ∈ P, ProvableCO M (.cf ant (.eq p (u₀ p)))) : ∀ {θ : FormulaCO sig}, θ.IsCfFree →
      ProvableCO M (.cf ant θ) → ProvableCO M (.cf (ant ++ antOfFinset P u₀) θ) := by
  classical induction P using Finset.induction_on with
  | empty => exact fun _ hθ ↦ by simpa [antOfFinset_empty] using hθ
  | @insert q P hqP ih =>
    intro θ hcf hθ
    have hp' : ∀ p ∈ P, ProvableCO M (.cf ant (.eq p (u₀ p))) :=
      fun p hpP ↦ hp p (Finset.mem_insert_of_mem hpP)
    exact cfRplA_antOfFinset_insert hqP rfl (fun _ _ ↦ rfl) (ProvableCO.cfCmp hcf
      (ih hp' (FormulaCO.isCfFree_eq q (u₀ q)) (hp q (Finset.mem_insert_self q P)))
      (ih hp' hcf hθ))

private lemma cf_extend_vars {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {ant : List (Σ w : sig.Dom, sig.Ran w)} (R : Finset sig.Dom) (u₀ : Assignment sig)
    {V : sig.Dom} {y : sig.Ran V} (hV : ProvableCO M (.cf ant (.eq V y))) :
    ∃ u : Assignment sig, (∀ w ∉ R, u w = u₀ w) ∧
      ProvableCO M (.cf (ant ++ antOfFinset R u) (.eq V y)) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨u₀, fun _ _ ↦ rfl, by simpa [antOfFinset_empty] using hV⟩
  | @insert q R hqR ih =>
    obtain ⟨u', hu', hV'⟩ := ih
    let ant' := ant ++ antOfFinset R u'
    obtain ⟨φ, hφ, hmem⟩ := (hM.bigOr_mem_iff).mp ((hM.mem_iff_provable).mpr
      (ProvableCO.cfValDef M ant' q))
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hφ
    refine ⟨Function.update u' q x, fun w hw ↦ ?_, cfRplA_antOfFinset_insert hqR
      (Function.update_self q x u')
      (fun w hwR ↦ Function.update_of_ne (fun (h : w = q) ↦ hqR (h ▸ hwR)) x u')
      (ProvableCO.cfCmp (FormulaCO.isCfFree_eq V y) (ProvableCO.ax hmem) hV')⟩
    have hwq : w ≠ q := fun h ↦ hw (h ▸ Finset.mem_insert_self q R)
    rw [Function.update_of_ne hwq, hu' w fun h ↦ hw (Finset.mem_insert_of_mem h)]

private lemma canonState_intervene_assign_eq {M : Set (FormulaCO sig)}
    (hM : ProvableCO.MaxConsistent M) :
    ∀ (V : sig.Dom) {ant : List (Σ w : sig.Dom, sig.Ran w)}, IsConsistentAnt ant →
      ∀ y : sig.Ran V, FormulaCO.cf ant (.eq V y) ∈ M →
      (interveneState ant (canonState M hM)).assign V = y := by
  classical
  intro V
  refine (wellFounded_transGen_of_isRecursive (canonEqns_isRecursive M hM)).induction
    (C := fun V ↦ ∀ {ant : List (Σ w : sig.Dom, sig.Ran w)}, IsConsistentAnt ant →
      ∀ y : sig.Ran V, FormulaCO.cf ant (.eq V y) ∈ M →
      (interveneState ant (canonState M hM)).assign V = y) V fun V ih ant hcons y hy ↦ ?_
  by_cases hVant : V ∈ antVars ant
  · obtain ⟨x, hx⟩ := mem_antVars_iff.mp hVant
    obtain ⟨_, _, huniq⟩ := existsUnique_cf_eq hM hcons V
    have hxy : x = y :=
      (huniq _ ((hM.mem_iff_provable).mpr (ProvableCO.cfEff hx))).trans (huniq _ hy).symm
    rw [interveneState_assign, interveneAssign_eq,
      (antToMap_eq_some_iff hcons V x).mpr hx, hxy]
  · let st := canonState M hM; let u₀ : Assignment sig := (interveneState ant st).assign
    let P : Finset sig.Dom := ((canonEqns M hM).pa V).toFinset.filter (fun p ↦ p ∉ antVars ant)
    have hP : ∀ p ∈ P, ProvableCO M (.cf ant (.eq p (u₀ p))) := fun p hp ↦ by
      simp only [P, Finset.mem_filter, Set.mem_toFinset] at hp
      obtain ⟨z, hz, _⟩ := existsUnique_cf_eq hM hcons p
      have hpz : u₀ p = z :=
        ih p (TransGen.single ((CausalEqns.causalDigraph_adj _ p V).mpr hp.1)) hcons z hz
      rw [hpz]; exact ProvableCO.ax hz
    have h1 := cf_extend_eqs P u₀ hP (FormulaCO.isCfFree_eq V y) (ProvableCO.ax hy)
    let R : Finset sig.Dom := ((domEraseFinset sig V).filter (fun w ↦ w ∉ antVars ant)) \ P
    obtain ⟨u, hu, h2⟩ := cf_extend_vars hM R u₀ h1
    have hu_ant {w x} (hx : ⟨w, x⟩ ∈ ant) : u w = x := by
      have hwR : w ∉ R := fun hR ↦
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2 (mem_antVars_iff.mpr ⟨x, hx⟩)
      rw [hu w hwR]; simp only [u₀, interveneState_assign]
      rw [interveneAssign_eq, (antToMap_eq_some_iff hcons w x).mpr hx]
    have hfull : ProvableCO M (.cf (antOfFinset (domEraseFinset sig V) u) (.eq V y)) := by
      refine (ProvableCO.cfRplA_subset_iff ?_ ?_).mp h2
      · intro p hp; obtain ⟨w, hw, rfl⟩ := mem_antOfFinset_iff.mp hp
        by_cases hwA : w ∈ antVars ant
        · obtain ⟨x, hx⟩ := mem_antVars_iff.mp hwA
          exact List.mem_append_left _ (List.mem_append_left _ (hu_ant hx ▸ hx))
        · by_cases hwP : w ∈ P
          · have hwR : w ∉ R := fun hR ↦ (Finset.mem_sdiff.mp hR).2 hwP
            exact List.mem_append_left _ (List.mem_append_right _
              (mem_antOfFinset_iff.mpr ⟨w, hwP, hu w hwR ▸ rfl⟩))
          · exact List.mem_append_right _ (mem_antOfFinset_iff.mpr
              ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hw, hwA⟩, hwP⟩, rfl⟩)
      · intro p hp; rcases List.mem_append.mp hp with hp | hpR
        · rcases List.mem_append.mp hp with hpa | hpP
          · exact mem_antOfFinset_iff.mpr ⟨p.1, mem_domEraseFinset.mpr fun h ↦
              hVant (h ▸ mem_antVars_iff.mpr ⟨p.2, hpa⟩),
              Sigma.ext rfl (heq_of_eq (hu_ant hpa).symm)⟩
          · obtain ⟨q, hqP, rfl⟩ := mem_antOfFinset_iff.mp hpP
            have hqpa : q ∈ (canonEqns M hM).pa V :=
              Set.mem_toFinset.mp (Finset.mem_filter.mp hqP).1
            have hqR : q ∉ R := fun hR ↦ (Finset.mem_sdiff.mp hR).2 hqP
            exact mem_antOfFinset_iff.mpr ⟨q, mem_domEraseFinset.mpr fun h ↦
              (canonEqns M hM).self_not_mem_pa V (h ▸ hqpa), by rw [hu q hqR]⟩
        · obtain ⟨q, hqR, rfl⟩ := mem_antOfFinset_iff.mp hpR
          exact mem_antOfFinset_iff.mpr
            ⟨q, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hqR).1).1, rfl⟩
    have hval : canonCFVal M V u = y :=
      (canonCFVal_eq_iff hM).mpr ((hM.mem_iff_provable).mpr hfull)
    have hval₀ : canonCFVal M V u₀ = y := (canonCFVal_eq_of_agree_pa hM V fun p hp ↦ by
      refine hu p fun hpR ↦ ?_
      simp only [R, Finset.mem_sdiff, Finset.mem_filter, P, canonEqns_pa] at hpR
      exact hpR.2 ⟨Set.mem_toFinset.mpr hp, hpR.1.2⟩).symm.trans hval
    have hVeq : u₀ V = if V ∈ st.eqns.endo then st.eqns.fn V u₀ else st.assign V := by
      simp only [u₀, interveneState_assign]
      rw [interveneAssign_eq st.eqns st.isRec,
        (antToMap_eq_none_iff_not_mem_antVars ant V).mpr hVant]
    change u₀ V = y; rw [hVeq]; split_ifs with hVendo
    · rw [canonState_eqns, canonEqns_endo] at hVendo
      rw [canonState_eqns, canonEqns_fn_of_mem hVendo, hval₀]
    · rw [canonState_eqns, canonEqns_endo] at hVendo
      rw [canonState_assign, ← canonCFVal_eq_canonAssign_of_not_mem_canonEndo hM hVendo u, hval]

private lemma modelsGCT_or_singleton {α β : FormulaCO sig} {st : RecCausalState sig} :
    (FormulaCO.or α β).ModelsGCT {st} ↔ α.ModelsGCT {st} ∨ β.ModelsGCT {st} := by
  refine ⟨fun ⟨T₁, T₂, hU, h1, h2⟩ ↦ ?_, fun h ↦ h.elim
    (fun hα ↦ ⟨{st}, ∅, Set.union_empty {st}, hα, β.modelsGCT_empty⟩)
    (fun hβ ↦ ⟨∅, {st}, Set.empty_union {st}, α.modelsGCT_empty, hβ⟩)⟩
  rcases Set.mem_union st T₁ T₂ |>.mp (hU ▸ Set.mem_singleton st) with hst₁ | hst₂
  exacts [Or.inl (α.modelsGCT_mono (Set.singleton_subset_iff.mpr hst₁) h1),
    Or.inr (β.modelsGCT_mono (Set.singleton_subset_iff.mpr hst₂) h2)]

private lemma cf_ant_cf_mem_iff {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    {ant₁ ant₂ : List (Σ w : sig.Dom, sig.Ran w)} (h₁ : IsConsistentAnt ant₁)
    (h₂ : IsConsistentAnt ant₂) {α : FormulaCO sig} :
    FormulaCO.cf ant₁ (.cf ant₂ α) ∈ M ↔ FormulaCO.cf (antDiff ant₁ ant₂ ++ ant₂) α ∈ M := by
  refine ⟨fun h ↦ (hM.mem_iff_provable).mpr (ProvableCO.cfExtr h₁ (ProvableCO.ax h)), fun h ↦ ?_⟩
  by_contra hnot
  have h1 := (hM.cf_neg_mem_iff h₁).mpr hnot
  have h2 : ProvableCO M (FormulaCO.cf ant₁ (.cf ant₂ (.neg α))) :=
    ProvableCO.cfRplC (ProvableCO.ax h1) (ProvableCO.negCfE (ProvableCO.ax (Set.mem_singleton _)))
  exact ((hM.cf_neg_mem_iff (isConsistentAnt_antDiff_append h₁ h₂)).mp
    ((hM.mem_iff_provable).mpr (ProvableCO.cfExtr h₁ h2))) h

/-- Counterfactual truth lemma over the canonical state `canonState M hM`. -/
theorem truthLemma_cf {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    (α : FormulaCO sig) {ant : List (Σ w : sig.Dom, sig.Ran w)} (hcons : IsConsistentAnt ant) :
    FormulaCO.cf ant α ∈ M ↔ α.ModelsGCT {interveneState ant (canonState M hM)} := by
  induction α generalizing ant with
  | eq w x =>
    simp only [FormulaCO.modelsGCT_eq, Set.mem_singleton_iff, forall_eq]
    refine ⟨canonState_intervene_assign_eq hM w hcons x, fun heq ↦ ?_⟩
    obtain ⟨z, hz, _⟩ := existsUnique_cf_eq hM hcons w
    exact ((canonState_intervene_assign_eq hM w hcons z hz).symm.trans heq) ▸ hz
  | neg β ih => rw [hM.cf_neg_mem_iff hcons, ih hcons, FormulaCO.modelsGCT_neg_singleton]
  | and β γ ih1 ih2 => rw [hM.cf_and_mem_iff, ih1 hcons, ih2 hcons, FormulaCO.modelsGCT_and]
  | or β γ ih1 ih2 => rw [hM.cf_or_mem_iff, ih1 hcons, ih2 hcons, modelsGCT_or_singleton]
  | cf ant₂ β ih =>
    rw [FormulaCO.modelsGCT_cf]
    by_cases h₂ : IsConsistentAnt ant₂
    · have hsing : interveneGenCausalTeam ant₂ {interveneState ant (canonState M hM)} =
          {interveneState (antDiff ant ant₂ ++ ant₂) (canonState M hM)} := by
        rw [interveneGenCausalTeam, Set.image_singleton,
          interveneState_interveneState_of_consistent hcons h₂]
      rw [cf_ant_cf_mem_iff hM hcons h₂, hsing, ih (isConsistentAnt_antDiff_append hcons h₂)]
      exact ⟨fun h _ ↦ h, fun h ↦ h h₂⟩
    · have hmem : FormulaCO.cf ant (.cf ant₂ β) ∈ M := (hM.mem_iff_provable).mpr
        (ProvableCO.cf_of_empty_provable ant (ProvableCO.exFalsoCf β h₂))
      exact ⟨fun _ hcons₂ ↦ (h₂ hcons₂).elim, fun _ ↦ hmem⟩

private lemma interveneState_nil (st : RecCausalState sig) : interveneState [] st = st := by
  classical
  refine RecCausalState.ext (interveneAssign_eq_self_of_compatible st.isRec isConsistentAnt_nil
    st.compat fun _ h ↦ (List.not_mem_nil h).elim) ?_
  rw [interveneState_eqns, interveneEqns_nil]; ext1
  · rw [CausalEqns.restrictEndo_endo, Set.sdiff_empty]
  · funext w; by_cases hw : w ∈ st.eqns.endo
    · rw [CausalEqns.restrictEndo_pa_of_mem ⟨hw, Set.notMem_empty w⟩]
    · rw [(st.eqns.restrictEndo ∅).pa_exo w
        (by rw [CausalEqns.restrictEndo_endo, Set.sdiff_empty]; exact hw), st.eqns.pa_exo w hw]
  · funext w s; by_cases hw : w ∈ st.eqns.endo
    · rw [CausalEqns.restrictEndo_fn_of_mem ⟨hw, Set.notMem_empty w⟩]
    · rw [(st.eqns.restrictEndo ∅).fn_exo w
        (by rw [CausalEqns.restrictEndo_endo, Set.sdiff_empty]; exact hw), st.eqns.fn_exo w hw]

private lemma cf_nil_mem_iff {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    (α : FormulaCO sig) : FormulaCO.cf [] α ∈ M ↔ α ∈ M := by
  induction α with
  | eq w x =>
    have mk_cf {y} (h : FormulaCO.eq w y ∈ M) : FormulaCO.cf [] (.eq w y) ∈ M :=
      (hM.mem_iff_provable).mpr (ProvableCO.cfI (FormulaCO.isCfFree_eq w y)
        (FormulaCO.eqSeq_nil.symm ▸ ProvableCO.top M) (ProvableCO.ax h))
    refine ⟨fun hcf ↦ ?_, mk_cf⟩
    obtain ⟨z, hz, _⟩ := existsUnique_eq hM w
    obtain ⟨_, _, huniq⟩ := existsUnique_cf_eq hM isConsistentAnt_nil w
    exact ((huniq _ hcf).trans (huniq _ (mk_cf hz)).symm) ▸ hz
  | neg β ih => rw [hM.cf_neg_mem_iff isConsistentAnt_nil, ih, hM.neg_mem_iff]
  | and β γ ih1 ih2 => rw [hM.cf_and_mem_iff, ih1, ih2, hM.and_mem_iff]
  | or β γ ih1 ih2 => rw [hM.cf_or_mem_iff, ih1, ih2, hM.or_mem_iff]
  | cf ant₂ β =>
    exact ⟨fun h ↦ (hM.mem_iff_provable).mpr ((ProvableCO.cfRplA_subset_iff
      (fun _ ↦ List.mem_append_right _) fun _ hp ↦ (List.mem_append.mp hp).elim
        (fun h0 ↦ (List.not_mem_nil (mem_antDiff_iff.mp h0).1).elim) id).mp
      (ProvableCO.cfExtr isConsistentAnt_nil (ProvableCO.ax h))), fun h ↦
    (hM.mem_iff_provable).mpr (ProvableCO.cfExp (antVars_nil (sig := sig) ▸ Set.empty_disjoint _)
      (ProvableCO.ax h))⟩

/-- Truth lemma for the canonical recursive causal state `canonState M hM`. -/
theorem truthLemma {M : Set (FormulaCO sig)} (hM : ProvableCO.MaxConsistent M)
    (α : FormulaCO sig) : α ∈ M ↔ α.ModelsGCT {canonState M hM} := by
  rw [← cf_nil_mem_iff hM α, truthLemma_cf hM α isConsistentAnt_nil, interveneState_nil]

/-- Completeness of `ProvableCO` over generalized causal teams for arbitrary premise sets `Γ`. -/
theorem ProvableCO.completenessGCT (Γ : Set (FormulaCO sig)) (α : FormulaCO sig) :
    FormulaCO.SemEntailsGCT Γ α ↔ ProvableCO Γ α := by
  refine ⟨fun hsem ↦ ?_, ProvableCO.soundGCT⟩
  by_contra hnprov
  have hcons : ProvableCO.Consistent (insert α.neg Γ) := fun hbot ↦ hnprov (ProvableCO.raa hbot)
  obtain ⟨M, hsub, hM⟩ := ProvableCO.exists_maxConsistent_superset hcons
  have hΓ : ∀ γ ∈ Γ, γ.ModelsGCT {canonState M hM} :=
    fun γ hγ ↦ (truthLemma hM γ).mp (hsub (Set.mem_insert_of_mem α.neg hγ))
  have hα : α ∈ M := (truthLemma hM α).mpr (hsem {canonState M hM} hΓ)
  exact ((hM.neg_mem_iff).mp (hsub (Set.mem_insert α.neg Γ))) hα

/-- Completeness of `ProvableCO` over causal teams for arbitrary premise sets `Γ`. -/
theorem ProvableCO.completenessCT (Γ : Set (FormulaCO sig)) (α : FormulaCO sig) :
    FormulaCO.SemEntailsCT Γ α ↔ ProvableCO Γ α :=
  (FormulaCO.semEntailsGCT_iff_semEntailsCT Γ α).symm.trans (ProvableCO.completenessGCT Γ α)

/-- Combined completeness theorem (`completeness_co`) for `ProvableCO` over both generalized causal
teams and causal teams for arbitrary premise sets `Γ`. -/
theorem completeness_co (Γ : Set (FormulaCO sig)) (α : FormulaCO sig) :
    (FormulaCO.SemEntailsGCT Γ α ↔ ProvableCO Γ α) ∧
      (FormulaCO.SemEntailsCT Γ α ↔ ProvableCO Γ α) :=
  ⟨ProvableCO.completenessGCT Γ α, ProvableCO.completenessCT Γ α⟩

end CompletenessCO

end Papers.arxiv_2201_08750
