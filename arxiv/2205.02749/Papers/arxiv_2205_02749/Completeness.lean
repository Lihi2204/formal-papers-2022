module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Lucía Gómez Álvarez,
   "Automating Reasoning with Standpoint Logic via Nested Sequents", arXiv:2205.02749 (v1),
   https://arxiv.org/abs/2205.02749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02749.ColoredSearch
public import Papers.arxiv_2205_02749.ProofSearch

/-!
# General Completeness, Decidability, Finite Model Property, and Thread-Zipping Example

Proves unrestricted completeness of $\mathsf{NS}(\mathcal{V})$ over arbitrary `(P, S)` without
`[Finite S]` (`NestedSequent.complete`, `Implication.complete_normalizeStar`, Theorem 2),
decidability of validity and `standpointLogic` (`proveNormalized`,
`instDecidableStandpointImplicationValid`, Corollary 1(1)), the finite model property over
arbitrary `(P, S)` with the `[Fintype S]` bound `Fintype.card S + I.succedent.sufoCard`
(`finite_model_property`, Corollary 1(2)), and Example 3 (`fig:proof-construction-example`).

## Source correspondence
- `calculus.tex` (Theorem 2, lines 142--144): `NestedSequent.complete`,
  `Implication.complete_normalizeStar`.
- `proof-search.tex` (Corollary 1, items 1--2, lines 354--364; Example 3,
  lines 130--230, Figure 3): `proveNormalized`,
  `instDecidableStandpointImplicationValid`, `instDecidableMemStandpointLogic`,
  `finite_model_property`, `finite_model_property_fintype`, `ex3Formula`, `ex3ZipDeriv`.
-/

public section

namespace Papers.arxiv_2205_02749

universe u v w

/-! ### Section 1: Standpoint Renaming on Nested Sequents and Derivations -/

namespace Nesting

/-- Maps standpoint symbols along `f : S → S'` inside a labeled nesting `(s)[Σ]_π`. -/
def mapStandpoints {P : Type u} {S : Type v} {S' : Type w} (f : S → S') (N : Nesting P S) :
    Nesting P S' :=
  ⟨f N.standpoint, N.formulas.map (Formula.mapStandpoints f), N.label⟩

lemma mapStandpoints_def {P : Type u} {S : Type v} {S' : Type w} (f : S → S') (N : Nesting P S) :
    N.mapStandpoints f = ⟨f N.standpoint, N.formulas.map (Formula.mapStandpoints f), N.label⟩ :=
  by rfl

@[simp, grind =] lemma mapStandpoints_standpoint {P : Type u} {S : Type v} {S' : Type w}
    (f : S → S') (N : Nesting P S) : (N.mapStandpoints f).standpoint = f N.standpoint := by rfl
@[simp, grind =] lemma mapStandpoints_formulas {P : Type u} {S : Type v} {S' : Type w}
    (f : S → S') (N : Nesting P S) :
    (N.mapStandpoints f).formulas = N.formulas.map (Formula.mapStandpoints f) := by rfl
@[simp, grind =] lemma mapStandpoints_label {P : Type u} {S : Type v} {S' : Type w}
    (f : S → S') (N : Nesting P S) : (N.mapStandpoints f).label = N.label := by rfl

@[simp] lemma mapStandpoints_id {P : Type u} {S : Type v} (N : Nesting P S) :
    N.mapStandpoints id = N := by cases N; simp [mapStandpoints_def]

lemma mapStandpoints_comp {P : Type u} {S₁ : Type v} {S₂ : Type w} {S₃ : Type*}
    (g : S₂ → S₃) (f : S₁ → S₂) (N : Nesting P S₁) :
    (N.mapStandpoints f).mapStandpoints g = N.mapStandpoints (g ∘ f) := by
  cases N
  simp [mapStandpoints_def, Multiset.map_map, Function.comp_def, Formula.mapStandpoints_comp]

end Nesting

namespace NestedSequent

/-- Maps standpoint symbols along `f : S → S'` across the antecedent, root, and nestings of `Φ`.
-/
def mapStandpoints {P : Type u} {S : Type v} {S' : Type w} [DecidableEq S']
    (f : S → S') (Φ : NestedSequent P S) : NestedSequent P S' :=
  ⟨Φ.antecedent.image (Sharpening.map f), Φ.root.map (Formula.mapStandpoints f),
    Φ.nestings.map (Nesting.mapStandpoints f)⟩

lemma mapStandpoints_def {P : Type u} {S : Type v} {S' : Type w} [DecidableEq S']
    (f : S → S') (Φ : NestedSequent P S) :
    Φ.mapStandpoints f = ⟨Φ.antecedent.image (Sharpening.map f),
      Φ.root.map (Formula.mapStandpoints f), Φ.nestings.map (Nesting.mapStandpoints f)⟩ := by rfl

@[simp, grind =] lemma mapStandpoints_antecedent {P : Type u} {S : Type v} {S' : Type w}
    [DecidableEq S'] (f : S → S') (Φ : NestedSequent P S) :
    (Φ.mapStandpoints f).antecedent = Φ.antecedent.image (Sharpening.map f) := by rfl
@[simp, grind =] lemma mapStandpoints_root {P : Type u} {S : Type v} {S' : Type w}
    [DecidableEq S'] (f : S → S') (Φ : NestedSequent P S) :
    (Φ.mapStandpoints f).root = Φ.root.map (Formula.mapStandpoints f) := by rfl
@[simp, grind =] lemma mapStandpoints_nestings {P : Type u} {S : Type v} {S' : Type w}
    [DecidableEq S'] (f : S → S') (Φ : NestedSequent P S) :
    (Φ.mapStandpoints f).nestings = Φ.nestings.map (Nesting.mapStandpoints f) := by rfl

@[simp] lemma mapStandpoints_ofImplication {P : Type u} {S : Type v} {S' : Type w}
    [DecidableEq S'] (f : S → S') (I : StandpointImplication P S) :
    (ofImplication I).mapStandpoints f = ofImplication (I.mapStandpoints f) := by
  cases I; ext <;> simp [ofImplication_def, StandpointImplication.mapStandpoints_def]

lemma mapStandpoints_comp {P : Type u} {S₁ : Type v} {S₂ : Type w} {S₃ : Type*}
    [DecidableEq S₂] [DecidableEq S₃] (g : S₂ → S₃) (f : S₁ → S₂) (Φ : NestedSequent P S₁) :
    (Φ.mapStandpoints f).mapStandpoints g = Φ.mapStandpoints (g ∘ f) := by
  ext <;> simp [Finset.image_image, Multiset.map_map, Function.comp_def, Sharpening.map_comp,
    Formula.mapStandpoints_comp, Nesting.mapStandpoints_comp]

@[simp] lemma mapStandpoints_id {P : Type u} {S : Type v} [DecidableEq S]
    (Φ : NestedSequent P S) : Φ.mapStandpoints id = Φ := by
  cases Φ; ext <;> simp [Sharpening.map_id]

private lemma formula_map_eq_self {P : Type u} {S : Type v} [DecidableEq S]
    {h : S → S} {A : Finset S} (hh : ∀ s ∈ A, h s = s) :
    ∀ {φ : Formula P S}, φ.standpoints ⊆ A → φ.mapStandpoints h = φ
  | .atom _, _ | .negAtom _, _ => rfl
  | .or _ _, hs | .and _ _, hs => by
    simp only [Formula.standpoints_or, Formula.standpoints_and, Finset.union_subset_iff] at hs
    simp [formula_map_eq_self hh hs.1, formula_map_eq_self hh hs.2]
  | .box s _, hs | .dia s _, hs => by
    simp only [Formula.standpoints_box, Formula.standpoints_dia, Finset.insert_subset_iff] at hs
    simp [hh s hs.1, formula_map_eq_self hh hs.2]

/-- Composing `f` and `g` fixes `Φ` whenever `g (f s) = s` on `Φ.standpoints`. -/
theorem mapStandpoints_comp_eq_self {P : Type u} {S : Type v} {S' : Type w}
    [DecidableEq S] [DecidableEq S'] {g : S' → S} {f : S → S'} {Φ : NestedSequent P S}
    (hgf : ∀ s ∈ Φ.standpoints, g (f s) = s) : (Φ.mapStandpoints f).mapStandpoints g = Φ := by
  rw [mapStandpoints_comp]
  have hm : ∀ {s}, ((∃ γ ∈ Φ.antecedent, s = γ.lhs ∨ s = γ.rhs) ∨
      (∃ φ ∈ Φ.root, s ∈ φ.standpoints) ∨
      (∃ N ∈ Φ.nestings, s = N.standpoint ∨ ∃ φ ∈ N.formulas, s ∈ φ.standpoints)) →
      g (f s) = s := fun h ↦ hgf _ ((mem_standpoints_iff Φ _).mpr h)
  ext
  · simp only [mapStandpoints_antecedent, Finset.mem_image]
    refine ⟨fun ⟨γ, hγ, heq⟩ ↦ ?_, fun hγ ↦ ⟨_, hγ, by
      ext <;> simp [hm (Or.inl ⟨_, hγ, Or.inl rfl⟩), hm (Or.inl ⟨_, hγ, Or.inr rfl⟩)]⟩⟩
    have hmap : γ.map (g ∘ f) = γ := by
      ext <;> simp [hm (Or.inl ⟨γ, hγ, Or.inl rfl⟩), hm (Or.inl ⟨γ, hγ, Or.inr rfl⟩)]
    rwa [← heq, hmap]
  · simp only [mapStandpoints_root]
    exact (Multiset.map_congr (f := Formula.mapStandpoints (g ∘ f)) (g := id) rfl fun φ hφ ↦
      formula_map_eq_self (fun _ hs ↦ hm (Or.inr (Or.inl ⟨φ, hφ, hs⟩))) Finset.Subset.rfl).trans
      (Multiset.map_id _)
  · simp only [mapStandpoints_nestings]
    refine (Multiset.map_congr (f := Nesting.mapStandpoints (g ∘ f)) (g := id) rfl
      fun N hN ↦ ?_).trans (Multiset.map_id _)
    have hforms : N.formulas.map (Formula.mapStandpoints (g ∘ f)) = N.formulas :=
      (Multiset.map_congr (f := Formula.mapStandpoints (g ∘ f)) (g := id) rfl fun φ hφ ↦
        formula_map_eq_self (fun _ hs ↦ hm (Or.inr (Or.inr ⟨N, hN, Or.inr ⟨φ, hφ, hs⟩⟩)))
          Finset.Subset.rfl).trans (Multiset.map_id _)
    ext <;> simp [Nesting.mapStandpoints_def, hm (Or.inr (Or.inr ⟨N, hN, Or.inl rfl⟩)), hforms]

theorem isFresh_mapStandpoints {P : Type u} {S : Type v} {S' : Type w} [DecidableEq S']
    (f : S → S') {Φ : NestedSequent P S} {π' : ℕ+} (hf : Φ.IsFresh π') :
    (Φ.mapStandpoints f).IsFresh π' := by
  rw [isFresh_iff] at hf ⊢; intro M hM
  rw [mapStandpoints_nestings, Multiset.mem_map] at hM; rcases hM with ⟨N, hN, rfl⟩; exact hf N hN

/-- Model-validity pullback along `f : S → S'` via `StandpointModel.comap`. -/
theorem validInModel_mapStandpoints_comap {P : Type u} {S : Type v} {S' : Type w}
    [Nonempty P] [DecidableEq S'] {star : S} {star' : S'} {Ω : Type*}
    (Φ : NestedSequent P S) (f : S → S') (M' : StandpointModel P S' star' Ω)
    (hf : M'.standpoints (f star) = Set.univ) :
    (Φ.mapStandpoints f).ValidInModel M' ↔ Φ.ValidInModel (M'.comap f hf) := by
  rw [validInModel_iff, validInModel_iff]
  refine forall_congr' fun π ↦ imp_congr ?_ (or_congr ?_ ?_)
  · simp only [StandpointModel.satisfiesAntecedent_iff, mapStandpoints_antecedent, Finset.mem_image]
    exact ⟨fun h γ hγ ↦ (Sharpening.satisfies_map_comap γ f M' hf).mp (h _ ⟨γ, hγ, rfl⟩),
      fun h _ ⟨γ, hγ, heq⟩ ↦ heq ▸ (Sharpening.satisfies_map_comap γ f M' hf).mpr (h γ hγ)⟩
  · simp only [mapStandpoints_root, Multiset.mem_map, exists_exists_and_eq_and]
    exact exists_congr fun φ ↦ and_congr_right fun _ ↦
      Formula.satisfies_mapStandpoints_comap φ f M' hf π
  · simp only [mapStandpoints_nestings, Multiset.mem_map, exists_exists_and_eq_and,
      Nesting.mapStandpoints_standpoint, Nesting.mapStandpoints_formulas,
      StandpointModel.comap_standpoints]
    exact exists_congr fun N ↦ and_congr_right fun _ ↦ forall₂_congr fun π' _ ↦
      exists_congr fun ψ ↦ and_congr_right fun _ ↦
        Formula.satisfies_mapStandpoints_comap ψ f M' hf π'

theorem valid_mapStandpoints_of_fix_star {P : Type u} {S : Type v} {S' : Type w}
    [Nonempty P] [DecidableEq S'] {star : S} {star' : S'} {Φ : NestedSequent P S}
    (f : S → S') (hf : f star = star') (hvalid : Φ.Valid star) :
    (Φ.mapStandpoints f).Valid star' := by
  rw [valid_iff, validUniv_iff] at hvalid ⊢; intro Ω M'
  have hstar : M'.standpoints (f star) = Set.univ := by rw [hf, M'.universal_eq_univ]
  exact (validInModel_mapStandpoints_comap Φ f M' hstar).mpr (hvalid Ω (M'.comap f hstar))

end NestedSequent

namespace StandpointImplication

lemma mapStandpoints_comp_eq_self {P : Type u} {S : Type v} {S' : Type w}
    [DecidableEq S] [DecidableEq S'] {g : S' → S} {f : S → S'} {I : StandpointImplication P S}
    (hgf : ∀ s ∈ I.standpoints, g (f s) = s) : (I.mapStandpoints f).mapStandpoints g = I := by
  have h := NestedSequent.mapStandpoints_comp_eq_self (Φ := NestedSequent.ofImplication I)
    (by simpa [NestedSequent.standpoints_ofImplication] using hgf)
  rw [NestedSequent.mapStandpoints_ofImplication, NestedSequent.mapStandpoints_ofImplication] at h
  exact StandpointImplication.ext
    (by simpa [NestedSequent.ofImplication_antecedent] using congrArg NestedSequent.antecedent h)
    (by simpa [NestedSequent.ofImplication_root] using congrArg NestedSequent.root h)

/-- Pulls validity of `I.mapStandpoints f` in `M'` back to `I` in `M'.comap f hf`. -/
theorem validInModel_mapStandpoints_comap {P : Type u} {S : Type v} {S' : Type w}
    {star : S} {star' : S'} {Ω : Type*} [DecidableEq S']
    (I : StandpointImplication P S) (f : S → S') (M' : StandpointModel P S' star' Ω)
    (hf : M'.standpoints (f star) = Set.univ) :
    (I.mapStandpoints f).ValidInModel M' ↔ I.ValidInModel (M'.comap f hf) := by
  simp only [validInModel_iff, satisfiesAt_iff, StandpointModel.satisfiesAntecedent_iff,
    mapStandpoints_antecedent, Finset.mem_image, mapStandpoints_succedent]
  refine forall_congr' fun π ↦ imp_congr ?_
    (Formula.satisfies_mapStandpoints_comap I.succedent f M' hf π)
  exact ⟨fun h γ hγ ↦ (Sharpening.satisfies_map_comap γ f M' hf).mp (h _ ⟨γ, hγ, rfl⟩),
    fun h _ ⟨γ, hγ, heq⟩ ↦ heq ▸ (Sharpening.satisfies_map_comap γ f M' hf).mpr (h γ hγ)⟩

theorem valid_mapStandpoints_of_fix_star {P : Type u} {S : Type v} {S' : Type w}
    [DecidableEq S'] {star : S} {star' : S'} {I : StandpointImplication P S}
    (f : S → S') (hf : f star = star') (hvalid : I.Valid star) :
    (I.mapStandpoints f).Valid star' := by
  rw [valid_iff, validUniv_iff] at hvalid ⊢; intro Ω M'
  have hstar : M'.standpoints (f star) = Set.univ := by rw [hf, M'.universal_eq_univ]
  exact (validInModel_mapStandpoints_comap I f M' hstar).mpr (hvalid Ω (M'.comap f hstar))

end StandpointImplication

/-- Any sharpening-closure relation $s_1 \preceq^*_{\Gamma'} s_2$ pushes forward along `g : S' → S`
sending `star'` to `star`. -/
theorem SharpeningClosure.mapStandpoints {S' : Type v} {S : Type w} [DecidableEq S]
    {star' : S'} {star : S} (g : S' → S) (hg : g star' = star)
    {Γ' : Finset (Sharpening S')} {s₁ s₂ : S'} (h : SharpeningClosure star' Γ' s₁ s₂) :
    SharpeningClosure star (Γ'.image (Sharpening.map g)) (g s₁) (g s₂) :=
  h.minimal (fun x y ↦ SharpeningClosure star (Γ'.image (Sharpening.map g)) (g x) (g y))
    (fun _ hγ ↦ .step (Finset.mem_image_of_mem _ hγ))
    (fun x ↦ hg ▸ .top (g x)) (fun x ↦ .refl (g x)) (fun h₁ h₂ ↦ h₁.trans h₂)

/-- Functorial transport of an $\mathsf{NS}(\mathcal{V})$ derivation `NSDeriv star' Φ'` along any
standpoint map `g : S' → S` satisfying `g star' = star`. -/
def NSDeriv.mapStandpoints {P : Type u} {S' : Type v} {S : Type w} [DecidableEq S]
    {star' : S'} {star : S} (g : S' → S) (hg : g star' = star) :
    {Φ' : NestedSequent P S'} → NSDeriv star' Φ' → NSDeriv star (Φ'.mapStandpoints g)
  | _, .idRoot ha hn => .idRoot (Multiset.mem_map_of_mem _ ha) (Multiset.mem_map_of_mem _ hn)
  | _, .idNest hN ha hn => .idNest (Multiset.mem_map_of_mem _ hN)
    (Multiset.mem_map_of_mem _ ha) (Multiset.mem_map_of_mem _ hn)
  | _, .orRoot hor d₁ => by
    simp only [NestedSequent.mapStandpoints_def]; exact .orRoot (Multiset.mem_map_of_mem _ hor)
      (by simpa [NestedSequent.mapStandpoints_def] using d₁.mapStandpoints g hg)
  | _, .orNest hor d₁ => by
    simp only [NestedSequent.mapStandpoints_def, Multiset.map_cons]
    exact .orNest (Multiset.mem_map_of_mem _ hor) (by simpa [NestedSequent.mapStandpoints_def,
      Nesting.mapStandpoints_def] using d₁.mapStandpoints g hg)
  | _, .andRoot hand d₁ d₂ => by
    simp only [NestedSequent.mapStandpoints_def]; exact .andRoot (Multiset.mem_map_of_mem _ hand)
      (by simpa [NestedSequent.mapStandpoints_def] using d₁.mapStandpoints g hg)
      (by simpa [NestedSequent.mapStandpoints_def] using d₂.mapStandpoints g hg)
  | _, .andNest hand d₁ d₂ => by
    simp only [NestedSequent.mapStandpoints_def, Multiset.map_cons]
    exact .andNest (Multiset.mem_map_of_mem _ hand)
      (by simpa [NestedSequent.mapStandpoints_def, Nesting.mapStandpoints_def] using
        d₁.mapStandpoints g hg)
      (by simpa [NestedSequent.mapStandpoints_def, Nesting.mapStandpoints_def] using
        d₂.mapStandpoints g hg)
  | _, .box (s := s) (φ := φ) hbox hfresh d₁ => by
    simp only [NestedSequent.mapStandpoints_def]; exact .box (s := g s) (φ := φ.mapStandpoints g)
      (hbox.elim (fun hr ↦ Or.inl (Multiset.mem_map_of_mem _ hr)) fun ⟨N, hN, hm⟩ ↦
        Or.inr ⟨N.mapStandpoints g, Multiset.mem_map_of_mem _ hN, Multiset.mem_map_of_mem _ hm⟩)
      (NestedSequent.isFresh_mapStandpoints g hfresh) (by simpa [NestedSequent.mapStandpoints_def,
        Nesting.mapStandpoints_def] using d₁.mapStandpoints g hg)
  | _, .nest s hfresh d₁ => by
    simp only [NestedSequent.mapStandpoints_def]
    exact .nest (g s) (NestedSequent.isFresh_mapStandpoints g hfresh) (by simpa
      [NestedSequent.mapStandpoints_def, Nesting.mapStandpoints_def] using d₁.mapStandpoints g hg)
  | _, .dia₁Root hdia hrel d₁ => by
    simp only [NestedSequent.mapStandpoints_def, Multiset.map_cons]
    exact .dia₁Root (Multiset.mem_map_of_mem (Formula.mapStandpoints g) hdia)
      (hrel.mapStandpoints g hg) (by simpa [NestedSequent.mapStandpoints_def,
        Nesting.mapStandpoints_def] using d₁.mapStandpoints g hg)
  | _, .dia₁Nest hdia hrel d₁ => by
    simp only [NestedSequent.mapStandpoints_def, Multiset.map_cons]
    exact .dia₁Nest (Multiset.mem_map_of_mem (Formula.mapStandpoints g) hdia)
      (hrel.mapStandpoints g hg) (by simpa [NestedSequent.mapStandpoints_def,
        Nesting.mapStandpoints_def] using d₁.mapStandpoints g hg)
  | _, .dia₂ hdia hrel d₁ => by
    simp only [NestedSequent.mapStandpoints_def, Multiset.map_cons]
    exact .dia₂ (Multiset.mem_map_of_mem (Formula.mapStandpoints g) hdia) (hrel.mapStandpoints g hg)
      (by simpa [NestedSequent.mapStandpoints_def, Nesting.mapStandpoints_def] using
        d₁.mapStandpoints g hg)
  | _, .diaStar (φ := φ) hdia d₁ => by
    simp only [NestedSequent.mapStandpoints_def]; exact .diaStar (φ := φ.mapStandpoints g) (by
      rcases hdia with hr | ⟨N, hN, hm⟩
      · exact Or.inl (by simpa [← hg] using Multiset.mem_map_of_mem (Formula.mapStandpoints g) hr)
      · exact Or.inr ⟨N.mapStandpoints g, Multiset.mem_map_of_mem _ hN,
          by simpa [← hg] using Multiset.mem_map_of_mem (Formula.mapStandpoints g) hm⟩)
      (by simpa [NestedSequent.mapStandpoints_def] using d₁.mapStandpoints g hg)

theorem NestedSequent.derivable_mapStandpoints {P : Type u} {S' : Type v} {S : Type w}
    [DecidableEq S] {star' : S'} {star : S} (g : S' → S) (hg : g star' = star)
    {Φ' : NestedSequent P S'} (h : Φ'.Derivable star') : (Φ'.mapStandpoints g).Derivable star := by
  rw [NestedSequent.derivable_iff] at h ⊢; obtain ⟨d⟩ := h; exact ⟨d.mapStandpoints g hg⟩

/-! ### Section 2: General Completeness of `NS(V)` Without `[Finite S]` (Theorem 2) -/

/-- Completeness of $\mathsf{NS}(\mathcal{V})$ (Theorem 2) for arbitrary `(P, S)` without
`[Finite S]`, under $\star \preceq s \in \Gamma \Rightarrow s = \star$. -/
theorem NestedSequent.complete {P : Type u} {S : Type v} [Nonempty P] {star : S}
    {Φ : NestedSequent P S} (hΓ : ∀ γ ∈ Φ.antecedent, γ.lhs = star → γ.rhs = star)
    (hvalid : Φ.Valid star) : Φ.Derivable star := by
  classical
  let S₀ : Type v := ↥(insert star Φ.standpoints)
  let star₀ : S₀ := ⟨star, Finset.mem_insert_self star Φ.standpoints⟩
  let f : S → S₀ := fun s ↦ if h : s ∈ insert star Φ.standpoints then ⟨s, h⟩ else star₀
  have hf_star : f star = star₀ := by dsimp [f, star₀]; split_ifs <;> rfl
  have hgf : ∀ s ∈ Φ.standpoints, Subtype.val (f s) = s := fun s hs ↦ by
    dsimp [f]; split_ifs with hm
    · rfl
    · exact False.elim (hm (Finset.mem_insert_of_mem hs))
  let Φ₀ : NestedSequent P S₀ := Φ.mapStandpoints f
  have hΓ₀ : ∀ γ ∈ Φ₀.antecedent, γ.lhs = star₀ → γ.rhs = star₀ := by
    intro γ hγ hlhs; rw [mapStandpoints_antecedent, Finset.mem_image] at hγ
    rcases hγ with ⟨γ', hγ', rfl⟩
    have hmem : γ'.lhs ∈ insert star Φ.standpoints :=
      Finset.mem_insert_of_mem ((mem_standpoints_iff Φ γ'.lhs).mpr (Or.inl ⟨γ', hγ', Or.inl rfl⟩))
    have hflhs : f γ'.lhs = ⟨γ'.lhs, hmem⟩ := by dsimp [f]; split_ifs; rfl
    change f γ'.rhs = star₀; rw [hΓ γ' hγ' (congrArg Subtype.val (hflhs.symm.trans hlhs)), hf_star]
  have ⟨nl, hnl⟩ : ∃ nl : List (Nesting P S₀), Multiset.ofList nl = Φ₀.nestings :=
    Quotient.inductionOn Φ₀.nestings fun l ↦ ⟨l, rfl⟩
  let Ψ₀ : SearchSequent P S₀ := ⟨Φ₀.antecedent, Φ₀.root, nl⟩
  have hΨ₀ : Ψ₀.toNestedSequent = Φ₀ := by rw [SearchSequent.toNestedSequent_def, hnl]
  have hderiv₀ : Φ₀.Derivable star₀ := hΨ₀ ▸ SearchSequent.complete_finite hΓ₀
    (hΨ₀ ▸ valid_mapStandpoints_of_fix_star f hf_star hvalid)
  have hback : (Φ₀.mapStandpoints Subtype.val).Derivable star :=
    derivable_mapStandpoints Subtype.val rfl hderiv₀
  rwa [mapStandpoints_comp_eq_self hgf] at hback

/-- Completeness of $\mathsf{NS}(\mathcal{V})$ under `s, s' ∈ S \ {star}` (`calculus.tex:10`). -/
theorem NestedSequent.complete_of_ne_star {P : Type u} {S : Type v} [Nonempty P] {star : S}
    {Φ : NestedSequent P S} (hΓ : ∀ γ ∈ Φ.antecedent, γ.lhs ≠ star ∧ γ.rhs ≠ star)
    (hvalid : Φ.Valid star) : Φ.Derivable star :=
  NestedSequent.complete (fun γ hγ hlhs ↦ False.elim ((hΓ γ hγ).1 hlhs)) hvalid

theorem NestedSequent.derivable_iff_valid {P : Type u} {S : Type v} [Nonempty P] {star : S}
    {Φ : NestedSequent P S} (hΓ : ∀ γ ∈ Φ.antecedent, γ.lhs = star → γ.rhs = star) :
    Φ.Derivable star ↔ Φ.Valid star := ⟨NestedSequent.Derivable.valid, NestedSequent.complete hΓ⟩

/-- Completeness of $\mathsf{NS}(\mathcal{V})$ for arbitrary implications via `normalizeStar`. -/
theorem StandpointImplication.complete_normalizeStar {P : Type u} {S : Type v} [Nonempty P]
    (star : S) (I : StandpointImplication P S) (hvalid : I.Valid star) :
    (NestedSequent.ofImplication (I.normalizeStar star)).Derivable star := by
  refine NestedSequent.complete (fun γ hγ hlhs ↦ ?_) ?_
  · rw [NestedSequent.ofImplication_antecedent] at hγ
    exact False.elim ((I.mem_normalizeStar_antecedent_ne_star star hγ).1 hlhs)
  · rw [NestedSequent.valid_ofImplication_iff, I.valid_normalizeStar_iff star]; exact hvalid

/-- Alias of `StandpointImplication.complete_normalizeStar`. -/
theorem Implication.complete_normalizeStar {P : Type u} {S : Type v} [Nonempty P]
    (star : S) (I : StandpointImplication P S) (hvalid : I.Valid star) :
    (NestedSequent.ofImplication (I.normalizeStar star)).Derivable star :=
  StandpointImplication.complete_normalizeStar star I hvalid

theorem StandpointImplication.valid_iff_derivable_normalizeStar {P : Type u} {S : Type v}
    [Nonempty P] (star : S) (I : StandpointImplication P S) :
    I.Valid star ↔ (NestedSequent.ofImplication (I.normalizeStar star)).Derivable star := by
  refine ⟨I.complete_normalizeStar star, fun hd ↦ ?_⟩
  rw [← I.valid_normalizeStar_iff star, ← NestedSequent.valid_ofImplication_iff]; exact hd.valid

/-! ### Section 3: Corollary 1(1) Decidability and Corollary 1(2) Finite Model Property -/

/-- Normalized decision procedure $\mathtt{Prove}_{\mathcal{V}}(\Gamma^\star \vdash \varphi^\star)$
over finite `S`. -/
noncomputable def proveNormalized {P : Type u} {S : Type v} [Fintype S]
    (star : S) (I : StandpointImplication P S) : Bool := by
  classical exact prove star (I.normalizeStar star)

lemma proveNormalized_def {P : Type u} {S : Type v} [Fintype S]
    (star : S) (I : StandpointImplication P S) :
    proveNormalized star I = by classical exact prove star (I.normalizeStar star) := by rfl

theorem proveNormalized_eq_prove_normalizeStar {P : Type u} {S : Type v}
    [Fintype S] [DecidableEq P] [DecidableEq S] (star : S) (I : StandpointImplication P S) :
    proveNormalized star I = prove star (I.normalizeStar star) := by
  rw [proveNormalized_def]
  exact congrArg₂ (fun dP dS ↦ @prove P S dP dS _ star (I.normalizeStar star))
    (funext₂ fun _ _ ↦ Subsingleton.elim _ _) (funext₂ fun _ _ ↦ Subsingleton.elim _ _)

/-- Corollary 1(1) decision equivalence on finite standpoint alphabets. -/
theorem proveNormalized_eq_true_iff_valid {P : Type u} {S : Type v} [Nonempty P] [Fintype S]
    (star : S) (I : StandpointImplication P S) : proveNormalized star I = true ↔ I.Valid star := by
  classical
  rw [proveNormalized_eq_prove_normalizeStar]; exact prove_normalizeStar_eq_true_iff_valid star I

theorem StandpointImplication.valid_iff_support_valid {P : Type u} {S : Type v} [DecidableEq S]
    (star : S) (I : StandpointImplication P S) :
    let S₀ := ↥(insert star I.standpoints)
    let star₀ : S₀ := ⟨star, Finset.mem_insert_self star I.standpoints⟩
    let f : S → S₀ := fun s ↦ if h : s ∈ insert star I.standpoints then ⟨s, h⟩ else star₀
    I.Valid star ↔ (I.mapStandpoints f).Valid star₀ := by
  intro S₀ star₀ f
  have hf_star : f star = star₀ := by dsimp [f, star₀]; split_ifs <;> rfl
  have hgf : ∀ s ∈ I.standpoints, Subtype.val (f s) = s := fun s hs ↦ by
    dsimp [f]; split_ifs with hm
    · rfl
    · exact False.elim (hm (Finset.mem_insert_of_mem hs))
  refine ⟨StandpointImplication.valid_mapStandpoints_of_fix_star f hf_star, fun h₀ ↦ ?_⟩
  have hback := StandpointImplication.valid_mapStandpoints_of_fix_star Subtype.val rfl h₀
  rwa [StandpointImplication.mapStandpoints_comp_eq_self hgf] at hback

/-- Corollary 1(1): Decidability of `I.Valid star` for arbitrary `P` (`[Nonempty P]`) and `S`. -/
noncomputable instance instDecidableStandpointImplicationValid {P : Type u} {S : Type v}
    [Nonempty P] (star : S) (I : StandpointImplication P S) : Decidable (I.Valid star) := by
  classical
  let S₀ := ↥(insert star I.standpoints)
  let star₀ : S₀ := ⟨star, Finset.mem_insert_self star I.standpoints⟩
  let f : S → S₀ := fun s ↦ if h : s ∈ insert star I.standpoints then ⟨s, h⟩ else star₀
  exact decidable_of_iff (proveNormalized star₀ (I.mapStandpoints f) = true)
    ((proveNormalized_eq_true_iff_valid star₀ (I.mapStandpoints f)).trans
      (StandpointImplication.valid_iff_support_valid star I).symm)

/-- Corollary 1(1): Decidable membership in `standpointLogic P star` for arbitrary `(P, S)`. -/
noncomputable instance instDecidableMemStandpointLogic {P : Type u} {S : Type v}
    [Nonempty P] (star : S) (I : StandpointImplication P S) :
    Decidable (I ∈ standpointLogic P star) :=
  decidable_of_iff (I.Valid star) (mem_standpointLogic_iff star I).symm

theorem decide_valid_eq_proveNormalized {P : Type u} {S : Type v} [Nonempty P] [Fintype S]
    (star : S) (I : StandpointImplication P S) :
    decide (I.Valid star) = proveNormalized star I := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact (proveNormalized_eq_true_iff_valid star I).symm

theorem decide_mem_standpointLogic_eq_proveNormalized {P : Type u} {S : Type v}
    [Nonempty P] [Fintype S] (star : S) (I : StandpointImplication P S) :
    decide (I ∈ standpointLogic P star) = proveNormalized star I := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_standpointLogic_iff]
  exact (proveNormalized_eq_true_iff_valid star I).symm

private lemma mem_normalizeStar_of_mem {P : Type u} {S : Type v} (star : S)
    (I : StandpointImplication P S) {γ : Sharpening S} (hγ : γ ∈ I.antecedent) :
    let f : S → S := by
      classical exact fun x ↦ if ReachInGamma I.antecedent star x then star else x
    f γ.rhs ≠ star → γ.map f ∈ (I.normalizeStar star).antecedent := by
  classical
  intro f hrhs; rw [StandpointImplication.normalizeStar_def]
  exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hγ, hrhs⟩

private lemma finite_model_property_fintype_aux {P : Type u} {S : Type v}
    [Nonempty P] [Fintype S] [DecidableEq P] [DecidableEq S] {star : S}
    {I : StandpointImplication P S} (hnot : ¬ I.Valid star) :
    ∃ (n : ℕ) (M : StandpointModel P S star (Fin (n + 1))),
      n ≤ Fintype.card S + I.succedent.sufoCard ∧
      M.SatisfiesAntecedent I.antecedent ∧ ¬ I.succedent.Satisfies M 0 ∧ ¬ I.ValidInModel M := by
  let I' := I.normalizeStar star
  have hf : prove star I' = false := by
    rw [← Bool.not_eq_true, prove_normalizeStar_eq_true_iff_valid]; exact hnot
  have hΓ' : ∀ γ ∈ I'.antecedent, γ.lhs = star → γ.rhs = star := fun γ hγ hlhs ↦
    False.elim ((I.mem_normalizeStar_antecedent_ne_star star hγ).1 hlhs)
  rcases (prove_false_counterModel_and_not_valid hf hΓ').1 with ⟨n, M', hn, hAnt', hnotSat'⟩
  let f : S → S := by classical exact fun x ↦ if ReachInGamma I.antecedent star x then star else x
  have hf_star : f star = star := by classical dsimp [f]; simp [ReachInGamma.refl]
  have hM'_star : M'.standpoints (f star) = Set.univ := by rw [hf_star, M'.universal_eq_univ]
  let M : StandpointModel P S star (Fin (n + 1)) := M'.comap f hM'_star
  have hAnt : M.SatisfiesAntecedent I.antecedent := fun γ hγ ↦ by
    by_cases hrhs : f γ.rhs = star
    · intro π _; rw [StandpointModel.comap_standpoints, hrhs, M'.universal_eq_univ]; trivial
    · exact (Sharpening.satisfies_map_comap γ f M' hM'_star).mp
        (hAnt' _ (mem_normalizeStar_of_mem star I hγ hrhs))
  have hnotSat : ¬ I.succedent.Satisfies M 0 := fun hsat ↦
    hnotSat' ((Formula.satisfies_mapStandpoints_comap I.succedent f M' hM'_star 0).mpr hsat)
  exact ⟨n, M, hn.trans (Nat.add_le_add_left (I.sufoCard_normalizeStar_le star) _),
    hAnt, hnotSat, fun hv ↦ hnotSat (hv 0 hAnt)⟩

/-- Corollary 1(2) Finite Model Property with support-cardinality bound for arbitrary `(P, S)`. -/
theorem finite_model_property_card_bound {P : Type u} {S : Type v}
    [Nonempty P] [DecidableEq P] [DecidableEq S] {star : S} {I : StandpointImplication P S}
    (hnot : ¬ I.Valid star) :
    ∃ (n : ℕ) (M : StandpointModel P S star (Fin (n + 1))),
      n ≤ (insert star I.standpoints).card + I.succedent.sufoCard ∧
      M.SatisfiesAntecedent I.antecedent ∧ ¬ I.succedent.Satisfies M 0 ∧ ¬ I.ValidInModel M := by
  let S₀ := ↥(insert star I.standpoints)
  let star₀ : S₀ := ⟨star, Finset.mem_insert_self star I.standpoints⟩
  let f : S → S₀ := fun s ↦ if h : s ∈ insert star I.standpoints then ⟨s, h⟩ else star₀
  have hnot₀ : ¬ (I.mapStandpoints f).Valid star₀ := fun hvalid₀ ↦
    hnot ((StandpointImplication.valid_iff_support_valid star I).mpr hvalid₀)
  rcases finite_model_property_fintype_aux hnot₀ with ⟨n, M₀, hn, hAnt₀, hnotSat₀, _⟩
  have hf_star : f star = star₀ := by dsimp [f, star₀]; split_ifs <;> rfl
  have hM₀_star : M₀.standpoints (f star) = Set.univ := by rw [hf_star, M₀.universal_eq_univ]
  let M : StandpointModel P S star (Fin (n + 1)) := M₀.comap f hM₀_star
  have hAnt : M.SatisfiesAntecedent I.antecedent := fun γ hγ ↦
    (Sharpening.satisfies_map_comap γ f M₀ hM₀_star).mp
      (hAnt₀ (γ.map f) (Finset.mem_image_of_mem _ hγ))
  have hnotSat : ¬ I.succedent.Satisfies M 0 := fun hsat ↦
    hnotSat₀ ((Formula.satisfies_mapStandpoints_comap I.succedent f M₀ hM₀_star 0).mpr hsat)
  have hcard : Fintype.card S₀ = (insert star I.standpoints).card := Fintype.card_coe _
  have hsufo : (I.mapStandpoints f).succedent.sufoCard ≤ I.succedent.sufoCard :=
    Formula.sufoCard_mapStandpoints_le f I.succedent
  exact ⟨n, M, by omega, hAnt, hnotSat, fun hv ↦ hnotSat (hv 0 hAnt)⟩

/-- Corollary 1(2) Finite Model Property for arbitrary `(P, S)` without `[Finite S]`. -/
theorem finite_model_property {P : Type u} {S : Type v} [Nonempty P] {star : S}
    {I : StandpointImplication P S} (hnot : ¬ I.Valid star) :
    ∃ (n : ℕ) (M : StandpointModel P S star (Fin (n + 1))),
      M.SatisfiesAntecedent I.antecedent ∧ ¬ I.succedent.Satisfies M 0 ∧ ¬ I.ValidInModel M := by
  classical
  rcases finite_model_property_card_bound hnot with ⟨n, M, _, h⟩; exact ⟨n, M, h⟩

/-- Corollary 1(2) Finite Model Property over finite `S` with bound
`Fintype.card S + I.succedent.sufoCard`. -/
theorem finite_model_property_fintype {P : Type u} {S : Type v}
    [Nonempty P] [Fintype S] [DecidableEq P] [DecidableEq S] {star : S}
    {I : StandpointImplication P S} (hnot : ¬ I.Valid star) :
    ∃ (n : ℕ) (M : StandpointModel P S star (Fin (n + 1))),
      n ≤ Fintype.card S + I.succedent.sufoCard ∧
      M.SatisfiesAntecedent I.antecedent ∧ ¬ I.succedent.Satisfies M 0 ∧ ¬ I.ValidInModel M := by
  rcases finite_model_property_card_bound hnot with ⟨n, M, hn, hAnt, hnotSat, hnotM⟩
  have hle : (insert star I.standpoints).card ≤ Fintype.card S := Finset.card_le_univ _
  exact ⟨n, M, by omega, hAnt, hnotSat, hnotM⟩

/-! ### Section 4: Example 3 (`fig:proof-construction-example`) -/

/-- Formula $\varphi := \Box_s(p \lor (\neg p \land \neg p)) \land \Diamond_s(q \lor \neg q)$
of Example 3. -/
def ex3Formula {P : Type u} {S : Type v} (s : S) (p q : P) : Formula P S :=
  .and (.box s (.or (.atom p) (.and (.negAtom p) (.negAtom p))))
    (.dia s (.or (.atom q) (.negAtom q)))
lemma ex3Formula_def {P : Type u} {S : Type v} (s : S) (p q : P) :
    ex3Formula s p q = .and (.box s (.or (.atom p) (.and (.negAtom p) (.negAtom p))))
      (.dia s (.or (.atom q) (.negAtom q))) := by rfl

/-- Standpoint implication $\emptyset \vdash \varphi$ of Example 3. -/
def ex3Implication {P : Type u} {S : Type v} (s : S) (p q : P) : StandpointImplication P S :=
  ⟨∅, ex3Formula s p q⟩
lemma ex3Implication_def {P : Type u} {S : Type v} (s : S) (p q : P) :
    ex3Implication s p q = ⟨∅, ex3Formula s p q⟩ := by rfl

/-- First proper coloring $\widetilde{\varphi}^1$ of Example 3. -/
def ex3Phi1 {P : Type u} {S : Type v} (s : S) (p q : P) : ColoredFormula P S :=
  .and (.box s (.or (.atom p .active)
      (.and (.negAtom p .active) (.negAtom p .inactive) .active) .active) .active)
    (.dia s (.or (.atom q .inactive) (.negAtom q .inactive) .inactive) .inactive) .active
lemma ex3Phi1_def {P : Type u} {S : Type v} (s : S) (p q : P) :
    ex3Phi1 s p q = .and (.box s (.or (.atom p .active)
      (.and (.negAtom p .active) (.negAtom p .inactive) .active) .active) .active)
    (.dia s (.or (.atom q .inactive) (.negAtom q .inactive) .inactive) .inactive) .active := by rfl

/-- Second proper coloring $\widetilde{\varphi}^2$ of Example 3. -/
def ex3Phi2 {P : Type u} {S : Type v} (s : S) (p q : P) : ColoredFormula P S :=
  .and (.box s (.or (.atom p .active)
      (.and (.negAtom p .inactive) (.negAtom p .active) .active) .active) .active)
    (.dia s (.or (.atom q .inactive) (.negAtom q .inactive) .inactive) .inactive) .active
lemma ex3Phi2_def {P : Type u} {S : Type v} (s : S) (p q : P) :
    ex3Phi2 s p q = .and (.box s (.or (.atom p .active)
      (.and (.negAtom p .inactive) (.negAtom p .active) .active) .active) .active)
    (.dia s (.or (.atom q .inactive) (.negAtom q .inactive) .inactive) .inactive) .active := by rfl

/-- Third proper coloring $\widetilde{\varphi}^3$ of Example 3. -/
def ex3Phi3 {P : Type u} {S : Type v} (s : S) (p q : P) : ColoredFormula P S :=
  .and (.box s (.or (.atom p .inactive)
      (.and (.negAtom p .inactive) (.negAtom p .inactive) .inactive) .inactive) .inactive)
    (.dia s (.or (.atom q .active) (.negAtom q .active) .active) .active) .active
lemma ex3Phi3_def {P : Type u} {S : Type v} (s : S) (p q : P) :
    ex3Phi3 s p q = .and (.box s (.or (.atom p .inactive)
      (.and (.negAtom p .inactive) (.negAtom p .inactive) .inactive) .inactive) .inactive)
    (.dia s (.or (.atom q .active) (.negAtom q .active) .active) .active) .active := by rfl

/-- `ex3Formula s p q` has exact proper-coloring list `[ex3Phi1, ex3Phi2, ex3Phi3]`. -/
theorem ex3Formula_properColoringList {P : Type u} {S : Type v} (s : S) (p q : P) :
    (ex3Formula s p q).properColoringList = [ex3Phi1 s p q, ex3Phi2 s p q, ex3Phi3 s p q] := by
  simp [ex3Formula_def, Formula.properColoringList_def, Formula.inactiveColoring_def,
    ex3Phi1_def, ex3Phi2_def, ex3Phi3_def]

/-- Exact finite set $\mathrm{pcs}(\varphi) = \{\widetilde{\varphi}^1, \widetilde{\varphi}^2,
\widetilde{\varphi}^3\}$. -/
theorem ex3Formula_pcs_eq {P : Type u} {S : Type v} [DecidableEq P] [DecidableEq S]
    (s : S) (p q : P) :
    (ex3Formula s p q).pcs = {ex3Phi1 s p q, ex3Phi2 s p q, ex3Phi3 s p q} := by
  rw [Formula.pcs_def, ex3Formula_properColoringList]; simp [List.toFinset_cons]

/-- `(ex3Formula s p q).pcs` has cardinality 3. -/
theorem ex3Formula_pcs_card {P : Type u} {S : Type v} [DecidableEq P] [DecidableEq S]
    (s : S) (p q : P) : (ex3Formula s p q).pcs.card = 3 := by
  rw [ex3Formula_pcs_eq,
    Finset.card_insert_of_notMem (by simp [ex3Phi1_def, ex3Phi2_def, ex3Phi3_def]),
    Finset.card_insert_of_notMem (by simp [ex3Phi2_def, ex3Phi3_def]), Finset.card_singleton]

/-- Universal validity of `ex3Implication s p q` across all standpoint models in `Type w`. -/
theorem ex3Implication_validUniv {P : Type u} {S : Type v} (star s : S) (p q : P) :
    (ex3Implication s p q).ValidUniv.{u, v, w} star := by
  intro Ω M π _; rw [ex3Implication_def, ex3Formula_def]
  simp only [Formula.satisfies_and, Formula.satisfies_box, Formula.satisfies_or,
    Formula.satisfies_atom, Formula.satisfies_negAtom, Formula.satisfies_dia]
  refine ⟨fun π' _ ↦ (Classical.em (π' ∈ M.val p)).elim Or.inl (fun hp ↦ Or.inr ⟨hp, hp⟩), ?_⟩
  obtain ⟨π', hπ'⟩ := M.standpoints_nonempty s; exact ⟨π', hπ', Classical.em (π' ∈ M.val q)⟩

theorem ex3_coloredProve_eq_true {P : Type u} {S : Type v}
    [Fintype S] [DecidableEq P] [DecidableEq S] (star s : S) (p q : P) :
    coloredProve star (ex3Implication s p q) = true := by
  rw [coloredProve_eq_true_iff]; intro φc hφc; rw [ex3Implication_def] at hφc ⊢; by_contra hne
  exact not_valid_of_coloredProofSearch_false hφc (fun _ hγ ↦ by simp at hγ)
    (Bool.eq_false_iff.mpr hne)
    (StandpointImplication.valid_of_validUniv (ex3Implication_validUniv.{u, v, 0} star s p q))

theorem ex3_coloredProofSearch_eq_true {P : Type u} {S : Type v}
    [Fintype S] [DecidableEq P] [DecidableEq S] (star s : S) (p q : P) :
    (coloredProofSearch star (ColoredSequent.initial ∅ (ex3Phi1 s p q))).1 = true ∧
    (coloredProofSearch star (ColoredSequent.initial ∅ (ex3Phi2 s p q))).1 = true ∧
    (coloredProofSearch star (ColoredSequent.initial ∅ (ex3Phi3 s p q))).1 = true := by
  have h := (coloredProve_eq_true_iff star _).mp (ex3_coloredProve_eq_true star s p q)
  rw [ex3Implication_def, ex3Formula_pcs_eq] at h
  exact ⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩

theorem ex3_prove_eq_true {P : Type u} {S : Type v}
    [Fintype S] [DecidableEq P] [DecidableEq S] (star s : S) (p q : P) :
    prove star (ex3Implication s p q) = true := by
  have : Nonempty P := ⟨p⟩
  rw [prove_eq_true_iff_valid (fun _ hγ ↦ by rw [ex3Implication_def] at hγ; simp at hγ)]
  exact StandpointImplication.valid_of_validUniv (ex3Implication_validUniv.{u, v, 0} star s p q)

theorem ex3_proofSearch_eq_true {P : Type u} {S : Type v} [Fintype S] [DecidableEq P]
    [DecidableEq S] (star s : S) (p q : P) (c : ComponentColoring P S) :
    (proofSearch star ∅ (ex3Formula s p q) c).1 = true :=
  (prove_eq_true_iff star (ex3Implication s p q)).mp (ex3_prove_eq_true star s p q) c

/-- Explicit zipped $\mathsf{NS}(\mathcal{V})$ derivation matching the bottom tree of
`fig:proof-construction-example` (`proof-search.tex:203-226`). -/
def ex3ZipDeriv {P : Type u} {S : Type v} (star s : S) (p q : P) :
    NSDeriv star (NestedSequent.ofImplication (ex3Implication s p q)) :=
  let ψ₂ : Formula P S := .and (.negAtom p) (.negAtom p)
  let ψ₁ : Formula P S := .or (.atom p) ψ₂
  let ψ₀ : Formula P S := .box s ψ₁
  let ψ₃ : Formula P S := .or (.atom q) (.negAtom q)
  let φ := ex3Formula s p q
  let Np : Nesting P S := ⟨s, .negAtom p ::ₘ .atom p ::ₘ ψ₂ ::ₘ {ψ₁}, 1⟩
  let Nq : Nesting P S := ⟨s, .atom q ::ₘ .negAtom q ::ₘ ψ₃ ::ₘ 0, 1⟩
  let dLeft : NSDeriv star ⟨∅, ψ₀ ::ₘ {φ}, 0⟩ :=
    .box (s := s) (φ := ψ₁) (π' := 1) (Or.inl (by simp [ψ₀])) (by simp) <|
      .orNest (φ := .atom p) (ψ := ψ₂) (N := ⟨s, {ψ₁}, 1⟩) (rest := 0) (by simp [ψ₁]) <|
        .andNest (φ := .negAtom p) (ψ := .negAtom p)
          (N := ⟨s, .atom p ::ₘ ψ₂ ::ₘ {ψ₁}, 1⟩) (rest := 0) (by simp [ψ₂])
          (.idNest (N := Np) (p := p) (by simp [Np]) (by simp [Np]) (by simp [Np]))
          (.idNest (N := Np) (p := p) (by simp [Np]) (by simp [Np]) (by simp [Np]))
  let dRight : NSDeriv star ⟨∅, (.dia s ψ₃) ::ₘ {φ}, 0⟩ :=
    .nest s (π' := 1) (by simp) <|
      .dia₁Root (s := s) (φ := ψ₃) (N' := ⟨s, 0, 1⟩) (rest := 0) (by simp) (.refl s) <|
        .orNest (φ := .atom q) (ψ := .negAtom q) (N := ⟨s, ψ₃ ::ₘ 0, 1⟩) (rest := 0)
          (by simp [ψ₃]) (.idNest (N := Nq) (p := q) (by simp [Nq]) (by simp [Nq]) (by simp [Nq]))
  have heq : NestedSequent.ofImplication (ex3Implication s p q) = ⟨∅, {φ}, 0⟩ := by
    rw [NestedSequent.ofImplication_def, ex3Implication_def]
  heq ▸ .andRoot (φ := ψ₀) (ψ := .dia s ψ₃) (Multiset.mem_singleton.mpr rfl) dLeft dRight

theorem ex3_derivable {P : Type u} {S : Type v} (star s : S) (p q : P) :
    (NestedSequent.ofImplication (ex3Implication s p q)).Derivable star :=
  (NestedSequent.derivable_iff star _).mpr ⟨ex3ZipDeriv star s p q⟩

end Papers.arxiv_2205_02749
