module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Lion, Farhad Arbab, Carolyn
   Talcott, "A Formal Framework for Distributed Cyber-Physical Systems", arXiv:2207.01048,
   https://arxiv.org/abs/2207.01048. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01048.TES
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Components, Refinement, Containment, and Algebraic Products

Formalization of components, refinement, containment, interaction signatures, algebraic products,
and the synchronous product `⋈` from Section 2 (`main.tex:109-337, 449, 709, 787-828`) of
Benjamin Lion, Farhad Arbab, and Carolyn Talcott, *A Formal Framework for Distributed
Cyber-Physical Systems* (`arXiv:2207.01048`).

## Main definitions

- `Component`: component `C = (E, L)` with interface `E ⊆ 𝔼` and behavior `L ⊆ TES(E)`
  (`main.tex:109-112`, Definition 1).
- `Component.unit`, `Component.zero`, `Component.free`, `Component.union`, `Component.sUnion`:
  unit `1`, empty `0`, free component `(E, TES(E))`, binary and indexed unions (`main.tex:449,
  555, 820-821`).
- `Component.Refines`: refinement `B ⊑ A` (`main.tex:194-197`, Definition 2).
- `Component.Contained`: component containment `A ≤ B` (`main.tex:207-211`, Definition 3).
- `InteractionSignature`, `Component.prod`: interaction signature `Σ = (R, ⊕)` and product
  `A ×_Σ B` (`main.tex:236-251`, Definition 4).
- `IsCommutativeProd`, `IsAssociativeProd`, `IsIdempotentProd`, `IsMonotonicProd`: algebraic
  laws and monotonicity (`main.tex:319-323`, Definition 5).
- `syncRel`, `syncSig`, `syncProd`: synchronous interaction signature `Σ_sync = (R_sync, ∪)`
  and product `⋈` (`main.tex:264-292`, Example 4).

## Main results

- `Component.refinementPartialOrder`: Lemma 1 (`lemma:po-ref`, `main.tex:198-204`).
- `Component.containmentPreorder`, `Component.containmentPartialOrder`: Lemma 2
  (`lemma:po-cont`, `main.tex:213-220`), plus `exists_contained_mutual_ne` (`main.tex:222-226`).
- `Component.prod_union_right`, `Component.prod_sUnion_right`: distributivity of product over
  same-interface unions (`main.tex:822-828`).
- `syncProd_comm`, `syncProd_assoc`: commutativity (`main.tex:537`) and associativity of `⋈`.
- `not_isMonotonicProd_syncProd`, `syncProd_refines_of_inter_eq`,
  `exists_not_syncProd_refines_of_mem_sdiff_inter`: counterexample and sharp repair for Lemma 3
  (`lemma:comp`, `main.tex:331-337`, `809-815`).
-/

public section

namespace Papers.arxiv_2207_01048

universe u

/-- A component `C = (E, L)` consisting of an interface `E ⊆ 𝔼` and a behavior `L ⊆ TES(E)`
(`main.tex:109-112`, Definition 1). Equality is strict structural equality of interface and
behavior (`main.tex:341`). -/
@[ext]
structure Component (𝔼 : Type u) where
  /-- The set of observable events `E` (interface). -/
  interface : Set 𝔼
  /-- The set of acceptable timed-event streams `L` (behavior). -/
  behavior : Set (TES 𝔼)
  /-- Every TES in `L` ranges over `E` (`L ⊆ TES(E)`). -/
  behavior_subset : behavior ⊆ TES.over interface

namespace Component

variable {𝔼 : Type u}

/-- The unit component `1 = (∅, TES(∅))` (`main.tex:449`). -/
def unit (𝔼 : Type u) : Component 𝔼 where
  interface := ∅
  behavior := TES.over ∅
  behavior_subset := Set.Subset.rfl

@[simp]
theorem unit_interface : (unit 𝔼).interface = ∅ := by rfl

@[simp]
theorem unit_behavior : (unit 𝔼).behavior = TES.over ∅ := by rfl

/-- The empty component `0 = (∅, ∅)` (`main.tex:449`). -/
def zero (𝔼 : Type u) : Component 𝔼 where
  interface := ∅
  behavior := ∅
  behavior_subset := Set.empty_subset _

@[simp]
theorem zero_interface : (zero 𝔼).interface = ∅ := by rfl

@[simp]
theorem zero_behavior : (zero 𝔼).behavior = ∅ := by rfl

theorem unit_ne_zero : unit 𝔼 ≠ zero 𝔼 := by
  intro h
  have hb : (unit 𝔼).behavior = (zero 𝔼).behavior := congrArg Component.behavior h
  have hmem : TES.constNat (∅ : Set 𝔼) ∈ (unit 𝔼).behavior :=
    TES.constNat_mem_over Set.Subset.rfl
  rw [hb] at hmem
  exact hmem

/-- The free component `(E, TES(E))` allowing all TESs over interface `E` (`main.tex:555`). -/
def free (E : Set 𝔼) : Component 𝔼 where
  interface := E
  behavior := TES.over E
  behavior_subset := Set.Subset.rfl

@[simp]
theorem free_interface (E : Set 𝔼) : (free E).interface = E := by rfl

@[simp]
theorem free_behavior (E : Set 𝔼) : (free E).behavior = TES.over E := by rfl

/-- Binary union of components `A ∪ B = (E_A ∪ E_B, L_A ∪ L_B)` (`main.tex:820`). -/
def union (A B : Component 𝔼) : Component 𝔼 where
  interface := A.interface ∪ B.interface
  behavior := A.behavior ∪ B.behavior
  behavior_subset := Set.union_subset
    (A.behavior_subset.trans (TES.over_mono Set.subset_union_left))
    (B.behavior_subset.trans (TES.over_mono Set.subset_union_right))

@[simp]
theorem union_interface (A B : Component 𝔼) :
    (A.union B).interface = A.interface ∪ B.interface := by rfl

@[simp]
theorem union_behavior (A B : Component 𝔼) :
    (A.union B).behavior = A.behavior ∪ B.behavior := by rfl

/-- Set union of a family of components `⋃ 𝒞 = (⋃_{C ∈ 𝒞} E_C, ⋃_{C ∈ 𝒞} L_C)`
(`main.tex:821`). -/
def sUnion (𝒞 : Set (Component 𝔼)) : Component 𝔼 where
  interface := ⋃ C ∈ 𝒞, C.interface
  behavior := ⋃ C ∈ 𝒞, C.behavior
  behavior_subset := by
    intro σ hσ
    simp only [Set.mem_iUnion] at hσ
    obtain ⟨C, hC, hσC⟩ := hσ
    exact TES.over_mono (Set.subset_biUnion_of_mem hC) (C.behavior_subset hσC)

@[simp]
theorem sUnion_interface (𝒞 : Set (Component 𝔼)) :
    (sUnion 𝒞).interface = ⋃ C ∈ 𝒞, C.interface := by rfl

@[simp]
theorem sUnion_behavior (𝒞 : Set (Component 𝔼)) :
    (sUnion 𝒞).behavior = ⋃ C ∈ 𝒞, C.behavior := by rfl

theorem sUnion_interface_eq_of_const {𝒞 : Set (Component 𝔼)} {E : Set 𝔼}
    (hne : 𝒞.Nonempty) (hE : ∀ C ∈ 𝒞, C.interface = E) :
    (sUnion 𝒞).interface = E := by
  ext e
  simp only [sUnion_interface, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨C, hC, he⟩
    rwa [hE C hC] at he
  · intro he
    obtain ⟨C, hC⟩ := hne
    exact ⟨C, hC, (hE C hC).symm ▸ he⟩

/-! ### Refinement and Lemma 1 (`main.tex:194-204, 787-790`) -/

/-- Component refinement `B ⊑ A` iff `E_B ⊆ E_A` and `L_B ⊆ L_A`
(`main.tex:194-197`, Definition 2). -/
def Refines (B A : Component 𝔼) : Prop :=
  B.interface ⊆ A.interface ∧ B.behavior ⊆ A.behavior

theorem refines_iff {B A : Component 𝔼} :
    B.Refines A ↔ B.interface ⊆ A.interface ∧ B.behavior ⊆ A.behavior := by
  rfl

theorem refines_refl (A : Component 𝔼) : A.Refines A :=
  ⟨Set.Subset.rfl, Set.Subset.rfl⟩

theorem refines_trans {A B C : Component 𝔼} (h₁ : A.Refines B) (h₂ : B.Refines C) :
    A.Refines C :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem refines_antisymm {A B : Component 𝔼} (h₁ : A.Refines B) (h₂ : B.Refines A) :
    A = B :=
  Component.ext (Set.Subset.antisymm h₁.1 h₂.1) (Set.Subset.antisymm h₁.2 h₂.2)

/-- Lemma 1 (`lemma:po-ref`, `main.tex:198-204`): refinement `⊑` is a partial order on
components. -/
@[instance_reducible]
def refinementPartialOrder (𝔼 : Type u) : PartialOrder (Component 𝔼) where
  le := Refines
  le_refl := refines_refl
  le_trans _ _ _ := refines_trans
  le_antisymm _ _ := refines_antisymm

theorem refines_sUnion {𝒞 : Set (Component 𝔼)} {C : Component 𝔼} (hC : C ∈ 𝒞) :
    C.Refines (sUnion 𝒞) :=
  ⟨Set.subset_biUnion_of_mem hC, Set.subset_biUnion_of_mem hC⟩

theorem sUnion_refines {𝒞 : Set (Component 𝔼)} {A : Component 𝔼}
    (h : ∀ C ∈ 𝒞, C.Refines A) : (sUnion 𝒞).Refines A := by
  constructor
  · exact Set.iUnion₂_subset fun C hC => (h C hC).1
  · exact Set.iUnion₂_subset fun C hC => (h C hC).2

/-! ### Containment and Lemma 2 (`main.tex:207-226, 791-806`) -/

/-- Component containment `A ≤ B` iff `E_A ⊆ E_B` and for every `σ ∈ L_A`, there exists
`τ ∈ L_B` with `σ ≤ τ` (`main.tex:211`, Definition 3). -/
def Contained (A B : Component 𝔼) : Prop :=
  A.interface ⊆ B.interface ∧ ∀ σ ∈ A.behavior, ∃ τ ∈ B.behavior, σ.Contained τ

theorem contained_iff {A B : Component 𝔼} :
    A.Contained B ↔
      A.interface ⊆ B.interface ∧ ∀ σ ∈ A.behavior, ∃ τ ∈ B.behavior, σ.Contained τ := by
  rfl

theorem contained_refl (A : Component 𝔼) : A.Contained A :=
  ⟨Set.Subset.rfl, fun σ hσ => ⟨σ, hσ, TES.contained_refl σ⟩⟩

theorem contained_trans {A B C : Component 𝔼} (h₁ : A.Contained B) (h₂ : B.Contained C) :
    A.Contained C := by
  refine ⟨h₁.1.trans h₂.1, fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, hστ⟩ := h₁.2 σ hσ
  obtain ⟨δ, hδ, hτδ⟩ := h₂.2 τ hτ
  exact ⟨δ, hδ, TES.contained_trans hστ hτδ⟩

theorem refines_imp_contained {A B : Component 𝔼} (h : A.Refines B) : A.Contained B :=
  ⟨h.1, fun σ hσ => ⟨σ, h.2 hσ, TES.contained_refl σ⟩⟩

/-- Lemma 2, Part 1 (`lemma:po-cont`, `main.tex:213-215`): containment `≤` is a preorder on
components. -/
@[instance_reducible]
def containmentPreorder (𝔼 : Type u) : Preorder (Component 𝔼) where
  le := Contained
  le_refl := contained_refl
  le_trans _ _ _ := contained_trans

/-- A component has no internal containment between distinct TESs (`main.tex:216`). -/
def IsContainmentAntichain (A : Component 𝔼) : Prop :=
  ∀ σ ∈ A.behavior, ∀ τ ∈ A.behavior, σ.Contained τ → σ = τ

theorem isContainmentAntichain_iff {A : Component 𝔼} :
    A.IsContainmentAntichain ↔
      ∀ σ ∈ A.behavior, ∀ τ ∈ A.behavior, σ.Contained τ → σ = τ :=
  Iff.rfl

theorem IsContainmentAntichain.apply {A : Component 𝔼} (h : A.IsContainmentAntichain)
    {σ τ : TES 𝔼} (hσ : σ ∈ A.behavior) (hτ : τ ∈ A.behavior)
    (hsub : σ.Contained τ) : σ = τ :=
  h σ hσ τ hτ hsub

/-- Antisymmetry of component containment on antichain components (`main.tex:216, 798-804`). -/
theorem contained_antisymm_of_antichain {A B : Component 𝔼}
    (hA : A.IsContainmentAntichain) (hB : B.IsContainmentAntichain)
    (hAB : A.Contained B) (hBA : B.Contained A) : A = B := by
  apply Component.ext
  · exact Set.Subset.antisymm hAB.1 hBA.1
  · ext σ
    constructor
    · intro hσ
      obtain ⟨τ, hτ, hστ⟩ := hAB.2 σ hσ
      obtain ⟨δ, hδ, hτδ⟩ := hBA.2 τ hτ
      have hσδ : σ = δ := hA σ hσ δ hδ (TES.contained_trans hστ hτδ)
      have hστ_eq : σ = τ := TES.contained_antisymm hστ (hσδ ▸ hτδ)
      exact hστ_eq ▸ hτ
    · intro hσ
      obtain ⟨τ, hτ, hστ⟩ := hBA.2 σ hσ
      obtain ⟨δ, hδ, hτδ⟩ := hAB.2 τ hτ
      have hσδ : σ = δ := hB σ hσ δ hδ (TES.contained_trans hστ hτδ)
      have hστ_eq : σ = τ := TES.contained_antisymm hστ (hσδ ▸ hτδ)
      exact hστ_eq ▸ hτ

/-- Lemma 2, Part 2 (`lemma:po-cont`, `main.tex:216-217`): on any set `𝒞` of components whose
elements have no internal containment between distinct TESs, containment `≤` is a partial
order. -/
@[instance_reducible]
def containmentPartialOrder (𝒞 : Set (Component 𝔼))
    (h𝒞 : ∀ A ∈ 𝒞, A.IsContainmentAntichain) : PartialOrder 𝒞 where
  le A B := A.1.Contained B.1
  le_refl A := contained_refl A.1
  le_trans _ _ _ := contained_trans
  le_antisymm A B hAB hBA :=
    Subtype.ext (contained_antisymm_of_antichain (h𝒞 A.1 A.2) (h𝒞 B.1 B.2) hAB hBA)

/-- Remark (`main.tex:222-226`): without the antichain hypothesis of Lemma 2, mutual containment
`A ≤ B` and `B ≤ A` does not imply `A = B`. -/
theorem exists_contained_mutual_ne {a b : 𝔼} (hab : a ≠ b) :
    ∃ A B : Component 𝔼, A.Contained B ∧ B.Contained A ∧ A ≠ B := by
  let E : Set 𝔼 := {a, b}
  let σ : TES 𝔼 := TES.constNat E
  let τ : TES 𝔼 := TES.constNat {a}
  have hσE : σ ∈ TES.over E := TES.constNat_mem_over Set.Subset.rfl
  have hτE : τ ∈ TES.over E := TES.constNat_mem_over (Set.singleton_subset_iff.mpr (Or.inl rfl))
  let A : Component 𝔼 := ⟨E, {σ, τ}, fun δ hδ => by rcases hδ with rfl | rfl <;> assumption⟩
  let B : Component 𝔼 := ⟨E, {σ}, fun δ hδ => by rcases hδ with rfl; exact hσE⟩
  refine ⟨A, B, ?_, ?_, ?_⟩
  · refine ⟨Set.Subset.rfl, fun δ hδ => ?_⟩
    rcases hδ with rfl | rfl
    · exact ⟨σ, rfl, TES.contained_refl σ⟩
    · refine ⟨σ, rfl, TES.contained_iff.mpr ⟨fun _ => ?_, TES.constNat_time_eq _ _⟩⟩
      simp only [σ, τ, TES.constNat_obs]
      exact Set.singleton_subset_iff.mpr (Or.inl rfl)
  · refine ⟨Set.Subset.rfl, fun δ hδ => ?_⟩
    rcases hδ with rfl
    exact ⟨σ, Or.inl rfl, TES.contained_refl σ⟩
  · intro hAB
    have hmem : τ ∈ B.behavior := by
      have h : τ ∈ A.behavior := Or.inr rfl
      rwa [hAB] at h
    have hEq : τ = σ := hmem
    have hobs : τ.obs 0 = σ.obs 0 := congrArg (fun x : TES 𝔼 => x.obs 0) hEq
    have hb : b ∈ ({a} : Set 𝔼) := by
      rw [← TES.constNat_obs {a} 0]
      change b ∈ τ.obs 0
      rw [hobs]
      rw [TES.constNat_obs]
      exact Or.inr rfl
    exact hab hb.symm

end Component

/-! ### Interaction signatures and algebraic product (`main.tex:228-251`) -/

/-- An interaction signature `Σ = (R, ⊕)` (`main.tex:234-244`), consisting of a composability
relation `R(E_A, E_B)` on TESs and a composition function `⊕ : TES(E_A) × TES(E_B) →
TES(E_A ∪ E_B)`. -/
structure InteractionSignature (𝔼 : Type u) where
  /-- Composability relation `R(E_1, E_2)` between TESs over interfaces `E_1` and `E_2`. -/
  rel : Set 𝔼 → Set 𝔼 → Set (TES 𝔼 × TES 𝔼)
  /-- Composition function `⊕` combining two TESs. -/
  comp : TES 𝔼 → TES 𝔼 → TES 𝔼
  /-- Closure of `⊕`: composing composable TESs over `E_1` and `E_2` yields a TES over
  `E_1 ∪ E_2`. -/
  comp_over : ∀ {E₁ E₂ : Set 𝔼} {σ τ : TES 𝔼},
    σ ∈ TES.over E₁ → τ ∈ TES.over E₂ → (σ, τ) ∈ rel E₁ E₂ → comp σ τ ∈ TES.over (E₁ ∪ E₂)

namespace Component

variable {𝔼 : Type u}

/-- The product `A ×_Σ B` of components `A` and `B` under interaction signature `sig = (R, ⊕)`
(`main.tex:245-251`, Definition 4). -/
def prod (sig : InteractionSignature 𝔼) (A B : Component 𝔼) : Component 𝔼 where
  interface := A.interface ∪ B.interface
  behavior :=
    { η | ∃ σ ∈ A.behavior, ∃ τ ∈ B.behavior,
      (σ, τ) ∈ sig.rel A.interface B.interface ∧ η = sig.comp σ τ }
  behavior_subset := by
    rintro η ⟨σ, hσ, τ, hτ, hrel, rfl⟩
    exact sig.comp_over (A.behavior_subset hσ) (B.behavior_subset hτ) hrel

@[simp]
theorem prod_interface (sig : InteractionSignature 𝔼) (A B : Component 𝔼) :
    (prod sig A B).interface = A.interface ∪ B.interface := by rfl

theorem mem_prod_behavior_iff {sig : InteractionSignature 𝔼} {A B : Component 𝔼} {η : TES 𝔼} :
    η ∈ (prod sig A B).behavior ↔
      ∃ σ ∈ A.behavior, ∃ τ ∈ B.behavior,
        (σ, τ) ∈ sig.rel A.interface B.interface ∧ η = sig.comp σ τ := by
  rfl

/-- Distributivity of `×_Σ` over binary union of components sharing the same interface
(`main.tex:822-828`). -/
theorem prod_union_right (sig : InteractionSignature 𝔼) (A B C : Component 𝔼)
    (hE : B.interface = C.interface) :
    prod sig A (B.union C) = (prod sig A B).union (prod sig A C) := by
  apply Component.ext
  · simp [hE]
  · ext η
    have hBC : (B.union C).interface = C.interface := by simp [hE]
    simp only [mem_prod_behavior_iff, union_behavior, Set.mem_union, hBC]
    constructor
    · rintro ⟨σ, hσ, τ, hτ | hτ, hrel, rfl⟩
      · exact Or.inl ⟨σ, hσ, τ, hτ, hE.symm ▸ hrel, rfl⟩
      · exact Or.inr ⟨σ, hσ, τ, hτ, hrel, rfl⟩
    · rintro (⟨σ, hσ, τ, hτ, hrel, rfl⟩ | ⟨σ, hσ, τ, hτ, hrel, rfl⟩)
      · exact ⟨σ, hσ, τ, Or.inl hτ, hE ▸ hrel, rfl⟩
      · exact ⟨σ, hσ, τ, Or.inr hτ, hrel, rfl⟩

/-- Distributivity of `×_Σ` over a nonempty set union of components sharing interface `E`. -/
theorem prod_sUnion_right (sig : InteractionSignature 𝔼) (A : Component 𝔼)
    {𝒞 : Set (Component 𝔼)} {E : Set 𝔼} (hne : 𝒞.Nonempty)
    (hE : ∀ C ∈ 𝒞, C.interface = E) :
    prod sig A (sUnion 𝒞) = sUnion (prod sig A '' 𝒞) := by
  have hsE : (sUnion 𝒞).interface = E := sUnion_interface_eq_of_const hne hE
  apply Component.ext
  · rw [prod_interface, hsE]
    ext e
    simp only [sUnion_interface, Set.mem_union, Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · rintro (he | he)
      · obtain ⟨C, hC⟩ := hne
        exact ⟨prod sig A C, ⟨C, hC, rfl⟩, Or.inl he⟩
      · obtain ⟨C, hC⟩ := hne
        exact ⟨prod sig A C, ⟨C, hC, rfl⟩, Or.inr ((hE C hC).symm ▸ he)⟩
    · rintro ⟨_, ⟨C, hC, rfl⟩, he | he⟩
      · exact Or.inl he
      · exact Or.inr (hE C hC ▸ he)
  · ext η
    simp only [mem_prod_behavior_iff, sUnion_behavior, Set.mem_iUnion, Set.mem_image,
      exists_prop, hsE]
    constructor
    · rintro ⟨σ, hσ, τ, ⟨C, hC, hτC⟩, hrel, rfl⟩
      exact ⟨prod sig A C, ⟨C, hC, rfl⟩, σ, hσ, τ, hτC, (hE C hC).symm ▸ hrel, rfl⟩
    · rintro ⟨_, ⟨C, hC, rfl⟩, σ, hσ, τ, hτC, hrel, rfl⟩
      exact ⟨σ, hσ, τ, ⟨C, hC, hτC⟩, hE C hC ▸ hrel, rfl⟩

/-- Distributivity of `×_Σ` on the left over a nonempty set union of components sharing
interface `E`. -/
theorem prod_sUnion_left (sig : InteractionSignature 𝔼) (B : Component 𝔼)
    {𝒞 : Set (Component 𝔼)} {E : Set 𝔼} (hne : 𝒞.Nonempty)
    (hE : ∀ C ∈ 𝒞, C.interface = E) :
    prod sig (sUnion 𝒞) B = sUnion ((fun C => prod sig C B) '' 𝒞) := by
  have hsE : (sUnion 𝒞).interface = E := sUnion_interface_eq_of_const hne hE
  apply Component.ext
  · rw [prod_interface, hsE]
    ext e
    simp only [sUnion_interface, Set.mem_union, Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · rintro (he | he)
      · obtain ⟨C, hC⟩ := hne
        exact ⟨prod sig C B, ⟨C, hC, rfl⟩, Or.inl ((hE C hC).symm ▸ he)⟩
      · obtain ⟨C, hC⟩ := hne
        exact ⟨prod sig C B, ⟨C, hC, rfl⟩, Or.inr he⟩
    · rintro ⟨_, ⟨C, hC, rfl⟩, he | he⟩
      · exact Or.inl (hE C hC ▸ he)
      · exact Or.inr he
  · ext η
    simp only [mem_prod_behavior_iff, sUnion_behavior, Set.mem_iUnion, Set.mem_image,
      exists_prop, hsE]
    constructor
    · rintro ⟨σ, ⟨C, hC, hσC⟩, τ, hτ, hrel, rfl⟩
      exact ⟨prod sig C B, ⟨C, hC, rfl⟩, σ, hσC, τ, hτ, (hE C hC).symm ▸ hrel, rfl⟩
    · rintro ⟨_, ⟨C, hC, rfl⟩, σ, hσC, τ, hτ, hrel, rfl⟩
      exact ⟨σ, ⟨C, hC, hσC⟩, τ, hτ, hE C hC ▸ hrel, rfl⟩

end Component

/-! ### Properties of component products (`main.tex:319-323, 415, 520`) -/

section ProductProperties

variable {𝔼 : Type u}

/-- Commutativity of a binary product on components. -/
def IsCommutativeProd (op : Component 𝔼 → Component 𝔼 → Component 𝔼) : Prop :=
  ∀ A B : Component 𝔼, op A B = op B A

theorem isCommutativeProd_iff {op : Component 𝔼 → Component 𝔼 → Component 𝔼} :
    IsCommutativeProd op ↔ ∀ A B : Component 𝔼, op A B = op B A := by
  rfl

theorem IsCommutativeProd.apply {op : Component 𝔼 → Component 𝔼 → Component 𝔼}
    (h : IsCommutativeProd op) (A B : Component 𝔼) : op A B = op B A :=
  h A B

/-- Associativity of a binary product on components. -/
def IsAssociativeProd (op : Component 𝔼 → Component 𝔼 → Component 𝔼) : Prop :=
  ∀ A B C : Component 𝔼, op (op A B) C = op A (op B C)

theorem isAssociativeProd_iff {op : Component 𝔼 → Component 𝔼 → Component 𝔼} :
    IsAssociativeProd op ↔ ∀ A B C : Component 𝔼, op (op A B) C = op A (op B C) := by
  rfl

theorem IsAssociativeProd.apply {op : Component 𝔼 → Component 𝔼 → Component 𝔼}
    (h : IsAssociativeProd op) (A B C : Component 𝔼) : op (op A B) C = op A (op B C) :=
  h A B C

/-- Idempotency of a binary product on components. -/
def IsIdempotentProd (op : Component 𝔼 → Component 𝔼 → Component 𝔼) : Prop :=
  ∀ A : Component 𝔼, op A A = A

theorem isIdempotentProd_iff {op : Component 𝔼 → Component 𝔼 → Component 𝔼} :
    IsIdempotentProd op ↔ ∀ A : Component 𝔼, op A A = A := by
  rfl

theorem IsIdempotentProd.apply {op : Component 𝔼 → Component 𝔼 → Component 𝔼}
    (h : IsIdempotentProd op) (A : Component 𝔼) : op A A = A :=
  h A

/-- Monotonicity of a product with respect to refinement (`main.tex:319-323`, Definition 5):
for all `A, B, C`, if `B ⊑ A` then `B × C ⊑ A × C`. -/
def IsMonotonicProd (op : Component 𝔼 → Component 𝔼 → Component 𝔼) : Prop :=
  ∀ A B C : Component 𝔼, B.Refines A → (op B C).Refines (op A C)

theorem isMonotonicProd_iff {op : Component 𝔼 → Component 𝔼 → Component 𝔼} :
    IsMonotonicProd op ↔
      ∀ A B C : Component 𝔼, B.Refines A → (op B C).Refines (op A C) :=
  Iff.rfl

theorem IsMonotonicProd.apply {op : Component 𝔼 → Component 𝔼 → Component 𝔼}
    (h : IsMonotonicProd op) {A B : Component 𝔼} (hBA : B.Refines A) (C : Component 𝔼) :
    (op B C).Refines (op A C) :=
  h A B C hBA

end ProductProperties

/-! ### Synchronous interaction signature and product `⋈` (`main.tex:264-292`) -/

section SyncProduct

variable {𝔼 : Type u}

/-- Synchronous composability relation `R_sync(E_1, E_2)` (`main.tex:286-287`, Example 4):
`∀ t ∈ ℝ₊, σ(t) ∩ E_2 = τ(t) ∩ E_1`. -/
def syncRel (E₁ E₂ : Set 𝔼) (σ τ : TES 𝔼) : Prop :=
  ∀ t : PosReal, σ.atTime t ∩ E₂ = τ.atTime t ∩ E₁

theorem syncRel_iff {E₁ E₂ : Set 𝔼} {σ τ : TES 𝔼} :
    syncRel E₁ E₂ σ τ ↔ ∀ t : PosReal, σ.atTime t ∩ E₂ = τ.atTime t ∩ E₁ := by
  rfl

theorem syncRel_symm {E₁ E₂ : Set 𝔼} {σ τ : TES 𝔼} (h : syncRel E₁ E₂ σ τ) :
    syncRel E₂ E₁ τ σ :=
  fun t => (h t).symm

/-- Synchronous interaction signature `Σ_sync = (R_sync, ∪)` (`main.tex:281-289`, Example 4). -/
noncomputable def syncSig (𝔼 : Type u) : InteractionSignature 𝔼 where
  rel := fun E₁ E₂ => { p | syncRel E₁ E₂ p.1 p.2 }
  comp := TES.union
  comp_over hσ hτ _ := TES.union_mem_over hσ hτ

/-- Synchronous product `A ⋈ B = A ×_{Σ_sync} B` (`main.tex:289`, Example 4). -/
noncomputable def syncProd (A B : Component 𝔼) : Component 𝔼 :=
  Component.prod (syncSig 𝔼) A B

theorem syncProd_eq_prod (A B : Component 𝔼) :
    syncProd A B = Component.prod (syncSig 𝔼) A B := by rfl

@[simp]
theorem syncProd_interface (A B : Component 𝔼) :
    (syncProd A B).interface = A.interface ∪ B.interface := by rfl

theorem mem_syncProd_behavior_iff {A B : Component 𝔼} {η : TES 𝔼} :
    η ∈ (syncProd A B).behavior ↔
      ∃ σ ∈ A.behavior, ∃ τ ∈ B.behavior,
        syncRel A.interface B.interface σ τ ∧ η = σ.union τ := by
  rfl

/-- Commutativity of the synchronous product `⋈` (`main.tex:537`). -/
theorem syncProd_comm : IsCommutativeProd (syncProd (𝔼 := 𝔼)) := by
  intro A B
  apply Component.ext
  · exact Set.union_comm A.interface B.interface
  · ext η
    simp only [mem_syncProd_behavior_iff]
    constructor
    · rintro ⟨σ, hσ, τ, hτ, hrel, rfl⟩
      exact ⟨τ, hτ, σ, hσ, syncRel_symm hrel, TES.union_comm σ τ⟩
    · rintro ⟨τ, hτ, σ, hσ, hrel, rfl⟩
      exact ⟨σ, hσ, τ, hτ, syncRel_symm hrel, TES.union_comm τ σ⟩

private theorem syncRel_assoc_forward {E₁ E₂ E₃ : Set 𝔼} {α β γ : TES 𝔼}
    (hα : α ∈ TES.over E₁) (hβ : β ∈ TES.over E₂)
    (h12 : syncRel E₁ E₂ α β) (h12_3 : syncRel (E₁ ∪ E₂) E₃ (α.union β) γ) :
    syncRel E₂ E₃ β γ ∧ syncRel E₁ (E₂ ∪ E₃) α (β.union γ) := by
  constructor
  · intro t
    ext e
    constructor
    · rintro ⟨heβ, he3⟩
      have hmem : e ∈ (α.union β).atTime t ∩ E₃ := by
        rw [TES.atTime_union]
        exact ⟨Or.inr heβ, he3⟩
      rw [h12_3 t] at hmem
      exact ⟨hmem.1, TES.atTime_subset_of_mem_over hβ t heβ⟩
    · rintro ⟨heγ, he2⟩
      have hmem : e ∈ γ.atTime t ∩ (E₁ ∪ E₂) := ⟨heγ, Or.inr he2⟩
      rw [← h12_3 t, TES.atTime_union] at hmem
      rcases hmem.1 with heα | heβ
      · have h1 : e ∈ α.atTime t ∩ E₂ := ⟨heα, he2⟩
        rw [h12 t] at h1
        exact ⟨h1.1, hmem.2⟩
      · exact ⟨heβ, hmem.2⟩
  · intro t
    ext e
    rw [TES.atTime_union]
    constructor
    · rintro ⟨heα, he2 | he3⟩
      · have h1 : e ∈ α.atTime t ∩ E₂ := ⟨heα, he2⟩
        rw [h12 t] at h1
        exact ⟨Or.inl h1.1, h1.2⟩
      · have h2 : e ∈ (α.union β).atTime t ∩ E₃ := by
          rw [TES.atTime_union]
          exact ⟨Or.inl heα, he3⟩
        rw [h12_3 t] at h2
        exact ⟨Or.inr h2.1, TES.atTime_subset_of_mem_over hα t heα⟩
    · rintro ⟨heβ | heγ, he1⟩
      · have h1 : e ∈ β.atTime t ∩ E₁ := ⟨heβ, he1⟩
        rw [← h12 t] at h1
        exact ⟨h1.1, Or.inl h1.2⟩
      · have h2 : e ∈ γ.atTime t ∩ (E₁ ∪ E₂) := ⟨heγ, Or.inl he1⟩
        rw [← h12_3 t, TES.atTime_union] at h2
        rcases h2.1 with heα | heβ
        · exact ⟨heα, Or.inr h2.2⟩
        · have h1 : e ∈ β.atTime t ∩ E₁ := ⟨heβ, he1⟩
          rw [← h12 t] at h1
          exact ⟨h1.1, Or.inl h1.2⟩

/-- Associativity of the synchronous product `⋈`. -/
theorem syncProd_assoc : IsAssociativeProd (syncProd (𝔼 := 𝔼)) := by
  intro A B C
  apply Component.ext
  · exact Set.union_assoc A.interface B.interface C.interface
  · ext η
    simp only [mem_syncProd_behavior_iff, syncProd_interface]
    constructor
    · rintro ⟨σ, ⟨α, hα, β, hβ, h12, rfl⟩, γ, hγ, h12_3, rfl⟩
      obtain ⟨h23, h1_23⟩ := syncRel_assoc_forward (A.behavior_subset hα)
        (B.behavior_subset hβ) h12 h12_3
      exact ⟨α, hα, β.union γ, ⟨β, hβ, γ, hγ, h23, rfl⟩, h1_23, TES.union_assoc α β γ⟩
    · rintro ⟨α, hα, τ, ⟨β, hβ, γ, hγ, h23, rfl⟩, h1_23, rfl⟩
      have h32 : syncRel C.interface B.interface γ β := syncRel_symm h23
      have h32_1 : syncRel (C.interface ∪ B.interface) A.interface (γ.union β) α := by
        rw [Set.union_comm, TES.union_comm]
        exact syncRel_symm h1_23
      obtain ⟨h21, h3_21⟩ := syncRel_assoc_forward (C.behavior_subset hγ)
        (B.behavior_subset hβ) h32 h32_1
      have h12 : syncRel A.interface B.interface α β := syncRel_symm h21
      have h12_3 : syncRel (A.interface ∪ B.interface) C.interface (α.union β) γ := by
        rw [Set.union_comm, TES.union_comm]
        exact syncRel_symm h3_21
      exact ⟨α.union β, ⟨α, hα, β, hβ, h12, rfl⟩, γ, hγ, h12_3, (TES.union_assoc α β γ).symm⟩

/-- Section 5.1 (`main.tex:709`): components with disjoint interfaces require no synchronous
coordination; every pair of TESs in their behaviors is synchronously composable. -/
theorem syncRel_of_disjoint {E₁ E₂ : Set 𝔼} (hdisj : Disjoint E₁ E₂)
    {σ τ : TES 𝔼} (hσ : σ ∈ TES.over E₁) (hτ : τ ∈ TES.over E₂) :
    syncRel E₁ E₂ σ τ := by
  intro t
  have h1 : σ.atTime t ∩ E₂ = ∅ :=
    Set.eq_empty_of_subset (Set.inter_subset_inter_left E₂ (TES.atTime_subset_of_mem_over hσ t))
      hdisj.inter_eq
  have h2 : τ.atTime t ∩ E₁ = ∅ :=
    Set.eq_empty_of_subset (Set.inter_subset_inter_left E₁ (TES.atTime_subset_of_mem_over hτ t))
      hdisj.symm.inter_eq
  rw [h1, h2]

/-- Behavior of `B ⋈ C` when `B` and `C` have disjoint interfaces (`main.tex:709`). -/
theorem syncProd_behavior_of_disjoint {B C : Component 𝔼}
    (hdisj : Disjoint B.interface C.interface) :
    (syncProd B C).behavior = { η | ∃ σ ∈ B.behavior, ∃ τ ∈ C.behavior, η = σ.union τ } := by
  ext η
  simp only [mem_syncProd_behavior_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ, τ, hτ, _, rfl⟩
    exact ⟨σ, hσ, τ, hτ, rfl⟩
  · rintro ⟨σ, hσ, τ, hτ, rfl⟩
    exact ⟨σ, hσ, τ, hτ,
      syncRel_of_disjoint hdisj (B.behavior_subset hσ) (C.behavior_subset hτ), rfl⟩

/-! ### Silent-observation predicates and idempotency of `⋈` -/

/-- A component has no silent observations if every observation in every TES of its behavior
is nonempty. -/
def NoSilentObs (A : Component 𝔼) : Prop :=
  ∀ σ ∈ A.behavior, ∀ i : ℕ, (σ.obs i).Nonempty

theorem noSilentObs_iff (A : Component 𝔼) :
    NoSilentObs A ↔ ∀ σ ∈ A.behavior, ∀ i : ℕ, (σ.obs i).Nonempty := by rfl

/-- A component is closed under arbitrary (non-Zeno) silent-observation insertion if whenever
`σ ∈ L_A` and `τ ∈ TES(∅)`, we have `σ ∪ τ ∈ L_A` (equivalently, any TES over `E_A` extending
`dom(σ)` with identical time-indexed observables belongs to `L_A`). -/
def ClosedUnderSilentInsertion (A : Component 𝔼) : Prop :=
  ∀ σ ∈ A.behavior, ∀ τ ∈ TES.over (∅ : Set 𝔼), σ.union τ ∈ A.behavior

theorem closedUnderSilentInsertion_iff_union (A : Component 𝔼) :
    ClosedUnderSilentInsertion A ↔
      ∀ σ ∈ A.behavior, ∀ τ ∈ TES.over (∅ : Set 𝔼), σ.union τ ∈ A.behavior := by rfl

/-- Characterization of `ClosedUnderSilentInsertion` via domain extension with identical
time-indexed observables. -/
theorem closedUnderSilentInsertion_iff (A : Component 𝔼) :
    ClosedUnderSilentInsertion A ↔
      ∀ σ ∈ A.behavior, ∀ σ' ∈ TES.over A.interface,
        σ.dom ⊆ σ'.dom → (∀ t : PosReal, σ'.atTime t = σ.atTime t) → σ' ∈ A.behavior := by
  constructor
  · intro h σ hσ σ' _ hdom hat
    have heq : σ.union σ'.silentCopy = σ' := by
      apply TES.ext_dom_atTime
      · simp [Set.union_eq_right.mpr hdom]
      · intro t; simp [hat t]
    rw [← heq]
    exact h σ hσ σ'.silentCopy σ'.silentCopy_mem_over_empty
  · intro h σ hσ τ hτ
    have hmem : σ.union τ ∈ TES.over A.interface := by
      simpa only [Set.union_empty] using TES.union_mem_over (A.behavior_subset hσ) hτ
    apply h σ hσ (σ.union τ) hmem
    · simp
    · intro t
      have hτt : τ.atTime t = ∅ := Set.eq_empty_of_subset (TES.atTime_subset_of_mem_over hτ t) rfl
      simp [hτt]

private theorem eq_of_syncRel_same_interface_noSilent {E : Set 𝔼} {σ τ : TES 𝔼}
    (hσ : σ ∈ TES.over E) (hτ : τ ∈ TES.over E)
    (hσne : ∀ i : ℕ, (σ.obs i).Nonempty) (hτne : ∀ i : ℕ, (τ.obs i).Nonempty)
    (hrel : syncRel E E σ τ) : σ = τ := by
  have hat : ∀ t : PosReal, σ.atTime t = τ.atTime t := by
    intro t
    have h1 : σ.atTime t ∩ E = σ.atTime t :=
      Set.inter_eq_left.mpr (TES.atTime_subset_of_mem_over hσ t)
    have h2 : τ.atTime t ∩ E = τ.atTime t :=
      Set.inter_eq_left.mpr (TES.atTime_subset_of_mem_over hτ t)
    rw [← h1, ← h2]
    exact hrel t
  have hdom : σ.dom = τ.dom := by
    ext t
    constructor
    · intro ht
      obtain ⟨i, rfl⟩ := TES.mem_dom_iff.mp ht
      by_contra hnot
      have heq := hat (σ.time i)
      rw [TES.atTime_time, TES.atTime_of_not_mem_dom hnot] at heq
      exact (hσne i).ne_empty heq
    · intro ht
      obtain ⟨j, rfl⟩ := TES.mem_dom_iff.mp ht
      by_contra hnot
      have heq := hat (τ.time j)
      rw [TES.atTime_time, TES.atTime_of_not_mem_dom hnot] at heq
      exact (hτne j).ne_empty heq.symm
  exact TES.ext_dom_atTime hdom hat

/-- On components with no silent observations, `⋈` is idempotent. -/
theorem syncProd_idem_of_noSilentObs {A : Component 𝔼} (hA : NoSilentObs A) :
    syncProd A A = A := by
  apply Component.ext
  · exact Set.union_self A.interface
  · ext η
    simp only [mem_syncProd_behavior_iff]
    constructor
    · rintro ⟨σ, hσ, τ, hτ, hrel, rfl⟩
      have heq := eq_of_syncRel_same_interface_noSilent
        (A.behavior_subset hσ) (A.behavior_subset hτ) (hA σ hσ) (hA τ hτ) hrel
      simpa [heq] using hτ
    · intro hη
      exact ⟨η, hη, η, hη, fun _ => rfl, (TES.union_self η).symm⟩

/-- On components with no silent observations sharing the same interface, `C ⋈ D ⊑ C`
(and hence `C ⋈ D ≤ C`). -/
theorem syncProd_refines_left_of_noSilentObs {C D : Component 𝔼}
    (hE : C.interface = D.interface) (hC : NoSilentObs C) (hD : NoSilentObs D) :
    (syncProd C D).Refines C := by
  refine ⟨by simp [hE], ?_⟩
  intro η hη
  obtain ⟨σ, hσ, τ, hτ, hrel, rfl⟩ := mem_syncProd_behavior_iff.mp hη
  have hτC : τ ∈ TES.over C.interface := hE ▸ D.behavior_subset hτ
  have hrel' : syncRel C.interface C.interface σ τ := by simpa [hE] using hrel
  have heq := eq_of_syncRel_same_interface_noSilent
    (C.behavior_subset hσ) hτC (hC σ hσ) (hD τ hτ) hrel'
  simpa [heq] using hσ

/-- On components closed under arbitrary silent-observation insertion, `⋈` is idempotent. -/
theorem syncProd_idem_of_closedUnderSilentInsertion {A : Component 𝔼}
    (hA : ClosedUnderSilentInsertion A) : syncProd A A = A := by
  apply Component.ext
  · exact Set.union_self A.interface
  · ext η
    simp only [mem_syncProd_behavior_iff]
    constructor
    · rintro ⟨σ, hσ, τ, hτ, hrel, rfl⟩
      have hat : ∀ t : PosReal, (σ.union τ).atTime t = σ.atTime t := by
        intro t
        have h1 : σ.atTime t ∩ A.interface = σ.atTime t :=
          Set.inter_eq_left.mpr (TES.atTime_subset_of_mem_over (A.behavior_subset hσ) t)
        have h2 : τ.atTime t ∩ A.interface = τ.atTime t :=
          Set.inter_eq_left.mpr (TES.atTime_subset_of_mem_over (A.behavior_subset hτ) t)
        have heq : σ.atTime t = τ.atTime t := by rw [← h1, ← h2]; exact hrel t
        simp [heq]
      have hmem : σ.union τ ∈ TES.over A.interface := by
        simpa only [Set.union_self] using
          TES.union_mem_over (A.behavior_subset hσ) (A.behavior_subset hτ)
      exact (closedUnderSilentInsertion_iff A).mp hA σ hσ (σ.union τ) hmem
        (by simp) hat
    · intro hη
      exact ⟨η, hη, η, hη, fun _ => rfl, (TES.union_self η).symm⟩

/-- On components sharing interface `E` where `C` is closed under silent-observation insertion,
`C ⋈ D ⊑ C` (and hence `C ⋈ D ≤ C`). -/
theorem syncProd_refines_left_of_closedUnderSilentInsertion {C D : Component 𝔼}
    (hE : C.interface = D.interface) (hC : ClosedUnderSilentInsertion C) :
    (syncProd C D).Refines C := by
  refine ⟨by simp [hE], ?_⟩
  intro η hη
  obtain ⟨σ, hσ, τ, hτ, hrel, rfl⟩ := mem_syncProd_behavior_iff.mp hη
  have hτC : τ ∈ TES.over C.interface := hE ▸ D.behavior_subset hτ
  have hat : ∀ t : PosReal, (σ.union τ).atTime t = σ.atTime t := by
    intro t
    have h1 : σ.atTime t ∩ C.interface = σ.atTime t :=
      Set.inter_eq_left.mpr (TES.atTime_subset_of_mem_over (C.behavior_subset hσ) t)
    have h2 : τ.atTime t ∩ C.interface = τ.atTime t :=
      Set.inter_eq_left.mpr (TES.atTime_subset_of_mem_over hτC t)
    have heq : σ.atTime t = τ.atTime t := by
      rw [← h1, ← h2]
      simpa [hE] using hrel t
    simp [heq]
  have hmem : σ.union τ ∈ TES.over C.interface := by
    simpa only [Set.union_self] using TES.union_mem_over (C.behavior_subset hσ) hτC
  exact (closedUnderSilentInsertion_iff C).mp hC σ hσ (σ.union τ) hmem
    (by simp) hat

/-- Without restricting silent observations, `⋈` is not idempotent on arbitrary components
(relevant to the remark at `main.tex:528`). -/
theorem exists_not_syncProd_idem (𝔼 : Type u) :
    ∃ A : Component 𝔼, syncProd A A ≠ A := by
  let t1 : PosReal := ⟨1 / 2, by norm_num⟩
  let t2 : PosReal := ⟨1 / 3, by norm_num⟩
  let base : TES 𝔼 := TES.constNat ∅
  have ht1 : t1 < base.time 0 := by
    change (t1 : ℝ) < (base.time 0 : ℝ)
    simp only [t1, base, TES.constNat_time_val]
    norm_num
  have ht2 : t2 < base.time 0 := by
    change (t2 : ℝ) < (base.time 0 : ℝ)
    simp only [t2, base, TES.constNat_time_val]
    norm_num
  let τ₁ : TES 𝔼 := base.insertSilentHead t1 ht1
  let τ₂ : TES 𝔼 := base.insertSilentHead t2 ht2
  have hbase : base ∈ TES.over (∅ : Set 𝔼) := TES.constNat_mem_over Set.Subset.rfl
  have hτ₁ : τ₁ ∈ TES.over ∅ := TES.insertSilentHead_mem_over hbase t1 ht1
  have hτ₂ : τ₂ ∈ TES.over ∅ := TES.insertSilentHead_mem_over hbase t2 ht2
  let A : Component 𝔼 := ⟨∅, {τ₁, τ₂}, fun δ hδ => by rcases hδ with rfl | rfl <;> assumption⟩
  refine ⟨A, ?_⟩
  intro hEq
  have hmem : τ₁.union τ₂ ∈ (syncProd A A).behavior :=
    mem_syncProd_behavior_iff.mpr ⟨τ₁, Or.inl rfl, τ₂, Or.inr rfl, fun t => by simp [A], rfl⟩
  rw [hEq] at hmem
  have hdom : (τ₁.union τ₂).dom = insert t1 (insert t2 base.dom) := by
    rw [TES.dom_union, TES.dom_insertSilentHead, TES.dom_insertSilentHead]
    ext s
    simp only [Set.mem_union, Set.mem_insert_iff]
    tauto
  have ht1_ne_t2 : t1 ≠ t2 := by
    intro h
    have hv : (1 / 2 : ℝ) = 1 / 3 := congrArg Subtype.val h
    norm_num at hv
  have ht1_not_base : t1 ∉ base.dom := by
    intro h
    obtain ⟨k, hk⟩ := TES.mem_dom_iff.mp h
    have hv : ((k + 1 : ℕ) : ℝ) = 1 / 2 := by
      have := congrArg Subtype.val hk
      simpa [base, t1] using this
    have hge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith
  have ht2_not_base : t2 ∉ base.dom := by
    intro h
    obtain ⟨k, hk⟩ := TES.mem_dom_iff.mp h
    have hv : ((k + 1 : ℕ) : ℝ) = 1 / 3 := by
      have := congrArg Subtype.val hk
      simpa [base, t2] using this
    have hge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith
  rcases hmem with h1 | h2
  · have hdomEq := congrArg TES.dom h1
    rw [hdom, TES.dom_insertSilentHead] at hdomEq
    have ht2mem : t2 ∈ insert t1 base.dom := hdomEq ▸ Or.inr (Or.inl rfl)
    rcases ht2mem with heq | hbase'
    · exact ht1_ne_t2 heq.symm
    · exact ht2_not_base hbase'
  · have hdomEq := congrArg TES.dom h2
    rw [hdom, TES.dom_insertSilentHead] at hdomEq
    have ht1mem : t1 ∈ insert t2 base.dom := hdomEq ▸ Or.inl rfl
    rcases ht1mem with heq | hbase'
    · exact ht1_ne_t2 heq
    · exact ht1_not_base hbase'

/-! ### Lemma 3 (`lemma:comp`, `main.tex:331-337, 809-815`): Disproof & Sharp Repair -/

/-- Counterexample to literal Lemma 3 (`lemma:comp`, `main.tex:331-337, 809-815`):
for any nonempty event universe `𝔼`, the synchronous product `⋈` is **not** monotonic under
arbitrary interface-enlarging refinements `B ⊑ A`. Enlarging `E_B` to `E_A` introduces new
synchronization constraints with `C` on `(E_A \ E_B) ∩ E_C`, which can eliminate behaviors
present in `B ⋈ C`. -/
theorem not_isMonotonicProd_syncProd [Nonempty 𝔼] :
    ¬ IsMonotonicProd (syncProd (𝔼 := 𝔼)) := by
  intro hmono
  obtain ⟨e⟩ := ‹Nonempty 𝔼›
  let β₀ : TES 𝔼 := TES.constNat ∅
  let δ₀ : TES 𝔼 := TES.constNat {e}
  let B : Component 𝔼 := ⟨∅, {β₀}, fun σ hσ => by
    rcases hσ with rfl; exact TES.constNat_mem_over Set.Subset.rfl⟩
  let A : Component 𝔼 := ⟨{e}, {β₀}, fun σ hσ => by
    rcases hσ with rfl; exact TES.constNat_mem_over (Set.empty_subset _)⟩
  let C : Component 𝔼 := ⟨{e}, {δ₀}, fun σ hσ => by
    rcases hσ with rfl; exact TES.constNat_mem_over Set.Subset.rfl⟩
  have hBA : B.Refines A := ⟨Set.empty_subset _, Set.Subset.rfl⟩
  have hBC_AC : (syncProd B C).Refines (syncProd A C) := hmono A B C hBA
  have hrelBC : syncRel B.interface C.interface β₀ δ₀ := by
    intro t
    have hβ : β₀.atTime t = ∅ :=
      Set.eq_empty_of_subset
        (TES.atTime_subset_of_mem_over (TES.constNat_mem_over Set.Subset.rfl) t) rfl
    simp [B, C, hβ]
  have hmemBC : β₀.union δ₀ ∈ (syncProd B C).behavior :=
    mem_syncProd_behavior_iff.mpr ⟨β₀, rfl, δ₀, rfl, hrelBC, rfl⟩
  have hmemAC : β₀.union δ₀ ∈ (syncProd A C).behavior := hBC_AC.2 hmemBC
  obtain ⟨σ, hσ, τ, hτ, hrelAC, _⟩ := mem_syncProd_behavior_iff.mp hmemAC
  rcases hσ with rfl
  rcases hτ with rfl
  have ht := hrelAC (δ₀.time 0)
  have hβ0 : β₀.atTime (δ₀.time 0) = ∅ :=
    Set.eq_empty_of_subset
      (TES.atTime_subset_of_mem_over (TES.constNat_mem_over Set.Subset.rfl) _) rfl
  rw [hβ0, Set.empty_inter, TES.atTime_time] at ht
  have he : e ∈ (∅ : Set 𝔼) := by
    rw [ht]
    exact ⟨by simp [δ₀], rfl⟩
  exact he

/-- Non-degenerate counterexample to literal Lemma 3 (`lemma:comp`): when `𝔼` has at least two
distinct events, monotonicity of `⋈` fails even when all three components `A, B, C` have
nonempty interfaces and nonempty, non-silent behaviors. -/
theorem exists_syncProd_not_refines_nonempty {a b : 𝔼} (hab : a ≠ b) :
    ∃ A B C : Component 𝔼,
      A.interface.Nonempty ∧ B.interface.Nonempty ∧ C.interface.Nonempty ∧
      A.behavior.Nonempty ∧ B.behavior.Nonempty ∧ C.behavior.Nonempty ∧
      NoSilentObs A ∧ NoSilentObs B ∧ NoSilentObs C ∧
      B.Refines A ∧ ¬ (syncProd B C).Refines (syncProd A C) := by
  let β₀ : TES 𝔼 := TES.constNat {a}
  let δ₀ : TES 𝔼 := TES.constNat {a, b}
  let B : Component 𝔼 := ⟨{a}, {β₀}, fun σ hσ => by
    rcases hσ with rfl; exact TES.constNat_mem_over Set.Subset.rfl⟩
  let A : Component 𝔼 := ⟨{a, b}, {β₀}, fun σ hσ => by
    rcases hσ with rfl
    exact TES.constNat_mem_over (Set.singleton_subset_iff.mpr (Or.inl rfl))⟩
  let C : Component 𝔼 := ⟨{a, b}, {δ₀}, fun σ hσ => by
    rcases hσ with rfl; exact TES.constNat_mem_over Set.Subset.rfl⟩
  have hnoA : NoSilentObs A := fun σ hσ _ => by rcases hσ with rfl; exact ⟨a, by simp [β₀]⟩
  have hnoB : NoSilentObs B := fun σ hσ _ => by rcases hσ with rfl; exact ⟨a, by simp [β₀]⟩
  have hnoC : NoSilentObs C := fun σ hσ _ => by
    rcases hσ with rfl; exact ⟨a, by simp [δ₀]⟩
  refine ⟨A, B, C, ⟨a, Or.inl rfl⟩, ⟨a, rfl⟩, ⟨a, Or.inl rfl⟩,
    ⟨β₀, rfl⟩, ⟨β₀, rfl⟩, ⟨δ₀, rfl⟩, hnoA, hnoB, hnoC,
    ⟨Set.singleton_subset_iff.mpr (Or.inl rfl), Set.Subset.rfl⟩, ?_⟩
  intro href
  have hrelBC : syncRel B.interface C.interface β₀ δ₀ := by
    intro t
    by_cases ht : t ∈ β₀.dom
    · obtain ⟨i, rfl⟩ := TES.mem_dom_iff.mp ht
      have htime : β₀.time i = δ₀.time i :=
        congrFun (congrArg DFunLike.coe (TES.constNat_time_eq {a} {a, b})) i
      rw [TES.atTime_time, htime, TES.atTime_time]
      ext x
      simp only [B, C, β₀, δ₀, TES.constNat_obs, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_insert_iff]
      grind
    · have hnot : t ∉ δ₀.dom := (TES.constNat_dom_eq {a} {a, b}) ▸ ht
      rw [TES.atTime_of_not_mem_dom ht, TES.atTime_of_not_mem_dom hnot,
        Set.empty_inter, Set.empty_inter]
  have hmemAC : β₀.union δ₀ ∈ (syncProd A C).behavior :=
    href.2 (mem_syncProd_behavior_iff.mpr ⟨β₀, rfl, δ₀, rfl, hrelBC, rfl⟩)
  obtain ⟨σ, hσ, τ, hτ, hrelAC, _⟩ := mem_syncProd_behavior_iff.mp hmemAC
  rcases hσ with rfl
  rcases hτ with rfl
  have ht := hrelAC (β₀.time 0)
  have htime : β₀.time 0 = δ₀.time 0 :=
    congrFun (congrArg DFunLike.coe (TES.constNat_time_eq {a} {a, b})) 0
  rw [TES.atTime_time, htime, TES.atTime_time] at ht
  have hb : b ∈ β₀.obs 0 ∩ C.interface := by
    rw [ht]
    exact ⟨by simp [δ₀], Or.inr rfl⟩
  have hba : b ∈ ({a} : Set 𝔼) := by simpa [β₀] using hb.1
  exact hab hba.symm

/-- Sharp repair of Lemma 3 (`lemma:comp`, `main.tex:331-337`): if `B ⊑ A` and `A` introduces no
new shared interface events with `C` (i.e. `A.interface ∩ C.interface = B.interface ∩ C.interface`),
then `B ⋈ C ⊑ A ⋈ C`. -/
theorem syncProd_refines_of_inter_eq {A B C : Component 𝔼}
    (hBA : B.Refines A) (hinter : A.interface ∩ C.interface = B.interface ∩ C.interface) :
    (syncProd B C).Refines (syncProd A C) := by
  refine ⟨by simpa only [syncProd_interface] using Set.union_subset_union_left C.interface hBA.1,
    ?_⟩
  intro η hη
  obtain ⟨β, hβ, δ, hδ, hrel, rfl⟩ := mem_syncProd_behavior_iff.mp hη
  refine mem_syncProd_behavior_iff.mpr ⟨β, hBA.2 hβ, δ, hδ, ?_, rfl⟩
  intro t
  have hδC : δ.atTime t ⊆ C.interface := TES.atTime_subset_of_mem_over (C.behavior_subset hδ) t
  calc
    β.atTime t ∩ C.interface = δ.atTime t ∩ B.interface := hrel t
    _ = (δ.atTime t ∩ C.interface) ∩ B.interface := by rw [Set.inter_eq_left.mpr hδC]
    _ = δ.atTime t ∩ (B.interface ∩ C.interface) := by
      rw [Set.inter_assoc, Set.inter_comm C.interface B.interface]
    _ = δ.atTime t ∩ (A.interface ∩ C.interface) := by rw [hinter]
    _ = (δ.atTime t ∩ C.interface) ∩ A.interface := by
      rw [Set.inter_comm A.interface C.interface, ← Set.inter_assoc]
    _ = δ.atTime t ∩ A.interface := by rw [Set.inter_eq_left.mpr hδC]

/-- Same-interface specialization of the repaired Lemma 3 (`lemma:comp`): if `B ⊑ A` and
`B.interface = A.interface`, then `B ⋈ C ⊑ A ⋈ C` for every component `C`. -/
theorem syncProd_refines_of_interface_eq {A B C : Component 𝔼}
    (hBA : B.Refines A) (hE : B.interface = A.interface) :
    (syncProd B C).Refines (syncProd A C) :=
  syncProd_refines_of_inter_eq hBA (by rw [hE])

/-- Sharpness converse for the repaired Lemma 3 (`lemma:comp`): whenever `E_B ⊆ E_A` and
`(E_A \ E_B) ∩ E_C` is nonempty, there exist components `B ⊑ A` and `C` with interfaces
`E_B, E_A, E_C` such that `¬ (B ⋈ C ⊑ A ⋈ C)`. -/
theorem exists_not_syncProd_refines_of_mem_sdiff_inter {E_B E_A E_C : Set 𝔼}
    (hsub : E_B ⊆ E_A) {e : 𝔼} (heA : e ∈ E_A) (heB : e ∉ E_B) (heC : e ∈ E_C) :
    ∃ A B C : Component 𝔼,
      A.interface = E_A ∧ B.interface = E_B ∧ C.interface = E_C ∧
      B.Refines A ∧ ¬ (syncProd B C).Refines (syncProd A C) := by
  let β₀ : TES 𝔼 := TES.constNat ∅
  let δ₀ : TES 𝔼 := TES.constNat {e}
  let B : Component 𝔼 := ⟨E_B, {β₀}, fun σ hσ => by
    rcases hσ with rfl; exact TES.constNat_mem_over (Set.empty_subset _)⟩
  let A : Component 𝔼 := ⟨E_A, {β₀}, fun σ hσ => by
    rcases hσ with rfl; exact TES.constNat_mem_over (Set.empty_subset _)⟩
  let C : Component 𝔼 := ⟨E_C, {δ₀}, fun σ hσ => by
    rcases hσ with rfl; exact TES.constNat_mem_over (Set.singleton_subset_iff.mpr heC)⟩
  refine ⟨A, B, C, rfl, rfl, rfl, ⟨hsub, Set.Subset.rfl⟩, ?_⟩
  intro href
  have hrelBC : syncRel B.interface C.interface β₀ δ₀ := by
    intro t
    have hβ : β₀.atTime t = ∅ :=
      Set.eq_empty_of_subset
        (TES.atTime_subset_of_mem_over (TES.constNat_mem_over Set.Subset.rfl) t) rfl
    rw [hβ, Set.empty_inter]
    ext x
    simp only [Set.mem_empty_iff_false, Set.mem_inter_iff, false_iff, not_and]
    intro hx
    have hxe : x = e :=
      TES.atTime_subset_of_mem_over (TES.constNat_mem_over Set.Subset.rfl) t hx
    exact hxe ▸ heB
  have hmemAC : β₀.union δ₀ ∈ (syncProd A C).behavior :=
    href.2 (mem_syncProd_behavior_iff.mpr ⟨β₀, rfl, δ₀, rfl, hrelBC, rfl⟩)
  obtain ⟨σ, hσ, τ, hτ, hrelAC, _⟩ := mem_syncProd_behavior_iff.mp hmemAC
  rcases hσ with rfl
  rcases hτ with rfl
  have ht := hrelAC (δ₀.time 0)
  have hβ0 : β₀.atTime (δ₀.time 0) = ∅ :=
    Set.eq_empty_of_subset
      (TES.atTime_subset_of_mem_over (TES.constNat_mem_over Set.Subset.rfl) _) rfl
  rw [hβ0, Set.empty_inter, TES.atTime_time] at ht
  have hcontr : e ∈ (∅ : Set 𝔼) := by
    rw [ht]
    exact ⟨by simp [δ₀], heA⟩
  exact hcontr

end SyncProduct

end Papers.arxiv_2207_01048
