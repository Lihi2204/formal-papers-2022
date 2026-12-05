module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Litan Kumar Das, Kumar Sankar Ray, Prakash
   Chandra Mali, "Coalgebraic Fuzzy geometric logic", arXiv:2205.13387,
   https://arxiv.org/abs/2205.13387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13387.CoalgebraicLogic

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Free-Frame Endofunctor and Disproof of Unqualified Final Model Existence

This module constructs the free frame `FreeFrame X` on a set `X`, the covariant endofunctor
`freeFrameEndofunctor : SFuzzyTop ⥤ SFuzzyTop` (`S ↦ PT(FreeFrame(P(S)))`), and its
single-operator unary characteristic fuzzy geometric modal signature `freeFrameCharSignature`.

## Main definitions

* `FreeFrame`, `FreeFrame.gen`, `FreeFrame.lift`, `FreeFrame.map`: the free frame on an
  arbitrary set `X`, realized concretely as upward-closed families of finite subsets of `X`.
* `freeFrameEndofunctor`: the endofunctor `S ↦ PT(FreeFrame(P(S)))` on **SFuzzy-Top**.
* `freeFrameCharSignature`: a 1-operator unary characteristic signature for
  `freeFrameEndofunctor`.

## Main results

* `FreeFrame.isSpatial`: every free frame `FreeFrame X` is spatial.
* `FreeFrame.not_surjective_to_freeFrame`: Cantor's theorem yields no surjection
  `X ↠ FreeFrame X`.
* `freeFrameCharSignature_isCharacteristic`: `freeFrameCharSignature` is characteristic for
  `freeFrameEndofunctor`.
* `no_final_model_for_freeFrameEndofunctor`: disproof under standard Lean axioms of the
  unqualified literal statement of **Theorem 2** (`main.tex` Theorem `\label{20}`, lines
  599–605): for `T = freeFrameEndofunctor` and every set `Φ` of propositional variables, the
  category `FMOD(T)` has no final (terminal) model.
-/

public section

namespace Papers.arxiv_2205_13387

open CategoryTheory unitInterval

universe u

/-! ### The free frame `FreeFrame X` on a set `X` -/

/-- The free frame `L(X)` on a set `X`, realized concretely as upward-closed sets of finite
subsets of `X` ordered by inclusion. -/
@[ext]
public structure FreeFrame (X : Type u) : Type u where
  /-- Set of finite subsets of `X` representing formal conjunctions. -/
  carrier : Set (Finset X)
  /-- Upward closure under subset inclusion (`A ∈ D`, `A ⊆ B` implies `B ∈ D`). -/
  upper : ∀ {A B : Finset X}, A ∈ carrier → A ⊆ B → B ∈ carrier

namespace FreeFrame

public instance instCompleteLattice (X : Type u) : CompleteLattice (FreeFrame X) where
  le D₁ D₂ := D₁.carrier ⊆ D₂.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := FreeFrame.ext (Set.Subset.antisymm h₁ h₂)
  sup D₁ D₂ := ⟨D₁.carrier ∪ D₂.carrier, fun h hAB ↦ h.elim
    (fun h₁ ↦ Or.inl (D₁.upper h₁ hAB)) (fun h₂ ↦ Or.inr (D₂.upper h₂ hAB))⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf D₁ D₂ := ⟨D₁.carrier ∩ D₂.carrier, fun h hAB ↦
    ⟨D₁.upper h.1 hAB, D₂.upper h.2 hAB⟩⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  top := ⟨Set.univ, fun _ _ ↦ trivial⟩
  le_top _ := Set.subset_univ _
  bot := ⟨∅, fun h _ ↦ h.elim⟩
  bot_le _ := Set.empty_subset _
  sSup S := ⟨⋃ D ∈ S, D.carrier, by
    intro A B hA hAB
    rcases Set.mem_iUnion₂.mp hA with ⟨D, hDS, hAD⟩
    exact Set.mem_iUnion₂.mpr ⟨D, hDS, D.upper hAD hAB⟩⟩
  isLUB_sSup S := by
    constructor
    · intro D hD A hA
      exact Set.mem_iUnion₂.mpr ⟨D, hD, hA⟩
    · intro E hE A hA
      rcases Set.mem_iUnion₂.mp hA with ⟨D, hDS, hAD⟩
      exact hE hDS hAD
  sInf S := ⟨⋂ D ∈ S, D.carrier, by
    intro A B hA hAB
    refine Set.mem_iInter₂.mpr fun D hD ↦ D.upper (Set.mem_iInter₂.mp hA D hD) hAB⟩
  isGLB_sInf S := by
    constructor
    · intro D hD A hA
      exact Set.mem_iInter₂.mp hA D hD
    · intro E hE A hA
      exact Set.mem_iInter₂.mpr fun D hD ↦ hE hD hA

public noncomputable instance instFrame (X : Type u) : Order.Frame (FreeFrame X) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun D S A hA ↦ by
        rcases hA with ⟨hAD, hAS⟩
        rcases Set.mem_iUnion₂.mp hAS with ⟨E, hES, hAE⟩
        have hle : D ⊓ E ≤ ⨆ G ∈ S, D ⊓ G := le_iSup₂_of_le E hES le_rfl
        exact hle ⟨hAD, hAE⟩ }

/-- Canonical generator `gen(x) = { A | x ∈ A }` in `FreeFrame X`. -/
@[expose]
public def gen {X : Type u} (x : X) : FreeFrame X where
  carrier := { A | x ∈ A }
  upper hA hAB := hAB hA

theorem finset_inf_gen_carrier {X : Type u} (A : Finset X) :
    (A.inf gen).carrier = { B : Finset X | A ⊆ B } := by
  classical
  refine Finset.induction_on A (by
    ext B
    simp only [Finset.inf_empty, Finset.empty_subset, Set.mem_ofPred_eq, iff_true]
    trivial) (fun x s _ ih ↦ ?_)
  rw [Finset.inf_insert]
  ext B
  change B ∈ (gen x).carrier ∩ (s.inf gen).carrier ↔ insert x s ⊆ B
  rw [ih]
  simp [gen, Finset.insert_subset_iff]

theorem eq_iSup_finset_inf_gen {X : Type u} (D : FreeFrame X) :
    D = ⨆ A : { A : Finset X | A ∈ D.carrier }, A.1.inf gen := by
  apply FreeFrame.ext
  ext B
  change B ∈ D.carrier ↔ B ∈ (⋃ E ∈ Set.range (fun A : { A : Finset X | A ∈ D.carrier } ↦
    A.1.inf gen), E.carrier)
  constructor
  · intro hB
    refine Set.mem_iUnion₂.mpr ⟨B.inf gen, ⟨⟨B, hB⟩, rfl⟩, ?_⟩
    rw [finset_inf_gen_carrier]
    exact Finset.Subset.refl B
  · intro h
    rcases Set.mem_iUnion₂.mp h with ⟨_, ⟨A, rfl⟩, hAB⟩
    rw [finset_inf_gen_carrier] at hAB
    exact D.upper A.2 hAB

/-- Universal frame homomorphism extension `FreeFrame X → F` of an arbitrary map `v : X → F`. -/
public noncomputable def lift {X : Type u} {F : Type*} [Order.Frame F] (v : X → F) :
    FrameHom (FreeFrame X) F where
  toFun D := ⨆ A : { A : Finset X | A ∈ D.carrier }, A.1.inf v
  map_top' := by
    apply le_antisymm le_top
    have hle := le_iSup (fun A : { A : Finset X | A ∈ (⊤ : FreeFrame X).carrier } ↦ A.1.inf v)
      ⟨∅, trivial⟩
    simpa using hle
  map_inf' D₁ D₂ := by
    classical
    apply le_antisymm
    · refine iSup_le fun A ↦ ?_
      exact le_inf
        (le_iSup (fun B : { B : Finset X | B ∈ D₁.carrier } ↦ B.1.inf v) ⟨A.1, A.2.1⟩)
        (le_iSup (fun B : { B : Finset X | B ∈ D₂.carrier } ↦ B.1.inf v) ⟨A.1, A.2.2⟩)
    · rw [inf_iSup_eq]
      refine iSup_le fun B ↦ ?_
      rw [iSup_inf_eq]
      refine iSup_le fun A ↦ ?_
      have hAB : A.1 ∪ B.1 ∈ (D₁ ⊓ D₂).carrier :=
        ⟨D₁.upper A.2 Finset.subset_union_left, D₂.upper B.2 Finset.subset_union_right⟩
      have hle := le_iSup
        (fun C : { C : Finset X | C ∈ (D₁ ⊓ D₂).carrier } ↦ C.1.inf v) ⟨A.1 ∪ B.1, hAB⟩
      simpa [Finset.inf_union] using hle
  map_sSup' S := by
    apply le_antisymm
    · refine iSup_le fun A ↦ ?_
      rcases Set.mem_iUnion₂.mp A.2 with ⟨D, hDS, hAD⟩
      exact le_trans
        (le_iSup (fun B : { B : Finset X | B ∈ D.carrier } ↦ B.1.inf v) ⟨A.1, hAD⟩)
        (le_sSup ⟨D, hDS, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨D, hDS, rfl⟩
      refine iSup_le fun A ↦ ?_
      have hAS : A.1 ∈ (sSup S).carrier := Set.mem_iUnion₂.mpr ⟨D, hDS, A.2⟩
      exact le_iSup (fun B : { B : Finset X | B ∈ (sSup S).carrier } ↦ B.1.inf v) ⟨A.1, hAS⟩

@[simp]
theorem lift_gen {X : Type u} {F : Type*} [Order.Frame F] (v : X → F) (x : X) :
    lift v (gen x) = v x := by
  classical
  apply le_antisymm
  · refine iSup_le fun A ↦ Finset.inf_le A.2
  · have hle := le_iSup (fun A : { A : Finset X | A ∈ (gen x).carrier } ↦ A.1.inf v)
      ⟨{x}, Finset.mem_singleton_self x⟩
    exact le_trans (by simp) hle

theorem hom_ext_gen {X : Type u} {F : Type*} [Order.Frame F]
    {h₁ h₂ : FrameHom (FreeFrame X) F} (h : ∀ x : X, h₁ (gen x) = h₂ (gen x)) :
    h₁ = h₂ := by
  classical
  ext D
  rw [eq_iSup_finset_inf_gen D, map_iSup, map_iSup]
  refine iSup_congr fun A ↦ ?_
  have map_finset_inf : ∀ (φ : FrameHom (FreeFrame X) F) (S : Finset X),
      φ (S.inf gen) = S.inf (fun x ↦ φ (gen x)) := by
    intro φ S
    refine Finset.induction_on S (by simp) (fun a s _ ih ↦ ?_)
    simp [Finset.inf_insert, ih]
  rw [map_finset_inf, map_finset_inf]
  congr 1
  funext x
  exact h x

/-- Functorial action `FreeFrame X → FreeFrame Y` of `f : X → Y`. -/
public noncomputable def map {X Y : Type u} (f : X → Y) :
    FrameHom (FreeFrame X) (FreeFrame Y) :=
  lift (fun x ↦ gen (f x))

@[simp]
theorem map_gen {X Y : Type u} (f : X → Y) (x : X) : map f (gen x) = gen (f x) :=
  lift_gen _ x

/-- Every free frame `FreeFrame X` is spatial (its `[0, 1]`-valued points separate elements). -/
theorem isSpatial (X : Type u) : IsSpatialFrame (Frm.of (FreeFrame X)) := by
  classical
  rw [isSpatialFrame_iff_zetaMap_bijective]
  refine ⟨fun D₁ D₂ heq ↦ ?_, zetaMap_surjective _⟩
  have hsub : ∀ E₁ E₂ : FreeFrame X,
      (∀ h : FrameHom (FreeFrame X) I, h E₁ = h E₂) → E₁.carrier ⊆ E₂.carrier := by
    intro E₁ E₂ hpt A hA₁
    by_contra hA₂
    let v : X → I := fun x ↦ if x ∈ A then ⊤ else ⊥
    have hv₁ : lift v E₁ = ⊤ := by
      apply le_antisymm le_top
      have hAinf : A.inf v = (⊤ : I) := by
        apply le_antisymm le_top
        refine Finset.le_inf fun x hx ↦ ?_
        simp [v, hx]
      have hle := le_iSup (fun B : { B : Finset X | B ∈ E₁.carrier } ↦ B.1.inf v) ⟨A, hA₁⟩
      exact le_trans (le_of_eq hAinf.symm) hle
    have hv₂ : lift v E₂ = ⊥ := by
      apply le_antisymm _ bot_le
      refine iSup_le fun B ↦ ?_
      have hnotSub : ¬ B.1 ⊆ A := fun hsub ↦ hA₂ (E₂.upper B.2 hsub)
      obtain ⟨x, hxB, hxA⟩ := Finset.not_subset.mp hnotSub
      exact le_trans (Finset.inf_le hxB) (by simp [v, hxA])
    have h10 : (⊤ : I) = ⊥ := by
      rw [← hv₁, hpt (lift v), hv₂]
    exact one_ne_zero h10
  have hpt : ∀ h : FrameHom (FreeFrame X) I, h D₁ = h D₂ :=
    fun h ↦ congrFun (FuzzyOpens.ext_iff.mp heq) h
  exact FreeFrame.ext (Set.Subset.antisymm (hsub D₁ D₂ hpt) (hsub D₂ D₁ fun h ↦ (hpt h).symm))

/-- Cantor injection `Set X ↪ FreeFrame X`, witnessing `|FreeFrame X| > |X|`. -/
theorem not_surjective_to_freeFrame (X : Type u) (f : X → FreeFrame X) :
    ¬ Function.Surjective f := by
  classical
  intro hsurj
  let ι : Set X → FreeFrame X := fun P ↦
    { carrier := { A | ∃ x ∈ A, x ∈ P }
      upper := fun ⟨x, hxA, hxP⟩ hAB ↦ ⟨x, hAB hxA, hxP⟩ }
  have hι_inj : Function.Injective ι := by
    intro P₁ P₂ heq
    ext x
    have hmem := congrArg (fun D : FreeFrame X ↦ ({x} : Finset X) ∈ D.carrier) heq
    simpa [ι] using hmem
  let g : X → Set X := fun x ↦ if h : ∃ P : Set X, ι P = f x then h.choose else ∅
  have hg_surj : Function.Surjective g := by
    intro P
    obtain ⟨x, hx⟩ := hsurj (ι P)
    refine ⟨x, ?_⟩
    have hex : ∃ Q : Set X, ι Q = f x := ⟨P, hx.symm⟩
    have hg : g x = hex.choose := by simp [g, hex]
    rw [hg]
    exact hι_inj (hex.choose_spec.trans hx)
  obtain ⟨x, hx⟩ := hg_surj { a : X | a ∉ g a }
  have hmem : x ∈ g x ↔ x ∉ g x := by
    change x ∈ g x ↔ x ∈ ({ a : X | a ∉ g a } : Set X)
    rw [hx]
  by_cases h : x ∈ g x
  · exact hmem.mp h h
  · exact h (hmem.mpr h)

end FreeFrame

/-! ### The free-frame endofunctor and disproof of unqualified Theorem 2 -/

/-- The free-frame endofunctor `T = PT ∘ FreeFrame ∘ P` on **SFuzzy-Top**. -/
@[expose]
public noncomputable def freeFrameEndofunctor : SFuzzyTop.{u} ⥤ SFuzzyTop.{u} where
  obj S := ⟨ptsFuzzyTop (Frm.of (FreeFrame (FuzzyOpens S.obj))), ptsFuzzyTop_isSober _⟩
  map f := ObjectProperty.homMk
    (PTFunctor.map (Frm.ofHom (FreeFrame.map f.hom.frameHom)).op)
  map_id S := ObjectProperty.hom_ext IsSober (FuzzyTop.hom_ext fun (h : FrameHom _ I) ↦
    FreeFrame.hom_ext_gen fun μ ↦ by
      change h (FreeFrame.map (FuzzyTop.Hom.frameHom (𝟙 S.obj)) (FreeFrame.gen μ)) =
        h (FreeFrame.gen μ)
      rw [FreeFrame.map_gen]
      rfl)
  map_comp f g := ObjectProperty.hom_ext IsSober (FuzzyTop.hom_ext fun (h : FrameHom _ I) ↦
    FreeFrame.hom_ext_gen fun μ ↦ by
      change h (FreeFrame.map (FuzzyTop.Hom.frameHom (f.hom ≫ g.hom)) (FreeFrame.gen μ)) =
        h (FreeFrame.map f.hom.frameHom (FreeFrame.map g.hom.frameHom (FreeFrame.gen μ)))
      rw [FreeFrame.map_gen, FreeFrame.map_gen, FreeFrame.map_gen]
      rfl)

/-- The 1-operator unary characteristic fuzzy geometric modal signature for
`freeFrameEndofunctor`, with lifting `λ_S(μ) = Ψ(gen(μ))`. -/
@[expose]
public noncomputable def freeFrameCharSignature :
    SoberModalSignature freeFrameEndofunctor.{u} where
  Op := PUnit
  arity _ := 1
  lifting _ :=
    { app := fun S μ ↦ psiOpen (Frm.of (FreeFrame (FuzzyOpens S.obj))) (FreeFrame.gen (μ 0))
      naturality := fun f μ ↦ FuzzyOpens.ext (funext fun h ↦ by
        change ptsApply h (FreeFrame.map f.hom.frameHom (FreeFrame.gen (μ 0))) =
          ptsApply h (FreeFrame.gen (f.hom.frameHom (μ 0)))
        rw [FreeFrame.map_gen]) }

/-- `freeFrameCharSignature` is characteristic for `freeFrameEndofunctor`. -/
theorem freeFrameCharSignature_isCharacteristic :
    freeFrameCharSignature.{u}.IsCharacteristic := by
  classical
  intro S
  have hsub :
      freeFrameCharSignature.subbasisSet S ⊆ (freeFrameEndofunctor.obj S).obj.top.IsOpen := by
    rintro _ ⟨op, μ, rfl⟩
    exact ⟨FreeFrame.gen (μ ⟨0, Nat.zero_lt_one⟩), rfl⟩
  refine ⟨hsub, FuzzyTopologicalSpace.finiteMeets_subset_isOpen _ hsub,
    fun _ hb₁ _ hb₂ ↦ FuzzyTopologicalSpace.finiteMeets_inf_mem hb₁ hb₂, ?_⟩
  rintro _ ⟨D, rfl⟩
  let genF : FuzzyOpens S.obj → FuzzySet (freeFrameEndofunctor.obj S).obj :=
    fun μ ↦ Psi (Frm.of (FreeFrame (FuzzyOpens S.obj))) (FreeFrame.gen μ)
  have hgenF_mem : ∀ μ, genF μ ∈ freeFrameCharSignature.subbasisSet S :=
    fun μ ↦ ⟨PUnit.unit, fun _ ↦ μ, rfl⟩
  refine ⟨(fun A : { A : Finset (FuzzyOpens S.obj) | A ∈ D.carrier } ↦
      (A.1.image genF).inf id) '' Set.univ, ?_, ?_⟩
  · rintro _ ⟨A, _, rfl⟩
    refine ⟨A.1.image genF, ?_, rfl⟩
    intro g hg
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨μ, _, rfl⟩
    exact hgenF_mem μ
  · funext h
    let h' : FrameHom (FreeFrame (FuzzyOpens S.obj)) I := h
    have hmap : h' D = ⨆ A : { A : Finset (FuzzyOpens S.obj) | A ∈ D.carrier },
        h' (A.1.inf FreeFrame.gen) := by
      conv_lhs => rw [FreeFrame.eq_iSup_finset_inf_gen D]
      exact map_iSup h'
        (fun A : { A : Finset (FuzzyOpens S.obj) | A ∈ D.carrier } ↦ A.1.inf FreeFrame.gen)
    have hinf_eq : ∀ A : Finset (FuzzyOpens S.obj),
        h' (A.inf FreeFrame.gen) = ((A.image genF).inf id) h := by
      intro A
      refine Finset.induction_on A (by
        change h' ⊤ = ⊤
        exact map_top h') (fun μ s _ ih ↦ ?_)
      rw [Finset.inf_insert, Finset.image_insert, Finset.inf_insert]
      change h' (FreeFrame.gen μ ⊓ s.inf FreeFrame.gen) = genF μ h ⊓ ((s.image genF).inf id) h
      rw [map_inf, ← ih]
      rfl
    change h' D = (sSup ((fun A : { A : Finset (FuzzyOpens S.obj) | A ∈ D.carrier } ↦
      (A.1.image genF).inf id) '' Set.univ)) h
    have hs : (sSup ((fun A : { A : Finset (FuzzyOpens S.obj) | A ∈ D.carrier } ↦
        (A.1.image genF).inf id) '' Set.univ) : FuzzySet (freeFrameEndofunctor.obj S).obj) h =
        ⨆ g : ↑((fun A : { A : Finset (FuzzyOpens S.obj) | A ∈ D.carrier } ↦
          (A.1.image genF).inf id) '' Set.univ), g.1 h :=
      sSup_apply
    rw [hmap, hs]
    apply le_antisymm
    · refine iSup_le fun A ↦ ?_
      rw [hinf_eq A.1]
      exact le_iSup
        (fun g : ↑((fun A : { A : Finset (FuzzyOpens S.obj) | A ∈ D.carrier } ↦
            (A.1.image genF).inf id) '' Set.univ) ↦ g.1 h)
        ⟨(A.1.image genF).inf id, ⟨A, trivial, rfl⟩⟩
    · refine iSup_le fun g ↦ ?_
      rcases g.2 with ⟨A, _, hAg⟩
      rw [← hAg]
      exact le_trans (le_of_eq (hinf_eq A.1).symm)
        (le_iSup (fun B : { B : Finset (FuzzyOpens S.obj) | B ∈ D.carrier } ↦
          h' (B.1.inf FreeFrame.gen)) A)

/-- **Disproof of the unqualified statement of Theorem 2** (`main.tex` Theorem `\label{20}`,
lines 599–605): under all standing and local hypotheses of Section 4 (`T` an endofunctor on
`SFuzzyTop` with a characteristic fuzzy geometric modal signature `Σ`), there is a concrete
endofunctor `freeFrameEndofunctor` with a 1-operator characteristic signature
`freeFrameCharSignature` such that for every set `Φ` of propositional variables, `FMOD(T)` has
no final (terminal) model. -/
theorem no_final_model_for_freeFrameEndofunctor (Φ : Type u)
    (F : SoberModel freeFrameEndofunctor.{u} Φ) :
    IsEmpty (Limits.IsTerminal F) := by
  constructor
  intro hTerm
  -- Step 1: Build the sober space S* = PT(FreeFrame(P(F) ⊕ Φ)) and test model M* in FMOD(T).
  let X : Type u := FuzzyOpens F.carrier.obj ⊕ Φ
  let Sstar : SFuzzyTop.{u} := ⟨ptsFuzzyTop (Frm.of (FreeFrame X)), ptsFuzzyTop_isSober _⟩
  let pi1 : Sstar ⟶ freeFrameEndofunctor.obj F.carrier :=
    ObjectProperty.homMk (PTFunctor.map (Frm.ofHom (FreeFrame.map Sum.inl)).op)
  let phiFun : F.carrier.obj → Sstar.obj := fun x ↦
    FreeFrame.lift fun z : X ↦ match z with
      | Sum.inl μ => ptsApply (F.str.hom.toFun x) (FreeFrame.gen μ)
      | Sum.inr p => (F.val p).val x
  let phiPrime : F.carrier ⟶ Sstar :=
    ObjectProperty.homMk
      { toFun := phiFun
        continuous := by
          rintro _ ⟨D, rfl⟩
          have hpre : FuzzySet.preimage phiFun (Psi (Frm.of (FreeFrame X)) D) =
              ⨆ A : { A : Finset X | A ∈ D.carrier },
                A.1.inf fun z : X ↦ match z with
                  | Sum.inl μ => FuzzySet.preimage F.str.hom.toFun
                      (Psi (Frm.of (FreeFrame (FuzzyOpens F.carrier.obj))) (FreeFrame.gen μ))
                  | Sum.inr p => (F.val p).val := by
            funext x
            change (FreeFrame.lift _ D) = _
            rw [iSup_apply]
            refine iSup_congr fun A ↦ ?_
            classical
            refine Finset.induction_on A.1 (by simp) (fun z s _ ih ↦ ?_)
            simp only [Finset.inf_insert, Pi.inf_apply, ih]
            cases z <;> rfl
          rw [hpre]
          refine F.carrier.obj.top.isOpen_iSup fun A ↦
            F.carrier.obj.top.isOpen_finset_inf A.1 fun z _ ↦ ?_
          cases z with
          | inl μ => exact F.str.hom.continuous _ ⟨FreeFrame.gen μ, rfl⟩
          | inr p => exact (F.val p).isOpen }
  have hpi1_phiPrime : phiPrime ≫ pi1 = F.str := by
    apply ObjectProperty.hom_ext IsSober
    apply FuzzyTop.hom_ext
    intro x
    exact FreeFrame.hom_ext_gen fun μ ↦ by
      change FreeFrame.lift _ (FreeFrame.map Sum.inl (FreeFrame.gen μ)) =
        ptsApply (F.str.hom.toFun x) (FreeFrame.gen μ)
      rw [FreeFrame.map_gen, FreeFrame.lift_gen]
  let Mstar : SoberModel freeFrameEndofunctor.{u} Φ :=
    { carrier := Sstar
      str := pi1 ≫ freeFrameEndofunctor.map phiPrime
      val := fun p ↦ psiOpen (Frm.of (FreeFrame X)) (FreeFrame.gen (Sum.inr p)) }
  let phiPrimeHom : F ⟶ Mstar :=
    { toHom := phiPrime
      comm := by rw [← Category.assoc, hpi1_phiPrime]
      val_eq := fun p ↦ FuzzyOpens.ext (funext fun x ↦ FreeFrame.lift_gen _ (Sum.inr p)) }
  -- Step 2: Lambek-style isomorphism F.carrier ≅ Sstar via terminality of F.
  let psiHom : Mstar ⟶ F := hTerm.from Mstar
  have hleft : phiPrimeHom ≫ psiHom = 𝟙 F := hTerm.hom_ext _ _
  have hleft_toHom : phiPrime ≫ psiHom.toHom = 𝟙 F.carrier :=
    congrArg SoberModel.Hom.toHom hleft
  have hright_toHom : psiHom.toHom ≫ phiPrime = 𝟙 Sstar := by
    apply ObjectProperty.hom_ext IsSober
    apply FuzzyTop.hom_ext
    intro (h : FrameHom (FreeFrame X) I)
    exact FreeFrame.hom_ext_gen fun z ↦ by
      cases z with
      | inl μ =>
          have hcomm := congrArg
            (fun m : Sstar ⟶ freeFrameEndofunctor.obj F.carrier ↦
              ptsApply (m.hom.toFun h) (FreeFrame.gen μ)) psiHom.comm
          have hT : freeFrameEndofunctor.map phiPrime ≫ freeFrameEndofunctor.map psiHom.toHom =
              𝟙 (freeFrameEndofunctor.obj F.carrier) := by
            rw [← freeFrameEndofunctor.map_comp, hleft_toHom, freeFrameEndofunctor.map_id]
          have hcomp : Mstar.str ≫ freeFrameEndofunctor.map psiHom.toHom = pi1 := by
            change (pi1 ≫ freeFrameEndofunctor.map phiPrime) ≫
              freeFrameEndofunctor.map psiHom.toHom = pi1
            rw [Category.assoc, hT, Category.comp_id]
          calc
            ptsApply (phiPrime.hom.toFun (psiHom.toHom.hom.toFun h))
                (FreeFrame.gen (Sum.inl μ))
                = ptsApply (F.str.hom.toFun (psiHom.toHom.hom.toFun h)) (FreeFrame.gen μ) :=
                  FreeFrame.lift_gen _ (Sum.inl μ)
            _ = ptsApply ((psiHom.toHom ≫ F.str).hom.toFun h) (FreeFrame.gen μ) := rfl
            _ = ptsApply ((Mstar.str ≫ freeFrameEndofunctor.map psiHom.toHom).hom.toFun h)
                  (FreeFrame.gen μ) := hcomm.symm
            _ = ptsApply (pi1.hom.toFun h) (FreeFrame.gen μ) := by rw [hcomp]
            _ = h (FreeFrame.gen (Sum.inl μ)) := by
                change h (FreeFrame.map Sum.inl (FreeFrame.gen μ)) = _
                rw [FreeFrame.map_gen]
      | inr p =>
          have hval := congrArg (fun u : FuzzyOpens Sstar.obj ↦ u.val h) (psiHom.val_eq p)
          calc
            ptsApply (phiPrime.hom.toFun (psiHom.toHom.hom.toFun h))
                (FreeFrame.gen (Sum.inr p))
                = (F.val p).val (psiHom.toHom.hom.toFun h) :=
                  FreeFrame.lift_gen _ (Sum.inr p)
            _ = (Mstar.val p).val h := hval
            _ = h (FreeFrame.gen (Sum.inr p)) := rfl
  -- Step 3: Derive a surjection FuzzyOpens F.carrier.obj ↠ FreeFrame (FuzzyOpens F.carrier.obj),
  -- contradicting Cantor's theorem.
  let fMap : FuzzyOpens F.carrier.obj → FreeFrame (FuzzyOpens F.carrier.obj) :=
    fun u ↦ FreeFrame.lift (fun z : X ↦ match z with
        | Sum.inl μ => FreeFrame.gen μ
        | Sum.inr _ => ⊥)
      ((zetaIso (Frm.of (FreeFrame X)) (FreeFrame.isSpatial X)).inv
        (psiHom.toHom.hom.frameHom u))
  apply FreeFrame.not_surjective_to_freeFrame (FuzzyOpens F.carrier.obj) fMap
  intro D
  let D' : FreeFrame X := FreeFrame.map Sum.inl D
  let u : FuzzyOpens F.carrier.obj := phiPrime.hom.frameHom (psiOpen (Frm.of (FreeFrame X)) D')
  refine ⟨u, ?_⟩
  have hframe : psiHom.toHom.hom.frameHom u = zetaMap (Frm.of (FreeFrame X)) D' := by
    apply FuzzyOpens.ext
    funext h
    have hcomp := congrArg (fun m : Sstar ⟶ Sstar ↦ m.hom.toFun h) hright_toHom
    change (psiOpen (Frm.of (FreeFrame X)) D').val ((psiHom.toHom ≫ phiPrime).hom.toFun h) =
      (psiOpen (Frm.of (FreeFrame X)) D').val h
    rw [hcomp]
    rfl
  have hzeta : (zetaIso (Frm.of (FreeFrame X)) (FreeFrame.isSpatial X)).inv
      (zetaMap (Frm.of (FreeFrame X)) D') = D' :=
    congrArg (fun k : Frm.of (FreeFrame X) ⟶ Frm.of (FreeFrame X) ↦ k D')
      (zetaIso (Frm.of (FreeFrame X)) (FreeFrame.isSpatial X)).hom_inv_id
  dsimp only [fMap]
  rw [hframe, hzeta]
  have hretr : (FreeFrame.lift (fun z : X ↦ match z with
        | Sum.inl μ => FreeFrame.gen μ
        | Sum.inr _ => ⊥)).comp (FreeFrame.map Sum.inl) =
      FrameHom.id (FreeFrame (FuzzyOpens F.carrier.obj)) :=
    FreeFrame.hom_ext_gen fun μ ↦ by
      change FreeFrame.lift _ (FreeFrame.map Sum.inl (FreeFrame.gen μ)) = FreeFrame.gen μ
      rw [FreeFrame.map_gen, FreeFrame.lift_gen]
  exact DFunLike.congr_fun hretr D

end Papers.arxiv_2205_13387
