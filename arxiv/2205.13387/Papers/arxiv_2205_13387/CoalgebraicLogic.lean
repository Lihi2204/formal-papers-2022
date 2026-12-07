module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Litan Kumar Das, Kumar Sankar Ray, Prakash
   Chandra Mali, "Coalgebraic Fuzzy geometric logic", arXiv:2205.13387v2,
   https://arxiv.org/abs/2205.13387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13387.FuzzyTopology

/-!
# Coalgebraic Fuzzy Geometric Logic

This module formalizes Section 3 (Coalgebraic logic) of Litan Kumar Das, Kumar Sankar Ray, and
Prakash Chandra Mali, *Coalgebraic Fuzzy geometric logic* (`arXiv:2205.13387v2`, `main.tex`
lines 365–476), together with the corresponding notions for endofunctors on **SFuzzy-Top**
used in Section 4.

## Main definitions

* `PredicateLifting`, `PredicateLifting.toNatTrans`, `PredicateLifting.IsMonotone`:
  fuzzy-open predicate liftings `λ : Qⁿ ⟶ Q ∘ T` (`main.tex` lines 368–383).
* `ModalSignature`, `ModalSignature.IsMonotone`, `ModalSignature.IsCharacteristic`:
  fuzzy geometric modal signatures (`main.tex` Definition 27).
* `Formula`: the infinitary modal language **FGML(Σ)** (`main.tex` Definition 28).
* `FuzzyGeometricModel`, `FuzzyGeometricModel.Hom`: fuzzy geometric models and the category
  `FMOD(T)` (`main.tex` Definitions 29 and 30).
* `FuzzyGeometricModel.eval`, `FuzzyGeometricModel.grade`, `FuzzyGeometricModel.ModalEquiv`,
  `FuzzyGeometricModel.BehavEquiv`: truth-degree semantics, modal equivalence, and behavioural
  equivalence (`main.tex` Definitions 31 and 32).
* `SoberPredicateLifting`, `SoberModalSignature`, `SoberModel`: the exact counterparts for an
  endofunctor `T : SFuzzyTop ⥤ SFuzzyTop`.

## Main results

* `FuzzyGeometricModel.hom_preserves_grade`: **Proposition 1** (`main.tex` lines 431–469),
  fuzzy geometric model morphisms preserve truth degrees.
* `FuzzyGeometricModel.behavEquiv_implies_modalEquiv`: **Proposition 2** (`main.tex` lines
  471–476), behaviourally equivalent states are modally equivalent.
* `SoberModel.hom_preserves_grade`, `SoberModel.behavEquiv_implies_modalEquiv`: the sober
  counterparts for `T : SFuzzyTop ⥤ SFuzzyTop`.
-/

public section

namespace Papers.arxiv_2205_13387

open CategoryTheory unitInterval

universe u

/-! ### Fuzzy-open predicate liftings and modal signatures (`main.tex` lines 368–390) -/

/-- An `n`-ary fuzzy-open predicate lifting for an endofunctor `T : FuzzyTop ⥤ FuzzyTop`,
equivalent to a natural transformation `Qⁿ ⟶ Q ∘ Tᵒᵖ` (`main.tex` lines 368–375). -/
@[ext]
public structure PredicateLifting (T : FuzzyTop.{u} ⥤ FuzzyTop.{u}) (n : ℕ) where
  /-- Component at each fuzzy topological space `S`. -/
  app : (S : FuzzyTop.{u}) → (Fin n → FuzzyOpens S) → FuzzyOpens (T.obj S)
  /-- Naturality with respect to fuzzy continuous maps `f : S₁ ⟶ S₂`. -/
  naturality : ∀ {S₁ S₂ : FuzzyTop.{u}} (f : S₁ ⟶ S₂) (μ : Fin n → FuzzyOpens S₂),
    (T.map f).frameHom (app S₂ μ) = app S₁ (fun i ↦ f.frameHom (μ i))

namespace PredicateLifting

/-- View a fuzzy-open predicate lifting directly as a natural transformation
`Qⁿ ⟶ Tᵒᵖ ⋙ Q` in **FS** (`main.tex` line 372). -/
@[expose]
public noncomputable def toNatTrans {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {n : ℕ}
    (lam : PredicateLifting T n) :
    QFunctor ⋙ FuzzySetCat.powFunctor n ⟶ T.op ⋙ QFunctor where
  app S := ⟨fun v ↦ lam.app S.unop v, fun _ ↦ le_top⟩
  naturality {_ _} f := FuzzySetCat.Hom.ext (funext fun μ ↦ (lam.naturality f.unop μ).symm)

/-- Recover a `PredicateLifting` from a natural transformation `Qⁿ ⟶ Tᵒᵖ ⋙ Q` in **FS**. -/
@[expose]
public noncomputable def ofNatTrans {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {n : ℕ}
    (τ : QFunctor ⋙ FuzzySetCat.powFunctor n ⟶ T.op ⋙ QFunctor) :
    PredicateLifting T n where
  app S μ := (τ.app (Opposite.op S)).toFun μ
  naturality {_ _} f μ := by
    have hnat := congrArg (fun m : FuzzySetCat.Hom _ _ ↦ m.toFun μ) (τ.naturality f.op)
    exact hnat.symm

/-- Dual predicate lifting `λ̌(μ₁, …, μₙ) = 1 - λ(1 - μ₁, …, 1 - μₙ)` on clopen fuzzy open sets
(`main.tex` line 374). Because the complement `1 - μᵢ` of an arbitrary fuzzy open set `μᵢ ∈ Q(S)`
need not be fuzzy open (`exists_not_open_compl`), clopenness `hμ` is required for `λ_S(1 - μ)` to
be well-typed; moreover, `dualApp` returns a `FuzzySet (T.obj S)` rather than `FuzzyOpens`
because `1 - λ_S(1 - μ)` need not be fuzzy open (`exists_dualApp_not_open`). -/
@[expose]
public def dualApp {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {n : ℕ}
    (lam : PredicateLifting T n) (S : FuzzyTop.{u}) (μ : Fin n → FuzzyOpens S)
    (hμ : ∀ i, FuzzySet.compl (μ i).val ∈ S.top.IsOpen) : FuzzySet (T.obj S) :=
  FuzzySet.compl (lam.app S (fun i ↦ ⟨FuzzySet.compl (μ i).val, hμ i⟩)).val

private def sierpinskiDelta : FuzzySet (ULift.{u} Bool) :=
  fun b ↦ if b.down then ⊤ else ⊥

private def sierpinskiSpace : FuzzyTop.{u} where
  carrier := ULift.{u} Bool
  top :=
    { IsOpen := { μ | μ = ⊥ ∨ μ = ⊤ ∨ μ = sierpinskiDelta.{u} }
      isOpen_bot := Or.inl rfl
      isOpen_top := Or.inr (Or.inl rfl)
      isOpen_inf := by
        rintro μ η (rfl | rfl | rfl) (rfl | rfl | rfl)
        · left; simp
        · left; simp
        · left; simp
        · left; simp
        · right; left; simp
        · right; right; simp
        · left; simp
        · right; right; simp
        · right; right; simp
      isOpen_sSup := by
        intro C hC
        classical
        by_cases htop : (⊤ : FuzzySet (ULift.{u} Bool)) ∈ C
        · right; left
          exact le_antisymm le_top (le_sSup htop)
        · by_cases hdel : sierpinskiDelta.{u} ∈ C
          · right; right
            apply le_antisymm _ (le_sSup hdel)
            refine sSup_le fun μ hμ ↦ ?_
            rcases hC μ hμ with rfl | rfl | rfl
            · exact bot_le
            · exact False.elim (htop hμ)
            · exact le_rfl
          · left
            apply le_antisymm _ bot_le
            refine sSup_le fun μ hμ ↦ ?_
            rcases hC μ hμ with rfl | rfl | rfl
            · exact le_rfl
            · exact False.elim (htop hμ)
            · exact False.elim (hdel hμ) }

private theorem not_sierpinski_compl :
    FuzzySet.compl sierpinskiDelta.{u} ∉ sierpinskiSpace.{u}.top.IsOpen := by
  rintro (h | h | h)
  · have h0 : unitInterval.symm (0 : I) = 0 := congrFun h ⟨false⟩
    rw [unitInterval.symm_zero] at h0
    exact one_ne_zero h0
  · have h1 : unitInterval.symm (1 : I) = 1 := congrFun h ⟨true⟩
    rw [unitInterval.symm_one] at h1
    exact zero_ne_one h1
  · have h1 : unitInterval.symm (1 : I) = 1 := congrFun h ⟨true⟩
    rw [unitInterval.symm_one] at h1
    exact zero_ne_one h1

/-- A fuzzy open set `μ ∈ Q(S)` need not have a fuzzy open complement `1 - μ` (`main.tex` line
374), showing that clopenness in `dualApp` is necessary for well-typedness. -/
theorem exists_not_open_compl :
    ∃ (S : FuzzyTop.{u}) (μ : FuzzyOpens S), FuzzySet.compl μ.val ∉ S.top.IsOpen :=
  ⟨sierpinskiSpace.{u}, ⟨sierpinskiDelta.{u}, Or.inr (Or.inr rfl)⟩, not_sierpinski_compl.{u}⟩

/-- Even on clopen inputs, `dualApp` need not produce a fuzzy open set in `T(S)` (`main.tex`
line 374), so its codomain is `FuzzySet (T.obj S)` rather than `FuzzyOpens (T.obj S)`. -/
theorem exists_dualApp_not_open :
    ∃ (T : FuzzyTop.{u} ⥤ FuzzyTop.{u}) (lam : PredicateLifting T 1) (S : FuzzyTop.{u})
      (μ : Fin 1 → FuzzyOpens S) (hμ : ∀ i, FuzzySet.compl (μ i).val ∈ S.top.IsOpen),
      lam.dualApp S μ hμ ∉ (T.obj S).top.IsOpen := by
  let T : FuzzyTop.{u} ⥤ FuzzyTop.{u} := (Functor.const FuzzyTop.{u}).obj sierpinskiSpace.{u}
  let lam : PredicateLifting T 1 :=
    { app := fun _ _ ↦ ⟨sierpinskiDelta.{u}, Or.inr (Or.inr rfl)⟩
      naturality := fun _ _ ↦ rfl }
  have hclopen : ∀ _ : Fin 1,
      FuzzySet.compl (⊤ : FuzzyOpens sierpinskiSpace.{u}).val ∈
        sierpinskiSpace.{u}.top.IsOpen := by
    intro _
    rw [show FuzzySet.compl (⊤ : FuzzyOpens sierpinskiSpace.{u}).val = ⊥ from
      funext fun _ ↦ unitInterval.symm_one]
    exact sierpinskiSpace.{u}.top.isOpen_bot
  exact ⟨T, lam, sierpinskiSpace.{u}, fun _ ↦ ⊤, hclopen, not_sierpinski_compl.{u}⟩

/-- A fuzzy-open predicate lifting `λ` is monotone if it is coordinatewise order-preserving
(`main.tex` Definition 26, lines 376–383). -/
@[expose]
public def IsMonotone {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {n : ℕ}
    (lam : PredicateLifting T n) : Prop :=
  ∀ (S : FuzzyTop.{u}) (μ η : Fin n → FuzzyOpens S),
    (∀ i, μ i ≤ η i) → lam.app S μ ≤ lam.app S η

end PredicateLifting

/-- A fuzzy geometric modal signature `Σ` for an endofunctor `T : FuzzyTop ⥤ FuzzyTop`
(`main.tex` line 384). -/
public structure ModalSignature (T : FuzzyTop.{u} ⥤ FuzzyTop.{u}) where
  /-- Index type of modal operators. -/
  Op : Type u
  /-- Arity of each modal operator. -/
  arity : Op → ℕ
  /-- Fuzzy-open predicate lifting associated to each modal operator. -/
  lifting : (op : Op) → PredicateLifting T (arity op)

namespace ModalSignature

/-- A modal signature is monotone iff every predicate lifting in `sig` is monotone
(`main.tex` line 384). -/
@[expose]
public def IsMonotone {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} (sig : ModalSignature T) : Prop :=
  ∀ op : sig.Op, (sig.lifting op).IsMonotone

/-- The subbasis generator set `{ λ_S(μ₁, …, μₙ) | λ ∈ sig, μᵢ ∈ Q(S) }` on `T(S)`. -/
@[expose]
public def subbasisSet {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} (sig : ModalSignature T)
    (S : FuzzyTop.{u}) : Set (FuzzySet (T.obj S)) :=
  { g | ∃ (op : sig.Op) (μ : Fin (sig.arity op) → FuzzyOpens S),
    g = ((sig.lifting op).app S μ).val }

/-- A signature `sig` is characteristic for `T` if `{ λ_S(μ₁, …, μₙ) }` is a subbasis for the
fuzzy topology on `T(S)` for every `S` (`main.tex` Definition 27, lines 388–390). -/
@[expose]
public def IsCharacteristic {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} (sig : ModalSignature T) : Prop :=
  ∀ S : FuzzyTop.{u}, (T.obj S).top.IsSubbasis (sig.subbasisSet S)

end ModalSignature

/-! ### The modal language `FGML(Σ)` (`main.tex` Definition 28) -/

/-- Formulas of fuzzy geometric modal logic **FGML(Σ)** over propositional variables `Φ` and
modal operators `Op` with arities `arity` (`main.tex` lines 392–396). -/
public inductive Formula (Φ : Type u) (Op : Type u) (arity : Op → ℕ) : Type (u + 1)
  | top : Formula Φ Op arity
  | var : Φ → Formula Φ Op arity
  | inf : Formula Φ Op arity → Formula Φ Op arity → Formula Φ Op arity
  | iSup : {J : Type u} → (J → Formula Φ Op arity) → Formula Φ Op arity
  | modal : (op : Op) → (Fin (arity op) → Formula Φ Op arity) → Formula Φ Op arity

namespace Formula

/-- The falsity formula `⊥ = ⋁ ∅`. -/
@[expose]
public def bot {Φ Op : Type u} {arity : Op → ℕ} : Formula Φ Op arity :=
  .iSup PEmpty.elim

/-- Finite conjunction of an `m`-tuple of formulas (with empty conjunction `⊤`). -/
@[expose]
public def finInf {Φ Op : Type u} {arity : Op → ℕ} :
    {m : ℕ} → (Fin m → Formula Φ Op arity) → Formula Φ Op arity
  | 0, _ => .top
  | _ + 1, f => .inf (f 0) (finInf fun i ↦ f i.succ)

end Formula

/-! ### Fuzzy geometric models and category `FMOD(T)` (`main.tex` lines 397–476) -/

/-- A fuzzy geometric model `(S, σ, V)` for an endofunctor `T : FuzzyTop ⥤ FuzzyTop`
(`main.tex` Definition 29, lines 397–400). -/
public structure FuzzyGeometricModel (T : FuzzyTop.{u} ⥤ FuzzyTop.{u}) (Φ : Type u) where
  /-- Underlying fuzzy topological space `S`. -/
  carrier : FuzzyTop.{u}
  /-- `T`-coalgebra structure map `σ : S → T(S)`. -/
  str : carrier ⟶ T.obj carrier
  /-- Valuation `V : Φ → Q(S)`. -/
  val : Φ → FuzzyOpens carrier

namespace FuzzyGeometricModel

/-- Underlying `T`-coalgebra of a fuzzy geometric model. -/
public abbrev toCoalgebra {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (M : FuzzyGeometricModel T Φ) : Endofunctor.Coalgebra T :=
  ⟨M.carrier, M.str⟩

/-- Morphisms in `FMOD(T)`: `T`-coalgebra morphisms preserving valuations (`main.tex` Definition
30, lines 404–412). -/
@[ext]
public structure Hom {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (M₁ M₂ : FuzzyGeometricModel T Φ) where
  /-- Underlying fuzzy continuous map. -/
  toHom : M₁.carrier ⟶ M₂.carrier
  /-- Coalgebra morphism condition `σ₁ ≫ T(f) = f ≫ σ₂`. -/
  comm : M₁.str ≫ T.map toHom = toHom ≫ M₂.str
  /-- Valuation preservation `f⁻¹ ∘ V₂ = V₁`. -/
  val_eq : ∀ p : Φ, toHom.frameHom (M₂.val p) = M₁.val p

public instance {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u} :
    Category.{u} (FuzzyGeometricModel T Φ) where
  Hom := Hom
  id M :=
    { toHom := 𝟙 M.carrier
      comm := by simp
      val_eq := fun _ ↦ FuzzyOpens.ext rfl }
  comp f g :=
    { toHom := f.toHom ≫ g.toHom
      comm := by rw [T.map_comp, ← Category.assoc, f.comm, Category.assoc, g.comm, Category.assoc]
      val_eq := fun p ↦ by
        rw [← f.val_eq p, ← g.val_eq p]
        exact FuzzyOpens.ext rfl }
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[simp]
theorem id_toHom {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (M : FuzzyGeometricModel T Φ) : (𝟙 M : M ⟶ M).toHom = 𝟙 M.carrier := rfl

@[simp]
theorem comp_toHom {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    {M₁ M₂ M₃ : FuzzyGeometricModel T Φ} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) :
    (f ≫ g).toHom = f.toHom ≫ g.toHom := rfl

/-- Semantics `⟦α⟧_S ∈ Q(S)` of a formula `α ∈ FGML(Σ)` on a fuzzy geometric model `M`
(`main.tex` Definition 31, lines 413–423). -/
@[expose]
public noncomputable def eval {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) (M : FuzzyGeometricModel T Φ) :
    Formula Φ sig.Op sig.arity → FuzzyOpens M.carrier
  | .top => ⊤
  | .var p => M.val p
  | .inf α β => eval sig M α ⊓ eval sig M β
  | .iSup f => ⨆ j, eval sig M (f j)
  | .modal op args => M.str.frameHom ((sig.lifting op).app M.carrier (fun i ↦ eval sig M (args i)))

@[simp]
theorem eval_top {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) (M : FuzzyGeometricModel T Φ) :
    M.eval sig .top = ⊤ := rfl

@[simp]
theorem eval_var {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) (M : FuzzyGeometricModel T Φ) (p : Φ) :
    M.eval sig (.var p) = M.val p := rfl

@[simp]
theorem eval_inf {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) (M : FuzzyGeometricModel T Φ)
    (α β : Formula Φ sig.Op sig.arity) :
    M.eval sig (.inf α β) = M.eval sig α ⊓ M.eval sig β := rfl

@[simp]
theorem eval_iSup {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) (M : FuzzyGeometricModel T Φ)
    {J : Type u} (f : J → Formula Φ sig.Op sig.arity) :
    M.eval sig (.iSup f) = ⨆ j, M.eval sig (f j) := rfl

@[simp]
theorem eval_modal {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) (M : FuzzyGeometricModel T Φ)
    (op : sig.Op) (args : Fin (sig.arity op) → Formula Φ sig.Op sig.arity) :
    M.eval sig (.modal op args) =
      M.str.frameHom ((sig.lifting op).app M.carrier (fun i ↦ M.eval sig (args i))) := rfl

theorem eval_finInf {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) (M : FuzzyGeometricModel T Φ) :
    ∀ {m : ℕ} (f : Fin m → Formula Φ sig.Op sig.arity),
      M.eval sig (Formula.finInf f) = ⨅ i : Fin m, M.eval sig (f i) := by
  intro m
  induction m with
  | zero =>
      intro f
      change M.eval sig .top = ⨅ i : Fin 0, M.eval sig (f i)
      rw [eval_top sig M]
      exact (iInf_of_empty (fun i : Fin 0 ↦ M.eval sig (f i))).symm
  | succ k ih =>
      intro f
      rw [Formula.finInf, eval_inf sig M, ih (fun i ↦ f i.succ)]
      exact le_antisymm
        (le_iInf fun i ↦ Fin.cases inf_le_left (fun j ↦ inf_le_right.trans (iInf_le _ j)) i)
        (le_inf (iInf_le _ 0) (le_iInf fun j ↦ iInf_le _ j.succ))

/-- Truth degree `gr(s ⊨ α) = ⟦α⟧_M(s)` (`main.tex` line 424). -/
@[expose]
public noncomputable def grade {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) (M : FuzzyGeometricModel T Φ) (s : M.carrier)
    (α : Formula Φ sig.Op sig.arity) : I :=
  (M.eval sig α).val s

/-- Modal equivalence `s₁ ≡_Σ s₂`: equal truth degrees for all formulas in **FGML(Σ)**
(`main.tex` line 424). -/
@[expose]
public def ModalEquiv {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) {M₁ M₂ : FuzzyGeometricModel T Φ}
    (s₁ : M₁.carrier) (s₂ : M₂.carrier) : Prop :=
  ∀ α : Formula Φ sig.Op sig.arity, M₁.grade sig s₁ α = M₂.grade sig s₂ α

/-- Behavioural equivalence in `FMOD(T)` (`main.tex` Definition 32, lines 425–428). -/
@[expose]
public def BehavEquiv {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    {M₁ M₂ : FuzzyGeometricModel T Φ} (s₁ : M₁.carrier) (s₂ : M₂.carrier) : Prop :=
  ∃ (C : FuzzyGeometricModel T Φ) (g : M₁ ⟶ C) (h : M₂ ⟶ C), g.toHom.toFun s₁ = h.toHom.toFun s₂

/-- Semantic inverse-image form of **Proposition 1** (`main.tex` lines 431–469):
`f⁻¹(⟦α⟧_K) = ⟦α⟧_S`. -/
theorem hom_preserves_eval {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) {S K : FuzzyGeometricModel T Φ} (f : S ⟶ K) :
    ∀ α : Formula Φ sig.Op sig.arity, f.toHom.frameHom (K.eval sig α) = S.eval sig α
  | .top => map_top f.toHom.frameHom
  | .var p => f.val_eq p
  | .inf α β => by
      rw [eval_inf, map_inf, hom_preserves_eval sig f α, hom_preserves_eval sig f β, eval_inf]
  | .iSup g => by
      rw [eval_iSup, map_iSup, eval_iSup]
      exact iSup_congr fun j ↦ hom_preserves_eval sig f (g j)
  | .modal op args => by
      have ih : (fun i ↦ f.toHom.frameHom (K.eval sig (args i))) =
          (fun i ↦ S.eval sig (args i)) :=
        funext fun i ↦ hom_preserves_eval sig f (args i)
      apply FuzzyOpens.ext
      funext s
      have hcomm : K.str.toFun (f.toHom.toFun s) = (T.map f.toHom).toFun (S.str.toFun s) := by
        have := congrArg (fun h : S.carrier ⟶ T.obj K.carrier ↦ h.toFun s) f.comm
        exact this.symm
      have hnat := (sig.lifting op).naturality f.toHom (fun i ↦ K.eval sig (args i))
      calc
        (f.toHom.frameHom (K.eval sig (.modal op args))).val s
            = ((sig.lifting op).app K.carrier (fun i ↦ K.eval sig (args i))).val
                (K.str.toFun (f.toHom.toFun s)) := rfl
        _ = ((sig.lifting op).app K.carrier (fun i ↦ K.eval sig (args i))).val
              ((T.map f.toHom).toFun (S.str.toFun s)) := by rw [hcomm]
        _ = ((T.map f.toHom).frameHom
              ((sig.lifting op).app K.carrier (fun i ↦ K.eval sig (args i)))).val
                (S.str.toFun s) := rfl
        _ = ((sig.lifting op).app S.carrier
              (fun i ↦ f.toHom.frameHom (K.eval sig (args i)))).val
                (S.str.toFun s) := by rw [hnat]
        _ = ((sig.lifting op).app S.carrier (fun i ↦ S.eval sig (args i))).val
              (S.str.toFun s) := by rw [ih]
        _ = (S.eval sig (.modal op args)).val s := rfl

/-- **Proposition 1** (`main.tex` lines 431–469): morphisms between fuzzy geometric models preserve
truth degrees, `gr(s ⊨ α) = gr(f(s) ⊨ α)`. -/
theorem hom_preserves_grade {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) {S K : FuzzyGeometricModel T Φ} (f : S ⟶ K)
    (s : S.carrier) (α : Formula Φ sig.Op sig.arity) :
    S.grade sig s α = K.grade sig (f.toHom.toFun s) α := by
  have h := congrArg (fun u : FuzzyOpens S.carrier ↦ u.val s) (hom_preserves_eval sig f α)
  exact h.symm

/-- **Proposition 2** (`main.tex` lines 471–476): behaviourally equivalent states in `FMOD(T)`
are modally equivalent. -/
theorem behavEquiv_implies_modalEquiv {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}} {Φ : Type u}
    (sig : ModalSignature T) {M₁ M₂ : FuzzyGeometricModel T Φ}
    {s₁ : M₁.carrier} {s₂ : M₂.carrier} (h : BehavEquiv s₁ s₂) :
    ModalEquiv sig s₁ s₂ := by
  rcases h with ⟨C, g, k, hgk⟩
  intro α
  rw [hom_preserves_grade sig g s₁ α, hom_preserves_grade sig k s₂ α, hgk]

end FuzzyGeometricModel

/-! ### Sober counterparts on `SFuzzyTop` (standing setting of Section 4) -/

/-- An `n`-ary fuzzy-open predicate lifting for an endofunctor `T : SFuzzyTop ⥤ SFuzzyTop`. -/
@[ext]
public structure SoberPredicateLifting (T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}) (n : ℕ) where
  /-- Component at each sober fuzzy topological space `S`. -/
  app : (S : SFuzzyTop.{u}) → (Fin n → FuzzyOpens S.obj) → FuzzyOpens (T.obj S).obj
  /-- Naturality with respect to fuzzy continuous maps `f : S₁ ⟶ S₂` in `SFuzzyTop`. -/
  naturality : ∀ {S₁ S₂ : SFuzzyTop.{u}} (f : S₁ ⟶ S₂) (μ : Fin n → FuzzyOpens S₂.obj),
    (T.map f).hom.frameHom (app S₂ μ) = app S₁ (fun i ↦ f.hom.frameHom (μ i))

/-- A fuzzy geometric modal signature for an endofunctor `T : SFuzzyTop ⥤ SFuzzyTop`. -/
public structure SoberModalSignature (T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}) where
  /-- Index type of modal operators. -/
  Op : Type u
  /-- Arity of each modal operator. -/
  arity : Op → ℕ
  /-- Predicate lifting associated to each modal operator. -/
  lifting : (op : Op) → SoberPredicateLifting T (arity op)

namespace SoberModalSignature

/-- Monotonicity of a sober modal signature. -/
@[expose]
public def IsMonotone {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} (sig : SoberModalSignature T) : Prop :=
  ∀ (op : sig.Op) (S : SFuzzyTop.{u}) (μ η : Fin (sig.arity op) → FuzzyOpens S.obj),
    (∀ i, μ i ≤ η i) → (sig.lifting op).app S μ ≤ (sig.lifting op).app S η

/-- The subbasis generator set `{ λ_S(μ₁, …, μₙ) | λ ∈ sig, μᵢ ∈ Q(S) }` on `T(S)`. -/
@[expose]
public def subbasisSet {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} (sig : SoberModalSignature T)
    (S : SFuzzyTop.{u}) : Set (FuzzySet (T.obj S).obj) :=
  { g | ∃ (op : sig.Op) (μ : Fin (sig.arity op) → FuzzyOpens S.obj),
    g = ((sig.lifting op).app S μ).val }

/-- Characteristicity of a modal signature for `T : SFuzzyTop ⥤ SFuzzyTop`
(`main.tex` Definition 27 restricted to Section 4's setting). -/
@[expose]
public def IsCharacteristic {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}}
    (sig : SoberModalSignature T) : Prop :=
  ∀ S : SFuzzyTop.{u}, (T.obj S).obj.top.IsSubbasis (sig.subbasisSet S)

end SoberModalSignature

/-- A fuzzy geometric model `(B, γ, V_B)` for an endofunctor `T : SFuzzyTop ⥤ SFuzzyTop`
(category `FMOD(T)` in Section 4, `main.tex` line 479). -/
public structure SoberModel (T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}) (Φ : Type u) where
  /-- Underlying sober fuzzy topological space. -/
  carrier : SFuzzyTop.{u}
  /-- `T`-coalgebra structure map `γ : B ⟶ T(B)` in `SFuzzyTop`. -/
  str : carrier ⟶ T.obj carrier
  /-- Valuation `V : Φ → Q(B)`. -/
  val : Φ → FuzzyOpens carrier.obj

namespace SoberModel

/-- Morphisms in `FMOD(T)` for `T : SFuzzyTop ⥤ SFuzzyTop`. -/
@[ext]
public structure Hom {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (M₁ M₂ : SoberModel T Φ) where
  /-- Underlying morphism in `SFuzzyTop`. -/
  toHom : M₁.carrier ⟶ M₂.carrier
  /-- Coalgebra morphism condition `γ₁ ≫ T(f) = f ≫ γ₂`. -/
  comm : M₁.str ≫ T.map toHom = toHom ≫ M₂.str
  /-- Valuation preservation `f⁻¹ ∘ V₂ = V₁`. -/
  val_eq : ∀ p : Φ, toHom.hom.frameHom (M₂.val p) = M₁.val p

public instance {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u} :
    Category.{u} (SoberModel T Φ) where
  Hom := Hom
  id M :=
    { toHom := 𝟙 M.carrier
      comm := by simp
      val_eq := fun _ ↦ FuzzyOpens.ext rfl }
  comp f g :=
    { toHom := f.toHom ≫ g.toHom
      comm := by rw [T.map_comp, ← Category.assoc, f.comm, Category.assoc, g.comm, Category.assoc]
      val_eq := fun p ↦ by
        rw [← f.val_eq p, ← g.val_eq p]
        exact FuzzyOpens.ext rfl }
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[simp]
theorem id_toHom {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (M : SoberModel T Φ) : (𝟙 M : M ⟶ M).toHom = 𝟙 M.carrier := rfl

@[simp]
theorem comp_toHom {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    {M₁ M₂ M₃ : SoberModel T Φ} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) :
    (f ≫ g).toHom = f.toHom ≫ g.toHom := rfl

/-- Semantics `⟦α⟧_B ∈ Q(B)` of a formula `α ∈ FGML(Σ)` on a sober fuzzy geometric model `M`. -/
@[expose]
public noncomputable def eval {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) (M : SoberModel T Φ) :
    Formula Φ sig.Op sig.arity → FuzzyOpens M.carrier.obj
  | .top => ⊤
  | .var p => M.val p
  | .inf α β => eval sig M α ⊓ eval sig M β
  | .iSup f => ⨆ j, eval sig M (f j)
  | .modal op args =>
      M.str.hom.frameHom ((sig.lifting op).app M.carrier (fun i ↦ eval sig M (args i)))

@[simp]
theorem eval_top {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) (M : SoberModel T Φ) : M.eval sig .top = ⊤ := rfl

@[simp]
theorem eval_var {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) (M : SoberModel T Φ) (p : Φ) :
    M.eval sig (.var p) = M.val p := rfl

@[simp]
theorem eval_inf {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) (M : SoberModel T Φ)
    (α β : Formula Φ sig.Op sig.arity) :
    M.eval sig (.inf α β) = M.eval sig α ⊓ M.eval sig β := rfl

@[simp]
theorem eval_iSup {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) (M : SoberModel T Φ)
    {J : Type u} (f : J → Formula Φ sig.Op sig.arity) :
    M.eval sig (.iSup f) = ⨆ j, M.eval sig (f j) := rfl

@[simp]
theorem eval_modal {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) (M : SoberModel T Φ)
    (op : sig.Op) (args : Fin (sig.arity op) → Formula Φ sig.Op sig.arity) :
    M.eval sig (.modal op args) =
      M.str.hom.frameHom ((sig.lifting op).app M.carrier (fun i ↦ M.eval sig (args i))) := rfl

@[simp]
theorem eval_bot {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) (M : SoberModel T Φ) :
    M.eval sig Formula.bot = ⊥ := by
  rw [Formula.bot, eval_iSup sig M]
  exact iSup_eq_bot.mpr fun e ↦ PEmpty.elim e

theorem eval_finInf {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) (M : SoberModel T Φ) :
    ∀ {m : ℕ} (f : Fin m → Formula Φ sig.Op sig.arity),
      M.eval sig (Formula.finInf f) = ⨅ i : Fin m, M.eval sig (f i) := by
  intro m
  induction m with
  | zero =>
      intro f
      change M.eval sig .top = ⨅ i : Fin 0, M.eval sig (f i)
      rw [eval_top sig M]
      exact (iInf_of_empty (fun i : Fin 0 ↦ M.eval sig (f i))).symm
  | succ k ih =>
      intro f
      rw [Formula.finInf, eval_inf sig M, ih (fun i ↦ f i.succ)]
      exact le_antisymm
        (le_iInf fun i ↦ Fin.cases inf_le_left (fun j ↦ inf_le_right.trans (iInf_le _ j)) i)
        (le_inf (iInf_le _ 0) (le_iInf fun j ↦ iInf_le _ j.succ))

/-- Truth degree `gr(b ⊨ α)` on a sober fuzzy geometric model. -/
@[expose]
public noncomputable def grade {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) (M : SoberModel T Φ) (b : M.carrier.obj)
    (α : Formula Φ sig.Op sig.arity) : I :=
  (M.eval sig α).val b

/-- Modal equivalence of states across sober fuzzy geometric models. -/
@[expose]
public def ModalEquiv {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) {M₁ M₂ : SoberModel T Φ}
    (b₁ : M₁.carrier.obj) (b₂ : M₂.carrier.obj) : Prop :=
  ∀ α : Formula Φ sig.Op sig.arity, M₁.grade sig b₁ α = M₂.grade sig b₂ α

/-- Behavioural equivalence in `FMOD(T)` for `T : SFuzzyTop ⥤ SFuzzyTop`. -/
@[expose]
public def BehavEquiv {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    {M₁ M₂ : SoberModel T Φ} (b₁ : M₁.carrier.obj) (b₂ : M₂.carrier.obj) : Prop :=
  ∃ (C : SoberModel T Φ) (g : M₁ ⟶ C) (h : M₂ ⟶ C), g.toHom.hom.toFun b₁ = h.toHom.hom.toFun b₂

/-- Proposition 1 for sober models: `f⁻¹(⟦α⟧_K) = ⟦α⟧_S`. -/
theorem hom_preserves_eval {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) {S K : SoberModel T Φ} (f : S ⟶ K) :
    ∀ α : Formula Φ sig.Op sig.arity, f.toHom.hom.frameHom (K.eval sig α) = S.eval sig α
  | .top => map_top f.toHom.hom.frameHom
  | .var p => f.val_eq p
  | .inf α β => by
      rw [eval_inf, map_inf, hom_preserves_eval sig f α, hom_preserves_eval sig f β, eval_inf]
  | .iSup g => by
      rw [eval_iSup, map_iSup, eval_iSup]
      exact iSup_congr fun j ↦ hom_preserves_eval sig f (g j)
  | .modal op args => by
      have ih : (fun i ↦ f.toHom.hom.frameHom (K.eval sig (args i))) =
          (fun i ↦ S.eval sig (args i)) :=
        funext fun i ↦ hom_preserves_eval sig f (args i)
      apply FuzzyOpens.ext
      funext s
      have hcomm : K.str.hom.toFun (f.toHom.hom.toFun s) =
          (T.map f.toHom).hom.toFun (S.str.hom.toFun s) := by
        have := congrArg (fun h : S.carrier ⟶ T.obj K.carrier ↦ h.hom.toFun s) f.comm
        exact this.symm
      have hnat := (sig.lifting op).naturality f.toHom (fun i ↦ K.eval sig (args i))
      calc
        (f.toHom.hom.frameHom (K.eval sig (.modal op args))).val s
            = ((sig.lifting op).app K.carrier (fun i ↦ K.eval sig (args i))).val
                (K.str.hom.toFun (f.toHom.hom.toFun s)) := rfl
        _ = ((sig.lifting op).app K.carrier (fun i ↦ K.eval sig (args i))).val
              ((T.map f.toHom).hom.toFun (S.str.hom.toFun s)) := by rw [hcomm]
        _ = ((T.map f.toHom).hom.frameHom
              ((sig.lifting op).app K.carrier (fun i ↦ K.eval sig (args i)))).val
                (S.str.hom.toFun s) := rfl
        _ = ((sig.lifting op).app S.carrier
              (fun i ↦ f.toHom.hom.frameHom (K.eval sig (args i)))).val
                (S.str.hom.toFun s) := by rw [hnat]
        _ = ((sig.lifting op).app S.carrier (fun i ↦ S.eval sig (args i))).val
              (S.str.hom.toFun s) := by rw [ih]
        _ = (S.eval sig (.modal op args)).val s := rfl

/-- Proposition 1 for sober models: morphisms preserve truth degrees. -/
theorem hom_preserves_grade {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) {S K : SoberModel T Φ} (f : S ⟶ K)
    (s : S.carrier.obj) (α : Formula Φ sig.Op sig.arity) :
    S.grade sig s α = K.grade sig (f.toHom.hom.toFun s) α := by
  have h := congrArg (fun u : FuzzyOpens S.carrier.obj ↦ u.val s) (hom_preserves_eval sig f α)
  exact h.symm

/-- Proposition 2 for sober models: behavioural equivalence implies modal
equivalence. -/
theorem behavEquiv_implies_modalEquiv {T : SFuzzyTop.{u} ⥤ SFuzzyTop.{u}} {Φ : Type u}
    (sig : SoberModalSignature T) {M₁ M₂ : SoberModel T Φ}
    {b₁ : M₁.carrier.obj} {b₂ : M₂.carrier.obj} (h : BehavEquiv b₁ b₂) :
    ModalEquiv sig b₁ b₂ := by
  rcases h with ⟨C, g, k, hgk⟩
  intro α
  rw [hom_preserves_grade sig g b₁ α, hom_preserves_grade sig k b₂ α, hgk]

end SoberModel

end Papers.arxiv_2205_13387
