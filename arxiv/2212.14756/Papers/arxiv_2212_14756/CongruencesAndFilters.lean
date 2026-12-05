module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Almiñana, G. Pelaitay, W. Zuluaga, "On
   Heyting algebras with negative tense operators", arXiv:2212.14756,
   https://arxiv.org/abs/2212.14756. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14756.Defs
public import PaperLib.Order.Heyting.Subdirect
public import PaperLib.ModelTheory.UniversalAlgebra.Subdirect
public import PaperLib.Order.BooleanAlgebra.SigmaComplete

/-!
# Congruences, Negative Tense Filters, and Subdirect Irreducibility

Formalization of Section 3.0 and Subsection 3.1 of *On Heyting algebras with negative tense
operators* (`arXiv:2212.14756v1`).

## Main declarations

- `THNullary`, `THUnary`, `THBin`, `tenseHeytingLang`, `tenseHeytingStructure`,
  `TenseHeytingHom.langHomEquiv`: algebraic language and structure for tense H-algebras.
- `HeytingCongruence`, `heytingCongruenceOrderIsoFilter`, `TenseCongruence`,
  `tenseCongruenceEquivLang`: Heyting and tense congruences and Monteiro's isomorphism.
- `IsNegativeTenseFilter`, `NegativeTenseFilter`, `tfae_negativeTenseFilter`,
  `negativeTenseFilterEquivCongruence`, `negativeTenseFilterEquivLangCongruence`: negative tense
  filters, equivalent characterizations, and congruence lattice isomorphism.
- `hasimotoSet`, `hasimotoAntitoneSet`, `hasimotoN`, `hasimotoNSet`, `iterN`, `iterNMeet`,
  `ntFilterGen`, `mem_ntFilterGen_iff`: Hasimoto operators, `[N]`-filters, and filter generation.
- `isSubdirectlyIrreducible_iff_exists_ne_top`, `isSimpleStructure_iff_forall_iterNMeet_eq_bot`:
  characterizations of subdirectly irreducible and simple tense H-algebras with witnesses.

## Source correspondence

- `25_10_19.tex`, Section 3 (`\label{s3}`) and Subsection 3.1
  (`\label{Negative tense filter generation}`):
  - Monteiro correspondence (`25_10_19.tex:357-361`): `HeytingCongruence`,
    `heytingCongruenceOrderIsoFilter`
  - Tense congruences (`25_10_19.tex:366-368`): `TenseCongruence`, `tenseCongruenceEquivLang`
  - `\label{def tnfilter}`: `IsNegativeTenseFilter`, `NegativeTenseFilter`
  - `\label{lem equivalent tnfilter}`: `tfae_negativeTenseFilter`,
    `exists_set_not_isPFilter_satisfying_tnfilter_conds`
  - `\label{l3}` / `\label{l4}` / `\label{t1}`: `NegativeTenseFilter.toTenseCongruence`,
    `TenseCongruence.toNegativeTenseFilter`, `negativeTenseFilterEquivCongruence`,
    `negativeTenseFilterEquivLangCongruence`
  - `\label{lem [u]}` / `\label{lem [u] tense H-algebras}` / `\label{lem [N] tense H-algebras}` /
    `\label{rem [u] are normal}`: `isGLB_hasimotoSet_iff`, `not_exists_hasimoto_glb_finCofin`,
    `isGLB_hasimotoSet_tenseG`, `isGLB_hasimotoSet_tenseH`, `isGLB_hasimotoNSet`,
    `inf_hasimoto_glb_eq_hasimotoN`, `isGLB_hasimotoSet_top`, `isGLB_hasimotoSet_inf`,
    `hasimotoN_top`, `hasimotoN_inf`
  - `\label{lem negative tense filters and [N]-filters}` /
    `\label{negative tense generated filter}`: `forall_hasimotoN_mem_iff_negativeTenseFilter`,
    `ntFilterGen`, `mem_ntFilterGen_iff`, `mem_ntFilterGen_singleton_iff`
  - `\label{subdirectly irreducible and simple tH-algebras}`:
    `isSubdirectlyIrreducible_iff_exists_ne_top`, `isSimpleStructure_iff_forall_iterNMeet_eq_bot`
-/

public section

namespace Papers.arxiv_2212_14756

open FirstOrder FirstOrder.Language TenseHeytingAlgebra

/-! ### First-order algebraic signature `tenseHeytingLang` -/

/-- Nullary function symbols (`⊥`, `⊤`) of `tenseHeytingLang`. -/
inductive THNullary : Type | bot | top deriving DecidableEq

/-- Unary function symbols (`g`, `h`, `f`, `p`) of `tenseHeytingLang`. -/
inductive THUnary : Type | tenseG | tenseH | tenseF | tenseP deriving DecidableEq

/-- Binary function symbols (`⊔`, `⊓`, `⇨`) of `tenseHeytingLang`. -/
inductive THBin : Type | sup | inf | himp deriving DecidableEq

/-- Arity-indexed function symbols of `tenseHeytingLang`. -/
@[expose] def THFunctions : ℕ → Type
  | 0 => THNullary | 1 => THUnary | 2 => THBin | _ + 3 => PEmpty

/-- First-order algebraic language of negative tense Heyting algebras. -/
@[expose] def tenseHeytingLang : FirstOrder.Language.{0, 0} where
  Functions := THFunctions
  Relations _ := PEmpty

theorem tenseHeytingLang_def :
    tenseHeytingLang = { Functions := THFunctions, Relations := fun _ ↦ PEmpty } := rfl

/-- `tenseHeytingLang` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicTenseHeytingLang : tenseHeytingLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- Canonical `tenseHeytingLang.Structure` induced by a `TenseHeytingAlgebra` instance. -/
@[instance_reducible]
def tenseHeytingStructure (A : Type*) [TenseHeytingAlgebra A] :
    tenseHeytingLang.Structure A where
  funMap {n} sym args := match n, sym with
    | 0, THNullary.bot => ⊥ | 0, THNullary.top => ⊤
    | 1, THUnary.tenseG => tenseG (args 0) | 1, THUnary.tenseH => tenseH (args 0)
    | 1, THUnary.tenseF => tenseF (args 0) | 1, THUnary.tenseP => tenseP (args 0)
    | 2, THBin.sup => args 0 ⊔ args 1 | 2, THBin.inf => args 0 ⊓ args 1
    | 2, THBin.himp => args 0 ⇨ args 1 | _ + 3, sym => PEmpty.elim sym
  RelMap {_} r _ := PEmpty.elim r

/-- Scoped `tenseHeytingLang.Structure` instance on any `TenseHeytingAlgebra`. -/
scoped instance instTenseHeytingStructure (A : Type*) [TenseHeytingAlgebra A] :
    tenseHeytingLang.Structure A :=
  tenseHeytingStructure A

@[simp] theorem instTenseHeytingStructure_eq (A : Type*) [TenseHeytingAlgebra A] :
    instTenseHeytingStructure A = tenseHeytingStructure A := by
  unfold instTenseHeytingStructure; rfl

section StructureSimp
variable {A : Type*} [TenseHeytingAlgebra A]
@[simp, grind =] theorem tenseHeytingStructure_bot (args : Fin 0 → A) :
    Structure.funMap (L := tenseHeytingLang) (n := 0) THNullary.bot args = ⊥ := by
  unfold instTenseHeytingStructure tenseHeytingStructure; rfl
@[simp, grind =] theorem tenseHeytingStructure_top (args : Fin 0 → A) :
    Structure.funMap (L := tenseHeytingLang) (n := 0) THNullary.top args = ⊤ := by
  unfold instTenseHeytingStructure tenseHeytingStructure; rfl
@[simp, grind =] theorem tenseHeytingStructure_tenseG (args : Fin 1 → A) :
    Structure.funMap (L := tenseHeytingLang) (n := 1) THUnary.tenseG args = tenseG (args 0) := by
  unfold instTenseHeytingStructure tenseHeytingStructure; rfl
@[simp, grind =] theorem tenseHeytingStructure_tenseH (args : Fin 1 → A) :
    Structure.funMap (L := tenseHeytingLang) (n := 1) THUnary.tenseH args = tenseH (args 0) := by
  unfold instTenseHeytingStructure tenseHeytingStructure; rfl
@[simp, grind =] theorem tenseHeytingStructure_tenseF (args : Fin 1 → A) :
    Structure.funMap (L := tenseHeytingLang) (n := 1) THUnary.tenseF args = tenseF (args 0) := by
  unfold instTenseHeytingStructure tenseHeytingStructure; rfl
@[simp, grind =] theorem tenseHeytingStructure_tenseP (args : Fin 1 → A) :
    Structure.funMap (L := tenseHeytingLang) (n := 1) THUnary.tenseP args = tenseP (args 0) := by
  unfold instTenseHeytingStructure tenseHeytingStructure; rfl
@[simp, grind =] theorem tenseHeytingStructure_sup (args : Fin 2 → A) :
    Structure.funMap (L := tenseHeytingLang) (n := 2) THBin.sup args = args 0 ⊔ args 1 := by
  unfold instTenseHeytingStructure tenseHeytingStructure; rfl
@[simp, grind =] theorem tenseHeytingStructure_inf (args : Fin 2 → A) :
    Structure.funMap (L := tenseHeytingLang) (n := 2) THBin.inf args = args 0 ⊓ args 1 := by
  unfold instTenseHeytingStructure tenseHeytingStructure; rfl
@[simp, grind =] theorem tenseHeytingStructure_himp (args : Fin 2 → A) :
    Structure.funMap (L := tenseHeytingLang) (n := 2) THBin.himp args = args 0 ⇨ args 1 := by
  unfold instTenseHeytingStructure tenseHeytingStructure; rfl
end StructureSimp

namespace TenseHeytingHom
section LangHomBridge
variable {A B : Type*} [TenseHeytingAlgebra A] [TenseHeytingAlgebra B]

/-- View a `TenseHeytingHom A B` as a first-order `tenseHeytingLang.Hom A B`. -/
def toLangHom (k : TenseHeytingHom A B) : A →[tenseHeytingLang] B where
  toFun := k
  map_fun' {n} sym args := match n, sym with
    | 0, .bot => map_bot k | 0, .top => map_top k
    | 1, .tenseG => k.map_tenseG (args 0) | 1, .tenseH => k.map_tenseH (args 0)
    | 1, .tenseF => k.map_tenseF (args 0) | 1, .tenseP => k.map_tenseP (args 0)
    | 2, .sup => map_sup k (args 0) (args 1) | 2, .inf => map_inf k (args 0) (args 1)
    | 2, .himp => map_himp k (args 0) (args 1)
    | _ + 3, sym => PEmpty.elim sym
  map_rel' {_} r := PEmpty.elim r

@[simp, grind =] theorem toLangHom_apply (k : TenseHeytingHom A B) (a : A) :
    k.toLangHom a = k a := by unfold toLangHom; rfl

/-- Construct a `TenseHeytingHom A B` from a first-order `tenseHeytingLang.Hom A B`. -/
def ofLangHom (φ : A →[tenseHeytingLang] B) : TenseHeytingHom A B where
  toFun := φ
  map_sup' a b := by simpa using φ.map_fun (n := 2) THBin.sup ![a, b]
  map_inf' a b := by simpa using φ.map_fun (n := 2) THBin.inf ![a, b]
  map_bot' := by simpa using φ.map_fun (n := 0) THNullary.bot ![]
  map_himp' a b := by simpa using φ.map_fun (n := 2) THBin.himp ![a, b]
  map_tenseG' a := by simpa using φ.map_fun (n := 1) THUnary.tenseG ![a]
  map_tenseH' a := by simpa using φ.map_fun (n := 1) THUnary.tenseH ![a]
  map_tenseF' a := by simpa using φ.map_fun (n := 1) THUnary.tenseF ![a]
  map_tenseP' a := by simpa using φ.map_fun (n := 1) THUnary.tenseP ![a]

@[simp, grind =] theorem ofLangHom_apply (φ : A →[tenseHeytingLang] B) (a : A) :
    ofLangHom φ a = φ a := by unfold ofLangHom; rfl
@[simp] theorem ofLangHom_toLangHom (k : TenseHeytingHom A B) :
    ofLangHom k.toLangHom = k := by ext a; simp
@[simp] theorem toLangHom_ofLangHom (φ : A →[tenseHeytingLang] B) :
    (ofLangHom φ).toLangHom = φ := by ext a; simp

/-- Bijection between `TenseHeytingHom A B` and `A →[tenseHeytingLang] B`. -/
def langHomEquiv : TenseHeytingHom A B ≃ (A →[tenseHeytingLang] B) where
  toFun := toLangHom; invFun := ofLangHom
  left_inv := ofLangHom_toLangHom; right_inv := toLangHom_ofLangHom

@[simp, grind =] theorem langHomEquiv_apply (k : TenseHeytingHom A B) :
    langHomEquiv k = k.toLangHom := by unfold langHomEquiv; rfl
@[simp, grind =] theorem langHomEquiv_symm_apply (φ : A →[tenseHeytingLang] B) :
    langHomEquiv.symm φ = ofLangHom φ := by unfold langHomEquiv; rfl
end LangHomBridge
end TenseHeytingHom

/-! ### Heyting and tense congruences -/

/-- Congruence relation on a Heyting algebra `A`, preserving `⊔`, `⊓`, and `⇨`. -/
structure HeytingCongruence (A : Type*) [HeytingAlgebra A] extends Setoid A where
  /-- Compatibility with `⊔`. -/
  sup' {x₁ y₁ x₂ y₂ : A} : r x₁ y₁ → r x₂ y₂ → r (x₁ ⊔ x₂) (y₁ ⊔ y₂)
  /-- Compatibility with `⊓`. -/
  inf' {x₁ y₁ x₂ y₂ : A} : r x₁ y₁ → r x₂ y₂ → r (x₁ ⊓ x₂) (y₁ ⊓ y₂)
  /-- Compatibility with `⇨`. -/
  himp' {x₁ y₁ x₂ y₂ : A} : r x₁ y₁ → r x₂ y₂ → r (x₁ ⇨ x₂) (y₁ ⇨ y₂)

namespace HeytingCongruence
section Basic
variable {A : Type*} [HeytingAlgebra A]

theorem toSetoid_injective : Function.Injective (toSetoid (A := A)) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ⟨⟩; rfl
instance instFunLike : FunLike (HeytingCongruence A) A (A → Prop) where
  coe θ := θ.r
  coe_injective _ _ h := toSetoid_injective (Setoid.ext fun x y ↦ iff_of_eq (congrFun₂ h x y))
@[simp] theorem toSetoid_rel (θ : HeytingCongruence A) {x y : A} :
    θ.toSetoid x y ↔ θ x y := Iff.rfl
@[ext] theorem ext {θ₁ θ₂ : HeytingCongruence A} (h : ∀ x y, θ₁ x y ↔ θ₂ x y) : θ₁ = θ₂ :=
  DFunLike.coe_injective (funext₂ fun x y ↦ propext (h x y))
protected theorem refl (θ : HeytingCongruence A) (x : A) : θ x x := θ.toSetoid.refl' x
protected theorem symm (θ : HeytingCongruence A) {x y : A} (h : θ x y) : θ y x :=
  θ.toSetoid.symm' h
protected theorem trans (θ : HeytingCongruence A) {x y z : A} (h₁ : θ x y) (h₂ : θ y z) : θ x z :=
  θ.toSetoid.trans' h₁ h₂
protected theorem sup_compat (θ : HeytingCongruence A) {x₁ y₁ x₂ y₂ : A} (h₁ : θ x₁ y₁)
    (h₂ : θ x₂ y₂) : θ (x₁ ⊔ x₂) (y₁ ⊔ y₂) := θ.sup' h₁ h₂
protected theorem inf_compat (θ : HeytingCongruence A) {x₁ y₁ x₂ y₂ : A} (h₁ : θ x₁ y₁)
    (h₂ : θ x₂ y₂) : θ (x₁ ⊓ x₂) (y₁ ⊓ y₂) := θ.inf' h₁ h₂
protected theorem himp_compat (θ : HeytingCongruence A) {x₁ y₁ x₂ y₂ : A} (h₁ : θ x₁ y₁)
    (h₂ : θ x₂ y₂) : θ (x₁ ⇨ x₂) (y₁ ⇨ y₂) := θ.himp' h₁ h₂
instance instLE : LE (HeytingCongruence A) := ⟨fun θ₁ θ₂ ↦ ∀ ⦃x y : A⦄, θ₁ x y → θ₂ x y⟩
theorem le_def {θ₁ θ₂ : HeytingCongruence A} : θ₁ ≤ θ₂ ↔ ∀ ⦃x y : A⦄, θ₁ x y → θ₂ x y := Iff.rfl
instance instPartialOrder : PartialOrder (HeytingCongruence A) where
  le_refl _ _ _ h := h; le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩
instance instTop : Top (HeytingCongruence A) :=
  ⟨{ toSetoid := ⊤, sup' := fun _ _ ↦ trivial, inf' := fun _ _ ↦ trivial,
     himp' := fun _ _ ↦ trivial }⟩
@[simp] theorem top_rel (x y : A) : (⊤ : HeytingCongruence A) x y := trivial
instance instBot : Bot (HeytingCongruence A) :=
  ⟨{ toSetoid := ⊥, sup' := congrArg₂ (· ⊔ ·), inf' := congrArg₂ (· ⊓ ·),
     himp' := congrArg₂ (· ⇨ ·) }⟩
@[simp, grind =] theorem bot_rel {x y : A} : (⊥ : HeytingCongruence A) x y ↔ x = y := Iff.rfl
instance instInhabited : Inhabited (HeytingCongruence A) := ⟨⊥⟩
instance instMin : Min (HeytingCongruence A) where
  min θ₁ θ₂ :=
    { toSetoid := θ₁.toSetoid ⊓ θ₂.toSetoid
      sup' := fun h₁ h₂ ↦ ⟨θ₁.sup_compat h₁.1 h₂.1, θ₂.sup_compat h₁.2 h₂.2⟩
      inf' := fun h₁ h₂ ↦ ⟨θ₁.inf_compat h₁.1 h₂.1, θ₂.inf_compat h₁.2 h₂.2⟩
      himp' := fun h₁ h₂ ↦ ⟨θ₁.himp_compat h₁.1 h₂.1, θ₂.himp_compat h₁.2 h₂.2⟩ }
@[simp, grind =] theorem inf_rel {θ₁ θ₂ : HeytingCongruence A} {x y : A} :
    (θ₁ ⊓ θ₂) x y ↔ θ₁ x y ∧ θ₂ x y := Iff.rfl
instance instInfSet : InfSet (HeytingCongruence A) where
  sInf S :=
    { toSetoid := ⟨fun x y ↦ ∀ θ ∈ S, θ x y,
        ⟨fun x θ _ ↦ θ.refl x, fun h θ hθ ↦ θ.symm (h θ hθ),
         fun h₁ h₂ θ hθ ↦ θ.trans (h₁ θ hθ) (h₂ θ hθ)⟩⟩
      sup' := fun h₁ h₂ θ hθ ↦ θ.sup_compat (h₁ θ hθ) (h₂ θ hθ)
      inf' := fun h₁ h₂ θ hθ ↦ θ.inf_compat (h₁ θ hθ) (h₂ θ hθ)
      himp' := fun h₁ h₂ θ hθ ↦ θ.himp_compat (h₁ θ hθ) (h₂ θ hθ) }
@[simp, grind =] theorem sInf_rel {S : Set (HeytingCongruence A)} {x y : A} :
    sInf S x y ↔ ∀ θ ∈ S, θ x y := Iff.rfl
instance instCompleteLattice : CompleteLattice (HeytingCongruence A) where
  __ := completeLatticeOfInf (HeytingCongruence A) fun _ ↦
    ⟨fun θ hθ _ _ h ↦ by rw [sInf_rel] at h; exact h θ hθ,
     fun _ h _ _ hx ↦ sInf_rel.mpr fun θ hθ ↦ h hθ hx⟩
  inf := (· ⊓ ·); inf_le_left _ _ _ _ h := (inf_rel.mp h).1
  inf_le_right _ _ _ _ h := (inf_rel.mp h).2; le_inf _ _ _ h₁ h₂ _ _ h := inf_rel.mpr ⟨h₁ h, h₂ h⟩
  top := ⊤; le_top _ _ _ _ := top_rel _ _; bot := ⊥; bot_le θ x _ h := (bot_rel.mp h) ▸ θ.refl x

/-- Heyting congruence `θ_F` associated to an order filter `F : Order.PFilter A`. -/
def ofPFilter (F : Order.PFilter A) : HeytingCongruence A where
  toSetoid := F.heytingSetoid
  sup' ha hb := ⟨F.sup_himp_sup_mem ha.1 hb.1, F.sup_himp_sup_mem ha.2 hb.2⟩
  inf' ha hb := ⟨F.inf_himp_inf_mem ha.1 hb.1, F.inf_himp_inf_mem ha.2 hb.2⟩
  himp' ha hb := ⟨F.himp_himp_himp_mem ha.2 hb.1, F.himp_himp_himp_mem ha.1 hb.2⟩
theorem ofPFilter_def (F : Order.PFilter A) : (ofPFilter F).toSetoid = F.heytingSetoid := by
  unfold ofPFilter; rfl
@[simp, grind =] theorem ofPFilter_rel {F : Order.PFilter A} {x y : A} :
    ofPFilter F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F := by
  rw [← toSetoid_rel, ofPFilter_def, Order.PFilter.heytingSetoid_iff]

/-- Congruence class `[⊤]_θ = {x : A | θ x ⊤}` of `⊤` as a bundled `Order.PFilter A`. -/
def toPFilter (θ : HeytingCongruence A) : Order.PFilter A :=
  HeytingAlgebra.IsImplicativeFilter.toPFilter (F := {x : A | θ x ⊤}) <|
    HeytingAlgebra.isImplicativeFilter_iff.mpr
      ⟨θ.refl ⊤, fun {x y} (hx : θ x ⊤) (hxy : θ (x ⇨ y) ⊤) ↦ by
        have h₁ : θ (x ⇨ y) (⊤ ⇨ y) := θ.himp_compat hx (θ.refl y)
        rw [top_himp] at h₁; exact θ.trans (θ.symm h₁) hxy⟩
@[simp, grind =] theorem mem_toPFilter_iff {θ : HeytingCongruence A} {x : A} :
    x ∈ θ.toPFilter ↔ θ x ⊤ := Iff.rfl
@[simp] theorem toPFilter_ofPFilter (F : Order.PFilter A) : (ofPFilter F).toPFilter = F := by
  refine SetLike.ext fun x ↦ ?_; simp only [mem_toPFilter_iff, ofPFilter_rel, himp_top, top_himp]
  exact ⟨fun h ↦ h.2, fun hx ↦ ⟨F.top_mem, hx⟩⟩
@[simp] theorem ofPFilter_toPFilter (θ : HeytingCongruence A) : ofPFilter θ.toPFilter = θ := by
  ext x y; simp only [ofPFilter_rel, mem_toPFilter_iff]
  refine ⟨fun ⟨hxy, hyx⟩ ↦ ?_, fun hxy ↦ ?_⟩
  · have h₁ : θ (x ⊓ (x ⇨ y)) (x ⊓ ⊤) := θ.inf_compat (θ.refl x) hxy
    have h₂ : θ (y ⊓ (y ⇨ x)) (y ⊓ ⊤) := θ.inf_compat (θ.refl y) hyx
    rw [inf_himp_self, inf_top_eq] at h₁; rw [inf_himp_self, inf_top_eq, inf_comm] at h₂
    exact θ.trans (θ.symm h₁) h₂
  · exact ⟨by have h := θ.himp_compat hxy (θ.refl y); rwa [himp_self] at h,
           by have h := θ.himp_compat (θ.symm hxy) (θ.refl x); rwa [himp_self] at h⟩
end Basic
end HeytingCongruence

/-- Monteiro's order isomorphism between `Order.PFilter A` and `HeytingCongruence A`. -/
def heytingCongruenceOrderIsoFilter (A : Type*) [HeytingAlgebra A] :
    Order.PFilter A ≃o HeytingCongruence A where
  toFun := HeytingCongruence.ofPFilter; invFun := HeytingCongruence.toPFilter
  left_inv := HeytingCongruence.toPFilter_ofPFilter
  right_inv := HeytingCongruence.ofPFilter_toPFilter
  map_rel_iff' {F G} := by
    dsimp only [Equiv.coe_fn_mk]; refine ⟨fun h x hx ↦ ?_, fun h x y hxy ↦ ?_⟩
    · have hrel : HeytingCongruence.ofPFilter F x ⊤ := by
        rw [HeytingCongruence.ofPFilter_rel, himp_top, top_himp]; exact ⟨F.top_mem, hx⟩
      have hrel' : HeytingCongruence.ofPFilter G x ⊤ := HeytingCongruence.le_def.mp h hrel
      rw [HeytingCongruence.ofPFilter_rel, top_himp] at hrel'; exact hrel'.2
    · rw [HeytingCongruence.ofPFilter_rel] at hxy ⊢; exact ⟨h hxy.1, h hxy.2⟩
@[simp, grind =] theorem heytingCongruenceOrderIsoFilter_apply {A : Type*} [HeytingAlgebra A]
    (F : Order.PFilter A) :
    heytingCongruenceOrderIsoFilter A F = HeytingCongruence.ofPFilter F := by
  unfold heytingCongruenceOrderIsoFilter; rfl
@[simp, grind =] theorem heytingCongruenceOrderIsoFilter_symm_apply {A : Type*}
    [HeytingAlgebra A] (θ : HeytingCongruence A) :
    (heytingCongruenceOrderIsoFilter A).symm θ = θ.toPFilter := by
  unfold heytingCongruenceOrderIsoFilter; rfl

/-- Congruence relation on a tense H-algebra `A`, compatible with `tenseG`, `tenseH`, `tenseF`,
and `tenseP`. -/
structure TenseCongruence (A : Type*) [TenseHeytingAlgebra A] extends HeytingCongruence A where
  /-- Compatibility with `tenseG`. -/
  tenseG' {x y : A} : r x y → r (tenseG x) (tenseG y)
  /-- Compatibility with `tenseH`. -/
  tenseH' {x y : A} : r x y → r (tenseH x) (tenseH y)
  /-- Compatibility with `tenseF`. -/
  tenseF' {x y : A} : r x y → r (tenseF x) (tenseF y)
  /-- Compatibility with `tenseP`. -/
  tenseP' {x y : A} : r x y → r (tenseP x) (tenseP y)

namespace TenseCongruence
section Basic
variable {A : Type*} [TenseHeytingAlgebra A]

theorem toHeytingCongruence_injective : Function.Injective (toHeytingCongruence (A := A)) := by
  rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ ⟨⟩; rfl
instance instFunLike : FunLike (TenseCongruence A) A (A → Prop) where
  coe θ := θ.r
  coe_injective _ _ h := toHeytingCongruence_injective (HeytingCongruence.ext fun x y ↦
    iff_of_eq (congrFun₂ h x y))
@[simp] theorem toHeytingCongruence_rel (θ : TenseCongruence A) {x y : A} :
    θ.toHeytingCongruence x y ↔ θ x y := Iff.rfl
@[ext] theorem ext {θ₁ θ₂ : TenseCongruence A} (h : ∀ x y, θ₁ x y ↔ θ₂ x y) : θ₁ = θ₂ :=
  DFunLike.coe_injective (funext₂ fun x y ↦ propext (h x y))
protected theorem refl (θ : TenseCongruence A) (x : A) : θ x x := θ.toHeytingCongruence.refl x
protected theorem symm (θ : TenseCongruence A) {x y : A} (h : θ x y) : θ y x :=
  θ.toHeytingCongruence.symm h
protected theorem trans (θ : TenseCongruence A) {x y z : A} (h₁ : θ x y) (h₂ : θ y z) : θ x z :=
  θ.toHeytingCongruence.trans h₁ h₂
protected theorem sup_compat (θ : TenseCongruence A) {x₁ y₁ x₂ y₂ : A} (h₁ : θ x₁ y₁)
    (h₂ : θ x₂ y₂) : θ (x₁ ⊔ x₂) (y₁ ⊔ y₂) := θ.toHeytingCongruence.sup_compat h₁ h₂
protected theorem inf_compat (θ : TenseCongruence A) {x₁ y₁ x₂ y₂ : A} (h₁ : θ x₁ y₁)
    (h₂ : θ x₂ y₂) : θ (x₁ ⊓ x₂) (y₁ ⊓ y₂) := θ.toHeytingCongruence.inf_compat h₁ h₂
protected theorem himp_compat (θ : TenseCongruence A) {x₁ y₁ x₂ y₂ : A} (h₁ : θ x₁ y₁)
    (h₂ : θ x₂ y₂) : θ (x₁ ⇨ x₂) (y₁ ⇨ y₂) := θ.toHeytingCongruence.himp_compat h₁ h₂
protected theorem tenseG_compat (θ : TenseCongruence A) {x y : A} (h : θ x y) :
    θ (tenseG x) (tenseG y) := θ.tenseG' h
protected theorem tenseH_compat (θ : TenseCongruence A) {x y : A} (h : θ x y) :
    θ (tenseH x) (tenseH y) := θ.tenseH' h
protected theorem tenseF_compat (θ : TenseCongruence A) {x y : A} (h : θ x y) :
    θ (tenseF x) (tenseF y) := θ.tenseF' h
protected theorem tenseP_compat (θ : TenseCongruence A) {x y : A} (h : θ x y) :
    θ (tenseP x) (tenseP y) := θ.tenseP' h
instance instLE : LE (TenseCongruence A) := ⟨fun θ₁ θ₂ ↦ ∀ ⦃x y : A⦄, θ₁ x y → θ₂ x y⟩
theorem le_def {θ₁ θ₂ : TenseCongruence A} : θ₁ ≤ θ₂ ↔ ∀ ⦃x y : A⦄, θ₁ x y → θ₂ x y := Iff.rfl
@[simp] theorem toHeytingCongruence_le_iff {θ₁ θ₂ : TenseCongruence A} :
    θ₁.toHeytingCongruence ≤ θ₂.toHeytingCongruence ↔ θ₁ ≤ θ₂ := Iff.rfl
instance instPartialOrder : PartialOrder (TenseCongruence A) where
  le_refl _ _ _ h := h; le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩
instance instTop : Top (TenseCongruence A) where
  top := { toHeytingCongruence := ⊤, tenseG' := fun _ ↦ trivial, tenseH' := fun _ ↦ trivial,
           tenseF' := fun _ ↦ trivial, tenseP' := fun _ ↦ trivial }
@[simp] theorem top_rel (x y : A) : (⊤ : TenseCongruence A) x y := trivial
instance instBot : Bot (TenseCongruence A) where
  bot := { toHeytingCongruence := ⊥, tenseG' := congrArg tenseG, tenseH' := congrArg tenseH,
           tenseF' := congrArg tenseF, tenseP' := congrArg tenseP }
@[simp, grind =] theorem bot_rel {x y : A} : (⊥ : TenseCongruence A) x y ↔ x = y := Iff.rfl
instance instInhabited : Inhabited (TenseCongruence A) := ⟨⊥⟩
instance instMin : Min (TenseCongruence A) where
  min θ₁ θ₂ :=
    { toHeytingCongruence := θ₁.toHeytingCongruence ⊓ θ₂.toHeytingCongruence
      tenseG' := fun h ↦ ⟨θ₁.tenseG_compat h.1, θ₂.tenseG_compat h.2⟩
      tenseH' := fun h ↦ ⟨θ₁.tenseH_compat h.1, θ₂.tenseH_compat h.2⟩
      tenseF' := fun h ↦ ⟨θ₁.tenseF_compat h.1, θ₂.tenseF_compat h.2⟩
      tenseP' := fun h ↦ ⟨θ₁.tenseP_compat h.1, θ₂.tenseP_compat h.2⟩ }
@[simp, grind =] theorem inf_rel {θ₁ θ₂ : TenseCongruence A} {x y : A} :
    (θ₁ ⊓ θ₂) x y ↔ θ₁ x y ∧ θ₂ x y := Iff.rfl
instance instInfSet : InfSet (TenseCongruence A) where
  sInf S :=
    have mk {u : A → A} (hu : ∀ θ : TenseCongruence A, ∀ {x y}, θ x y → θ (u x) (u y)) {x y : A}
        (h : (sInf (toHeytingCongruence '' S)).toSetoid x y) :
        (sInf (toHeytingCongruence '' S)).toSetoid (u x) (u y) := by
      rw [HeytingCongruence.toSetoid_rel, HeytingCongruence.sInf_rel] at h ⊢
      rintro _ ⟨θ, hθ, rfl⟩; rw [toHeytingCongruence_rel]
      exact hu θ (θ.toHeytingCongruence_rel.mp (h _ ⟨θ, hθ, rfl⟩))
    { toHeytingCongruence := sInf (toHeytingCongruence '' S)
      tenseG' := mk (fun θ {_ _} h ↦ θ.tenseG_compat h)
      tenseH' := mk (fun θ {_ _} h ↦ θ.tenseH_compat h)
      tenseF' := mk (fun θ {_ _} h ↦ θ.tenseF_compat h)
      tenseP' := mk (fun θ {_ _} h ↦ θ.tenseP_compat h) }
@[simp, grind =] theorem sInf_rel {S : Set (TenseCongruence A)} {x y : A} :
    sInf S x y ↔ ∀ θ ∈ S, θ x y := by
  change (sInf (toHeytingCongruence '' S) : HeytingCongruence A) x y ↔ ∀ θ ∈ S, θ x y
  rw [HeytingCongruence.sInf_rel]
  exact ⟨fun h θ hθ ↦ θ.toHeytingCongruence_rel.mp (h _ ⟨θ, hθ, rfl⟩),
    fun h _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ θ.toHeytingCongruence_rel.mpr (h θ hθ)⟩
instance instCompleteLattice : CompleteLattice (TenseCongruence A) where
  __ := completeLatticeOfInf (TenseCongruence A) fun _ ↦
    ⟨fun θ hθ _ _ h ↦ by rw [sInf_rel] at h; exact h θ hθ,
     fun _ h _ _ hx ↦ sInf_rel.mpr fun θ hθ ↦ h hθ hx⟩
  inf := (· ⊓ ·); inf_le_left _ _ _ _ h := (inf_rel.mp h).1
  inf_le_right _ _ _ _ h := (inf_rel.mp h).2; le_inf _ _ _ h₁ h₂ _ _ h := inf_rel.mpr ⟨h₁ h, h₂ h⟩
  top := ⊤; le_top _ _ _ _ := top_rel _ _; bot := ⊥; bot_le θ x _ h := (bot_rel.mp h) ▸ θ.refl x

/-- Convert a `TenseCongruence A` to a first-order `tenseHeytingLang.Congruence A`. -/
def toLangCongruence (θ : TenseCongruence A) :
    @FirstOrder.Language.Congruence tenseHeytingLang A (tenseHeytingStructure A) :=
  let _ : tenseHeytingLang.Structure A := tenseHeytingStructure A
  { toSetoid := θ.toSetoid
    fun_equiv' := fun {n} sym {x y} h ↦ by
      change θ _ _
      match n, sym with
      | 0, .bot => exact θ.refl ⊥ | 0, .top => exact θ.refl ⊤
      | 1, .tenseG => exact θ.tenseG_compat (h 0) | 1, .tenseH => exact θ.tenseH_compat (h 0)
      | 1, .tenseF => exact θ.tenseF_compat (h 0) | 1, .tenseP => exact θ.tenseP_compat (h 0)
      | 2, .sup => exact θ.sup_compat (h 0) (h 1) | 2, .inf => exact θ.inf_compat (h 0) (h 1)
      | 2, .himp => exact θ.himp_compat (h 0) (h 1) | _ + 3, sym => exact PEmpty.elim sym }

@[simp, grind =] theorem toLangCongruence_rel (θ : TenseCongruence A) {x y : A} :
    θ.toLangCongruence x y ↔ θ x y := Iff.rfl

/-- Convert a first-order `tenseHeytingLang.Congruence A` to a `TenseCongruence A`. -/
def ofLangCongruence
    (c : @FirstOrder.Language.Congruence tenseHeytingLang A (tenseHeytingStructure A)) :
    TenseCongruence A :=
  let _ : tenseHeytingLang.Structure A := tenseHeytingStructure A
  have bin (op : THBin) {x₁ y₁ x₂ y₂ : A} (h₁ : c.toSetoid x₁ y₁) (h₂ : c.toSetoid x₂ y₂) :=
    c.fun_equiv (n := 2) op (x := ![x₁, x₂]) (y := ![y₁, y₂]) fun i ↦ by
      fin_cases i <;> [exact c.toSetoid_rel.mp h₁; exact c.toSetoid_rel.mp h₂]
  have un (op : THUnary) {x y : A} (h : c.toSetoid x y) :=
    c.fun_equiv (n := 1) op (x := ![x]) (y := ![y]) fun i ↦ by
      fin_cases i; exact c.toSetoid_rel.mp h
  { toSetoid := c.toSetoid
    sup' := fun h₁ h₂ ↦ by simpa using bin THBin.sup h₁ h₂
    inf' := fun h₁ h₂ ↦ by simpa using bin THBin.inf h₁ h₂
    himp' := fun h₁ h₂ ↦ by simpa using bin THBin.himp h₁ h₂
    tenseG' := fun h ↦ by simpa using un THUnary.tenseG h
    tenseH' := fun h ↦ by simpa using un THUnary.tenseH h
    tenseF' := fun h ↦ by simpa using un THUnary.tenseF h
    tenseP' := fun h ↦ by simpa using un THUnary.tenseP h }

@[simp, grind =] theorem ofLangCongruence_rel
    (c : @FirstOrder.Language.Congruence tenseHeytingLang A (tenseHeytingStructure A))
    {x y : A} : ofLangCongruence c x y ↔ c x y := by
  let _ : tenseHeytingLang.Structure A := tenseHeytingStructure A; rfl
@[simp] theorem ofLangCongruence_toLangCongruence (θ : TenseCongruence A) :
    ofLangCongruence θ.toLangCongruence = θ := by ext x y; simp
@[simp] theorem toLangCongruence_ofLangCongruence
    (c : @FirstOrder.Language.Congruence tenseHeytingLang A (tenseHeytingStructure A)) :
    (ofLangCongruence c).toLangCongruence = c := by
  let _ : tenseHeytingLang.Structure A := tenseHeytingStructure A; ext x y; simp
end Basic
end TenseCongruence

/-- Order isomorphism between `TenseCongruence A` and `tenseHeytingLang.Congruence A`. -/
def tenseCongruenceEquivLang (A : Type*) [TenseHeytingAlgebra A] :
    TenseCongruence A ≃o
      @FirstOrder.Language.Congruence tenseHeytingLang A (tenseHeytingStructure A) where
  toFun := TenseCongruence.toLangCongruence; invFun := TenseCongruence.ofLangCongruence
  left_inv := TenseCongruence.ofLangCongruence_toLangCongruence
  right_inv := TenseCongruence.toLangCongruence_ofLangCongruence
  map_rel_iff' {θ₁ θ₂} := by
    let _ : tenseHeytingLang.Structure A := tenseHeytingStructure A
    dsimp only [Equiv.coe_fn_mk]
    rw [FirstOrder.Language.Congruence.le_def, TenseCongruence.le_def]
    simp only [TenseCongruence.toLangCongruence_rel]

@[simp, grind =] theorem tenseCongruenceEquivLang_apply {A : Type*} [TenseHeytingAlgebra A]
    (θ : TenseCongruence A) : tenseCongruenceEquivLang A θ = θ.toLangCongruence := by
  unfold tenseCongruenceEquivLang; rfl
@[simp, grind =] theorem tenseCongruenceEquivLang_symm_apply {A : Type*} [TenseHeytingAlgebra A]
    (c : @FirstOrder.Language.Congruence tenseHeytingLang A (tenseHeytingStructure A)) :
    (tenseCongruenceEquivLang A).symm c = TenseCongruence.ofLangCongruence c := by
  unfold tenseCongruenceEquivLang; rfl

/-! ### Negative tense filters and congruence isomorphism -/

/-- Predicate characterizing subsets `S ⊆ A` that are order filters closed under contraposition
for all four negative tense operators. -/
def IsNegativeTenseFilter {A : Type*} [TenseHeytingAlgebra A] (S : Set A) : Prop :=
  Order.IsPFilter S ∧
    ∀ ⦃x y : A⦄, x ⇨ y ∈ S →
      tenseG y ⇨ tenseG x ∈ S ∧ tenseH y ⇨ tenseH x ∈ S ∧
      tenseF y ⇨ tenseF x ∈ S ∧ tenseP y ⇨ tenseP x ∈ S

theorem isNegativeTenseFilter_def {A : Type*} [TenseHeytingAlgebra A] (S : Set A) :
    IsNegativeTenseFilter S =
      (Order.IsPFilter S ∧
        ∀ ⦃x y : A⦄, x ⇨ y ∈ S →
          tenseG y ⇨ tenseG x ∈ S ∧ tenseH y ⇨ tenseH x ∈ S ∧
          tenseF y ⇨ tenseF x ∈ S ∧ tenseP y ⇨ tenseP x ∈ S) := by
  unfold IsNegativeTenseFilter; rfl

@[simp, grind =] theorem isNegativeTenseFilter_iff {A : Type*} [TenseHeytingAlgebra A]
    {S : Set A} :
    IsNegativeTenseFilter S ↔
      Order.IsPFilter S ∧
        ∀ ⦃x y : A⦄, x ⇨ y ∈ S →
          tenseG y ⇨ tenseG x ∈ S ∧ tenseH y ⇨ tenseH x ∈ S ∧
          tenseF y ⇨ tenseF x ∈ S ∧ tenseP y ⇨ tenseP x ∈ S := by
  rw [isNegativeTenseFilter_def]

/-- Bundled negative tense filter of a tense H-algebra `A`. -/
structure NegativeTenseFilter (A : Type*) [TenseHeytingAlgebra A] extends Order.PFilter A where
  /-- Contraposition under `tenseG`. -/
  himp_tenseG' {x y : A} : x ⇨ y ∈ toPFilter → tenseG y ⇨ tenseG x ∈ toPFilter
  /-- Contraposition under `tenseH`. -/
  himp_tenseH' {x y : A} : x ⇨ y ∈ toPFilter → tenseH y ⇨ tenseH x ∈ toPFilter
  /-- Contraposition under `tenseF`. -/
  himp_tenseF' {x y : A} : x ⇨ y ∈ toPFilter → tenseF y ⇨ tenseF x ∈ toPFilter
  /-- Contraposition under `tenseP`. -/
  himp_tenseP' {x y : A} : x ⇨ y ∈ toPFilter → tenseP y ⇨ tenseP x ∈ toPFilter

namespace NegativeTenseFilter
section Basic
variable {A : Type*} [TenseHeytingAlgebra A]

theorem toPFilter_injective : Function.Injective (toPFilter (A := A)) := by
  rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ ⟨⟩; rfl
instance instSetLike : SetLike (NegativeTenseFilter A) A where
  coe F := (F.toPFilter : Set A)
  coe_injective _ _ h := toPFilter_injective (SetLike.coe_injective h)
@[simp] theorem mem_toPFilter_iff {F : NegativeTenseFilter A} {a : A} : a ∈ F.toPFilter ↔ a ∈ F :=
  Iff.rfl
@[simp] theorem coe_toPFilter (F : NegativeTenseFilter A) : (F.toPFilter : Set A) = (F : Set A) :=
  rfl
@[ext] theorem ext {F₁ F₂ : NegativeTenseFilter A} (h : ∀ a : A, a ∈ F₁ ↔ a ∈ F₂) : F₁ = F₂ :=
  SetLike.ext h
instance instPartialOrder : PartialOrder (NegativeTenseFilter A) :=
  PartialOrder.ofSetLike (NegativeTenseFilter A)
@[simp] theorem toPFilter_le_iff {F₁ F₂ : NegativeTenseFilter A} :
    F₁.toPFilter ≤ F₂.toPFilter ↔ F₁ ≤ F₂ := Iff.rfl
@[simp] theorem top_mem (F : NegativeTenseFilter A) : (⊤ : A) ∈ F := F.toPFilter.top_mem
theorem mem_of_le (F : NegativeTenseFilter A) {x y : A} (hxy : x ≤ y) (hx : x ∈ F) : y ∈ F :=
  F.toPFilter.mem_of_le hxy hx
theorem inf_mem (F : NegativeTenseFilter A) {x y : A} (hx : x ∈ F) (hy : y ∈ F) : x ⊓ y ∈ F :=
  F.toPFilter.inf_mem hx hy
theorem mp_mem (F : NegativeTenseFilter A) {x y : A} (hx : x ∈ F) (hxy : x ⇨ y ∈ F) : y ∈ F :=
  F.toPFilter.mp_mem hx hxy
theorem himp_tenseG_mem (F : NegativeTenseFilter A) {x y : A} (h : x ⇨ y ∈ F) :
    tenseG y ⇨ tenseG x ∈ F := F.himp_tenseG' h
theorem himp_tenseH_mem (F : NegativeTenseFilter A) {x y : A} (h : x ⇨ y ∈ F) :
    tenseH y ⇨ tenseH x ∈ F := F.himp_tenseH' h
theorem himp_tenseF_mem (F : NegativeTenseFilter A) {x y : A} (h : x ⇨ y ∈ F) :
    tenseF y ⇨ tenseF x ∈ F := F.himp_tenseF' h
theorem himp_tenseP_mem (F : NegativeTenseFilter A) {x y : A} (h : x ⇨ y ∈ F) :
    tenseP y ⇨ tenseP x ∈ F := F.himp_tenseP' h
theorem isNegativeTenseFilter (F : NegativeTenseFilter A) : IsNegativeTenseFilter (F : Set A) :=
  isNegativeTenseFilter_iff.mpr ⟨F.toPFilter.isPFilter, fun {_ _} h ↦
    ⟨F.himp_tenseG_mem h, F.himp_tenseH_mem h, F.himp_tenseF_mem h, F.himp_tenseP_mem h⟩⟩

/-- Bundle a set satisfying `IsNegativeTenseFilter` into a `NegativeTenseFilter A`. -/
def ofIsNegativeTenseFilter {S : Set A} (hS : IsNegativeTenseFilter S) : NegativeTenseFilter A :=
  let h := isNegativeTenseFilter_iff.mp hS
  { toPFilter := h.1.toPFilter, himp_tenseG' := fun hxy ↦ (h.2 hxy).1,
    himp_tenseH' := fun hxy ↦ (h.2 hxy).2.1, himp_tenseF' := fun hxy ↦ (h.2 hxy).2.2.1,
    himp_tenseP' := fun hxy ↦ (h.2 hxy).2.2.2 }
@[simp, grind =] theorem mem_ofIsNegativeTenseFilter {S : Set A} (hS : IsNegativeTenseFilter S)
    {a : A} : a ∈ ofIsNegativeTenseFilter hS ↔ a ∈ S := Iff.rfl
instance instBot : Bot (NegativeTenseFilter A) where
  bot :=
    have mk {u : A → A} (hu : Antitone u) {x y : A} (h : x ⇨ y ∈ (⊥ : Order.PFilter A)) :
        u y ⇨ u x ∈ (⊥ : Order.PFilter A) := by
      rw [Order.PFilter.mem_bot, himp_eq_top_iff] at h ⊢; exact hu h
    { toPFilter := ⊥, himp_tenseG' := mk tenseG_anti, himp_tenseH' := mk tenseH_anti,
      himp_tenseF' := mk tenseF_anti, himp_tenseP' := mk tenseP_anti }
@[simp, grind =] theorem mem_bot {a : A} : a ∈ (⊥ : NegativeTenseFilter A) ↔ a = ⊤ :=
  Order.PFilter.mem_bot
@[simp] theorem toPFilter_bot : (⊥ : NegativeTenseFilter A).toPFilter = ⊥ := rfl
instance instTop : Top (NegativeTenseFilter A) where
  top := { toPFilter := ⊤, himp_tenseG' := fun _ ↦ Order.PFilter.mem_top _,
           himp_tenseH' := fun _ ↦ Order.PFilter.mem_top _,
           himp_tenseF' := fun _ ↦ Order.PFilter.mem_top _,
           himp_tenseP' := fun _ ↦ Order.PFilter.mem_top _ }
@[simp] theorem mem_top (a : A) : a ∈ (⊤ : NegativeTenseFilter A) := Order.PFilter.mem_top a
@[simp] theorem toPFilter_top : (⊤ : NegativeTenseFilter A).toPFilter = ⊤ := rfl
instance instInhabited : Inhabited (NegativeTenseFilter A) := ⟨⊥⟩
instance instMin : Min (NegativeTenseFilter A) where
  min F₁ F₂ :=
    have mk {u : A → A} (hu₁ : ∀ {x y}, x ⇨ y ∈ F₁ → u y ⇨ u x ∈ F₁)
        (hu₂ : ∀ {x y}, x ⇨ y ∈ F₂ → u y ⇨ u x ∈ F₂) {x y : A}
        (h : x ⇨ y ∈ F₁.toPFilter ⊓ F₂.toPFilter) : u y ⇨ u x ∈ F₁.toPFilter ⊓ F₂.toPFilter :=
      Order.PFilter.mem_inf.mpr
        ⟨hu₁ (Order.PFilter.mem_inf.mp h).1, hu₂ (Order.PFilter.mem_inf.mp h).2⟩
    { toPFilter := F₁.toPFilter ⊓ F₂.toPFilter
      himp_tenseG' := mk F₁.himp_tenseG_mem F₂.himp_tenseG_mem
      himp_tenseH' := mk F₁.himp_tenseH_mem F₂.himp_tenseH_mem
      himp_tenseF' := mk F₁.himp_tenseF_mem F₂.himp_tenseF_mem
      himp_tenseP' := mk F₁.himp_tenseP_mem F₂.himp_tenseP_mem }
@[simp, grind =] theorem mem_inf {F₁ F₂ : NegativeTenseFilter A} {a : A} :
    a ∈ F₁ ⊓ F₂ ↔ a ∈ F₁ ∧ a ∈ F₂ := Order.PFilter.mem_inf
instance instInfSet : InfSet (NegativeTenseFilter A) where
  sInf S :=
    have mk {u : A → A} (hu : ∀ F : NegativeTenseFilter A, ∀ {x y}, x ⇨ y ∈ F → u y ⇨ u x ∈ F)
        {x y : A} (h : x ⇨ y ∈ sInf (toPFilter '' S)) : u y ⇨ u x ∈ sInf (toPFilter '' S) := by
      rw [Order.PFilter.mem_sInf] at h ⊢
      rintro _ ⟨F, hF, rfl⟩; exact hu F (h F.toPFilter ⟨F, hF, rfl⟩)
    { toPFilter := sInf (toPFilter '' S)
      himp_tenseG' := mk (fun F {_ _} h ↦ F.himp_tenseG_mem h)
      himp_tenseH' := mk (fun F {_ _} h ↦ F.himp_tenseH_mem h)
      himp_tenseF' := mk (fun F {_ _} h ↦ F.himp_tenseF_mem h)
      himp_tenseP' := mk (fun F {_ _} h ↦ F.himp_tenseP_mem h) }
@[simp, grind =] theorem mem_sInf {S : Set (NegativeTenseFilter A)} {a : A} :
    a ∈ sInf S ↔ ∀ F ∈ S, a ∈ F := by
  change a ∈ (sInf (toPFilter '' S) : Order.PFilter A) ↔ ∀ F ∈ S, a ∈ F
  rw [Order.PFilter.mem_sInf]
  exact ⟨fun h F hF ↦ F.mem_toPFilter_iff.mp (h _ ⟨F, hF, rfl⟩),
    fun h _ ⟨F, hF, hEq⟩ ↦ hEq ▸ F.mem_toPFilter_iff.mpr (h F hF)⟩

instance instCompleteLattice : CompleteLattice (NegativeTenseFilter A) where
  __ := completeLatticeOfInf (NegativeTenseFilter A) fun _ ↦
    ⟨fun F hF _ h ↦ (mem_sInf.mp h) F hF, fun _ h _ ha ↦ mem_sInf.mpr fun _ hF ↦ h hF ha⟩
  inf := (· ⊓ ·); inf_le_left _ _ _ h := (mem_inf.mp h).1
  inf_le_right _ _ _ h := (mem_inf.mp h).2; le_inf _ _ _ h₁ h₂ _ h := mem_inf.mpr ⟨h₁ h, h₂ h⟩
  top := ⊤; le_top _ _ _ := mem_top _; bot := ⊥; bot_le _ _ h := (mem_bot.mp h) ▸ top_mem _
end Basic
end NegativeTenseFilter

section EquivalentTNFilter
variable {A : Type*} [TenseHeytingAlgebra A]

/-- Equivalent characterizations of when an order filter `F : Order.PFilter A` is a negative
tense filter. -/
theorem tfae_negativeTenseFilter (F : Order.PFilter A) :
    List.TFAE
      [∀ x y : A, x ⇨ y ∈ F →
        tenseG y ⇨ tenseG x ∈ F ∧ tenseH y ⇨ tenseH x ∈ F ∧
        tenseF y ⇨ tenseF x ∈ F ∧ tenseP y ⇨ tenseP x ∈ F,
       ∀ x y : A, (x ⇨ y) ⊓ (y ⇨ x) ∈ F →
        (tenseG x ⇨ tenseG y) ⊓ (tenseG y ⇨ tenseG x) ∈ F ∧
        (tenseH x ⇨ tenseH y) ⊓ (tenseH y ⇨ tenseH x) ∈ F ∧
        (tenseF x ⇨ tenseF y) ⊓ (tenseF y ⇨ tenseF x) ∈ F ∧
        (tenseP x ⇨ tenseP y) ⊓ (tenseP y ⇨ tenseP x) ∈ F,
       (∀ x y : A, tenseG x ⇨ y ∈ F → tenseH y ⇨ x ∈ F) ∧
        (∀ x y : A, tenseH x ⇨ y ∈ F → tenseG y ⇨ x ∈ F) ∧
        (∀ x y : A, x ⇨ tenseP y ∈ F → y ⇨ tenseF x ∈ F) ∧
        (∀ x y : A, x ⇨ tenseF y ∈ F → y ⇨ tenseP x ∈ F)] := by
  tfae_have 1 → 2 := fun h₁ x y hxy ↦ by
    obtain ⟨hg₁, hh₁, hf₁, hp₁⟩ := h₁ x y (F.mem_of_le inf_le_left hxy)
    obtain ⟨hg₂, hh₂, hf₂, hp₂⟩ := h₁ y x (F.mem_of_le inf_le_right hxy)
    exact ⟨F.inf_mem hg₂ hg₁, F.inf_mem hh₂ hh₁, F.inf_mem hf₂ hf₁, F.inf_mem hp₂ hp₁⟩
  tfae_have 2 → 1 := fun h₂ x y hxy ↦ by
    have hsup : ((x ⊔ y) ⇨ y) ⊓ (y ⇨ (x ⊔ y)) ∈ F := by
      rw [sup_himp_distrib, himp_self, himp_eq_top_iff.mpr le_sup_right]
      exact F.inf_mem (F.inf_mem hxy F.top_mem) F.top_mem
    obtain ⟨hg, hh, hf, hp⟩ := h₂ (x ⊔ y) y hsup
    have anti_step : ∀ {u : A → A}, Antitone u →
        (u (x ⊔ y) ⇨ u y) ⊓ (u y ⇨ u (x ⊔ y)) ∈ F → u y ⇨ u x ∈ F := fun hu huF ↦
      F.mem_of_le (himp_le_himp_left (hu le_sup_left)) (F.mem_of_le inf_le_right huF)
    exact ⟨anti_step tenseG_anti hg, anti_step tenseH_anti hh,
      anti_step tenseF_anti hf, anti_step tenseP_anti hp⟩
  tfae_have 1 → 3 := fun h₁ ↦
    ⟨fun x y h ↦ F.mem_of_le (himp_le_himp_left (tenseH_tenseG_le x)) (h₁ _ _ h).2.1,
     fun x y h ↦ F.mem_of_le (himp_le_himp_left (tenseG_tenseH_le x)) (h₁ _ _ h).1,
     fun x y h ↦ F.mem_of_le (himp_le_himp_right (le_tenseF_tenseP y)) (h₁ _ _ h).2.2.1,
     fun x y h ↦ F.mem_of_le (himp_le_himp_right (le_tenseP_tenseF y)) (h₁ _ _ h).2.2.2⟩
  tfae_have 3 → 1 := fun ⟨ha, hb, hc, hd⟩ x y hxy ↦
    ⟨hb (tenseG x) y (F.mem_of_le (himp_le_himp_right (tenseH_tenseG_le x)) hxy),
     ha (tenseH x) y (F.mem_of_le (himp_le_himp_right (tenseG_tenseH_le x)) hxy),
     hc x (tenseF y) (F.mem_of_le (himp_le_himp_left (le_tenseP_tenseF y)) hxy),
     hd x (tenseP y) (F.mem_of_le (himp_le_himp_left (le_tenseF_tenseP y)) hxy)⟩
  tfae_finish

/-- Erratum witness: on `Bool` equipped with `extremeTenseHeytingAlgebra Bool`, `∅` satisfies
all implicational conditions (1)–(3) vacuously while failing `Order.IsPFilter`. -/
theorem exists_set_not_isPFilter_satisfying_tnfilter_conds :
    let _ : TenseHeytingAlgebra Bool := extremeTenseHeytingAlgebra Bool
    ∃ S : Set Bool, ¬ Order.IsPFilter S ∧
      (∀ x y : Bool, x ⇨ y ∈ S →
        tenseG y ⇨ tenseG x ∈ S ∧ tenseH y ⇨ tenseH x ∈ S ∧
        tenseF y ⇨ tenseF x ∈ S ∧ tenseP y ⇨ tenseP x ∈ S) ∧
      (∀ x y : Bool, (x ⇨ y) ⊓ (y ⇨ x) ∈ S →
        (tenseG x ⇨ tenseG y) ⊓ (tenseG y ⇨ tenseG x) ∈ S ∧
        (tenseH x ⇨ tenseH y) ⊓ (tenseH y ⇨ tenseH x) ∈ S ∧
        (tenseF x ⇨ tenseF y) ⊓ (tenseF y ⇨ tenseF x) ∈ S ∧
        (tenseP x ⇨ tenseP y) ⊓ (tenseP y ⇨ tenseP x) ∈ S) ∧
      ((∀ x y : Bool, tenseG x ⇨ y ∈ S → tenseH y ⇨ x ∈ S) ∧
        (∀ x y : Bool, tenseH x ⇨ y ∈ S → tenseG y ⇨ x ∈ S) ∧
        (∀ x y : Bool, x ⇨ tenseP y ∈ S → y ⇨ tenseF x ∈ S) ∧
        (∀ x y : Bool, x ⇨ tenseF y ∈ S → y ⇨ tenseP x ∈ S)) := by
  let _ : TenseHeytingAlgebra Bool := extremeTenseHeytingAlgebra Bool
  exact ⟨(∅ : Set Bool), fun hF ↦ let ⟨_, hx⟩ := hF.toPFilter.nonempty; hx,
    by simp, by simp, by simp⟩

/-- Every negative tense filter `F` induces a tense congruence `θ_F`. -/
def NegativeTenseFilter.toTenseCongruence (F : NegativeTenseFilter A) : TenseCongruence A :=
  have mk {u : A → A} (hu : ∀ {x y}, x ⇨ y ∈ F → u y ⇨ u x ∈ F) {x y : A}
      (h : (HeytingCongruence.ofPFilter F.toPFilter).toSetoid x y) :
      (HeytingCongruence.ofPFilter F.toPFilter).toSetoid (u x) (u y) := by
    rw [HeytingCongruence.toSetoid_rel, HeytingCongruence.ofPFilter_rel] at h ⊢
    exact ⟨hu h.2, hu h.1⟩
  { toHeytingCongruence := HeytingCongruence.ofPFilter F.toPFilter
    tenseG' := mk F.himp_tenseG_mem, tenseH' := mk F.himp_tenseH_mem,
    tenseF' := mk F.himp_tenseF_mem, tenseP' := mk F.himp_tenseP_mem }
@[simp, grind =] theorem NegativeTenseFilter.toTenseCongruence_rel {F : NegativeTenseFilter A}
    {x y : A} : F.toTenseCongruence x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F := by
  unfold NegativeTenseFilter.toTenseCongruence
  rw [← TenseCongruence.toHeytingCongruence_rel, HeytingCongruence.ofPFilter_rel,
    NegativeTenseFilter.mem_toPFilter_iff, NegativeTenseFilter.mem_toPFilter_iff]

/-- Every tense congruence `θ` induces a negative tense filter `[⊤]_θ = {a : A | θ a ⊤}`. -/
def TenseCongruence.toNegativeTenseFilter (θ : TenseCongruence A) : NegativeTenseFilter A :=
  let F : Order.PFilter A := θ.toHeytingCongruence.toPFilter
  have step1 {u v : A → A} (hv : ∀ {a b}, θ a b → θ (v a) (v b))
      (hle : ∀ x y, v ((u x ⇨ y) ⇨ y) ≤ x) (x y : A) (h : u x ⇨ y ∈ F) : v y ⇨ x ∈ F := by
    rw [HeytingCongruence.mem_toPFilter_iff, TenseCongruence.toHeytingCongruence_rel] at h ⊢
    have h₁ : θ ((u x ⇨ y) ⇨ y) (⊤ ⇨ y) := θ.himp_compat h (θ.refl y); rw [top_himp] at h₁
    have h₂ := θ.himp_compat (hv h₁) (θ.refl x); rw [himp_eq_top_iff.mpr (hle x y)] at h₂
    exact θ.symm h₂
  have step2 {u v : A → A} (hv : ∀ {a b}, θ a b → θ (v a) (v b))
      (hle : ∀ x y, y ≤ v (x ⊓ u y)) (x y : A) (h : x ⇨ u y ∈ F) : y ⇨ v x ∈ F := by
    rw [HeytingCongruence.mem_toPFilter_iff, TenseCongruence.toHeytingCongruence_rel] at h ⊢
    have h₁ : θ (x ⊓ (x ⇨ u y)) (x ⊓ ⊤) := θ.inf_compat (θ.refl x) h
    rw [inf_himp_self, inf_top_eq] at h₁
    have h₂ := θ.himp_compat (θ.refl y) (hv h₁); rw [himp_eq_top_iff.mpr (hle x y)] at h₂
    exact θ.symm h₂
  have hcond3 : (∀ x y : A, tenseG x ⇨ y ∈ F → tenseH y ⇨ x ∈ F) ∧
      (∀ x y : A, tenseH x ⇨ y ∈ F → tenseG y ⇨ x ∈ F) ∧
      (∀ x y : A, x ⇨ tenseP y ∈ F → y ⇨ tenseF x ∈ F) ∧
      (∀ x y : A, x ⇨ tenseF y ∈ F → y ⇨ tenseP x ∈ F) :=
    ⟨step1 θ.tenseH_compat tenseH_himp_himp_le, step1 θ.tenseG_compat tenseG_himp_himp_le,
     step2 θ.tenseF_compat le_tenseF_inf_tenseP, step2 θ.tenseP_compat le_tenseP_inf_tenseF⟩
  have hcond1 : ∀ x y : A, x ⇨ y ∈ F →
      tenseG y ⇨ tenseG x ∈ F ∧ tenseH y ⇨ tenseH x ∈ F ∧
      tenseF y ⇨ tenseF x ∈ F ∧ tenseP y ⇨ tenseP x ∈ F :=
    ((tfae_negativeTenseFilter F).out 3 1).mp hcond3
  { toPFilter := F, himp_tenseG' := fun {x y} h ↦ (hcond1 x y h).1,
    himp_tenseH' := fun {x y} h ↦ (hcond1 x y h).2.1,
    himp_tenseF' := fun {x y} h ↦ (hcond1 x y h).2.2.1,
    himp_tenseP' := fun {x y} h ↦ (hcond1 x y h).2.2.2 }
@[simp, grind =] theorem TenseCongruence.mem_toNegativeTenseFilter_iff {θ : TenseCongruence A}
    {a : A} : a ∈ θ.toNegativeTenseFilter ↔ θ a ⊤ := by
  unfold TenseCongruence.toNegativeTenseFilter; rw [← NegativeTenseFilter.mem_toPFilter_iff]
  exact HeytingCongruence.mem_toPFilter_iff.trans θ.toHeytingCongruence_rel
@[simp] theorem TenseCongruence.toNegativeTenseFilter_toTenseCongruence
    (F : NegativeTenseFilter A) : F.toTenseCongruence.toNegativeTenseFilter = F := by
  ext a; simp only [TenseCongruence.mem_toNegativeTenseFilter_iff,
    NegativeTenseFilter.toTenseCongruence_rel, himp_top, top_himp]
  exact ⟨fun h ↦ h.2, fun ha ↦ ⟨F.top_mem, ha⟩⟩
@[simp] theorem NegativeTenseFilter.toTenseCongruence_toNegativeTenseFilter
    (θ : TenseCongruence A) : θ.toNegativeTenseFilter.toTenseCongruence = θ := by
  apply TenseCongruence.toHeytingCongruence_injective
  have hEq : θ.toNegativeTenseFilter.toTenseCongruence.toHeytingCongruence =
      HeytingCongruence.ofPFilter θ.toHeytingCongruence.toPFilter := by
    ext x y; simp only [TenseCongruence.toHeytingCongruence_rel,
      NegativeTenseFilter.toTenseCongruence_rel, HeytingCongruence.ofPFilter_rel,
      TenseCongruence.mem_toNegativeTenseFilter_iff, HeytingCongruence.mem_toPFilter_iff]
  rw [hEq, HeytingCongruence.ofPFilter_toPFilter]
end EquivalentTNFilter

/-- Lattice isomorphism between `NegativeTenseFilter A` and `TenseCongruence A`. -/
def negativeTenseFilterEquivCongruence (A : Type*) [TenseHeytingAlgebra A] :
    NegativeTenseFilter A ≃o TenseCongruence A where
  toFun := NegativeTenseFilter.toTenseCongruence; invFun := TenseCongruence.toNegativeTenseFilter
  left_inv := TenseCongruence.toNegativeTenseFilter_toTenseCongruence
  right_inv := NegativeTenseFilter.toTenseCongruence_toNegativeTenseFilter
  map_rel_iff' {F G} := by
    dsimp only [Equiv.coe_fn_mk]; refine ⟨fun h a ha ↦ ?_, fun h x y hxy ↦ ?_⟩
    · have hrel : F.toTenseCongruence a ⊤ := by
        rw [NegativeTenseFilter.toTenseCongruence_rel, himp_top, top_himp]; exact ⟨F.top_mem, ha⟩
      have hrel' : G.toTenseCongruence a ⊤ := TenseCongruence.le_def.mp h hrel
      rw [NegativeTenseFilter.toTenseCongruence_rel, top_himp] at hrel'; exact hrel'.2
    · rw [NegativeTenseFilter.toTenseCongruence_rel] at hxy ⊢; exact ⟨h hxy.1, h hxy.2⟩
@[simp, grind =] theorem negativeTenseFilterEquivCongruence_apply {A : Type*}
    [TenseHeytingAlgebra A] (F : NegativeTenseFilter A) :
    negativeTenseFilterEquivCongruence A F = F.toTenseCongruence := by
  unfold negativeTenseFilterEquivCongruence; rfl
@[simp, grind =] theorem negativeTenseFilterEquivCongruence_symm_apply {A : Type*}
    [TenseHeytingAlgebra A] (θ : TenseCongruence A) :
    (negativeTenseFilterEquivCongruence A).symm θ = θ.toNegativeTenseFilter := by
  unfold negativeTenseFilterEquivCongruence; rfl

/-- Lattice isomorphism between `NegativeTenseFilter A` and `tenseHeytingLang.Congruence A`. -/
def negativeTenseFilterEquivLangCongruence (A : Type*) [TenseHeytingAlgebra A] :
    NegativeTenseFilter A ≃o
      @FirstOrder.Language.Congruence tenseHeytingLang A (tenseHeytingStructure A) :=
  (negativeTenseFilterEquivCongruence A).trans (tenseCongruenceEquivLang A)
@[simp, grind =] theorem negativeTenseFilterEquivLangCongruence_apply {A : Type*}
    [TenseHeytingAlgebra A] (F : NegativeTenseFilter A) :
    negativeTenseFilterEquivLangCongruence A F = F.toTenseCongruence.toLangCongruence := by
  unfold negativeTenseFilterEquivLangCongruence
  rw [OrderIso.trans_apply, negativeTenseFilterEquivCongruence_apply,
    tenseCongruenceEquivLang_apply]
@[simp, grind =] theorem negativeTenseFilterEquivLangCongruence_symm_apply {A : Type*}
    [TenseHeytingAlgebra A]
    (c : @FirstOrder.Language.Congruence tenseHeytingLang A (tenseHeytingStructure A)) :
    (negativeTenseFilterEquivLangCongruence A).symm c =
      (TenseCongruence.ofLangCongruence c).toNegativeTenseFilter := by
  unfold negativeTenseFilterEquivLangCongruence
  rw [OrderIso.symm_trans_apply, tenseCongruenceEquivLang_symm_apply,
    negativeTenseFilterEquivCongruence_symm_apply]

/-! ### Hasimoto `[u]` / `[N]` operators and negative tense filter generation -/

/-- Defining set `{u b ⇔ u c | a ≤ b ⇔ c}` for Hasimoto's partial operator `[u](a)`. -/
def hasimotoSet {A : Type*} [HeytingAlgebra A] (u : A → A) (a : A) : Set A :=
  {z : A | ∃ b c : A, a ≤ (b ⇨ c) ⊓ (c ⇨ b) ∧ z = (u b ⇨ u c) ⊓ (u c ⇨ u b)}
theorem hasimotoSet_def {A : Type*} [HeytingAlgebra A] (u : A → A) (a : A) :
    hasimotoSet u a =
      {z : A | ∃ b c : A, a ≤ (b ⇨ c) ⊓ (c ⇨ b) ∧ z = (u b ⇨ u c) ⊓ (u c ⇨ u b)} := by
  unfold hasimotoSet; rfl
@[simp, grind =] theorem mem_hasimotoSet_iff {A : Type*} [HeytingAlgebra A] {u : A → A}
    {a z : A} : z ∈ hasimotoSet u a ↔
      ∃ b c : A, a ≤ (b ⇨ c) ⊓ (c ⇨ b) ∧ z = (u b ⇨ u c) ⊓ (u c ⇨ u b) := Iff.rfl

/-- Simplified defining set `{u(a ⊓ b) ⇨ u b | b : A}` for `[u](a)` when `u` is antitone. -/
def hasimotoAntitoneSet {A : Type*} [HeytingAlgebra A] (u : A → A) (a : A) : Set A :=
  {z : A | ∃ b : A, z = u (a ⊓ b) ⇨ u b}
theorem hasimotoAntitoneSet_def {A : Type*} [HeytingAlgebra A] (u : A → A) (a : A) :
    hasimotoAntitoneSet u a = {z : A | ∃ b : A, z = u (a ⊓ b) ⇨ u b} := by
  unfold hasimotoAntitoneSet; rfl
@[simp, grind =] theorem mem_hasimotoAntitoneSet_iff {A : Type*} [HeytingAlgebra A] {u : A → A}
    {a z : A} : z ∈ hasimotoAntitoneSet u a ↔ ∃ b : A, z = u (a ⊓ b) ⇨ u b := Iff.rfl

section HasimotoHeyting
variable {A : Type*} [HeytingAlgebra A]

/-- For an antitone operator `u` on a Heyting algebra `A`, `hasimotoSet u a` and
`hasimotoAntitoneSet u a` have identical lower bounds. -/
theorem lowerBounds_hasimotoSet_eq {u : A → A} (hu : Antitone u) (a : A) :
    lowerBounds (hasimotoSet u a) = lowerBounds (hasimotoAntitoneSet u a) := by
  ext w; constructor
  · rintro hw _ ⟨b, rfl⟩
    have hab : a ≤ (b ⇨ (a ⊓ b)) ⊓ ((a ⊓ b) ⇨ b) := le_inf
      (le_himp_iff.mpr le_rfl) (le_of_le_of_eq le_top (himp_eq_top_iff.mpr inf_le_right).symm)
    have heq : (u b ⇨ u (a ⊓ b)) ⊓ (u (a ⊓ b) ⇨ u b) = u (a ⊓ b) ⇨ u b := by
      rw [himp_eq_top_iff.mpr (hu inf_le_right), top_inf_eq]
    exact heq ▸ hw ⟨b, a ⊓ b, hab, rfl⟩
  · rintro hw _ ⟨b, c, hab, rfl⟩
    have habEq : a ⊓ b = a ⊓ c := le_antisymm
      (le_inf inf_le_left ((inf_le_inf_right b (hab.trans inf_le_left)).trans himp_inf_le))
      (le_inf inf_le_left ((inf_le_inf_right c (hab.trans inf_le_right)).trans himp_inf_le))
    have hwb : w ≤ u (a ⊓ b) ⇨ u b := hw ⟨b, rfl⟩
    have hwc : w ≤ u (a ⊓ c) ⇨ u c := hw ⟨c, rfl⟩
    rw [← habEq] at hwc; rw [habEq] at hwb
    exact le_inf
      (le_himp_iff.mpr ((inf_le_inf_left w (hu (inf_le_right : a ⊓ b ≤ b))).trans
        (le_himp_iff.mp hwc)))
      (le_himp_iff.mpr ((inf_le_inf_left w (hu (inf_le_right : a ⊓ c ≤ c))).trans
        (le_himp_iff.mp hwb)))

/-- For an antitone operator `u`, `x` is a greatest lower bound of `hasimotoSet u a` iff `x` is
a greatest lower bound of `hasimotoAntitoneSet u a`. -/
theorem isGLB_hasimotoSet_iff {u : A → A} (hu : Antitone u) (a x : A) :
    IsGLB (hasimotoSet u a) x ↔ IsGLB (hasimotoAntitoneSet u a) x := by
  simp only [IsGLB, IsGreatest, lowerBounds_hasimotoSet_eq hu a]

/-- Over a frame, `sInf (hasimotoSet u a) = sInf (hasimotoAntitoneSet u a)` for antitone `u`. -/
theorem sInf_hasimotoSet_eq {B : Type*} [Order.Frame B] {u : B → B} (hu : Antitone u) (a : B) :
    sInf (hasimotoSet u a) = sInf (hasimotoAntitoneSet u a) :=
  ((isGLB_sInf (hasimotoAntitoneSet u a)).unique
    ((isGLB_hasimotoSet_iff hu a _).mp (isGLB_sInf (hasimotoSet u a)))).symm

/-- Normality at `⊤`: for any `u : A → A`, `⊤` is the GLB of `hasimotoSet u ⊤`. -/
theorem isGLB_hasimotoSet_top (u : A → A) : IsGLB (hasimotoSet u (⊤ : A)) ⊤ := by
  refine ⟨?_, fun _ _ ↦ le_top⟩; rintro _ ⟨b, c, hbc, rfl⟩
  have hEq : b = c := le_antisymm (himp_eq_top_iff.mp (top_le_iff.mp (hbc.trans inf_le_left)))
    (himp_eq_top_iff.mp (top_le_iff.mp (hbc.trans inf_le_right)))
  subst hEq; simp

/-- Normality for binary meets: if `[u](a) = x` and `[u](b) = y` exist as greatest lower bounds,
then `[u](a ⊓ b) = x ⊓ y`. -/
theorem isGLB_hasimotoSet_inf {u : A → A} {a b x y : A}
    (hx : IsGLB (hasimotoSet u a) x) (hy : IsGLB (hasimotoSet u b) y) :
    IsGLB (hasimotoSet u (a ⊓ b)) (x ⊓ y) := by
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨b', c', hab, rfl⟩
    let d : A := (a ⇨ b') ⊓ (b ⇨ c')
    have had : a ≤ (b' ⇨ d) ⊓ (d ⇨ b') := le_inf
      (by rw [himp_inf_distrib]
          exact le_inf (le_of_le_of_eq le_top (himp_eq_top_iff.mpr le_himp).symm)
            (le_himp_iff.mpr (le_himp_iff.mpr
              (by simpa [inf_assoc, inf_comm, inf_left_comm] using
                le_himp_iff.mp (hab.trans inf_le_left)))))
      (le_himp_iff.mpr ((inf_le_inf_left a inf_le_left).trans
        (by rw [inf_comm]; exact himp_inf_le)))
    have hbd : b ≤ (d ⇨ c') ⊓ (c' ⇨ d) := le_inf
      (le_himp_iff.mpr ((inf_le_inf_left b inf_le_right).trans
        (by rw [inf_comm]; exact himp_inf_le)))
      (by rw [himp_inf_distrib]
          exact le_inf (le_himp_iff.mpr (le_himp_iff.mpr
            (by simpa [inf_assoc, inf_comm, inf_left_comm] using
              le_himp_iff.mp (hab.trans inf_le_right))))
            (le_of_le_of_eq le_top (himp_eq_top_iff.mpr le_himp).symm))
    have hxd := hx.1 ⟨b', d, had, rfl⟩; have hyd := hy.1 ⟨d, c', hbd, rfl⟩
    have step {a b p q r : A} (hpq : a ≤ p ⇨ q) (hqr : b ≤ q ⇨ r) : a ⊓ b ≤ p ⇨ r :=
      le_himp_iff.mpr <| calc
        (a ⊓ b) ⊓ p ≤ ((p ⇨ q) ⊓ (q ⇨ r)) ⊓ p := inf_le_inf_right p (inf_le_inf hpq hqr)
        _ = (p ⊓ (p ⇨ q)) ⊓ (q ⇨ r) := by ac_rfl
        _ ≤ q ⊓ (q ⇨ r) := inf_le_inf_right (q ⇨ r) ((inf_comm p (p ⇨ q)).le.trans himp_inf_le)
        _ ≤ r := (inf_comm q (q ⇨ r)).le.trans himp_inf_le
    exact le_inf (step (hxd.trans inf_le_left) (hyd.trans inf_le_left))
      ((inf_comm (a := x) (b := y)).le.trans
        (step (hyd.trans inf_le_right) (hxd.trans inf_le_right)))
  · have hmono : ∀ {s t : A}, s ≤ t → hasimotoSet u t ⊆ hasimotoSet u s := by
      rintro s t hst _ ⟨b', c', ht, rfl⟩; exact ⟨b', c', hst.trans ht, rfl⟩
    exact le_inf (hx.2 fun _ hz ↦ hw (hmono inf_le_left hz))
      (hy.2 fun _ hz ↦ hw (hmono inf_le_right hz))
end HasimotoHeyting

section HasimotoCounterexample
/-- Auxiliary antitone map on `BooleanAlgebra.FiniteCofiniteNat` witnessing nonexistence of
Hasimoto's `[u](a)`. -/
private noncomputable def finCofinAntitoneMap (X : BooleanAlgebra.FiniteCofiniteNat) :
    BooleanAlgebra.FiniteCofiniteNat := by
  classical
  exact if hX : (X : Set ℕ).Finite then
    if (0 : ℕ) ∈ (X : Set ℕ) then
      BooleanAlgebra.FiniteCofiniteNat.mk {m : ℕ | ∀ n ∈ (X : Set ℕ), 2 * n + 1 ≠ m}
        (Or.inr <| (hX.image (fun n : ℕ ↦ 2 * n + 1)).subset fun m hm ↦ by
          rw [Set.mem_compl_iff] at hm; change ¬ ∀ n ∈ (X : Set ℕ), 2 * n + 1 ≠ m at hm
          push Not at hm; obtain ⟨n, hn, rfl⟩ := hm; exact ⟨n, hn, rfl⟩)
    else ⊤
  else ⊥
private lemma finCofinAntitoneMap_finite_mem {X : BooleanAlgebra.FiniteCofiniteNat}
    (hX : (X : Set ℕ).Finite) (h0 : (0 : ℕ) ∈ (X : Set ℕ)) :
    (finCofinAntitoneMap X : Set ℕ) = {m : ℕ | ∀ n ∈ (X : Set ℕ), 2 * n + 1 ≠ m} := by
  classical simp [finCofinAntitoneMap, hX, h0, BooleanAlgebra.FiniteCofiniteNat.coe_mk]
private lemma finCofinAntitoneMap_finite_notMem {X : BooleanAlgebra.FiniteCofiniteNat}
    (hX : (X : Set ℕ).Finite) (h0 : (0 : ℕ) ∉ (X : Set ℕ)) : finCofinAntitoneMap X = ⊤ := by
  classical simp [finCofinAntitoneMap, hX, h0]
private lemma finCofinAntitoneMap_infinite {X : BooleanAlgebra.FiniteCofiniteNat}
    (hX : ¬ (X : Set ℕ).Finite) : finCofinAntitoneMap X = ⊥ := by
  classical simp [finCofinAntitoneMap, hX]
private lemma finCofinAntitoneMap_anti : Antitone finCofinAntitoneMap := by
  intro X Y hXY
  have hsub : (X : Set ℕ) ⊆ (Y : Set ℕ) := BooleanAlgebra.FiniteCofiniteNat.coe_le_coe.mp hXY
  by_cases hY : (Y : Set ℕ).Finite
  · have hX : (X : Set ℕ).Finite := hY.subset hsub
    by_cases h0X : (0 : ℕ) ∈ (X : Set ℕ)
    · rw [BooleanAlgebra.FiniteCofiniteNat.coe_le_coe,
        finCofinAntitoneMap_finite_mem hY (hsub h0X), finCofinAntitoneMap_finite_mem hX h0X]
      exact fun m hm n hnX ↦ hm n (hsub hnX)
    · rw [finCofinAntitoneMap_finite_notMem hX h0X]; exact le_top
  · rw [finCofinAntitoneMap_infinite hY]; exact bot_le

/-- Erratum counterexample: on `BooleanAlgebra.FiniteCofiniteNat`, there exist an antitone map
`u` and an element `a` for which Hasimoto's `[u](a)` fails to exist. -/
theorem not_exists_hasimoto_glb_finCofin :
    ∃ (u : BooleanAlgebra.FiniteCofiniteNat → BooleanAlgebra.FiniteCofiniteNat)
      (a : BooleanAlgebra.FiniteCofiniteNat),
      Antitone u ∧ ¬ ∃ x : BooleanAlgebra.FiniteCofiniteNat, IsGLB (hasimotoSet u a) x := by
  open BooleanAlgebra.FiniteCofiniteNat in
  let s0 := singleton 0; let a := s0ᶜ
  refine ⟨finCofinAntitoneMap, a, finCofinAntitoneMap_anti, ?_⟩
  rintro ⟨x, hx⟩; replace hx := (isGLB_hasimotoSet_iff finCofinAntitoneMap_anti a x).mp hx
  have hx_not_odd : ∀ n : ℕ, 2 * n + 1 ∉ (x : Set ℕ) := fun n hn ↦ by
    let b := s0 ⊔ singleton n; have hmem := coe_le_coe.mp (hx.1 ⟨b, rfl⟩) hn
    have hb_fin : (b : Set ℕ).Finite := by simp [b, s0, coe_sup, coe_singleton]
    have hab_fin : ((a ⊓ b : BooleanAlgebra.FiniteCofiniteNat) : Set ℕ).Finite :=
      hb_fin.subset (coe_le_coe.mp inf_le_right)
    have h0_ab : (0 : ℕ) ∉ ((a ⊓ b : BooleanAlgebra.FiniteCofiniteNat) : Set ℕ) := by
      simp [a, s0, coe_inf, coe_compl, coe_singleton]
    have h0_b : (0 : ℕ) ∈ (b : Set ℕ) := by simp [b, s0, coe_sup, coe_singleton]
    rw [finCofinAntitoneMap_finite_notMem hab_fin h0_ab, top_himp,
      finCofinAntitoneMap_finite_mem hb_fin h0_b] at hmem
    exact hmem n (by simp [b, coe_sup, coe_singleton]) rfl
  have hx_fin : (x : Set ℕ).Finite := x.finite_or_compl_finite.resolve_right <|
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n + 1)
      (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega) hx_not_odd
  obtain ⟨m, ⟨k, hk_eq⟩, hkx⟩ :=
    ((Set.infinite_range_of_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega) :
      (Set.range fun k : ℕ ↦ 2 * k).Infinite).sdiff hx_fin).nonempty
  dsimp only at hk_eq; subst hk_eq; let sk := singleton (2 * k)
  have hlb : x ⊔ sk ∈ lowerBounds (hasimotoAntitoneSet finCofinAntitoneMap a) := by
    rintro _ ⟨b, rfl⟩; refine sup_le (hx.1 ⟨b, rfl⟩) ?_
    by_cases hb : (b : Set ℕ).Finite
    · by_cases h0b : (0 : ℕ) ∈ (b : Set ℕ)
      · refine le_trans ?_ (le_himp : finCofinAntitoneMap b ≤ _)
        rw [coe_le_coe, finCofinAntitoneMap_finite_mem hb h0b]
        intro z hz n _ hodd; have hzEq : z = 2 * k := by simpa [sk] using hz
        omega
      · have hab_eq : a ⊓ b = b := inf_eq_right.mpr <| coe_le_coe.mpr fun z hzb ↦ by
          simp only [a, s0, coe_compl, coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff]
          rintro rfl; exact h0b hzb
        rw [hab_eq, himp_self]; exact le_top
    · have hab_inf : ¬ ((a ⊓ b : BooleanAlgebra.FiniteCofiniteNat) : Set ℕ).Finite := by
        intro hfin
        have hcov : (Set.univ : Set ℕ) = ((a ⊓ b : BooleanAlgebra.FiniteCofiniteNat) : Set ℕ) ∪
            ((a : Set ℕ)ᶜ ∪ (b : Set ℕ)ᶜ) := by
          rw [coe_inf, ← Set.compl_inter, Set.union_compl_self]
        have hac_fin : (a : Set ℕ)ᶜ.Finite := by simp [a, s0, coe_compl, coe_singleton]
        exact Set.infinite_univ (hcov ▸ hfin.union
          (hac_fin.union (b.finite_or_compl_finite.resolve_left hb)))
      rw [finCofinAntitoneMap_infinite hab_inf, bot_himp]; exact le_top
  exact hkx (coe_le_coe.mp (le_sup_right.trans (hx.2 hlb)) (by simp [sk]))
end HasimotoCounterexample

section HasimotoTense
variable {A : Type*} [TenseHeytingAlgebra A]

private lemma isGLB_hasimotoSet_of_inf_top {u : A → A} (hu : Antitone u) (htop : u ⊤ = ⊥)
    (hinf : ∀ x y : A, u (x ⊓ y) = u x ⊔ u y) (a : A) : IsGLB (hasimotoSet u a) (u a)ᶜ := by
  rw [isGLB_hasimotoSet_iff hu]; refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨b, rfl⟩; refine le_himp_iff.mpr ?_
    rw [inf_comm, hinf, inf_sup_right]
    exact sup_le (inf_compl_eq_bot.le.trans bot_le) inf_le_left
  · have hw1 : w ≤ u (a ⊓ ⊤) ⇨ u ⊤ := hw ⟨⊤, rfl⟩; rwa [inf_top_eq, htop, himp_bot] at hw1

/-- In any tense H-algebra `A`, Hasimoto's `[g](a)` exists and equals `(tenseG a)ᶜ`. -/
theorem isGLB_hasimotoSet_tenseG (a : A) : IsGLB (hasimotoSet (tenseG : A → A) a) (tenseG a)ᶜ :=
  isGLB_hasimotoSet_of_inf_top tenseG_anti tenseG_top tenseG_inf a

/-- In any tense H-algebra `A`, Hasimoto's `[h](a)` exists and equals `(tenseH a)ᶜ`. -/
theorem isGLB_hasimotoSet_tenseH (a : A) : IsGLB (hasimotoSet (tenseH : A → A) a) (tenseH a)ᶜ :=
  isGLB_hasimotoSet_of_inf_top tenseH_anti tenseH_top tenseH_inf a

/-- Over a tense H-algebra equipped with a compatible infimum operation,
`sInf (hasimotoSet tenseG a) = (tenseG a)ᶜ`. -/
theorem sInf_hasimotoSet_tenseG {B : Type*} [TenseHeytingAlgebra B] [InfSet B]
    (hsInf : ∀ S : Set B, IsGLB S (sInf S)) (a : B) :
    sInf (hasimotoSet (tenseG : B → B) a) = (tenseG a)ᶜ :=
  (hsInf _).unique (isGLB_hasimotoSet_tenseG a)

/-- Over a tense H-algebra equipped with a compatible infimum operation,
`sInf (hasimotoSet tenseH a) = (tenseH a)ᶜ`. -/
theorem sInf_hasimotoSet_tenseH {B : Type*} [TenseHeytingAlgebra B] [InfSet B]
    (hsInf : ∀ S : Set B, IsGLB S (sInf S)) (a : B) :
    sInf (hasimotoSet (tenseH : B → B) a) = (tenseH a)ᶜ :=
  (hsInf _).unique (isGLB_hasimotoSet_tenseH a)

/-- Hasimoto's operator `[N](a) = (tenseG a)ᶜ ⊓ (tenseH a)ᶜ` on a tense H-algebra. -/
def hasimotoN (a : A) : A := (tenseG a)ᶜ ⊓ (tenseH a)ᶜ
theorem hasimotoN_def (a : A) : hasimotoN a = (tenseG a)ᶜ ⊓ (tenseH a)ᶜ := by
  unfold hasimotoN; rfl
@[simp, grind =] theorem hasimotoN_apply (a : A) : hasimotoN a = (tenseG a)ᶜ ⊓ (tenseH a)ᶜ := by
  unfold hasimotoN; rfl

/-- Union of the four Hasimoto sets for `g, h, f, p` at `a`. -/
def hasimotoNSet (a : A) : Set A :=
  hasimotoSet (tenseG : A → A) a ∪ hasimotoSet (tenseH : A → A) a ∪
    hasimotoSet (tenseF : A → A) a ∪ hasimotoSet (tenseP : A → A) a
theorem hasimotoNSet_def (a : A) :
    hasimotoNSet a = hasimotoSet (tenseG : A → A) a ∪ hasimotoSet (tenseH : A → A) a ∪
      hasimotoSet (tenseF : A → A) a ∪ hasimotoSet (tenseP : A → A) a := by
  unfold hasimotoNSet; rfl

private lemma compl_mem_lowerBounds_of_inf_le {u v : A → A} (hu : Antitone u)
    (hinf : ∀ x y : A, u (x ⊓ y) ≤ u x ⊔ v y) (a : A) :
    (v a)ᶜ ∈ lowerBounds (hasimotoSet u a) := by
  rw [lowerBounds_hasimotoSet_eq hu]; rintro _ ⟨b, rfl⟩; refine le_himp_iff.mpr ?_
  calc (v a)ᶜ ⊓ u (a ⊓ b)
      ≤ (v a)ᶜ ⊓ (u b ⊔ v a) := by rw [inf_comm a b]; exact inf_le_inf_left _ (hinf b a)
    _ = ((v a)ᶜ ⊓ u b) ⊔ ((v a)ᶜ ⊓ v a) := inf_sup_left _ _ _
    _ ≤ u b ⊔ ⊥ := sup_le (inf_le_right.trans le_sup_left)
        (compl_inf_eq_bot.le.trans le_sup_right)
    _ = u b := sup_bot_eq _

/-- In any tense H-algebra `A`, `hasimotoN a = (tenseG a)ᶜ ⊓ (tenseH a)ᶜ` is the greatest lower
bound of `hasimotoNSet a` unconditionally. -/
theorem isGLB_hasimotoNSet (a : A) : IsGLB (hasimotoNSet a) (hasimotoN a) := by
  rw [hasimotoNSet_def, hasimotoN_def]; refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro z (((hz | hz) | hz) | hz)
    · exact inf_le_left.trans ((isGLB_hasimotoSet_tenseG a).1 hz)
    · exact inf_le_right.trans ((isGLB_hasimotoSet_tenseH a).1 hz)
    · exact inf_le_left.trans
        (compl_mem_lowerBounds_of_inf_le tenseF_anti tenseF_inf_le_tenseF_sup_tenseG a hz)
    · exact inf_le_right.trans
        (compl_mem_lowerBounds_of_inf_le tenseP_anti tenseP_inf_le_tenseP_sup_tenseH a hz)
  · exact le_inf ((isGLB_hasimotoSet_tenseG a).2 fun z hz ↦ hw (Or.inl (Or.inl (Or.inl hz))))
      ((isGLB_hasimotoSet_tenseH a).2 fun z hz ↦ hw (Or.inl (Or.inl (Or.inr hz))))

/-- Whenever `[f](a) = lf` and `[p](a) = lp` exist as greatest lower bounds, the four-fold meet
`[f](a) ⊓ [g](a) ⊓ [h](a) ⊓ [p](a)` equals `hasimotoN a`. -/
theorem inf_hasimoto_glb_eq_hasimotoN {a lf lp : A}
    (hf : IsGLB (hasimotoSet (tenseF : A → A) a) lf)
    (hp : IsGLB (hasimotoSet (tenseP : A → A) a) lp) :
    lf ⊓ (tenseG a)ᶜ ⊓ (tenseH a)ᶜ ⊓ lp = hasimotoN a := by
  have hgf := hf.2 (compl_mem_lowerBounds_of_inf_le tenseF_anti tenseF_inf_le_tenseF_sup_tenseG a)
  have hhp := hp.2 (compl_mem_lowerBounds_of_inf_le tenseP_anti tenseP_inf_le_tenseP_sup_tenseH a)
  rw [hasimotoN_def]
  exact le_antisymm
    (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right)) (inf_le_left.trans inf_le_right))
    (le_inf (le_inf (le_inf (inf_le_left.trans hgf) inf_le_left) inf_le_right)
      (inf_le_right.trans hhp))

/-- `hasimotoN` preserves `⊤`. -/
theorem hasimotoN_top : hasimotoN (⊤ : A) = ⊤ := by simp
/-- `hasimotoN` preserves binary meets. -/
theorem hasimotoN_inf (a b : A) : hasimotoN (a ⊓ b) = hasimotoN a ⊓ hasimotoN b := by
  simp only [hasimotoN_def, tenseG_inf, tenseH_inf, compl_sup]; ac_rfl
/-- `hasimotoN` is monotone. -/
theorem hasimotoN_mono : Monotone (hasimotoN : A → A) := fun a b hab ↦ by
  have h := hasimotoN_inf a b; rw [inf_eq_left.mpr hab] at h; exact h ▸ inf_le_right

/-- For any order filter `F : Order.PFilter A`, `F` is closed under `hasimotoN` (`[N]`-filter)
if and only if `F` satisfies the negative tense filter condition. -/
theorem forall_hasimotoN_mem_iff_negativeTenseFilter (F : Order.PFilter A) :
    (∀ a ∈ F, hasimotoN a ∈ F) ↔
      ∀ x y : A, x ⇨ y ∈ F →
        tenseG y ⇨ tenseG x ∈ F ∧ tenseH y ⇨ tenseH x ∈ F ∧
        tenseF y ⇨ tenseF x ∈ F ∧ tenseP y ⇨ tenseP x ∈ F := by
  refine ⟨fun hN ↦ ?_, fun htn a ha ↦ ?_⟩
  · refine ((tfae_negativeTenseFilter F).out 2 1).mp fun x y hxy ↦ ?_
    have hmem : hasimotoN ((x ⇨ y) ⊓ (y ⇨ x)) ∈ F := hN _ hxy
    have hNle : ∀ u ∈ ({tenseG, tenseH, tenseF, tenseP} : Set (A → A)),
        hasimotoN ((x ⇨ y) ⊓ (y ⇨ x)) ≤ (u x ⇨ u y) ⊓ (u y ⇨ u x) := by
      intro u hu; apply (isGLB_hasimotoNSet ((x ⇨ y) ⊓ (y ⇨ x))).1; rw [hasimotoNSet_def]
      rcases hu with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl ⟨x, y, le_rfl, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨x, y, le_rfl, rfl⟩))
      · exact Or.inl (Or.inr ⟨x, y, le_rfl, rfl⟩)
      · exact Or.inr ⟨x, y, le_rfl, rfl⟩
    exact ⟨F.mem_of_le (hNle tenseG (by simp)) hmem, F.mem_of_le (hNle tenseH (by simp)) hmem,
      F.mem_of_le (hNle tenseF (by simp)) hmem, F.mem_of_le (hNle tenseP (by simp)) hmem⟩
  · obtain ⟨hg, hh, -, -⟩ := htn ⊤ a (by rwa [top_himp])
    rw [tenseG_top, himp_bot] at hg; rw [tenseH_top, himp_bot] at hh
    rw [hasimotoN_def]; exact F.inf_mem hg hh

/-- Iterated Hasimoto operator `[N]^n` on a tense H-algebra. -/
def iterN : ℕ → A → A
  | 0, a => a | n + 1, a => hasimotoN (iterN n a)
@[simp, grind =] theorem iterN_zero (a : A) : iterN 0 a = a := by unfold iterN; rfl
@[simp, grind =] theorem iterN_succ (n : ℕ) (a : A) :
    iterN (n + 1) a = hasimotoN (iterN n a) := by rw [iterN]

/-- Cumulative meet `[N]^{(k)}(a) = [N]^0(a) ⊓ ⋯ ⊓ [N]^k(a)`. -/
def iterNMeet : ℕ → A → A
  | 0, a => a | k + 1, a => iterNMeet k a ⊓ iterN (k + 1) a
@[simp, grind =] theorem iterNMeet_zero (a : A) : iterNMeet 0 a = a := by unfold iterNMeet; rfl
@[simp, grind =] theorem iterNMeet_succ (k : ℕ) (a : A) :
    iterNMeet (k + 1) a = iterNMeet k a ⊓ iterN (k + 1) a := by rw [iterNMeet]
@[simp] theorem iterN_top (n : ℕ) : iterN n (⊤ : A) = ⊤ := by
  induction n with | zero => simp | succ n ih => simp [ih]
theorem iterN_inf (n : ℕ) (a b : A) : iterN n (a ⊓ b) = iterN n a ⊓ iterN n b := by
  induction n with | zero => simp | succ n ih => rw [iterN_succ, ih, hasimotoN_inf]; rfl
theorem iterN_mono (n : ℕ) : Monotone (iterN n : A → A) := fun a b hab ↦ by
  have h := iterN_inf n a b; rw [inf_eq_left.mpr hab] at h; exact h ▸ inf_le_right
@[simp] theorem iterNMeet_top (k : ℕ) : iterNMeet k (⊤ : A) = ⊤ := by
  induction k with | zero => simp | succ k ih => simp [ih]
theorem iterNMeet_inf (k : ℕ) (a b : A) :
    iterNMeet k (a ⊓ b) = iterNMeet k a ⊓ iterNMeet k b := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterNMeet_succ, iterNMeet_succ, iterNMeet_succ, ih, iterN_inf]; ac_rfl
theorem iterNMeet_mono (k : ℕ) : Monotone (iterNMeet k : A → A) := fun a b hab ↦ by
  have h := iterNMeet_inf k a b; rw [inf_eq_left.mpr hab] at h; exact h ▸ inf_le_right
theorem iterNMeet_antitone_nat (a : A) : Antitone (fun k : ℕ ↦ iterNMeet k a) :=
  antitone_nat_of_succ_le fun k ↦ by rw [iterNMeet_succ]; exact inf_le_left
theorem iterNMeet_le_iterN {k n : ℕ} (h : n ≤ k) (a : A) : iterNMeet k a ≤ iterN n a := by
  induction k with
  | zero => obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h; simp
  | succ k ih =>
    rcases Nat.of_le_succ h with hnk | rfl
    · exact (by rw [iterNMeet_succ]; exact inf_le_left :
        iterNMeet (k + 1) a ≤ iterNMeet k a).trans (ih hnk)
    · rw [iterNMeet_succ]; exact inf_le_right
theorem iterNMeet_le_self (k : ℕ) (a : A) : iterNMeet k a ≤ a := by
  simpa using iterNMeet_le_iterN (Nat.zero_le k) a
theorem hasimotoN_iterNMeet_ge (k : ℕ) (a : A) :
    iterNMeet (k + 1) a ≤ hasimotoN (iterNMeet k a) := by
  induction k with
  | zero => simp [iterNMeet_succ, iterN_succ]
  | succ k ih =>
    have h₁ : hasimotoN (iterNMeet (k + 1) a) = hasimotoN (iterNMeet k a) ⊓ iterN (k + 2) a := by
      rw [iterNMeet_succ, hasimotoN_inf, ← iterN_succ]
    rw [h₁, iterNMeet_succ]; exact inf_le_inf_right _ ih

private lemma iterN_mem_of_mem (F : NegativeTenseFilter A) {a : A} (ha : a ∈ F) :
    ∀ n : ℕ, iterN n a ∈ F
  | 0 => by simpa using ha
  | n + 1 => by
    rw [iterN_succ]
    exact (forall_hasimotoN_mem_iff_negativeTenseFilter F.toPFilter).mpr
      (fun _ _ hxy ↦ ⟨F.himp_tenseG_mem hxy, F.himp_tenseH_mem hxy,
        F.himp_tenseF_mem hxy, F.himp_tenseP_mem hxy⟩) _ (iterN_mem_of_mem F ha n)
private lemma iterNMeet_mem_of_mem (F : NegativeTenseFilter A) {a : A} (ha : a ∈ F) :
    ∀ k : ℕ, iterNMeet k a ∈ F
  | 0 => by simpa using ha
  | k + 1 => by
    rw [iterNMeet_succ]
    exact F.inf_mem (iterNMeet_mem_of_mem F ha k) (iterN_mem_of_mem F ha (k + 1))

/-- Negative tense filter `[X)_N` generated by a subset `X ⊆ A`. -/
def ntFilterGen (X : Set A) : NegativeTenseFilter A :=
  sInf {F : NegativeTenseFilter A | X ⊆ (F : Set A)}
theorem ntFilterGen_def (X : Set A) :
    ntFilterGen X = sInf {F : NegativeTenseFilter A | X ⊆ (F : Set A)} := by
  unfold ntFilterGen; rfl
theorem subset_ntFilterGen (X : Set A) : X ⊆ (ntFilterGen X : Set A) := fun _ hx ↦ by
  rw [SetLike.mem_coe, ntFilterGen_def, NegativeTenseFilter.mem_sInf]; exact fun _ hF ↦ hF hx
theorem ntFilterGen_le_iff {X : Set A} {F : NegativeTenseFilter A} :
    ntFilterGen X ≤ F ↔ X ⊆ (F : Set A) :=
  ⟨fun h ↦ (subset_ntFilterGen X).trans h, fun h ↦ by rw [ntFilterGen_def]; exact sInf_le h⟩

/-- Explicit characterization of the generated negative tense filter `[X)_N`: an element `y`
belongs to `ntFilterGen X` iff `iterNMeet k (s.inf id) ≤ y` for some finite subset `s ⊆ X` and
some `k : ℕ`. -/
theorem mem_ntFilterGen_iff {X : Set A} {y : A} :
    y ∈ ntFilterGen X ↔
      ∃ s : Finset A, (↑s : Set A) ⊆ X ∧ ∃ k : ℕ, iterNMeet k (s.inf id) ≤ y := by
  classical
  let S : Set A :=
    {z : A | ∃ s : Finset A, (↑s : Set A) ⊆ X ∧ ∃ k : ℕ, iterNMeet k (s.inf id) ≤ z}
  have hPFilter : Order.IsPFilter S :=
    Order.IsPFilter.of_def ⟨⊤, ∅, by simp, 0, by simp⟩
      (fun z₁ ⟨s₁, hs₁, k₁, hk₁⟩ z₂ ⟨s₂, hs₂, k₂, hk₂⟩ ↦
        ⟨z₁ ⊓ z₂, ⟨s₁ ∪ s₂, Finset.coe_union s₁ s₂ ▸ Set.union_subset hs₁ hs₂, max k₁ k₂, by
          rw [Finset.inf_union, iterNMeet_inf]
          exact inf_le_inf ((iterNMeet_antitone_nat _ (le_max_left k₁ k₂)).trans hk₁)
            ((iterNMeet_antitone_nat _ (le_max_right k₁ k₂)).trans hk₂)⟩,
          inf_le_left, inf_le_right⟩)
      (fun hzw ⟨s, hs, k, hk⟩ ↦ ⟨s, hs, k, hk.trans hzw⟩)
  have htn := (forall_hasimotoN_mem_iff_negativeTenseFilter hPFilter.toPFilter).mp
    fun _ ⟨s, hs, k, hk⟩ ↦
      ⟨s, hs, k + 1, (hasimotoN_iterNMeet_ge k (s.inf id)).trans (hasimotoN_mono hk)⟩
  let G :=
    NegativeTenseFilter.ofIsNegativeTenseFilter (isNegativeTenseFilter_iff.mpr ⟨hPFilter, htn⟩)
  have hXG : X ⊆ (G : Set A) := fun x hx ↦
    ⟨{x}, Finset.singleton_subset_set_iff.mpr hx, 0, by simp⟩
  refine ⟨fun hy ↦ ntFilterGen_le_iff.mpr hXG hy, fun ⟨s, hs, k, hk⟩ ↦ ?_⟩
  have hsinf : ∀ t : Finset A, (↑t : Set A) ⊆ X → t.inf id ∈ ntFilterGen X := by
    intro t ht; induction t using Finset.induction_on with
    | empty => simp [(ntFilterGen X).top_mem]
    | @insert x t _ ih =>
      rw [Finset.inf_insert]; exact (ntFilterGen X).inf_mem
        (subset_ntFilterGen X (ht (Finset.mem_coe.mpr (Finset.mem_insert_self x t))))
        (ih ((Finset.coe_subset.mpr (Finset.subset_insert x t)).trans ht))
  exact (ntFilterGen X).mem_of_le hk (iterNMeet_mem_of_mem (ntFilterGen X) (hsinf s hs) k)

/-- Principal negative tense filter characterization: `y ∈ ntFilterGen {a}` iff
`iterNMeet k a ≤ y` for some `k : ℕ`. -/
theorem mem_ntFilterGen_singleton_iff {a y : A} :
    y ∈ ntFilterGen ({a} : Set A) ↔ ∃ k : ℕ, iterNMeet k a ≤ y := by
  rw [mem_ntFilterGen_iff]
  refine ⟨fun ⟨s, hs, k, hk⟩ ↦ ⟨k, (iterNMeet_mono k (Finset.le_inf fun x hx ↦ ?_)).trans hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨{a}, by simp, k, by simpa using hk⟩⟩
  have hxa : x = a := Set.mem_singleton_iff.mp (hs (Finset.mem_coe.mpr hx))
  subst hxa; exact le_rfl
end HasimotoTense

/-! ### Subdirectly irreducible and simple tense H-algebras -/

section SubdirectAndSimple

private lemma ntFilterGen_singleton_ne_bot_of_ne_top {A : Type*} [TenseHeytingAlgebra A]
    {a : A} (ha : a ≠ ⊤) : ntFilterGen ({a} : Set A) ≠ ⊥ := fun hbot ↦ ha <| by
  have hmem : a ∈ ntFilterGen ({a} : Set A) := subset_ntFilterGen _ (Set.mem_singleton a)
  rwa [hbot, NegativeTenseFilter.mem_bot] at hmem

/-- Characterization of subdirectly irreducible tense H-algebras: `A` is subdirectly irreducible
over `tenseHeytingLang` if and only if `A` is nontrivial and there exists `b ≠ ⊤` such that for
every `a ≠ ⊤`, `iterNMeet k a ≤ b` for some `k : ℕ`. -/
theorem isSubdirectlyIrreducible_iff_exists_ne_top (A : Type*) [TenseHeytingAlgebra A] :
    IsSubdirectlyIrreducible tenseHeytingLang A ↔
      Nontrivial A ∧ ∃ b : A, b ≠ ⊤ ∧ ∀ a : A, a ≠ ⊤ → ∃ k : ℕ, iterNMeet k a ≤ b := by
  change @IsSubdirectlyIrreducible tenseHeytingLang A (tenseHeytingStructure A) ↔ _
  let iso := negativeTenseFilterEquivLangCongruence A
  have hiso_si : @IsSubdirectlyIrreducible tenseHeytingLang A (tenseHeytingStructure A) ↔
      IsCompletelyMeetIrred (⊥ : NegativeTenseFilter A) := by
    let _ : tenseHeytingLang.Structure A := tenseHeytingStructure A
    rw [FirstOrder.Language.isSubdirectlyIrreducible_iff, ← iso.map_bot,
      iso.isCompletelyMeetIrred_iff]
  rw [hiso_si, isCompletelyMeetIrred_iff_lt_sInf]
  refine ⟨fun hlt ↦ ?_, fun ⟨_, b, hb, hall⟩ ↦ ?_⟩
  · have hex : ∃ b ∈ sInf {F : NegativeTenseFilter A | (⊥ : NegativeTenseFilter A) < F},
        b ∉ (⊥ : NegativeTenseFilter A) := by
      by_contra hno; push Not at hno; exact not_le_of_gt hlt fun b hb ↦ hno b hb
    obtain ⟨b, hb_mem, hb_not_bot⟩ := hex; rw [NegativeTenseFilter.mem_bot] at hb_not_bot
    refine ⟨⟨⟨b, ⊤, hb_not_bot⟩⟩, b, hb_not_bot, fun a ha ↦ mem_ntFilterGen_singleton_iff.mp ?_⟩
    exact NegativeTenseFilter.mem_sInf.mp hb_mem _
      (bot_lt_iff_ne_bot.mpr (ntFilterGen_singleton_ne_bot_of_ne_top ha))
  · refine lt_of_le_of_ne bot_le fun hEq ↦ hb ?_
    rw [← NegativeTenseFilter.mem_bot, hEq, NegativeTenseFilter.mem_sInf]; intro F hF
    have hex : ∃ a ∈ F, a ∉ (⊥ : NegativeTenseFilter A) := by
      by_contra hno; push Not at hno
      have hle : F ≤ ⊥ := fun a ha ↦ hno a ha; exact not_le_of_gt hF hle
    obtain ⟨a, haF, ha_top⟩ := hex; rw [NegativeTenseFilter.mem_bot] at ha_top
    obtain ⟨k, hk⟩ := hall a ha_top; exact F.mem_of_le hk (iterNMeet_mem_of_mem F haF k)

/-- Characterization of simple tense H-algebras: `A` is simple over `tenseHeytingLang` if and
only if `A` is nontrivial and for every `a ≠ ⊤`, `iterNMeet k a = ⊥` for some `k : ℕ`. -/
theorem isSimpleStructure_iff_forall_iterNMeet_eq_bot (A : Type*) [TenseHeytingAlgebra A] :
    IsSimpleStructure tenseHeytingLang A ↔
      Nontrivial A ∧ ∀ a : A, a ≠ ⊤ → ∃ k : ℕ, iterNMeet k a = ⊥ := by
  change @IsSimpleStructure tenseHeytingLang A (tenseHeytingStructure A) ↔ _
  let _ : tenseHeytingLang.Structure A := tenseHeytingStructure A
  let iso := negativeTenseFilterEquivLangCongruence A
  rw [FirstOrder.Language.isSimpleStructure_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsimp a ha ↦ ?_, fun hall c ↦ ?_⟩
  · rcases hsimp (iso (ntFilterGen ({a} : Set A))) with hbot | htop
    · rw [← iso.map_bot, iso.injective.eq_iff] at hbot
      exact absurd hbot (ntFilterGen_singleton_ne_bot_of_ne_top ha)
    · rw [← iso.map_top, iso.injective.eq_iff] at htop
      obtain ⟨k, hk⟩ := mem_ntFilterGen_singleton_iff.mp
        (htop ▸ NegativeTenseFilter.mem_top (⊥ : A))
      exact ⟨k, le_bot_iff.mp hk⟩
  · by_cases hF : iso.symm c = ⊥
    · left; rw [← iso.apply_symm_apply c, hF, iso.map_bot]
    · right
      have hex : ∃ a ∈ iso.symm c, a ≠ ⊤ := by
        by_contra hno; push Not at hno; apply hF; ext x
        rw [NegativeTenseFilter.mem_bot]
        exact ⟨fun hx ↦ hno x hx, fun hx ↦ hx ▸ (iso.symm c).top_mem⟩
      obtain ⟨a, haF, ha_top⟩ := hex; obtain ⟨k, hk⟩ := hall a ha_top
      have hbot_mem : (⊥ : A) ∈ iso.symm c := hk ▸ iterNMeet_mem_of_mem (iso.symm c) haF k
      have hF_top : iso.symm c = ⊤ := by ext x; simp [(iso.symm c).mem_of_le bot_le hbot_mem]
      rw [← iso.apply_symm_apply c, hF_top, iso.map_top]

/-- Coordinatewise `TenseHeytingAlgebra` structure on the binary product `A × B`. -/
scoped instance instProdTenseHeytingAlgebra (A B : Type*) [TenseHeytingAlgebra A]
    [TenseHeytingAlgebra B] : TenseHeytingAlgebra (A × B) where
  tenseG p := (tenseG p.1, tenseG p.2); tenseH p := (tenseH p.1, tenseH p.2)
  tenseF p := (tenseF p.1, tenseF p.2); tenseP p := (tenseP p.1, tenseP p.2)
  tenseG_top := Prod.ext tenseG_top tenseG_top; tenseH_top := Prod.ext tenseH_top tenseH_top
  tenseF_bot := Prod.ext tenseF_bot tenseF_bot; tenseP_bot := Prod.ext tenseP_bot tenseP_bot
  tenseG_inf x y := Prod.ext (tenseG_inf x.1 y.1) (tenseG_inf x.2 y.2)
  tenseH_inf x y := Prod.ext (tenseH_inf x.1 y.1) (tenseH_inf x.2 y.2)
  tenseF_sup x y := Prod.ext (tenseF_sup x.1 y.1) (tenseF_sup x.2 y.2)
  tenseP_sup x y := Prod.ext (tenseP_sup x.1 y.1) (tenseP_sup x.2 y.2)
  tenseG_tenseH_le x := ⟨tenseG_tenseH_le x.1, tenseG_tenseH_le x.2⟩
  tenseH_tenseG_le x := ⟨tenseH_tenseG_le x.1, tenseH_tenseG_le x.2⟩
  le_tenseP_tenseF x := ⟨le_tenseP_tenseF x.1, le_tenseP_tenseF x.2⟩
  le_tenseF_tenseP x := ⟨le_tenseF_tenseP x.1, le_tenseF_tenseP x.2⟩
  tenseG_inf_tenseF_le_tenseG_sup _ _ :=
    ⟨tenseG_inf_tenseF_le_tenseG_sup _ _, tenseG_inf_tenseF_le_tenseG_sup _ _⟩
  tenseH_inf_tenseP_le_tenseH_sup _ _ :=
    ⟨tenseH_inf_tenseP_le_tenseH_sup _ _, tenseH_inf_tenseP_le_tenseH_sup _ _⟩
  tenseF_inf_le_tenseF_sup_tenseG _ _ :=
    ⟨tenseF_inf_le_tenseF_sup_tenseG _ _, tenseF_inf_le_tenseF_sup_tenseG _ _⟩
  tenseP_inf_le_tenseP_sup_tenseH _ _ :=
    ⟨tenseP_inf_le_tenseP_sup_tenseH _ _, tenseP_inf_le_tenseP_sup_tenseH _ _⟩

/-- One-element trivial `TenseHeytingAlgebra` on `PUnit`. -/
scoped instance instPUnitTenseHeytingAlgebra : TenseHeytingAlgebra PUnit where
  tenseG _ := (); tenseH _ := (); tenseF _ := (); tenseP _ := ()
  tenseG_top := rfl; tenseH_top := rfl; tenseF_bot := rfl; tenseP_bot := rfl
  tenseG_inf _ _ := rfl; tenseH_inf _ _ := rfl; tenseF_sup _ _ := rfl; tenseP_sup _ _ := rfl
  tenseG_tenseH_le _ := le_rfl; tenseH_tenseG_le _ := le_rfl
  le_tenseP_tenseF _ := le_rfl; le_tenseF_tenseP _ := le_rfl
  tenseG_inf_tenseF_le_tenseG_sup _ _ := le_rfl; tenseH_inf_tenseP_le_tenseH_sup _ _ := le_rfl
  tenseF_inf_le_tenseF_sup_tenseG _ _ := le_rfl; tenseP_inf_le_tenseP_sup_tenseH _ _ := le_rfl

/-- Explicit extreme `TenseHeytingAlgebra` structure on `Bool` (`g = h = f = p = (! ·)`). -/
@[instance_reducible] noncomputable def boolTenseHeytingAlgebra : TenseHeytingAlgebra Bool where
  tenseG := (! ·); tenseH := (! ·); tenseF := (! ·); tenseP := (! ·)
  tenseG_top := of_decide_eq_true rfl; tenseH_top := of_decide_eq_true rfl
  tenseF_bot := of_decide_eq_true rfl; tenseP_bot := of_decide_eq_true rfl
  tenseG_inf := of_decide_eq_true rfl; tenseH_inf := of_decide_eq_true rfl
  tenseF_sup := of_decide_eq_true rfl; tenseP_sup := of_decide_eq_true rfl
  tenseG_tenseH_le := of_decide_eq_true rfl; tenseH_tenseG_le := of_decide_eq_true rfl
  le_tenseP_tenseF := of_decide_eq_true rfl; le_tenseF_tenseP := of_decide_eq_true rfl
  tenseG_inf_tenseF_le_tenseG_sup := of_decide_eq_true rfl
  tenseH_inf_tenseP_le_tenseH_sup := of_decide_eq_true rfl
  tenseF_inf_le_tenseF_sup_tenseG := of_decide_eq_true rfl
  tenseP_inf_le_tenseP_sup_tenseH := of_decide_eq_true rfl

/-- Erratum witness on `Bool × Bool`: with the extreme tense structure on each factor,
`Bool × Bool` is not subdirectly irreducible, even though the swapped quantifier condition
`∀ a ≠ ⊤, ∃ b ≠ ⊤, ∃ k, iterNMeet k a ≤ b` holds (taking `b = a, k = 0`), as does
`∃ b, ∀ a ≠ ⊤, ∃ k, iterNMeet k a ≤ b` without `b ≠ ⊤` (taking `b = ⊤`). -/
theorem not_isSubdirectlyIrreducible_bool_prod :
    let _ : TenseHeytingAlgebra Bool := boolTenseHeytingAlgebra
    ¬ IsSubdirectlyIrreducible tenseHeytingLang (Bool × Bool) ∧
      (∀ a : Bool × Bool, a ≠ ⊤ → ∃ b : Bool × Bool, b ≠ ⊤ ∧ ∃ k : ℕ, iterNMeet k a ≤ b) ∧
      (∃ b : Bool × Bool, ∀ a : Bool × Bool, a ≠ ⊤ → ∃ k : ℕ, iterNMeet k a ≤ b) := by
  let _ : TenseHeytingAlgebra Bool := boolTenseHeytingAlgebra
  refine ⟨?_, fun a ha ↦ ⟨a, ha, 0, by simp⟩, ⟨⊤, fun _ _ ↦ ⟨0, le_top⟩⟩⟩
  rw [isSubdirectlyIrreducible_iff_exists_ne_top]
  rintro ⟨_, ⟨b₁, b₂⟩, hb, hall⟩
  have hn : ∀ (n : ℕ) (u v : Bool),
      iterN n ((u, v) : Bool × Bool) = (iterN n u, iterN n v) := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ihn => intro u v; rw [iterN_succ, ihn]; rfl
  have hiter_prod : ∀ (k : ℕ) (x y : Bool),
      iterNMeet k ((x, y) : Bool × Bool) = (iterNMeet k x, iterNMeet k y) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih => intro x y; rw [iterNMeet_succ, ih, hn]; rfl
  obtain ⟨k₁, hk₁⟩ := hall (false, true) (by decide)
  obtain ⟨k₂, hk₂⟩ := hall (true, false) (by decide)
  rw [hiter_prod] at hk₁ hk₂
  exact hb (Prod.ext (top_le_iff.mp ((iterNMeet_top k₂ (A := Bool)) ▸ hk₂.1))
    (top_le_iff.mp ((iterNMeet_top k₁ (A := Bool)) ▸ hk₁.2)))

/-- Erratum witness on `PUnit`: the trivial one-element algebra is not simple, even though
`∀ a : PUnit, a ≠ ⊤ → ∃ k, iterNMeet k a = ⊥` holds vacuously. -/
theorem not_isSimpleStructure_punit :
    ¬ IsSimpleStructure tenseHeytingLang PUnit ∧
      (∀ a : PUnit, a ≠ ⊤ → ∃ k : ℕ, iterNMeet k a = ⊥) :=
  ⟨fun h ↦ not_nontrivial PUnit h.nontrivial, fun a ha ↦ absurd (Subsingleton.elim a ⊤) ha⟩

/-- Erratum witness on `PUnit`: the trivial one-element algebra is not subdirectly irreducible. -/
theorem not_isSubdirectlyIrreducible_punit :
    ¬ IsSubdirectlyIrreducible tenseHeytingLang PUnit :=
  fun h ↦ not_nontrivial PUnit h.nontrivial

/-- Positive witness: `Bool` equipped with the extreme tense structure is a simple tense
H-algebra. -/
theorem isSimpleStructure_bool :
    let _ : TenseHeytingAlgebra Bool := boolTenseHeytingAlgebra
    IsSimpleStructure tenseHeytingLang Bool := by
  let _ : TenseHeytingAlgebra Bool := boolTenseHeytingAlgebra
  rw [isSimpleStructure_iff_forall_iterNMeet_eq_bot]
  exact ⟨inferInstance, fun a ha ↦ ⟨0, by cases a <;> [rfl; exact absurd rfl ha]⟩⟩

/-- Positive witness: `Bool` equipped with the extreme tense structure is subdirectly
irreducible over `tenseHeytingLang`. -/
theorem isSubdirectlyIrreducible_bool :
    let _ : TenseHeytingAlgebra Bool := boolTenseHeytingAlgebra
    IsSubdirectlyIrreducible tenseHeytingLang Bool := by
  let _ : TenseHeytingAlgebra Bool := boolTenseHeytingAlgebra
  exact isSimpleStructure_bool.isSubdirectlyIrreducible

end SubdirectAndSimple

end Papers.arxiv_2212_14756
