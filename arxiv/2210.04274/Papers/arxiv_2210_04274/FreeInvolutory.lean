module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Kadantsev, Aleksandra Shutova, "On
   Schreier varieties of racks", arXiv:2210.04274 (arXiv:2210.04274v1),
   https://arxiv.org/abs/2210.04274. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04274.Defs
public import Papers.arxiv_2210_04274.UniversalCoxeter

import Mathlib.Tactic.Group

/-!
# Free Involutory Racks, Free Involutory Quandles, and Two-Element Fibers

Algebraic models, universal properties, basis structures, and freeness characterizations for free
involutory racks $X \times W(X)$ and free involutory quandles $\mathrm{IFQ}(X)$ over the universal
Coxeter group $W(X) = \langle X \mid x^2 = 1 \;\forall x \in X \rangle$, together with the
canonical surjective projection $f : X \times W(X) \to \mathrm{IFQ}(X)$ and its two-element fiber
theorem, from Georgii Kadantsev and Aleksandra Shutova, *On Schreier varieties of racks*
(`arXiv:2210.04274v1`), formalized under standard Lean axioms.

## Main declarations
- `FreeInvolutoryRack`, `FreeInvolutoryRack.isInvolutory`, `FreeInvolutoryRack.lift`,
  `FreeInvolutoryRack.existsUnique_hom`, `FreeInvolutoryRackBasis`, `IsFreeInvolutoryRack`,
  `isFreeInvolutoryRack_iff_exists_universal`: free involutory rack $X \times W(X)$ and freeness.
- `IsConjOfInvolutoryGen`, `FreeInvolutoryQuandle`, `toFreeInvolutoryQuandle`,
  `toFreeInvolutoryQuandle_eq_iff`, `FreeInvolutoryQuandle.lift`,
  `FreeInvolutoryQuandle.existsUnique_hom`, `FreeInvolutoryQuandleBasis`,
  `IsFreeInvolutoryQuandle`, `isFreeInvolutoryQuandle_iff_exists_universal`: free involutory
  quandle $\mathrm{IFQ}(X)$, two-element rack fibers, and universal property.

## Source correspondence
`main.tex` (`arXiv:2210.04274v1`):
- *Algebraic representation of racks and quandles* (line 114): `IsConjOfInvolutoryGen`,
  `FreeInvolutoryQuandle`, `FreeInvolutoryQuandle.instQuandle`,
  `FreeInvolutoryQuandle.existsUnique_hom`, `IsFreeInvolutoryQuandle`,
  `isFreeInvolutoryQuandle_iff_exists_universal`.
- *Proof* (lines 165–168): `FreeInvolutoryRack`, `FreeInvolutoryRack.instRack`,
  `FreeInvolutoryRack.existsUnique_hom`, `IsFreeInvolutoryRack`,
  `isFreeInvolutoryRack_iff_exists_universal`, `toFreeInvolutoryQuandle`,
  `toFreeInvolutoryQuandle_eq_iff`.
-/

public section
open scoped Quandles
universe u v
namespace Papers.arxiv_2210_04274

/-! ### 1. Free Involutory Rack and `IsFreeInvolutoryRack` -/

/-- Free involutory rack $X \times W(X)$ on `X` over `UniversalCoxeterGroup X`. -/
@[ext] structure FreeInvolutoryRack (X : Type u) : Type u where
  /-- Underlying generator coordinate in `X`. -/
  gen : X
  /-- Underlying conjugating word in `UniversalCoxeterGroup X`. -/
  word : UniversalCoxeterGroup X

namespace FreeInvolutoryRack
/-- Canonical equivalence between `FreeInvolutoryRack X` and `X × UniversalCoxeterGroup X`. -/
def equivProd (X : Type u) : FreeInvolutoryRack X ≃ X × UniversalCoxeterGroup X :=
  ⟨fun r ↦ (r.gen, r.word), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivProd_apply {X : Type u} (r : FreeInvolutoryRack X) :
    equivProd X r = (r.gen, r.word) := by rfl
@[simp, grind =] theorem equivProd_symm_apply {X : Type u} (p : X × UniversalCoxeterGroup X) :
    (equivProd X).symm p = ⟨p.1, p.2⟩ := by rfl

private theorem act_act_word {X : Type u} (x y : FreeInvolutoryRack X) :
    y.word * x.word⁻¹ * UniversalCoxeterGroup.of x.gen * x.word * x.word⁻¹ *
      UniversalCoxeterGroup.of x.gen * x.word = y.word := by
  calc y.word * x.word⁻¹ * UniversalCoxeterGroup.of x.gen * x.word * x.word⁻¹ *
        UniversalCoxeterGroup.of x.gen * x.word
      = y.word * x.word⁻¹ *
          (UniversalCoxeterGroup.of x.gen * UniversalCoxeterGroup.of x.gen) * x.word := by group
    _ = y.word := by rw [UniversalCoxeterGroup.of_mul_self]; group

/-- Involutory Fenn–Rourke rack structure on `FreeInvolutoryRack X`. -/
noncomputable instance instRack (X : Type u) : Rack (FreeInvolutoryRack X) where
  act y x := ⟨x.gen, x.word * y.word⁻¹ * UniversalCoxeterGroup.of y.gen * y.word⟩
  self_distrib := by
    intro z y x; refine FreeInvolutoryRack.ext rfl ?_; dsimp only
    have hz_inv : (y.word * z.word⁻¹ * UniversalCoxeterGroup.of z.gen * z.word)⁻¹ =
        z.word⁻¹ * UniversalCoxeterGroup.of z.gen * z.word * y.word⁻¹ := by simp [mul_assoc]
    rw [hz_inv]
    calc (x.word * y.word⁻¹ * UniversalCoxeterGroup.of y.gen * y.word) *
          z.word⁻¹ * UniversalCoxeterGroup.of z.gen * z.word
        = x.word * z.word⁻¹ *
            (UniversalCoxeterGroup.of z.gen * UniversalCoxeterGroup.of z.gen) *
            z.word * y.word⁻¹ * UniversalCoxeterGroup.of y.gen * y.word *
            z.word⁻¹ * UniversalCoxeterGroup.of z.gen * z.word := by
            rw [UniversalCoxeterGroup.of_mul_self]; group
      _ = (x.word * z.word⁻¹ * UniversalCoxeterGroup.of z.gen * z.word) *
            (z.word⁻¹ * UniversalCoxeterGroup.of z.gen * z.word * y.word⁻¹) *
            UniversalCoxeterGroup.of y.gen *
            (y.word * z.word⁻¹ * UniversalCoxeterGroup.of z.gen * z.word) := by group
  invAct y x := ⟨x.gen, x.word * y.word⁻¹ * UniversalCoxeterGroup.of y.gen * y.word⟩
  left_inv x y := by exact FreeInvolutoryRack.ext rfl (act_act_word x y)
  right_inv x y := by exact FreeInvolutoryRack.ext rfl (act_act_word x y)

@[simp, grind =] theorem gen_act {X : Type u} (y x : FreeInvolutoryRack X) : (y ◃ x).gen = x.gen :=
  by rfl
@[simp, grind =] theorem word_act {X : Type u} (y x : FreeInvolutoryRack X) :
    (y ◃ x).word = x.word * y.word⁻¹ * UniversalCoxeterGroup.of y.gen * y.word := by rfl
@[simp, grind =] theorem gen_invAct {X : Type u} (y x : FreeInvolutoryRack X) :
    (y ◃⁻¹ x).gen = x.gen := by rfl
@[simp, grind =] theorem word_invAct {X : Type u} (y x : FreeInvolutoryRack X) :
    (y ◃⁻¹ x).word = x.word * y.word⁻¹ * UniversalCoxeterGroup.of y.gen * y.word := by rfl
@[simp, grind =] theorem gen_rightAct {X : Type u} (x y : FreeInvolutoryRack X) :
    (rightAct x y).gen = x.gen := by rw [rightAct_def, gen_act]
@[simp, grind =] theorem word_rightAct {X : Type u} (x y : FreeInvolutoryRack X) :
    (rightAct x y).word = x.word * y.word⁻¹ * UniversalCoxeterGroup.of y.gen * y.word := by
  rw [rightAct_def, word_act]
@[simp, grind =] theorem gen_rightInvAct {X : Type u} (x y : FreeInvolutoryRack X) :
    (rightInvAct x y).gen = x.gen := by rw [rightInvAct_def, gen_invAct]
@[simp, grind =] theorem word_rightInvAct {X : Type u} (x y : FreeInvolutoryRack X) :
    (rightInvAct x y).word = x.word * y.word⁻¹ * UniversalCoxeterGroup.of y.gen * y.word := by
  rw [rightInvAct_def, word_invAct]

/-- `FreeInvolutoryRack X` is an involutory rack. -/
theorem isInvolutory (X : Type u) : Rack.IsInvolutory (FreeInvolutoryRack X) :=
  Rack.isInvolutory_iff_invAct_eq_act.mpr fun _ _ ↦ rfl

/-- Canonical embedding `x ↦ (x, 1)` of generators into `FreeInvolutoryRack X`. -/
noncomputable def of {X : Type u} (x : X) : FreeInvolutoryRack X := ⟨x, 1⟩
theorem of_def {X : Type u} (x : X) : of x = ⟨x, 1⟩ := by rfl
@[simp, grind =] theorem gen_of {X : Type u} (x : X) : (of x).gen = x := by rfl
@[simp, grind =] theorem word_of {X : Type u} (x : X) : (of x).word = 1 := by rfl

/-- The canonical generator map `FreeInvolutoryRack.of` is injective. -/
theorem of_injective {X : Type u} : Function.Injective (of (X := X)) :=
  fun _ _ h ↦ congrArg gen h

/-- Explicit self-action formula $(a, u) \triangleright (a, u) = (a, s_a u)$. -/
@[simp, grind =] theorem rightAct_self_mk {X : Type u} (a : X) (u : UniversalCoxeterGroup X) :
    rightAct (⟨a, u⟩ : FreeInvolutoryRack X) ⟨a, u⟩ = ⟨a, UniversalCoxeterGroup.of a * u⟩ :=
  FreeInvolutoryRack.ext (gen_rightAct _ _) (by rw [word_rightAct]; group)

/-- No element of `FreeInvolutoryRack X` is idempotent (`r ▷ r ≠ r`). -/
theorem rightAct_self_ne_self {X : Type u} (r : FreeInvolutoryRack X) : rightAct r r ≠ r := by
  rcases r with ⟨a, u⟩; rw [rightAct_self_mk]; intro h
  have hu : UniversalCoxeterGroup.of a * u = u := congrArg word h
  exact UniversalCoxeterGroup.of_ne_one a (mul_right_cancel (hu.trans (one_mul u).symm))

private theorem evalSignedWord_mk_aux {X : Type u} (a : X) (u : UniversalCoxeterGroup X) :
    ∀ L : List X, evalSignedWord (⟨a, u⟩ : FreeInvolutoryRack X)
      (L.map fun x ↦ (of x, true)) = ⟨a, u * (universalCoxeterSystem X).wordProd L⟩
  | [] => by simp
  | x :: tl => by
    have hstep : rightSignedAct (⟨a, u⟩ : FreeInvolutoryRack X) (of x) true =
        ⟨a, u * UniversalCoxeterGroup.of x⟩ := by
      rw [rightSignedAct_true, rightAct_def]; exact FreeInvolutoryRack.ext rfl (by simp)
    rw [List.map_cons, evalSignedWord_cons, hstep, evalSignedWord_mk_aux a _ tl,
      (universalCoxeterSystem X).wordProd_cons, ← UniversalCoxeterGroup.of_def, mul_assoc]

/-- Evaluating `L : List X` on `FreeInvolutoryRack.of a` yields `⟨a, wordProd L⟩`. -/
theorem evalSignedWord_wordProd {X : Type u} (a : X) (L : List X) :
    evalSignedWord (of a) (L.map fun x ↦ (of x, true)) =
      ⟨a, (universalCoxeterSystem X).wordProd L⟩ := by
  rw [of_def, evalSignedWord_mk_aux, one_mul]

/-- Two rack homomorphisms out of `FreeInvolutoryRack X` are equal if they agree on `of`. -/
@[ext] theorem hom_ext {X : Type*} {R : Type*} [Rack R] {f₁ f₂ : FreeInvolutoryRack X →◃ R}
    (h : ∀ x : X, f₁ (of x) = f₂ (of x)) : f₁ = f₂ := by
  refine DFunLike.ext f₁ f₂ fun ⟨a, u⟩ ↦ ?_
  obtain ⟨L, rfl⟩ := (universalCoxeterSystem X).wordProd_surjective u
  rw [← evalSignedWord_wordProd, ShelfHom.map_evalSignedWord, ShelfHom.map_evalSignedWord,
    List.map_map, List.map_map]
  exact congrArg₂ evalSignedWord (h a) (List.map_congr_left fun x _ ↦ Prod.ext (h x) rfl)

/-- Universal lift equivalence `(X → R) ≃ (FreeInvolutoryRack X →◃ R)` for involutory racks. -/
noncomputable def lift {X : Type*} {R : Type*} [Rack R] (hR : Rack.IsInvolutory R) :
    (X → R) ≃ (FreeInvolutoryRack X →◃ R) where
  toFun ρ :=
    let ψ : UniversalCoxeterGroup X →* (R ≃◃ R)ᵐᵒᵖ :=
      UniversalCoxeterGroup.lift ⟨fun x ↦ MulOpposite.op (Rack.innerAut (ρ x)), fun x ↦ by
        rw [← MulOpposite.op_pow, Rack.isInvolutory_iff_innerAut_sq_eq_one.mp hR (ρ x),
          MulOpposite.op_one]⟩
    { toFun := fun r ↦ (MulOpposite.unop (ψ r.word)) (ρ r.gen)
      map_act' := fun {y x} ↦ by
        rw [gen_act, word_act, map_mul, map_mul, map_mul, map_inv, UniversalCoxeterGroup.lift_of]
        change ((MulOpposite.unop (ψ y.word) * Rack.innerAut (ρ y.gen) *
            (MulOpposite.unop (ψ y.word))⁻¹) * MulOpposite.unop (ψ x.word)) (ρ x.gen) = _
        rw [Rack.conj_innerAut, ShelfEquiv.mul_apply, Rack.innerAut_apply] }
  invFun f := f ∘ of
  left_inv ρ := funext fun x ↦ by
    let ψ : UniversalCoxeterGroup X →* (R ≃◃ R)ᵐᵒᵖ :=
      UniversalCoxeterGroup.lift ⟨fun y ↦ MulOpposite.op (Rack.innerAut (ρ y)), fun y ↦ by
        rw [← MulOpposite.op_pow, Rack.isInvolutory_iff_innerAut_sq_eq_one.mp hR (ρ y),
          MulOpposite.op_one]⟩
    change (MulOpposite.unop (ψ 1)) (ρ x) = ρ x; simp
  right_inv f := hom_ext fun x ↦ by
    let ψ : UniversalCoxeterGroup X →* (R ≃◃ R)ᵐᵒᵖ :=
      UniversalCoxeterGroup.lift ⟨fun y ↦ MulOpposite.op (Rack.innerAut (f (of y))), fun y ↦ by
        rw [← MulOpposite.op_pow, Rack.isInvolutory_iff_innerAut_sq_eq_one.mp hR (f (of y)),
          MulOpposite.op_one]⟩
    change (MulOpposite.unop (ψ 1)) (f (of x)) = f (of x); simp

@[simp, grind =] theorem lift_of {X : Type*} {R : Type*} [Rack R] (hR : Rack.IsInvolutory R)
    (ρ : X → R) (x : X) : lift hR ρ (of x) = ρ x := congr_fun ((lift hR).symm_apply_apply ρ) x
@[simp, grind =] theorem lift_symm_apply {X : Type*} {R : Type*} [Rack R]
    (hR : Rack.IsInvolutory R) (f : FreeInvolutoryRack X →◃ R) (x : X) :
    (lift hR).symm f x = f (of x) := by rfl

/-- Universal property of `FreeInvolutoryRack X` over involutory racks. -/
theorem existsUnique_hom {X : Type*} {R : Type*} [Rack R] (hR : Rack.IsInvolutory R)
    (ρ : X → R) : ∃! f : FreeInvolutoryRack X →◃ R, f ∘ of = ρ :=
  (lift hR).symm.bijective.existsUnique ρ

/-- Functoriality of `FreeInvolutoryRack` along `f : X → Y`. -/
noncomputable def map {X Y : Type*} (f : X → Y) :
    FreeInvolutoryRack X →◃ FreeInvolutoryRack Y :=
  ⟨fun r ↦ ⟨f r.gen, UniversalCoxeterGroup.map f r.word⟩, by intro y x; ext <;> simp⟩

@[simp, grind =] theorem map_mk {X Y : Type*} (f : X → Y) (a : X) (u : UniversalCoxeterGroup X) :
    map f ⟨a, u⟩ = ⟨f a, UniversalCoxeterGroup.map f u⟩ := by rfl
@[simp, grind =] theorem map_of {X Y : Type*} (f : X → Y) (x : X) :
    map f (of x) = of (f x) := by rw [of_def, map_mk, map_one, of_def]

/-- Functorial rack isomorphism `FreeInvolutoryRack X ≃◃ FreeInvolutoryRack Y` along `e : X ≃ Y`. -/
noncomputable def congr {X Y : Type*} (e : X ≃ Y) :
    FreeInvolutoryRack X ≃◃ FreeInvolutoryRack Y where
  toFun := map e; invFun := map e.symm; map_act' := (map e).map_act
  left_inv r := FreeInvolutoryRack.ext (e.symm_apply_apply r.gen) <|
    DFunLike.congr_fun (UniversalCoxeterGroup.hom_ext fun x ↦ by simp :
      (UniversalCoxeterGroup.map e.symm).comp (UniversalCoxeterGroup.map e) = .id _) r.word
  right_inv r := FreeInvolutoryRack.ext (e.apply_symm_apply r.gen) <|
    DFunLike.congr_fun (UniversalCoxeterGroup.hom_ext fun y ↦ by simp :
      (UniversalCoxeterGroup.map e).comp (UniversalCoxeterGroup.map e.symm) = .id _) r.word

@[simp, grind =] theorem congr_apply {X Y : Type*} (e : X ≃ Y) (r : FreeInvolutoryRack X) :
    congr e r = map e r := by rfl
@[simp, grind =] theorem congr_symm {X Y : Type*} (e : X ≃ Y) :
    (congr e).symm = congr e.symm := by rfl
end FreeInvolutoryRack

/-- A free involutory rack basis of `R` indexed by `ι`, given by `R ≃◃ FreeInvolutoryRack ι`. -/
structure FreeInvolutoryRackBasis (ι : Type*) (R : Type*) [Rack R] where
  /-- Constructs a `FreeInvolutoryRackBasis` from `R ≃◃ FreeInvolutoryRack ι`. -/
  ofRepr ::
  /-- Underlying rack isomorphism `R ≃◃ FreeInvolutoryRack ι`. -/
  repr : R ≃◃ FreeInvolutoryRack ι

/-- Typeclass asserting that a rack `R : Type u` admits a `FreeInvolutoryRackBasis` in `Type u`. -/
class IsFreeInvolutoryRack (R : Type u) [Rack R] : Prop where
  /-- Existence of a free involutory rack basis of `R` indexed in `Type u`. -/
  nonempty_basis : ∃ (ι : Type u), Nonempty (FreeInvolutoryRackBasis ι R)

namespace FreeInvolutoryRackBasis
section BasisAPI
variable {ι ι' R R' : Type*} [Rack R] [Rack R']

/-- Every rack admitting a `FreeInvolutoryRackBasis` is automatically involutory. -/
theorem isInvolutory (b : FreeInvolutoryRackBasis ι R) : Rack.IsInvolutory R :=
  (Rack.isInvolutory_congr b.repr).mpr (FreeInvolutoryRack.isInvolutory ι)

/-- Coercion of a `FreeInvolutoryRackBasis ι R` to its generator embedding `ι → R`. -/
noncomputable instance instFunLike : FunLike (FreeInvolutoryRackBasis ι R) ι R where
  coe b i := b.repr.symm (FreeInvolutoryRack.of i)
  coe_injective := by
    rintro ⟨b⟩ ⟨b'⟩ hbb'
    have hhom : b.symm.toShelfHom = b'.symm.toShelfHom :=
      FreeInvolutoryRack.hom_ext (congr_fun hbb')
    have hsymm : b.symm = b'.symm := ShelfEquiv.ext fun x ↦ DFunLike.congr_fun hhom x
    rw [ofRepr.injEq, ← ShelfEquiv.symm_symm b, ← ShelfEquiv.symm_symm b', hsymm]

@[simp, grind =] theorem repr_apply_coe (b : FreeInvolutoryRackBasis ι R) (i : ι) :
    b.repr (b i) = FreeInvolutoryRack.of i := b.repr.apply_symm_apply (FreeInvolutoryRack.of i)

/-- Canonical basis of `FreeInvolutoryRack X` indexed by `X`. -/
noncomputable def ofFreeInvolutoryRack (X : Type*) :
    FreeInvolutoryRackBasis X (FreeInvolutoryRack X) := ofRepr (.refl (FreeInvolutoryRack X))
@[simp, grind =] theorem ofFreeInvolutoryRack_apply {X : Type*} (x : X) :
    ofFreeInvolutoryRack X x = FreeInvolutoryRack.of x := by rfl

/-- Reindexes a `FreeInvolutoryRackBasis` along `e : ι ≃ ι'`. -/
protected noncomputable def reindex (b : FreeInvolutoryRackBasis ι R) (e : ι ≃ ι') :
    FreeInvolutoryRackBasis ι' R := ofRepr (b.repr.trans (FreeInvolutoryRack.congr e))
@[simp, grind =] theorem reindex_apply (b : FreeInvolutoryRackBasis ι R) (e : ι ≃ ι') (i' : ι') :
    b.reindex e i' = b (e.symm i') := by
  apply (b.reindex e).repr.injective
  rw [repr_apply_coe]; symm
  change FreeInvolutoryRack.congr e (b.repr (b (e.symm i'))) = FreeInvolutoryRack.of i'
  simp

/-- Transports a `FreeInvolutoryRackBasis` along `e : R ≃◃ R'`. -/
protected noncomputable def map (b : FreeInvolutoryRackBasis ι R) (e : R ≃◃ R') :
    FreeInvolutoryRackBasis ι R' := ofRepr (e.symm.trans b.repr)
@[simp, grind =] theorem map_apply (b : FreeInvolutoryRackBasis ι R) (e : R ≃◃ R') (i : ι) :
    b.map e i = e (b i) := by rfl

/-- Every `FreeInvolutoryRackBasis` is injective. -/
protected theorem injective (b : FreeInvolutoryRackBasis ι R) : Function.Injective b :=
  b.repr.symm.injective.comp FreeInvolutoryRack.of_injective

/-- Universal lift equivalence `(ι → T) ≃ (R →◃ T)` into an involutory rack `T`. -/
noncomputable def lift (b : FreeInvolutoryRackBasis ι R) {T : Type*} [Rack T]
    (hT : Rack.IsInvolutory T) : (ι → T) ≃ (R →◃ T) :=
  (FreeInvolutoryRack.lift hT).trans ⟨fun f ↦ f.comp b.repr.toShelfHom,
    fun f ↦ f.comp b.repr.symm.toShelfHom, fun f ↦ by ext r; simp, fun f ↦ by ext r; simp⟩

@[simp, grind =] theorem lift_apply_coe (b : FreeInvolutoryRackBasis ι R) {T : Type*} [Rack T]
    (hT : Rack.IsInvolutory T) (ρ : ι → T) (i : ι) : b.lift hT ρ (b i) = ρ i := by simp [lift]
@[simp, grind =] theorem lift_symm_apply (b : FreeInvolutoryRackBasis ι R) {T : Type*} [Rack T]
    (hT : Rack.IsInvolutory T) (f : R →◃ T) (i : ι) : (b.lift hT).symm f i = f (b i) := by rfl
end BasisAPI

/-- Constructs a `FreeInvolutoryRackBasis X R` from involutivity and the universal property. -/
noncomputable def ofUniqueLift {R : Type u} [Rack R] (hR : Rack.IsInvolutory R)
    (X : Type u) (φ : X → R)
    (h : ∀ {T : Type u} [Rack T], Rack.IsInvolutory T → ∀ (ρ : X → T), ∃! f : R →◃ T, f ∘ φ = ρ) :
    FreeInvolutoryRackBasis X R :=
  let g : R →◃ FreeInvolutoryRack X :=
    (h (FreeInvolutoryRack.isInvolutory X) FreeInvolutoryRack.of).choose
  let hg : ∀ x, g (φ x) = FreeInvolutoryRack.of x :=
    congr_fun (h (FreeInvolutoryRack.isInvolutory X) FreeInvolutoryRack.of).choose_spec.1
  let f : FreeInvolutoryRack X →◃ R := FreeInvolutoryRack.lift hR φ
  ofRepr
    { toFun := g, invFun := f, map_act' := g.map_act
      left_inv := fun r ↦ by
        have hu := (h hR φ).choose_spec.2
        have hc : (f.comp g : R →◃ R) ∘ φ = φ := funext fun x ↦ by
          change f (g (φ x)) = φ x; rw [hg x, FreeInvolutoryRack.lift_of]
        exact DFunLike.congr_fun ((hu (f.comp g) hc).trans (hu (.id R) rfl).symm) r
      right_inv := fun w ↦ DFunLike.congr_fun (FreeInvolutoryRack.hom_ext fun x ↦ by
        change g (f (FreeInvolutoryRack.of x)) = FreeInvolutoryRack.of x
        rw [FreeInvolutoryRack.lift_of, hg x] : g.comp f = .id (FreeInvolutoryRack X)) w }

/-- Any rack admitting a `FreeInvolutoryRackBasis` satisfies `IsFreeInvolutoryRack`. -/
theorem isFreeInvolutoryRack {ι : Type*} {R : Type u} [Rack R] (b : FreeInvolutoryRackBasis ι R) :
    IsFreeInvolutoryRack R := ⟨Set.range b, ⟨b.reindex (Equiv.ofInjective b b.injective)⟩⟩
end FreeInvolutoryRackBasis

/-- Every free involutory rack is involutory. -/
theorem IsFreeInvolutoryRack.isInvolutory (R : Type u) [Rack R] [IsFreeInvolutoryRack R] :
    Rack.IsInvolutory R :=
  let ⟨_, ⟨b⟩⟩ := IsFreeInvolutoryRack.nonempty_basis (R := R); b.isInvolutory

/-- Every `FreeInvolutoryRack X` is a free involutory rack. -/
instance FreeInvolutoryRack.instIsFreeInvolutoryRack (X : Type u) :
    IsFreeInvolutoryRack (FreeInvolutoryRack X) :=
  (FreeInvolutoryRackBasis.ofFreeInvolutoryRack X).isFreeInvolutoryRack

/-- Freeness of involutory racks is preserved across rack isomorphisms. -/
theorem IsFreeInvolutoryRack.ofShelfEquiv {R₁ : Type*} {R₂ : Type u} [Rack R₁] [Rack R₂]
    [IsFreeInvolutoryRack R₁] (e : R₁ ≃◃ R₂) : IsFreeInvolutoryRack R₂ :=
  let ⟨_, ⟨b⟩⟩ := IsFreeInvolutoryRack.nonempty_basis (R := R₁); (b.map e).isFreeInvolutoryRack

/-- Universal-property characterization of `IsFreeInvolutoryRack` in `Type u`. -/
theorem isFreeInvolutoryRack_iff_exists_universal {R : Type u} [Rack R] :
    IsFreeInvolutoryRack R ↔ Rack.IsInvolutory R ∧
      ∃ (X : Type u) (φ : X → R), Function.Injective φ ∧
        ∀ {T : Type u} [Rack T], Rack.IsInvolutory T → ∀ (ρ : X → T), ∃! f : R →◃ T, f ∘ φ = ρ :=
  ⟨fun hR ↦ let ⟨X, ⟨b⟩⟩ := hR.nonempty_basis
      ⟨b.isInvolutory, X, b, b.injective, fun hT ρ ↦ (b.lift hT).symm.bijective.existsUnique ρ⟩,
    fun ⟨hR, X, φ, _, h⟩ ↦ (FreeInvolutoryRackBasis.ofUniqueLift hR X φ @h).isFreeInvolutoryRack⟩

/-! ### 2. Free Involutory Quandle, Two-Element Fibers, and `IsFreeInvolutoryQuandle` -/

/-- Predicate asserting that `g : UniversalCoxeterGroup X` is conjugate to some generator
`UniversalCoxeterGroup.of x`. -/
def IsConjOfInvolutoryGen {X : Type u} (g : UniversalCoxeterGroup X) : Prop :=
  ∃ (x : X) (w : UniversalCoxeterGroup X), g = w⁻¹ * UniversalCoxeterGroup.of x * w

theorem isConjOfInvolutoryGen_def {X : Type u} (g : UniversalCoxeterGroup X) :
    IsConjOfInvolutoryGen g =
      (∃ (x : X) (w : UniversalCoxeterGroup X), g = w⁻¹ * UniversalCoxeterGroup.of x * w) := by rfl

@[simp, grind =] theorem isConjOfInvolutoryGen_iff {X : Type u} {g : UniversalCoxeterGroup X} :
    IsConjOfInvolutoryGen g ↔
      ∃ (x : X) (w : UniversalCoxeterGroup X), g = w⁻¹ * UniversalCoxeterGroup.of x * w := by rfl

/-- Generator conjugates in `UniversalCoxeterGroup X` are precisely the Coxeter reflections of
`universalCoxeterSystem X`. -/
theorem isConjOfInvolutoryGen_iff_isReflection {X : Type u} {g : UniversalCoxeterGroup X} :
    IsConjOfInvolutoryGen g ↔ (universalCoxeterSystem X).IsReflection g :=
  ⟨fun ⟨x, w, hw⟩ ↦ ⟨w⁻¹, x, by simpa [UniversalCoxeterGroup.of_def] using hw⟩,
    fun ⟨u, x, hu⟩ ↦ ⟨x, u⁻¹, by simpa [UniversalCoxeterGroup.of_def] using hu⟩⟩

/-- Every generator `UniversalCoxeterGroup.of x` satisfies `IsConjOfInvolutoryGen`. -/
theorem IsConjOfInvolutoryGen.of {X : Type u} (x : X) :
    IsConjOfInvolutoryGen (UniversalCoxeterGroup.of x) := ⟨x, 1, by simp⟩

/-- Closure of `IsConjOfInvolutoryGen` under right conjugation $v^{-1} g v$. -/
theorem IsConjOfInvolutoryGen.conj {X : Type u} {g : UniversalCoxeterGroup X}
    (hg : IsConjOfInvolutoryGen g) (v : UniversalCoxeterGroup X) :
    IsConjOfInvolutoryGen (v⁻¹ * g * v) :=
  let ⟨x, w, hw⟩ := hg; ⟨x, w * v, by rw [hw]; group⟩

/-- Every element satisfying `IsConjOfInvolutoryGen` is self-inverse. -/
theorem IsConjOfInvolutoryGen.inv {X : Type u} {g : UniversalCoxeterGroup X}
    (hg : IsConjOfInvolutoryGen g) : g⁻¹ = g := (isConjOfInvolutoryGen_iff_isReflection.mp hg).inv

/-- Every element satisfying `IsConjOfInvolutoryGen` squares to `1`. -/
theorem IsConjOfInvolutoryGen.mul_self {X : Type u} {g : UniversalCoxeterGroup X}
    (hg : IsConjOfInvolutoryGen g) : g * g = 1 :=
  (isConjOfInvolutoryGen_iff_isReflection.mp hg).mul_self

/-- Free involutory quandle $\mathrm{IFQ}(X)$ of generator conjugates in `UniversalCoxeterGroup X`.
-/
@[ext] structure FreeInvolutoryQuandle (X : Type u) : Type u where
  /-- Underlying group element in `UniversalCoxeterGroup X`. -/
  val : UniversalCoxeterGroup X
  /-- Witness that `val` is conjugate to some generator `UniversalCoxeterGroup.of x`. -/
  isConj : IsConjOfInvolutoryGen val

namespace FreeInvolutoryQuandle
private theorem conj_conj_val {X : Type u} (x y : FreeInvolutoryQuandle X) :
    x.val⁻¹ * (x.val⁻¹ * y.val * x.val) * x.val = y.val := by
  calc x.val⁻¹ * (x.val⁻¹ * y.val * x.val) * x.val
      = (x.val * x.val)⁻¹ * y.val * (x.val * x.val) := by group
    _ = y.val := by rw [x.isConj.mul_self]; simp

/-- Involutory right-conjugation quandle structure on `FreeInvolutoryQuandle X`. -/
noncomputable instance instQuandle (X : Type u) : Quandle (FreeInvolutoryQuandle X) where
  act y x := ⟨y.val⁻¹ * x.val * y.val, x.isConj.conj y.val⟩
  self_distrib := by intro x y z; exact FreeInvolutoryQuandle.ext (by group)
  invAct y x := ⟨y.val⁻¹ * x.val * y.val, x.isConj.conj y.val⟩
  left_inv x y := by exact FreeInvolutoryQuandle.ext (conj_conj_val x y)
  right_inv x y := by exact FreeInvolutoryQuandle.ext (conj_conj_val x y)
  fix := by intro x; exact FreeInvolutoryQuandle.ext (by group)

@[simp, grind =] theorem val_act {X : Type u} (y x : FreeInvolutoryQuandle X) :
    (y ◃ x).val = y.val⁻¹ * x.val * y.val := by rfl
@[simp, grind =] theorem val_invAct {X : Type u} (y x : FreeInvolutoryQuandle X) :
    (y ◃⁻¹ x).val = y.val⁻¹ * x.val * y.val := by rfl
@[simp, grind =] theorem val_rightAct {X : Type u} (x y : FreeInvolutoryQuandle X) :
    (rightAct x y).val = y.val⁻¹ * x.val * y.val := by rw [rightAct_def, val_act]
@[simp, grind =] theorem val_rightInvAct {X : Type u} (x y : FreeInvolutoryQuandle X) :
    (rightInvAct x y).val = y.val⁻¹ * x.val * y.val := by rw [rightInvAct_def, val_invAct]

/-- `FreeInvolutoryQuandle X` is an involutory quandle. -/
theorem isInvolutory (X : Type u) : Rack.IsInvolutory (FreeInvolutoryQuandle X) :=
  Rack.isInvolutory_iff_invAct_eq_act.mpr fun _ _ ↦ rfl

/-- Canonical embedding of generators `X → FreeInvolutoryQuandle X`. -/
noncomputable def of {X : Type u} (x : X) : FreeInvolutoryQuandle X :=
  ⟨UniversalCoxeterGroup.of x, IsConjOfInvolutoryGen.of x⟩
theorem of_def {X : Type u} (x : X) :
    of x = ⟨UniversalCoxeterGroup.of x, IsConjOfInvolutoryGen.of x⟩ := by rfl
@[simp, grind =] theorem val_of {X : Type u} (x : X) : (of x).val = UniversalCoxeterGroup.of x :=
  by rfl

/-- The canonical generator map `FreeInvolutoryQuandle.of` is injective. -/
theorem of_injective {X : Type u} : Function.Injective (of (X := X)) :=
  fun _ _ h ↦ UniversalCoxeterGroup.of_injective (congrArg val h)
end FreeInvolutoryQuandle

/-- Canonical surjective rack homomorphism `FreeInvolutoryRack X →◃ FreeInvolutoryQuandle X`
sending `(x, w)` to $w^{-1} s_x w$. -/
noncomputable def toFreeInvolutoryQuandle {X : Type u} :
    FreeInvolutoryRack X →◃ FreeInvolutoryQuandle X where
  toFun r := ⟨r.word⁻¹ * UniversalCoxeterGroup.of r.gen * r.word, r.gen, r.word, rfl⟩
  map_act' := by
    intro y x; refine FreeInvolutoryQuandle.ext ?_
    rw [FreeInvolutoryRack.gen_act, FreeInvolutoryRack.word_act, FreeInvolutoryQuandle.val_act]
    dsimp only
    have hyinv : (y.word⁻¹ * UniversalCoxeterGroup.of y.gen * y.word)⁻¹ =
        y.word⁻¹ * UniversalCoxeterGroup.of y.gen * y.word := by simp [mul_assoc]
    have hxinv : (x.word * y.word⁻¹ * UniversalCoxeterGroup.of y.gen * y.word)⁻¹ =
        y.word⁻¹ * UniversalCoxeterGroup.of y.gen * y.word * x.word⁻¹ := by simp [mul_assoc]
    rw [hyinv, hxinv]; group

@[simp, grind =] theorem val_toFreeInvolutoryQuandle {X : Type u} (r : FreeInvolutoryRack X) :
    (toFreeInvolutoryQuandle r).val = r.word⁻¹ * UniversalCoxeterGroup.of r.gen * r.word := by rfl
@[simp, grind =] theorem toFreeInvolutoryQuandle_of {X : Type u} (x : X) :
    toFreeInvolutoryQuandle (FreeInvolutoryRack.of x) = FreeInvolutoryQuandle.of x := by ext; simp

/-- The canonical projection `toFreeInvolutoryQuandle` is surjective. -/
theorem toFreeInvolutoryQuandle_surjective {X : Type u} :
    Function.Surjective (toFreeInvolutoryQuandle (X := X)) :=
  fun q ↦ let ⟨x, w, hw⟩ := q.isConj; ⟨⟨x, w⟩, FreeInvolutoryQuandle.ext hw.symm⟩

/-- Two-element fiber theorem for `toFreeInvolutoryQuandle`: two elements of
`FreeInvolutoryRack X` have the same image in `FreeInvolutoryQuandle X` iff they are equal or one
is the self-action `rightAct r₂ r₂` of the other. -/
theorem toFreeInvolutoryQuandle_eq_iff {X : Type u} (r₁ r₂ : FreeInvolutoryRack X) :
    toFreeInvolutoryQuandle r₁ = toFreeInvolutoryQuandle r₂ ↔
      r₁ = r₂ ∨ r₁ = rightAct r₂ r₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [FreeInvolutoryQuandle.ext_iff, val_toFreeInvolutoryQuandle,
      val_toFreeInvolutoryQuandle] at h
    have hgen : r₁.gen = r₂.gen := conj_of_eq_conj_of_imp_eq_involutory h
    rw [← hgen] at h
    have hcomm : (r₁.word * r₂.word⁻¹) * UniversalCoxeterGroup.of r₁.gen =
        UniversalCoxeterGroup.of r₁.gen * (r₁.word * r₂.word⁻¹) := by
      calc (r₁.word * r₂.word⁻¹) * UniversalCoxeterGroup.of r₁.gen
          = r₁.word * (r₂.word⁻¹ * UniversalCoxeterGroup.of r₁.gen * r₂.word) * r₂.word⁻¹ := by
            group
        _ = r₁.word * (r₁.word⁻¹ * UniversalCoxeterGroup.of r₁.gen * r₁.word) * r₂.word⁻¹ := by
            rw [← h]
        _ = UniversalCoxeterGroup.of r₁.gen * (r₁.word * r₂.word⁻¹) := by group
    rcases (comm_of_iff_involutory r₁.gen (r₁.word * r₂.word⁻¹)).mp hcomm with h1 | hof
    · exact Or.inl (FreeInvolutoryRack.ext hgen (eq_of_mul_inv_eq_one h1))
    · right; rcases r₁ with ⟨a₁, u₁⟩; rcases r₂ with ⟨a₂, u₂⟩
      dsimp at hgen hof; subst hgen; rw [FreeInvolutoryRack.rightAct_self_mk]
      exact FreeInvolutoryRack.ext rfl (eq_mul_of_mul_inv_eq hof)
  · rcases h with rfl | rfl
    · rfl
    · rw [ShelfHom.map_rightAct, Quandle.rightAct_self]

namespace FreeInvolutoryQuandle
/-- Every rack homomorphism from `FreeInvolutoryRack X` into a quandle is constant on
`toFreeInvolutoryQuandle`-fibers. -/
theorem apply_eq_of_toFreeInvolutoryQuandle_eq {X : Type*} {Q : Type*} [Quandle Q]
    (F : FreeInvolutoryRack X →◃ Q) {r₁ r₂ : FreeInvolutoryRack X}
    (h : toFreeInvolutoryQuandle r₁ = toFreeInvolutoryQuandle r₂) : F r₁ = F r₂ := by
  rcases (toFreeInvolutoryQuandle_eq_iff r₁ r₂).mp h with rfl | rfl
  · rfl
  · rw [ShelfHom.map_rightAct, Quandle.rightAct_self]

/-- Two quandle homomorphisms out of `FreeInvolutoryQuandle X` are equal if they agree on `of`. -/
@[ext] theorem hom_ext {X : Type*} {Q : Type*} [Quandle Q]
    {f₁ f₂ : FreeInvolutoryQuandle X →◃ Q} (h : ∀ x : X, f₁ (of x) = f₂ (of x)) : f₁ = f₂ := by
  have hcomp : f₁.comp toFreeInvolutoryQuandle = f₂.comp toFreeInvolutoryQuandle :=
    FreeInvolutoryRack.hom_ext fun x ↦ by simp [h x]
  refine DFunLike.ext f₁ f₂ fun q ↦ ?_
  obtain ⟨r, rfl⟩ := toFreeInvolutoryQuandle_surjective q
  exact DFunLike.congr_fun hcomp r

/-- Universal lift equivalence `(X → Q) ≃ (FreeInvolutoryQuandle X →◃ Q)` for involutory quandles.
-/
noncomputable def lift {X : Type*} {Q : Type*} [Quandle Q] (hQ : Rack.IsInvolutory Q) :
    (X → Q) ≃ (FreeInvolutoryQuandle X →◃ Q) where
  toFun ρ :=
    let s : FreeInvolutoryQuandle X → FreeInvolutoryRack X :=
      Function.surjInv toFreeInvolutoryQuandle_surjective
    { toFun := fun q ↦ FreeInvolutoryRack.lift hQ ρ (s q)
      map_act' := fun {q₁ q₂} ↦ by
        have hs := Function.surjInv_eq (@toFreeInvolutoryQuandle_surjective X)
        have hact : toFreeInvolutoryQuandle (s (q₁ ◃ q₂)) =
            toFreeInvolutoryQuandle (s q₁ ◃ s q₂) := by
          rw [hs (q₁ ◃ q₂), toFreeInvolutoryQuandle.map_act, hs q₁, hs q₂]
        rw [apply_eq_of_toFreeInvolutoryQuandle_eq (FreeInvolutoryRack.lift hQ ρ) hact,
          (FreeInvolutoryRack.lift hQ ρ).map_act] }
  invFun f := f ∘ of
  left_inv ρ := funext fun x ↦ by
    let s : FreeInvolutoryQuandle X → FreeInvolutoryRack X :=
      Function.surjInv toFreeInvolutoryQuandle_surjective
    have hs : toFreeInvolutoryQuandle (s (of x)) =
        toFreeInvolutoryQuandle (FreeInvolutoryRack.of x) := by
      rw [Function.surjInv_eq toFreeInvolutoryQuandle_surjective, toFreeInvolutoryQuandle_of]
    change FreeInvolutoryRack.lift hQ ρ (s (of x)) = ρ x
    rw [apply_eq_of_toFreeInvolutoryQuandle_eq (FreeInvolutoryRack.lift hQ ρ) hs,
      FreeInvolutoryRack.lift_of]
  right_inv f := by
    let s : FreeInvolutoryQuandle X → FreeInvolutoryRack X :=
      Function.surjInv toFreeInvolutoryQuandle_surjective
    have hhom : FreeInvolutoryRack.lift hQ (f ∘ of) = f.comp toFreeInvolutoryQuandle :=
      FreeInvolutoryRack.hom_ext fun y ↦ by simp
    refine DFunLike.ext _ _ fun q ↦ ?_
    change FreeInvolutoryRack.lift hQ (f ∘ of) (s q) = f q
    rw [hhom, ShelfHom.comp_apply, Function.surjInv_eq toFreeInvolutoryQuandle_surjective]

@[simp, grind =] theorem lift_of {X : Type*} {Q : Type*} [Quandle Q] (hQ : Rack.IsInvolutory Q)
    (ρ : X → Q) (x : X) : lift hQ ρ (of x) = ρ x := congr_fun ((lift hQ).symm_apply_apply ρ) x
@[simp, grind =] theorem lift_symm_apply {X : Type*} {Q : Type*} [Quandle Q]
    (hQ : Rack.IsInvolutory Q) (f : FreeInvolutoryQuandle X →◃ Q) (x : X) :
    (lift hQ).symm f x = f (of x) := by rfl
@[simp, grind =] theorem lift_toFreeInvolutoryQuandle {X : Type*} {Q : Type*} [Quandle Q]
    (hQ : Rack.IsInvolutory Q) (ρ : X → Q) (r : FreeInvolutoryRack X) :
    lift hQ ρ (toFreeInvolutoryQuandle r) = FreeInvolutoryRack.lift hQ ρ r :=
  DFunLike.congr_fun
    (FreeInvolutoryRack.hom_ext fun x ↦ by simp : (lift hQ ρ).comp toFreeInvolutoryQuandle = _) r

/-- Universal property of `FreeInvolutoryQuandle X` over involutory quandles. -/
theorem existsUnique_hom {X : Type*} {Q : Type*} [Quandle Q] (hQ : Rack.IsInvolutory Q)
    (ρ : X → Q) : ∃! f : FreeInvolutoryQuandle X →◃ Q, f ∘ of = ρ :=
  (lift hQ).symm.bijective.existsUnique ρ

/-- Functoriality of `FreeInvolutoryQuandle` along `f : X → Y`. -/
noncomputable def map {X Y : Type*} (f : X → Y) :
    FreeInvolutoryQuandle X →◃ FreeInvolutoryQuandle Y :=
  ⟨fun q ↦ ⟨UniversalCoxeterGroup.map f q.val,
    let ⟨x, w, hw⟩ := q.isConj; ⟨f x, UniversalCoxeterGroup.map f w, by simp [hw]⟩⟩,
    by intro y x; ext; simp⟩

@[simp, grind =] theorem val_map {X Y : Type*} (f : X → Y) (q : FreeInvolutoryQuandle X) :
    (map f q).val = UniversalCoxeterGroup.map f q.val := by rfl
@[simp, grind =] theorem map_of {X Y : Type*} (f : X → Y) (x : X) :
    map f (of x) = of (f x) := by ext; simp

/-- Functorial quandle isomorphism `FreeInvolutoryQuandle X ≃◃ FreeInvolutoryQuandle Y`. -/
noncomputable def congr {X Y : Type*} (e : X ≃ Y) :
    FreeInvolutoryQuandle X ≃◃ FreeInvolutoryQuandle Y where
  toFun := map e; invFun := map e.symm; map_act' := (map e).map_act
  left_inv q := FreeInvolutoryQuandle.ext <|
    DFunLike.congr_fun (UniversalCoxeterGroup.hom_ext fun x ↦ by simp :
      (UniversalCoxeterGroup.map e.symm).comp (UniversalCoxeterGroup.map e) = .id _) q.val
  right_inv q := FreeInvolutoryQuandle.ext <|
    DFunLike.congr_fun (UniversalCoxeterGroup.hom_ext fun y ↦ by simp :
      (UniversalCoxeterGroup.map e).comp (UniversalCoxeterGroup.map e.symm) = .id _) q.val

@[simp, grind =] theorem congr_apply {X Y : Type*} (e : X ≃ Y) (q : FreeInvolutoryQuandle X) :
    congr e q = map e q := by rfl
@[simp, grind =] theorem congr_symm {X Y : Type*} (e : X ≃ Y) :
    (congr e).symm = congr e.symm := by rfl
end FreeInvolutoryQuandle

/-- A free involutory quandle basis of `Q` indexed by `ι`, given by `Q ≃◃ FreeInvolutoryQuandle ι`.
-/
structure FreeInvolutoryQuandleBasis (ι : Type*) (Q : Type*) [Quandle Q] where
  /-- Constructs a `FreeInvolutoryQuandleBasis` from `Q ≃◃ FreeInvolutoryQuandle ι`. -/
  ofRepr ::
  /-- Underlying quandle isomorphism `Q ≃◃ FreeInvolutoryQuandle ι`. -/
  repr : Q ≃◃ FreeInvolutoryQuandle ι

/-- Typeclass asserting that a quandle `Q : Type u` admits a `FreeInvolutoryQuandleBasis` in
`Type u`. -/
class IsFreeInvolutoryQuandle (Q : Type u) [Quandle Q] : Prop where
  /-- Existence of a free involutory quandle basis of `Q` indexed in `Type u`. -/
  nonempty_basis : ∃ (ι : Type u), Nonempty (FreeInvolutoryQuandleBasis ι Q)

namespace FreeInvolutoryQuandleBasis
section BasisAPI
variable {ι ι' Q Q' : Type*} [Quandle Q] [Quandle Q']

/-- Every quandle admitting a `FreeInvolutoryQuandleBasis` is automatically involutory. -/
theorem isInvolutory (b : FreeInvolutoryQuandleBasis ι Q) : Rack.IsInvolutory Q :=
  (Rack.isInvolutory_congr b.repr).mpr (FreeInvolutoryQuandle.isInvolutory ι)

/-- Coercion of a `FreeInvolutoryQuandleBasis ι Q` to its generator embedding `ι → Q`. -/
noncomputable instance instFunLike : FunLike (FreeInvolutoryQuandleBasis ι Q) ι Q where
  coe b i := b.repr.symm (FreeInvolutoryQuandle.of i)
  coe_injective := by
    rintro ⟨b⟩ ⟨b'⟩ hbb'
    have hhom : b.symm.toShelfHom = b'.symm.toShelfHom :=
      FreeInvolutoryQuandle.hom_ext (congr_fun hbb')
    have hsymm : b.symm = b'.symm := ShelfEquiv.ext fun x ↦ DFunLike.congr_fun hhom x
    rw [ofRepr.injEq, ← ShelfEquiv.symm_symm b, ← ShelfEquiv.symm_symm b', hsymm]

@[simp, grind =] theorem repr_apply_coe (b : FreeInvolutoryQuandleBasis ι Q) (i : ι) :
    b.repr (b i) = FreeInvolutoryQuandle.of i :=
  b.repr.apply_symm_apply (FreeInvolutoryQuandle.of i)

/-- Canonical basis of `FreeInvolutoryQuandle X` indexed by `X`. -/
noncomputable def ofFreeInvolutoryQuandle (X : Type*) :
    FreeInvolutoryQuandleBasis X (FreeInvolutoryQuandle X) :=
  ofRepr (.refl (FreeInvolutoryQuandle X))
@[simp, grind =] theorem ofFreeInvolutoryQuandle_apply {X : Type*} (x : X) :
    ofFreeInvolutoryQuandle X x = FreeInvolutoryQuandle.of x := by rfl

/-- Reindexes a `FreeInvolutoryQuandleBasis` along `e : ι ≃ ι'`. -/
protected noncomputable def reindex (b : FreeInvolutoryQuandleBasis ι Q) (e : ι ≃ ι') :
    FreeInvolutoryQuandleBasis ι' Q := ofRepr (b.repr.trans (FreeInvolutoryQuandle.congr e))
@[simp, grind =] theorem reindex_apply (b : FreeInvolutoryQuandleBasis ι Q) (e : ι ≃ ι')
    (i' : ι') : b.reindex e i' = b (e.symm i') := by
  apply (b.reindex e).repr.injective
  rw [repr_apply_coe]; symm
  change FreeInvolutoryQuandle.congr e (b.repr (b (e.symm i'))) = FreeInvolutoryQuandle.of i'
  simp

/-- Transports a `FreeInvolutoryQuandleBasis` along `e : Q ≃◃ Q'`. -/
protected noncomputable def map (b : FreeInvolutoryQuandleBasis ι Q) (e : Q ≃◃ Q') :
    FreeInvolutoryQuandleBasis ι Q' := ofRepr (e.symm.trans b.repr)
@[simp, grind =] theorem map_apply (b : FreeInvolutoryQuandleBasis ι Q) (e : Q ≃◃ Q') (i : ι) :
    b.map e i = e (b i) := by rfl

/-- Every `FreeInvolutoryQuandleBasis` is injective. -/
protected theorem injective (b : FreeInvolutoryQuandleBasis ι Q) : Function.Injective b :=
  b.repr.symm.injective.comp FreeInvolutoryQuandle.of_injective

/-- Universal lift equivalence `(ι → T) ≃ (Q →◃ T)` into an involutory quandle `T`. -/
noncomputable def lift (b : FreeInvolutoryQuandleBasis ι Q) {T : Type*} [Quandle T]
    (hT : Rack.IsInvolutory T) : (ι → T) ≃ (Q →◃ T) :=
  (FreeInvolutoryQuandle.lift hT).trans ⟨fun f ↦ f.comp b.repr.toShelfHom,
    fun f ↦ f.comp b.repr.symm.toShelfHom, fun f ↦ by ext q; simp, fun f ↦ by ext q; simp⟩

@[simp, grind =] theorem lift_apply_coe (b : FreeInvolutoryQuandleBasis ι Q) {T : Type*}
    [Quandle T] (hT : Rack.IsInvolutory T) (ρ : ι → T) (i : ι) : b.lift hT ρ (b i) = ρ i := by
  simp [lift]
@[simp, grind =] theorem lift_symm_apply (b : FreeInvolutoryQuandleBasis ι Q) {T : Type*}
    [Quandle T] (hT : Rack.IsInvolutory T) (f : Q →◃ T) (i : ι) :
    (b.lift hT).symm f i = f (b i) := by rfl
end BasisAPI

/-- Constructs a `FreeInvolutoryQuandleBasis X Q` from involutivity and the universal property. -/
noncomputable def ofUniqueLift {Q : Type u} [Quandle Q] (hQ : Rack.IsInvolutory Q)
    (X : Type u) (φ : X → Q)
    (h : ∀ {T : Type u} [Quandle T], Rack.IsInvolutory T →
      ∀ (ρ : X → T), ∃! f : Q →◃ T, f ∘ φ = ρ) :
    FreeInvolutoryQuandleBasis X Q :=
  let g : Q →◃ FreeInvolutoryQuandle X :=
    (h (FreeInvolutoryQuandle.isInvolutory X) FreeInvolutoryQuandle.of).choose
  let hg : ∀ x, g (φ x) = FreeInvolutoryQuandle.of x :=
    congr_fun (h (FreeInvolutoryQuandle.isInvolutory X) FreeInvolutoryQuandle.of).choose_spec.1
  let f : FreeInvolutoryQuandle X →◃ Q := FreeInvolutoryQuandle.lift hQ φ
  ofRepr
    { toFun := g, invFun := f, map_act' := g.map_act
      left_inv := fun q ↦ by
        have hu := (h hQ φ).choose_spec.2
        have hc : (f.comp g : Q →◃ Q) ∘ φ = φ := funext fun x ↦ by
          change f (g (φ x)) = φ x; rw [hg x, FreeInvolutoryQuandle.lift_of]
        exact DFunLike.congr_fun ((hu (f.comp g) hc).trans (hu (.id Q) rfl).symm) q
      right_inv := fun w ↦ DFunLike.congr_fun (FreeInvolutoryQuandle.hom_ext fun x ↦ by
        change g (f (FreeInvolutoryQuandle.of x)) = FreeInvolutoryQuandle.of x
        rw [FreeInvolutoryQuandle.lift_of, hg x] : g.comp f = .id (FreeInvolutoryQuandle X)) w }

/-- Any quandle admitting a `FreeInvolutoryQuandleBasis` satisfies `IsFreeInvolutoryQuandle`. -/
theorem isFreeInvolutoryQuandle {ι : Type*} {Q : Type u} [Quandle Q]
    (b : FreeInvolutoryQuandleBasis ι Q) : IsFreeInvolutoryQuandle Q :=
  ⟨Set.range b, ⟨b.reindex (Equiv.ofInjective b b.injective)⟩⟩
end FreeInvolutoryQuandleBasis

/-- Every free involutory quandle is involutory. -/
theorem IsFreeInvolutoryQuandle.isInvolutory (Q : Type u) [Quandle Q]
    [IsFreeInvolutoryQuandle Q] : Rack.IsInvolutory Q :=
  let ⟨_, ⟨b⟩⟩ := IsFreeInvolutoryQuandle.nonempty_basis (Q := Q); b.isInvolutory

/-- Every `FreeInvolutoryQuandle X` is a free involutory quandle. -/
instance FreeInvolutoryQuandle.instIsFreeInvolutoryQuandle (X : Type u) :
    IsFreeInvolutoryQuandle (FreeInvolutoryQuandle X) :=
  (FreeInvolutoryQuandleBasis.ofFreeInvolutoryQuandle X).isFreeInvolutoryQuandle

/-- Freeness of involutory quandles is preserved across quandle isomorphisms. -/
theorem IsFreeInvolutoryQuandle.ofShelfEquiv {Q₁ : Type*} {Q₂ : Type u} [Quandle Q₁] [Quandle Q₂]
    [IsFreeInvolutoryQuandle Q₁] (e : Q₁ ≃◃ Q₂) : IsFreeInvolutoryQuandle Q₂ :=
  let ⟨_, ⟨b⟩⟩ := IsFreeInvolutoryQuandle.nonempty_basis (Q := Q₁)
  (b.map e).isFreeInvolutoryQuandle

/-- Universal-property characterization of `IsFreeInvolutoryQuandle` in `Type u`. -/
theorem isFreeInvolutoryQuandle_iff_exists_universal {Q : Type u} [Quandle Q] :
    IsFreeInvolutoryQuandle Q ↔ Rack.IsInvolutory Q ∧
      ∃ (X : Type u) (φ : X → Q), Function.Injective φ ∧
        ∀ {T : Type u} [Quandle T], Rack.IsInvolutory T →
          ∀ (ρ : X → T), ∃! f : Q →◃ T, f ∘ φ = ρ :=
  ⟨fun hQ ↦ let ⟨X, ⟨b⟩⟩ := hQ.nonempty_basis
      ⟨b.isInvolutory, X, b, b.injective, fun hT ρ ↦ (b.lift hT).symm.bijective.existsUnique ρ⟩,
    fun ⟨hQ, X, φ, _, h⟩ ↦
      (FreeInvolutoryQuandleBasis.ofUniqueLift hQ X φ @h).isFreeInvolutoryQuandle⟩

end Papers.arxiv_2210_04274
end
