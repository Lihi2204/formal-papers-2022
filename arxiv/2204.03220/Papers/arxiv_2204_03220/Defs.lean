module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikken Prima Puspita, Indah Emilia
   Wijayanti, Budi Surodjo, "Continuous Comodules", arXiv:2204.03220,
   https://arxiv.org/abs/2204.03220v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Coalgebra.Comodule.End
public import PaperLib.Algebra.Coalgebra.Comodule.Essential
public import PaperLib.Algebra.Coalgebra.LeftComodule

/-!
# Core Definitions for Continuous Comodules (`arXiv:2204.03220v1`)

Shared paper-specific definitions and classes for Nikken Prima Puspita, Indah Emilia Wijayanti,
and Budi Surodjo, *Continuous Comodules* (`arXiv:2204.03220v1`,
`Continuous_Comodules.tex`), built on canonical `Mathlib`,
`TauCeti`, and `PaperLib.Algebra.Coalgebra` carriers strictly inside
`namespace Papers.arxiv_2204_03220`.
-/

public section

namespace Papers.arxiv_2204_03220

open TauCeti

universe u v w x

section CleanClasses
variable {R : Type u} {C : Type v} {M : Type w} {N : Type x} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]

section Right
variable [AddCommMonoid M] [Module R M] [Comodule R C M]
  [AddCommMonoid N] [Module R N] [Comodule R C N]

variable (R C M) in
/-- A right `C`-comodule `M` is *clean* if `TauCeti.Comodule.End R C M` is a clean ring. -/
class IsCleanComodule : Prop where
  /-- The comodule endomorphism semiring `Comodule.End R C M` is clean. -/
  isCleanRing_end : Ring.IsCleanRing (Comodule.End R C M)

@[grind =] theorem isCleanComodule_iff :
    IsCleanComodule R C M ↔ Ring.IsCleanRing (Comodule.End R C M) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

variable (R C M) in
theorem isCleanComodule_def : IsCleanComodule R C M = Ring.IsCleanRing (Comodule.End R C M) :=
  propext isCleanComodule_iff

/-- Conjugation by a comodule equivalence `e : Comodule.Equiv R C M N` induces a ring
isomorphism `Comodule.End R C M ≃+* Comodule.End R C N`. -/
def endRingEquiv (e : Comodule.Equiv R C M N) :
    Comodule.End R C M ≃+* Comodule.End R C N where
  toFun f := e.toHom.comp (f.comp e.symm.toHom)
  invFun g := e.symm.toHom.comp (g.comp e.toHom)
  left_inv f := by
    exact Comodule.Hom.ext fun m ↦ by
      simp only [Comodule.Hom.comp_apply, e.symm.toHom_apply, e.toHom_apply, e.symm_apply_apply]
  right_inv g := by
    exact Comodule.Hom.ext fun n ↦ by
      simp only [Comodule.Hom.comp_apply, e.toHom_apply, e.symm.toHom_apply, e.apply_symm_apply]
  map_mul' f₁ f₂ := by
    exact Comodule.Hom.ext fun n ↦ by
      simp only [Comodule.End.mul_apply, Comodule.Hom.comp_apply, e.toHom_apply,
        e.symm.toHom_apply, e.symm_apply_apply]
  map_add' f₁ f₂ := by
    exact Comodule.Hom.ext fun n ↦ by
      simp only [Comodule.Hom.add_apply, Comodule.Hom.comp_apply, map_add]

@[simp, grind =] theorem endRingEquiv_apply (e : Comodule.Equiv R C M N)
    (f : Comodule.End R C M) (n : N) : endRingEquiv e f n = e (f (e.symm n)) := by
  change (e.toHom.comp (f.comp e.symm.toHom)) n = e (f (e.symm n))
  rw [Comodule.Hom.comp_apply, Comodule.Hom.comp_apply, e.toHom_apply, e.symm.toHom_apply]

@[simp, grind =] theorem endRingEquiv_symm_apply (e : Comodule.Equiv R C M N)
    (g : Comodule.End R C N) (m : M) : (endRingEquiv e).symm g m = e.symm (g (e m)) := by
  change (e.symm.toHom.comp (g.comp e.toHom)) m = e.symm (g (e m))
  rw [Comodule.Hom.comp_apply, Comodule.Hom.comp_apply, e.symm.toHom_apply, e.toHom_apply]

end Right

section Left
variable [AddCommMonoid M] [Module R M] [Coalgebra.LeftComodule R C M]

variable (R C M) in
/-- A left `C`-comodule `M` is *clean* if `Coalgebra.LeftComodEnd R C M` is a clean ring. -/
class IsCleanLeftComodule : Prop where
  /-- The left comodule endomorphism semiring `Coalgebra.LeftComodEnd R C M` is clean. -/
  isCleanRing_end : Ring.IsCleanRing (Coalgebra.LeftComodEnd R C M)

@[grind =] theorem isCleanLeftComodule_iff :
    IsCleanLeftComodule R C M ↔ Ring.IsCleanRing (Coalgebra.LeftComodEnd R C M) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

variable (R C M) in
theorem isCleanLeftComodule_def :
    IsCleanLeftComodule R C M = Ring.IsCleanRing (Coalgebra.LeftComodEnd R C M) :=
  propext isCleanLeftComodule_iff

end Left

variable (R C) in
/-- An `R`-coalgebra `C` is *clean* if `Comodule.End R C C` is a clean ring. -/
class IsCleanCoalgebra : Prop where
  /-- The right self-comodule endomorphism semiring `Comodule.End R C C` is clean. -/
  isCleanRing_end : Ring.IsCleanRing (Comodule.End R C C)

@[grind =] theorem isCleanCoalgebra_iff :
    IsCleanCoalgebra R C ↔ Ring.IsCleanRing (Comodule.End R C C) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

variable (R C) in
theorem isCleanCoalgebra_def : IsCleanCoalgebra R C = Ring.IsCleanRing (Comodule.End R C C) :=
  propext isCleanCoalgebra_iff

end CleanClasses

section InvariantAndCoHopfian
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- A subcomodule `W` of `M` is `f`-invariant (`IsInvariant f W`) if `f w ∈ W` for all `w ∈ W`. -/
def IsInvariant (f : Comodule.End R C M) (W : Subcomodule R C M) : Prop := ∀ w ∈ W, f w ∈ W

theorem isInvariant_def (f : Comodule.End R C M) (W : Subcomodule R C M) :
    IsInvariant f W = (∀ w ∈ W, f w ∈ W) := by rfl

@[grind =] theorem isInvariant_iff {f : Comodule.End R C M} {W : Subcomodule R C M} :
    IsInvariant f W ↔ ∀ w ∈ W, f w ∈ W := by rfl

@[simp] theorem isInvariant_bot (f : Comodule.End R C M) :
    IsInvariant f (⊥ : Subcomodule R C M) := by
  intro w hw; rw [Subcomodule.mem_bot] at hw ⊢; rw [hw, map_zero]

@[simp] theorem isInvariant_top (f : Comodule.End R C M) :
    IsInvariant f (⊤ : Subcomodule R C M) := fun _ _ ↦ Subcomodule.mem_top _

/-- Binary joins of `f`-invariant subcomodules are `f`-invariant. -/
theorem IsInvariant.sup {f : Comodule.End R C M} {W₁ W₂ : Subcomodule R C M}
    (h₁ : IsInvariant f W₁) (h₂ : IsInvariant f W₂) : IsInvariant f (W₁ ⊔ W₂) := by
  rw [isInvariant_iff, Subcomodule.map_le_iff.symm, Subcomodule.map_sup]
  exact sup_le ((Subcomodule.map_le_iff.mpr h₁).trans le_sup_left)
    ((Subcomodule.map_le_iff.mpr h₂).trans le_sup_right)

/-- Restriction `f|_W : Comodule.End R C W` of `f` to an `f`-invariant subcomodule `W`. -/
noncomputable def restrict [Module.Flat R C] (f : Comodule.End R C M) {W : Subcomodule R C M}
    (hW : IsInvariant f W) : Comodule.End R C W :=
  (f.comp W.subtype).codRestrict W fun w ↦ by
    rw [Comodule.Hom.comp_apply, W.subtype_apply]; exact hW w.1 w.2

theorem restrict_def [Module.Flat R C] (f : Comodule.End R C M) {W : Subcomodule R C M}
    (hW : IsInvariant f W) :
    restrict f hW = (f.comp W.subtype).codRestrict W (fun w ↦ by
      rw [Comodule.Hom.comp_apply, W.subtype_apply]; exact hW w.1 w.2) := by rfl

@[simp, grind =] theorem coe_restrict_apply [Module.Flat R C] (f : Comodule.End R C M)
    {W : Subcomodule R C M} (hW : IsInvariant f W) (w : W) :
    ((restrict f hW w : W) : M) = f w.1 := by
  rw [restrict_def, Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply, W.subtype_apply]

/-- `f : Comodule.End R C M` is an *essential monomorphism* if `f` is injective and
`f.range.IsEssential`. -/
def IsEssentialMono (f : Comodule.End R C M) : Prop :=
  Function.Injective f ∧ f.range.IsEssential

theorem isEssentialMono_def (f : Comodule.End R C M) :
    IsEssentialMono f = (Function.Injective f ∧ f.range.IsEssential) := by rfl

@[grind =] theorem isEssentialMono_iff {f : Comodule.End R C M} :
    IsEssentialMono f ↔ Function.Injective f ∧ f.range.IsEssential := by rfl

variable (R C M) in
/-- A right `C`-comodule `M` is *co-Hopfian* if every injective endomorphism is surjective. -/
class IsCoHopfian : Prop where
  /-- Every injective right `C`-comodule endomorphism of `M` is surjective. -/
  surjective_of_injective : ∀ f : Comodule.End R C M, Function.Injective f → Function.Surjective f

@[grind =] theorem isCoHopfian_iff :
    IsCoHopfian R C M ↔ ∀ f : Comodule.End R C M, Function.Injective f → Function.Surjective f :=
  ⟨fun h ↦ h.surjective_of_injective, fun h ↦ ⟨h⟩⟩

variable (R C M) in
/-- A right `C`-comodule `M` is *essentially co-Hopfian* if every essential monomorphism is
surjective. -/
class IsEssentiallyCoHopfian : Prop where
  /-- Every essential monomorphism in `Comodule.End R C M` is surjective. -/
  surjective_of_isEssentialMono :
    ∀ f : Comodule.End R C M, IsEssentialMono f → Function.Surjective f

@[grind =] theorem isEssentiallyCoHopfian_iff :
    IsEssentiallyCoHopfian R C M ↔
      ∀ f : Comodule.End R C M, IsEssentialMono f → Function.Surjective f :=
  ⟨fun h ↦ h.surjective_of_isEssentialMono, fun h ↦ ⟨h⟩⟩

/-- Every co-Hopfian right `C`-comodule is essentially co-Hopfian. -/
instance IsCoHopfian.toIsEssentiallyCoHopfian [h : IsCoHopfian R C M] :
    IsEssentiallyCoHopfian R C M := ⟨fun f hf ↦ h.surjective_of_injective f hf.1⟩

variable (R C M) in
/-- Left `C*`-nonsingularity of `M`: no nonzero element of `M` is annihilated by an essential
left ideal `I` of `WithConv (C →ₗ[R] R)`. -/
class IsConvNonsingular : Prop where
  /-- If an essential left ideal `I` of `C*` annihilates `m : M`, then `m = 0`. -/
  eq_zero_of_isEssential_annihilator :
    ∀ m : M, ∀ I : Submodule (WithConv (C →ₗ[R] R)) (WithConv (C →ₗ[R] R)),
      TauCeti.IsEssential I →
        (∀ α ∈ I, Comodule.convolutionAction (R := R) (C := C) (M := M) α m = 0) → m = 0

@[grind =] theorem isConvNonsingular_iff : IsConvNonsingular R C M ↔
    ∀ m : M, ∀ I : Submodule (WithConv (C →ₗ[R] R)) (WithConv (C →ₗ[R] R)),
      TauCeti.IsEssential I →
        (∀ α ∈ I, Comodule.convolutionAction (R := R) (C := C) (M := M) α m = 0) → m = 0 :=
  ⟨fun h ↦ h.eq_zero_of_isEssential_annihilator, fun h ↦ ⟨h⟩⟩

end InvariantAndCoHopfian

section AlphaStarAndCleanPair
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

variable (R C M) in
/-- The `α*`-condition on `M`: `Coalgebra.alphaMap R C (M ⧸ convOrbit R C m)` is injective for
every `m ≠ 0`. -/
class HasAlphaStar : Prop where
  /-- Injectivity of `α_{M / (C* ⇀ m)}` for every nonzero `m : M`. -/
  alphaMap_quotient_injective :
    ∀ m : M, m ≠ 0 → Function.Injective (Coalgebra.alphaMap R C (M ⧸ Comodule.convOrbit R C m))

@[grind =] theorem hasAlphaStar_iff : HasAlphaStar R C M ↔
    ∀ m : M, m ≠ 0 → Function.Injective (Coalgebra.alphaMap R C (M ⧸ Comodule.convOrbit R C m)) :=
  ⟨fun h ↦ h.alphaMap_quotient_injective, fun h ↦ ⟨h⟩⟩

/-- Every right `C`-comodule over an `R`-projective coalgebra `C` satisfies `HasAlphaStar`. -/
instance instHasAlphaStarOfProjective [Module.Projective R C] : HasAlphaStar R C M :=
  ⟨fun _ _ ↦ Coalgebra.alphaMap_injective_of_projective⟩

variable (R C) in
/-- Under `[HasAlphaStar R C M]`, the cyclic orbit `C* ⇀ m` promoted to a right `C`-subcomodule. -/
noncomputable def orbitSubcomodule [HasAlphaStar R C M] (m : M) : Subcomodule R C M :=
  Subcomodule.ofSubmodule (Comodule.convOrbit R C m) fun x hx ↦ by
    by_cases hm : m = 0
    · subst hm; obtain ⟨f, rfl⟩ := Comodule.mem_convOrbit_iff.mp hx
      rw [map_zero, map_zero]; exact ⟨0, map_zero _⟩
    · have hmem := (Comodule.convOrbitSubcomodule R C m
        (HasAlphaStar.alphaMap_quotient_injective m hm)).coact_mem
        ((Comodule.mem_convOrbitSubcomodule_iff _).mpr hx)
      rwa [← Subcomodule.toSubmodule_carrier, Comodule.convOrbitSubcomodule_toSubmodule] at hmem

@[simp] theorem orbitSubcomodule_toSubmodule [HasAlphaStar R C M] (m : M) :
    (orbitSubcomodule R C m).toSubmodule = Comodule.convOrbit R C m := by rfl

@[simp, grind =] theorem mem_orbitSubcomodule_iff [HasAlphaStar R C M] {m x : M} :
    x ∈ orbitSubcomodule R C m ↔ x ∈ Comodule.convOrbit R C m := by rfl

/-- An element `(W, e) ∈ ξ_f` for `f : Comodule.End R C M`: an `f`-invariant subcomodule `W` and
an idempotent `e : Comodule.End R C W` such that `f|_W - e` is a unit in `Comodule.End R C W`. -/
structure CleanPair [Module.Flat R C] (f : Comodule.End R C M) where
  /-- The `f`-invariant right `C`-subcomodule `W` of `M`. -/
  subcomodule : Subcomodule R C M
  /-- The idempotent endomorphism `e : Comodule.End R C subcomodule`. -/
  idem : Comodule.End R C subcomodule
  /-- Invariance `f(W) ⊆ W` of `subcomodule` under `f`. -/
  isInvariant : IsInvariant f subcomodule
  /-- Idempotence `e * e = e` of `idem`. -/
  isIdempotent : IsIdempotentElem idem
  /-- Unit property of `f|_W - e` in `Comodule.End R C subcomodule`. -/
  isUnit_sub : IsUnit (restrict f isInvariant - idem)

namespace CleanPair
variable [Module.Flat R C]

@[ext (iff := false)]
theorem ext {f : Comodule.End R C M} {p q : CleanPair f} (h : p.subcomodule = q.subcomodule)
    (hidem : ∀ x : p.subcomodule, (p.idem x : M) = (q.idem ⟨x.1, h ▸ x.2⟩ : M)) : p = q := by
  rcases p with ⟨W, ep, hInvP, hIdemP, hUnitP⟩; rcases q with ⟨W', eq, hInvQ, hIdemQ, hUnitQ⟩
  dsimp only at h hidem; subst h; congr; ext x; exact hidem x

/-- Partial order on `CleanPair f`: subcomodule containment and idempotent restriction. -/
instance instPartialOrder (f : Comodule.End R C M) : PartialOrder (CleanPair f) where
  le p q := ∃ h : p.subcomodule ≤ q.subcomodule,
    ∀ x : p.subcomodule, (q.idem ⟨x.1, h x.2⟩ : M) = (p.idem x : M)
  le_refl p := by exact ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans p q r := by
    rintro ⟨hpq, he_pq⟩ ⟨hqr, he_qr⟩
    exact ⟨hpq.trans hqr, fun x ↦ (he_qr ⟨x.1, hpq x.2⟩).trans (he_pq x)⟩
  le_antisymm p q := by
    rintro ⟨hpq, he_pq⟩ ⟨hqp, _⟩
    exact ext (le_antisymm hpq hqp) fun x ↦ (he_pq x).symm

theorem le_def {f : Comodule.End R C M} (p q : CleanPair f) :
    (p ≤ q) = (∃ h : p.subcomodule ≤ q.subcomodule,
      ∀ x : p.subcomodule, (q.idem ⟨x.1, h x.2⟩ : M) = (p.idem x : M)) := by rfl

@[grind =] theorem le_iff {f : Comodule.End R C M} {p q : CleanPair f} :
    p ≤ q ↔ ∃ h : p.subcomodule ≤ q.subcomodule,
      ∀ x : p.subcomodule, (q.idem ⟨x.1, h x.2⟩ : M) = (p.idem x : M) := by rfl

/-- `CleanPair.subcomodule` is monotone with respect to `≤`. -/
theorem subcomodule_mono {f : Comodule.End R C M} {p q : CleanPair f} (h : p ≤ q) :
    p.subcomodule ≤ q.subcomodule := h.1

/-- Bottom element `(⊥, 0)` of `CleanPair f`. -/
noncomputable instance instOrderBot (f : Comodule.End R C M) : OrderBot (CleanPair f) where
  bot :=
    { subcomodule := ⊥, idem := 0, isInvariant := isInvariant_bot f
      isIdempotent := IsIdempotentElem.zero
      isUnit_sub := by
        exact Comodule.End.isUnit_iff_bijective.mpr
          ⟨fun x y _ ↦ Subtype.ext
              ((Subcomodule.mem_bot.mp x.2).trans (Subcomodule.mem_bot.mp y.2).symm),
            fun y ↦ ⟨0, Subtype.ext <| by
              rw [map_zero, ZeroMemClass.coe_zero, Subcomodule.mem_bot.mp y.2]⟩⟩ }
  bot_le p := by
    refine ⟨bot_le, fun x ↦ ?_⟩
    have hx0 : (⟨x.1, Subcomodule.le_def.mp bot_le x.2⟩ : p.subcomodule) = 0 :=
      Subtype.ext (Subcomodule.mem_bot.mp x.2)
    rw [hx0, map_zero, Comodule.Hom.zero_apply, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]

@[simp] theorem bot_subcomodule (f : Comodule.End R C M) : (⊥ : CleanPair f).subcomodule = ⊥ := by
  rfl

end CleanPair
end AlphaStarAndCleanPair

end Papers.arxiv_2204_03220
