module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan, "On the Irreducibility of
   the Krawtchouck Polynomials", arXiv:2212.07539, https://arxiv.org/abs/2212.07539. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.GaloisGroups.CompositeWreath
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Papers.arxiv_2212_07539.Parity
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.FieldTheory.GaloisGroups.Discriminant.Basic
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Wreath Product Galois Structure, Conjectures, and the `t = -1` Specialization
Formalizes `Gal_ℚ(K_m^{(δ, t)}(X^2)) ↪ S_2 ≀ S_m`, `E_m^{(δ, t)}`, the symmetric Galois
conjectures with non-square discriminant and `m ∈ {1, 2}`, and the `t = -1` two-power
specialization (`arXiv:2212.07539v1`, `main.tex`) under standard
Lean axioms.
-/

public section
namespace Papers.arxiv_2212_07539
open Finset MulAction Polynomial
open scoped IntermediateField
attribute [local instance] TauCeti.moduleNNRat Polynomial.Gal.splits_ℚ_ℂ

/-! ### 1. Wreath Product Embedding and Elementary 2-Group -/
private noncomputable abbrev U_ (m : ℕ) (δ : Fin 2) (t : ℚ) : ℚ[X] := underlyingKrawtchouk m δ t
private noncomputable abbrev cSq (m : ℕ) (δ : Fin 2) (t : ℚ) : ℚ[X] := (U_ m δ t).comp (X ^ 2)
private theorem dX2 : (X ^ 2 : ℚ[X]).natDegree ≠ 0 :=
  mt (natDegree_X_pow 2).symm.trans two_ne_zero
private theorem dX2p : 1 ≤ (X ^ 2 : ℚ[X]).natDegree := by rw [natDegree_X_pow]; omega
private noncomputable abbrev rc (m : ℕ) (δ : Fin 2) (t : ℚ) :=
  Gal.restrictComp (U_ m δ t) (X ^ 2) dX2
private theorem card_rs_C {q : ℚ[X]} (hq : q.Separable) :
    Fintype.card (q.rootSet ℂ) = q.natDegree := card_rootSet_eq_natDegree hq Gal.splits_ℚ_ℂ.out
/-- Surjectivity of Galois restriction from `K_m^{(δ, t)}(X^2)` to `K_m^{(δ, t)}`. -/
theorem restrictComp_underlyingKrawtchouk_surjective (m : ℕ) (δ : Fin 2) (t : ℚ)
    (hq0 : (X ^ 2 : ℚ[X]).natDegree ≠ 0 := mt (natDegree_X_pow 2).symm.trans two_ne_zero) :
    Function.Surjective (Polynomial.Gal.restrictComp (underlyingKrawtchouk m δ t) (X ^ 2) hq0) :=
  Gal.restrictComp_surjective_of_one_le_natDegree (U_ m δ t) (X ^ 2) dX2p hq0
/-- The kernel `E_m^{(δ, t)}` of Galois restriction from `K_m^{(δ, t)}(X^2)` to `K_m^{(δ, t)}`. -/
noncomputable def elementaryTwoGroup (m : ℕ) (δ : Fin 2) (t : ℚ) :
    Subgroup ((underlyingKrawtchouk m δ t).comp (X ^ 2)).Gal := (rc m δ t).ker
/-- Definitional expansion of `elementaryTwoGroup` as the kernel of `restrictComp`. -/
theorem elementaryTwoGroup_def (m : ℕ) (δ : Fin 2) (t : ℚ)
    (hq0 : (X ^ 2 : ℚ[X]).natDegree ≠ 0 := mt (natDegree_X_pow 2).symm.trans two_ne_zero) :
    elementaryTwoGroup m δ t =
      (Polynomial.Gal.restrictComp (underlyingKrawtchouk m δ t) (X ^ 2) hq0).ker := by rfl
/-- Membership in `elementaryTwoGroup m δ t` via `Polynomial.Gal.restrictComp`. -/
@[simp] theorem mem_elementaryTwoGroup_iff (m : ℕ) (δ : Fin 2) (t : ℚ)
    (σ : ((underlyingKrawtchouk m δ t).comp (X ^ 2)).Gal) : σ ∈ elementaryTwoGroup m δ t ↔
      Polynomial.Gal.restrictComp (underlyingKrawtchouk m δ t) (X ^ 2)
        (mt (natDegree_X_pow 2).symm.trans two_ne_zero) σ = 1 := by
  rw [elementaryTwoGroup_def, MonoidHom.mem_ker]
/-- `elementaryTwoGroup m δ t` is normal in `((underlyingKrawtchouk m δ t).comp (X ^ 2)).Gal`. -/
instance instNormalElementaryTwoGroup (m : ℕ) (δ : Fin 2) (t : ℚ) :
    (elementaryTwoGroup m δ t).Normal := by rw [elementaryTwoGroup_def]; infer_instance
/-- Quotient isomorphism `Gal_ℚ(K_m^{(δ, t)}(X^2)) ⧸ E_m^{(δ, t)} ≃* Gal_ℚ(K_m^{(δ, t)})`. -/
noncomputable def quotientElementaryTwoGroupMulEquiv (m : ℕ) (δ : Fin 2) (t : ℚ) :
    ((underlyingKrawtchouk m δ t).comp (X ^ 2)).Gal ⧸ elementaryTwoGroup m δ t ≃*
      (underlyingKrawtchouk m δ t).Gal :=
  (QuotientGroup.quotientMulEquivOfEq (elementaryTwoGroup_def m δ t)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (rc m δ t)
      (restrictComp_underlyingKrawtchouk_surjective m δ t dX2))
/-- Definitional expansion of `quotientElementaryTwoGroupMulEquiv`. -/
theorem quotientElementaryTwoGroupMulEquiv_def (m : ℕ) (δ : Fin 2) (t : ℚ)
    (hq0 : (X ^ 2 : ℚ[X]).natDegree ≠ 0 := mt (natDegree_X_pow 2).symm.trans two_ne_zero) :
    quotientElementaryTwoGroupMulEquiv m δ t =
      (QuotientGroup.quotientMulEquivOfEq (elementaryTwoGroup_def m δ t hq0)).trans
        (QuotientGroup.quotientKerEquivOfSurjective
          (Polynomial.Gal.restrictComp (underlyingKrawtchouk m δ t) (X ^ 2) hq0)
          (restrictComp_underlyingKrawtchouk_surjective m δ t hq0)) := by rfl
/-- Applying `quotientElementaryTwoGroupMulEquiv` to a coset evaluates `restrictComp`. -/
@[simp] theorem quotientElementaryTwoGroupMulEquiv_mk (m : ℕ) (δ : Fin 2) (t : ℚ)
    (σ : ((underlyingKrawtchouk m δ t).comp (X ^ 2)).Gal) :
    quotientElementaryTwoGroupMulEquiv m δ t (QuotientGroup.mk σ) =
      Polynomial.Gal.restrictComp (underlyingKrawtchouk m δ t) (X ^ 2)
        (mt (natDegree_X_pow 2).symm.trans two_ne_zero) σ := by
  rw [quotientElementaryTwoGroupMulEquiv_def, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]; rfl
private theorem one_le_of_irr {m : ℕ} {δ : Fin 2} {t : ℚ} (h : Irreducible (cSq m δ t)) :
    1 ≤ m := by
  by_contra hm; obtain rfl : m = 0 := by omega
  exact h.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by
    rw [degree_eq_natDegree h.ne_zero, natDegree_comp, natDegree_underlyingKrawtchouk,
      zero_mul]; rfl))
/-- Irreducibility of `K_m^{(δ, t)}(X^2)` implies irreducibility of `K_m^{(δ, t)}(X)`. -/
theorem irreducible_of_irreducible_underlyingKrawtchouk_comp_sq {m : ℕ} {δ : Fin 2} {t : ℚ}
    (hirr : Irreducible ((underlyingKrawtchouk m δ t).comp (X ^ 2))) :
    Irreducible (underlyingKrawtchouk m δ t) := (irreducible_comp_iff.mp hirr).1
private theorem adjSqLe (m : ℕ) (δ : Fin 2) (t : ℚ) (x : (cSq m δ t).rootSet
    (cSq m δ t).SplittingField) : ℚ⟮(x : (cSq m δ t).SplittingField) ^ 2⟯ ≤
      ℚ⟮(x : (cSq m δ t).SplittingField)⟯ :=
  IntermediateField.adjoin_simple_le_iff.mpr
    (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) 2)
/-- Block-orbit cardinality `m` of `ℚ(x^2)` in `Polynomial.intermediateFieldWreathHom`. -/
theorem natCard_intermediateFieldBlockOrbit_sq {m : ℕ} {δ : Fin 2} {t : ℚ}
    (hirr : Irreducible ((underlyingKrawtchouk m δ t).comp (X ^ 2)))
    (x : ((underlyingKrawtchouk m δ t).comp (X ^ 2)).rootSet
      ((underlyingKrawtchouk m δ t).comp (X ^ 2)).SplittingField) :
    Nat.card (Polynomial.intermediateFieldBlockOrbit ((underlyingKrawtchouk m δ t).comp (X ^ 2)) x
      ℚ⟮(x : ((underlyingKrawtchouk m δ t).comp (X ^ 2)).SplittingField) ^ 2⟯) = m := by
  have hp := irreducible_of_irreducible_underlyingKrawtchouk_comp_sq hirr
  rw [natCard_intermediateFieldBlockOrbit hirr hirr.separable x _ (adjSqLe m δ t x),
    IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ _), ← minpoly.eq_of_irreducible hp
      (by simpa [aeval_comp] using aeval_eq_zero_of_mem_rootSet x.2),
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero)),
    natDegree_underlyingKrawtchouk]
/-- Root-block cardinality `2` of `ℚ(x^2)` in `Polynomial.intermediateFieldWreathHom`. -/
theorem natCard_intermediateFieldRootBlock_sq {m : ℕ} {δ : Fin 2} {t : ℚ}
    (hirr : Irreducible ((underlyingKrawtchouk m δ t).comp (X ^ 2)))
    (x : ((underlyingKrawtchouk m δ t).comp (X ^ 2)).rootSet
      ((underlyingKrawtchouk m δ t).comp (X ^ 2)).SplittingField) :
    Nat.card (Polynomial.intermediateFieldRootBlock ((underlyingKrawtchouk m δ t).comp (X ^ 2)) x
      ℚ⟮(x : ((underlyingKrawtchouk m δ t).comp (X ^ 2)).SplittingField) ^ 2⟯) = 2 := by
  have hd := natDegree_eq_finrank_mul_finrank_of_le_adjoin hirr x _ (adjSqLe m δ t x)
  rw [← natCard_intermediateFieldBlockOrbit hirr hirr.separable x _ (adjSqLe m δ t x),
    natCard_intermediateFieldBlockOrbit_sq hirr x, ← natCard_intermediateFieldRootBlock
      hirr hirr.separable x _ (adjSqLe m δ t x), natDegree_comp, natDegree_underlyingKrawtchouk,
    natDegree_X_pow, mul_comm m 2] at hd
  have hm : 0 < m := one_le_of_irr hirr; exact (Nat.mul_left_inj hm.ne').mp hd.symm
/-- Injective wreath-product embedding `Gal_ℚ(K_m^{(δ, t)}(X^2)) ↪ S_2 ≀ S_m`. -/
theorem exists_injective_gal_to_wreathProduct_fin {m : ℕ} {δ : Fin 2} {t : ℚ}
    (hirr : Irreducible ((underlyingKrawtchouk m δ t).comp (X ^ 2))) :
    ∃ φ : ((underlyingKrawtchouk m δ t).comp (X ^ 2)).Gal →*
        TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin m), Function.Injective φ := by
  have hm := one_le_of_irr hirr
  obtain ⟨z, hz⟩ := (SplittingField.splits (cSq m δ t)).exists_eval_eq_zero (ne_of_gt (by
    rw [← natDegree_pos_iff_degree_pos, natDegree_map, natDegree_comp,
      natDegree_underlyingKrawtchouk, natDegree_X_pow]; positivity))
  let x : (cSq m δ t).rootSet (cSq m δ t).SplittingField :=
    ⟨z, (mem_rootSet_of_ne hirr.ne_zero).mpr (by rwa [aeval_def, ← eval_map])⟩
  let K := ℚ⟮(x : (cSq m δ t).SplittingField) ^ 2⟯; have hK := adjSqLe m δ t x
  have eB := Finite.equivFinOfCardEq (natCard_intermediateFieldRootBlock_sq hirr x)
  let mapB := TauCeti.WreathProduct.map
    (ι := intermediateFieldBlockOrbit (cSq m δ t) x K) eB.permCongrHom.toMonoidHom
  let congrO := TauCeti.WreathProduct.congr (D := Equiv.Perm (Fin 2))
    (Finite.equivFinOfCardEq (natCard_intermediateFieldBlockOrbit_sq hirr x))
  refine ⟨congrO.toMonoidHom.comp (mapB.comp (intermediateFieldWreathHom hirr
    hirr.separable x K hK)), fun _ _ h ↦ intermediateFieldWreathHom_injective hirr
      hirr.separable x K hK (SemidirectProduct.ext (funext fun c ↦ eB.permCongrHom.injective ?_)
        ?_)⟩
  · simpa [mapB] using congrArg (·.left c) (congrO.injective h)
  · simpa [mapB] using congrArg SemidirectProduct.right (congrO.injective h)
/-- Every element of `elementaryTwoGroup m δ t` has order dividing `2` under separability. -/
theorem pow_two_eq_one_of_mem_elementaryTwoGroup {m : ℕ} {δ : Fin 2} {t : ℚ}
    (hsep : ((underlyingKrawtchouk m δ t).comp (X ^ 2)).Separable)
    {g : ((underlyingKrawtchouk m δ t).comp (X ^ 2)).Gal}
    (hg : g ∈ elementaryTwoGroup m δ t) : g ^ 2 = 1 := by
  have hp0 := underlyingKrawtchouk_ne_zero m δ t
  suffices h : (⟨g, hg⟩ : (rc m δ t).ker) ^ 2 = 1 from congrArg Subtype.val h
  apply Gal.compKerToPiPerm_injective hp0 dX2; rw [map_pow, map_one]; funext β
  have hc : Nat.card (compRootFiber (q := (X ^ 2 : ℚ[X])) (E := (cSq m δ t).SplittingField)
      hp0 β) = 2 := by
    rw [natCard_compRootFiber hp0 dX2p (SplittingField.splits _) hsep β, natDegree_X_pow]
  rw [Pi.pow_apply, Pi.one_apply]; exact (Finite.equivFinOfCardEq hc).permCongrHom.injective
    (by rw [map_pow, map_one]; exact (by decide : ∀ π : Equiv.Perm (Fin 2), π ^ 2 = 1) _)
/-- `elementaryTwoGroup m δ t` is abelian under separability. -/
theorem mul_comm_of_mem_elementaryTwoGroup {m : ℕ} {δ : Fin 2} {t : ℚ}
    (hsep : ((underlyingKrawtchouk m δ t).comp (X ^ 2)).Separable)
    {g h : ((underlyingKrawtchouk m δ t).comp (X ^ 2)).Gal}
    (hg : g ∈ elementaryTwoGroup m δ t) (hh : h ∈ elementaryTwoGroup m δ t) : g * h = h * g := by
  have hi : ∀ {x}, x ∈ elementaryTwoGroup m δ t → x⁻¹ = x := fun hx ↦ inv_eq_of_mul_eq_one_right
    (by simpa [sq] using pow_two_eq_one_of_mem_elementaryTwoGroup hsep hx)
  rw [← hi (Subgroup.mul_mem _ hg hh), mul_inv_rev, hi hh, hi hg]
/-- `Nat.card (elementaryTwoGroup m δ t)` divides `2 ^ m` under separability. -/
theorem natCard_elementaryTwoGroup_dvd {m : ℕ} {δ : Fin 2} {t : ℚ}
    (hsep : ((underlyingKrawtchouk m δ t).comp (X ^ 2)).Separable) :
    Nat.card (elementaryTwoGroup m δ t) ∣ 2 ^ m := by
  rw [elementaryTwoGroup_def (hq0 := dX2)]; simpa [natDegree_X_pow,
    show (2 : ℕ).factorial = 2 from rfl, natDegree_underlyingKrawtchouk] using
    Gal.natCard_ker_restrictComp_dvd (underlyingKrawtchouk_ne_zero m δ t) dX2p hsep dX2

/-! ### 2. Symmetric Galois Conjectures, Discriminant Consequence, and Low Degrees -/
/-- Conjecture that every irreducible `underlyingKrawtchouk m δ t` over `ℚ` has full symmetric
Galois action on its complex roots. -/
def UnderlyingKrawtchoukGaloisConjecture : Prop :=
  ∀ (m : ℕ) (δ : Fin 2) (t : ℚ), Irreducible (underlyingKrawtchouk m δ t) →
    Function.Surjective (Polynomial.Gal.galActionHom (underlyingKrawtchouk m δ t) ℂ)
/-- Definitional expansion of `UnderlyingKrawtchoukGaloisConjecture`. -/
theorem underlyingKrawtchoukGaloisConjecture_def : UnderlyingKrawtchoukGaloisConjecture =
    ∀ (m : ℕ) (δ : Fin 2) (t : ℚ), Irreducible (underlyingKrawtchouk m δ t) →
      Function.Surjective (Polynomial.Gal.galActionHom (underlyingKrawtchouk m δ t) ℂ) := by rfl
/-- Logical equivalence unfolding `UnderlyingKrawtchoukGaloisConjecture`. -/
@[simp] theorem underlyingKrawtchoukGaloisConjecture_iff : UnderlyingKrawtchoukGaloisConjecture ↔
    ∀ (m : ℕ) (δ : Fin 2) (t : ℚ), Irreducible (underlyingKrawtchouk m δ t) →
      Function.Surjective (Polynomial.Gal.galActionHom (underlyingKrawtchouk m δ t) ℂ) := by
  rw [underlyingKrawtchoukGaloisConjecture_def]
/-- Equivalence with the `n = 2 * m + δ.val ≥ 1` indexing of the conjecture. -/
theorem underlyingKrawtchoukGaloisConjecture_iff_natIndex : UnderlyingKrawtchoukGaloisConjecture ↔
    ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ) (δ : Fin 2), n = 2 * m + δ.val → ∀ (t : ℚ),
      Irreducible (underlyingKrawtchouk m δ t) →
        Function.Surjective (Polynomial.Gal.galActionHom (underlyingKrawtchouk m δ t) ℂ) := by
  rw [underlyingKrawtchoukGaloisConjecture_iff]
  refine ⟨fun h _ _ m δ _ t hirr ↦ h m δ t hirr, fun h m δ t hirr ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · exact (hirr.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by
      rw [degree_eq_natDegree hirr.ne_zero, natDegree_underlyingKrawtchouk]; rfl))).elim
  · exact h (2 * m + δ.val) (by omega) m δ rfl t hirr
/-- Equivalence with isomorphism `(underlyingKrawtchouk m δ t).Gal ≃* Perm (rootSet ℂ)`. -/
theorem underlyingKrawtchoukGaloisConjecture_iff_nonempty_mulEquiv_perm_rootSet :
    UnderlyingKrawtchoukGaloisConjecture ↔
      ∀ (m : ℕ) (δ : Fin 2) (t : ℚ), Irreducible (underlyingKrawtchouk m δ t) →
        Nonempty ((underlyingKrawtchouk m δ t).Gal ≃*
          Equiv.Perm ((underlyingKrawtchouk m δ t).rootSet ℂ)) := by
  rw [underlyingKrawtchoukGaloisConjecture_iff]
  refine ⟨fun h m δ t hirr ↦ ⟨MulEquiv.ofBijective (Gal.galActionHom (U_ m δ t) ℂ)
    ⟨Gal.galActionHom_injective _ ℂ, h m δ t hirr⟩⟩, fun h m δ t hirr ↦ ?_⟩
  obtain ⟨e⟩ := h m δ t hirr; exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Gal.galActionHom_injective _ ℂ, Fintype.card_congr e.toEquiv⟩).2
/-- Equivalence with isomorphism `(underlyingKrawtchouk m δ t).Gal ≃* Equiv.Perm (Fin m)`. -/
theorem underlyingKrawtchoukGaloisConjecture_iff_nonempty_mulEquiv_perm_fin :
    UnderlyingKrawtchoukGaloisConjecture ↔
      ∀ (m : ℕ) (δ : Fin 2) (t : ℚ), Irreducible (underlyingKrawtchouk m δ t) →
        Nonempty ((underlyingKrawtchouk m δ t).Gal ≃* Equiv.Perm (Fin m)) := by
  rw [underlyingKrawtchoukGaloisConjecture_iff_nonempty_mulEquiv_perm_rootSet]
  refine forall₃_congr fun m δ t ↦ imp_congr_right fun h ↦ ?_
  have ep := Fintype.equivFinOfCardEq (α := (U_ m δ t).rootSet ℂ)
    (by rw [card_rs_C h.separable, natDegree_underlyingKrawtchouk])
  exact ⟨fun ⟨e⟩ ↦ ⟨e.trans ep.permCongrHom⟩, fun ⟨e⟩ ↦ ⟨e.trans ep.symm.permCongrHom⟩⟩
/-- Under `UnderlyingKrawtchoukGaloisConjecture`, irreducible `K_m^{(δ, t)}` (`m ≥ 2`) have
non-square discriminant in `ℚ`. -/
theorem not_isSquare_discr_of_underlyingKrawtchoukGaloisConjecture
    (hconj : UnderlyingKrawtchoukGaloisConjecture) {m : ℕ} (hm : 2 ≤ m) (δ : Fin 2) (t : ℚ)
    (hirr : Irreducible (underlyingKrawtchouk m δ t)) :
    ¬ IsSquare (underlyingKrawtchouk m δ t).discr := by
  classical
  let p := U_ m δ t; rw [hirr.separable.isSquare_discr_iff_sign_eq_one (by simp),
    Gal.sign_eq_one_iff_range_le_alternatingGroup p ℂ]; intro hle
  have : Nontrivial (p.rootSet ℂ) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [card_rs_C hirr.separable, natDegree_underlyingKrawtchouk]; omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne (p.rootSet ℂ)
  obtain ⟨σ, hσ⟩ := underlyingKrawtchoukGaloisConjecture_iff.mp hconj m δ t hirr (Equiv.swap a b)
  have hmem : Equiv.swap a b ∈ alternatingGroup (p.rootSet ℂ) := hle ⟨σ, hσ⟩
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap hab] at hmem
  exact absurd hmem (by decide)
/-- Unconditional verification of `UnderlyingKrawtchoukGaloisConjecture` in degree `m = 1`. -/
theorem surjective_galActionHom_underlyingKrawtchouk_one (δ : Fin 2) (t : ℚ)
    (hirr : Irreducible (underlyingKrawtchouk 1 δ t)) :
    Function.Surjective (Polynomial.Gal.galActionHom (underlyingKrawtchouk 1 δ t) ℂ) := by
  have : Subsingleton ((U_ 1 δ t).rootSet ℂ) := Fintype.card_le_one_iff_subsingleton.mp
    (by rw [card_rs_C hirr.separable, natDegree_underlyingKrawtchouk])
  exact fun _ ↦ ⟨1, Subsingleton.elim _ _⟩
private theorem natCard_gal_deg_two {q : ℚ[X]} (hirr : Irreducible q) (hdeg : q.natDegree = 2) :
    Nat.card q.Gal = 2 := by
  have hdvd : 2 ∣ Fintype.card q.Gal := by
    rw [← Nat.card_eq_fintype_card]; simpa [hdeg] using
      Gal.prime_degree_dvd_card hirr (hdeg ▸ Nat.prime_two)
  have hp : Fintype.card (Equiv.Perm (q.rootSet ℂ)) = 2 := by
    rw [Fintype.card_perm, card_rs_C hirr.separable, hdeg]; rfl
  have := hp ▸ Fintype.card_le_of_injective _ (Gal.galActionHom_injective q ℂ)
  have := Nat.le_of_dvd Fintype.card_pos hdvd; rw [Nat.card_eq_fintype_card]; omega
/-- Unconditional verification of `UnderlyingKrawtchoukGaloisConjecture` in degree `m = 2`. -/
theorem surjective_galActionHom_underlyingKrawtchouk_two (δ : Fin 2) (t : ℚ)
    (hirr : Irreducible (underlyingKrawtchouk 2 δ t)) :
    Function.Surjective (Polynomial.Gal.galActionHom (underlyingKrawtchouk 2 δ t) ℂ) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Gal.galActionHom_injective (U_ 2 δ t) ℂ, by
    rw [← Nat.card_eq_fintype_card, natCard_gal_deg_two hirr (natDegree_underlyingKrawtchouk 2 δ t),
      Fintype.card_perm, card_rs_C hirr.separable, natDegree_underlyingKrawtchouk]; rfl⟩).2

/-! ### 3. The `t = -1` Specialization: Eisenstein Irreducibility at `2` -/
/-- Primality of the ideal `(2)` in `ℤ`. -/
scoped instance instIsPrimeSpanTwoInt : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
private abbrev TwoLoc := Localization.AtPrime (Ideal.span {(2 : ℤ)})
private abbrev maxId := IsLocalRing.maximalIdeal TwoLoc
private theorem isUnit_primeCompl (y : (Ideal.span {(2 : ℤ)}).primeCompl) :
    IsUnit (algebraMap ℤ ℚ y.1) := IsUnit.mk0 _ fun h0 ↦
  y.2 (Ideal.mem_span_singleton.mpr ⟨0, by simpa using Int.cast_eq_zero.mp h0⟩)
/-- Canonical ring homomorphism embedding `Localization.AtPrime (Ideal.span {(2 : ℤ)})` into
`ℚ`. -/
noncomputable def twoLocalizationToRat : Localization.AtPrime (Ideal.span {(2 : ℤ)}) →+* ℚ :=
  IsLocalization.lift isUnit_primeCompl
/-- `twoLocalizationToRat` agrees with integer casting on `ℤ`. -/
theorem twoLocalizationToRat_algebraMap (z : ℤ) :
    twoLocalizationToRat (algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) z) =
      (z : ℚ) := by simp [twoLocalizationToRat]
/-- `twoLocalizationToRat` is injective. -/
theorem twoLocalizationToRat_injective : Function.Injective twoLocalizationToRat := by
  rw [twoLocalizationToRat, IsLocalization.lift_injective_iff]; intro a b
  rw [(FaithfulSMul.algebraMap_injective ℤ TwoLoc).eq_iff,
    (FaithfulSMul.algebraMap_injective ℤ ℚ).eq_iff]
private theorem choose_neg_one_sub {R : Type*} [CommRing R] [BinomialRing R] {n j : ℕ}
    (hjn : j ≤ n) :
    Ring.choose (-1 - (j : R)) (n - j) = (-1 : R) ^ (n - j) * (n.choose j : R) := by
  have hadd : ((j + 1 : ℕ) : R) + ((n - j : ℕ) : R) - 1 = (n : R) := by
    rw [← Nat.cast_add, show j + 1 + (n - j) = n + 1 by omega]; push_cast; ring
  have hpow : ∀ k : ℕ, ((Int.negOnePow (k : ℤ) : ℤ) : R) = (-1 : R) ^ k := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, Int.cast_neg, ih, pow_succ]; ring
  rw [show (-1 - (j : R)) = -(((j + 1 : ℕ) : R)) by push_cast; ring, Ring.choose_neg, hadd,
    Ring.choose_natCast, Nat.choose_symm hjn, Units.smul_def, zsmul_eq_mul, hpow]
private theorem coeff_zero_two_pow {k : ℕ} (hk : 1 ≤ k) :
    (binaryKrawtchouk (2 ^ k) (-1 : ℚ)).coeff 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have he : Even (2 ^ (m + 1)) := ⟨2 ^ m, by rw [pow_succ]; ring⟩
  rw [coeff_zero_binaryKrawtchouk]; simpa [he.neg_one_pow] using
    choose_neg_one_sub (R := ℚ) (Nat.zero_le (2 ^ (m + 1)))
private theorem padicVal_fac_le : ∀ {j : ℕ}, 1 ≤ j → padicValNat 2 j.factorial ≤ j - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro j; induction j using Nat.strong_induction_on with | ind j ih =>
  intro hj; rcases eq_or_lt_of_le hj with rfl | hj2; · rw [Nat.padicValNat_def]; simp
  · have hs := TauCeti.padicValNat_factorial_eq_add_sum 2 j 1
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, zero_add] at hs
    have := ih (j / 2) (Nat.div_lt_self (by omega) (by omega)) (by omega); omega
private theorem exists_loc_neg_two_pow {j : ℕ} (hj : 1 ≤ j) : ∃ r : TwoLoc, r ∈ maxId ∧
    ((∃ k, 1 ≤ k ∧ j = 2 ^ k) → r ∉ maxId ^ 2) ∧
    twoLocalizationToRat r = (-2 : ℚ) ^ j * (j.factorial : ℚ)⁻¹ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let v := padicValNat 2 j.factorial; have hv_le := padicVal_fac_le hj
  let u := ordCompl[2] j.factorial; have hfac : 2 ^ v * u = j.factorial := by
    simpa [u, v, Nat.factorization_def _ Nat.prime_two, Nat.padicValNat_def] using
      Nat.ordProj_mul_ordCompl_eq_self j.factorial 2
  let b : P.primeCompl := ⟨(u : ℤ), fun hm ↦ (mt Int.natCast_dvd_natCast.mp (Nat.not_dvd_ordCompl
    Nat.prime_two (Nat.factorial_ne_zero j))) (Ideal.mem_span_singleton.mp hm)⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, j - v = e + 1 := ⟨j - v - 1, by omega⟩
  let c : ℤ := (-1 : ℤ) ^ j * (2 : ℤ) ^ e; refine ⟨IsLocalization.mk' TwoLoc (2 * c) b, ?_, ?_, ?_⟩
  · have h2 : algebraMap ℤ TwoLoc 2 ∈ maxId := by
      dsimp only [maxId, TwoLoc]; rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
    rw [IsLocalization.mk'_eq_mul_mk'_one (x := 2 * c), _root_.map_mul, mul_assoc]
    exact Ideal.mul_mem_right _ maxId h2
  · rintro ⟨k, hk, rfl⟩ hmem2; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have : v = 2 ^ (m + 1) - 1 := by
      simpa [v] using TauCeti.sub_one_mul_padicValNat_factorial_pow 2 (m + 1)
    have he0 : e = 0 := by have := Nat.one_le_pow (m + 1) 2 (by omega); omega
    have hev : Even (2 ^ (m + 1)) := ⟨2 ^ m, by rw [pow_succ]; ring⟩
    have : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
      (by simpa [P] using Int.prime_two.irreducible)
    have ha : (2 * c : ℤ) ∈ P ^ 2 := by
      rw [← IsLocalization.AtPrime.under_maximalIdeal_pow P TwoLoc 2]
      change algebraMap ℤ TwoLoc (2 * c) ∈ maxId ^ 2
      rw [← IsLocalization.mk'_spec' TwoLoc (2 * c) b]; exact Ideal.mul_mem_left _ _ hmem2
    rw [show 2 * c = 2 by dsimp [c]; rw [he0, pow_zero, hev.neg_one_pow]; ring,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha; norm_num at ha
  · rw [twoLocalizationToRat, IsLocalization.lift_mk'_spec,
      show (2 * c : ℤ) = (-1 : ℤ) ^ j * (2 : ℤ) ^ (j - v) by dsimp [c]; rw [he, pow_succ]; ring]
    have hsp : (-2 : ℚ) ^ j = (-1 : ℚ) ^ j * (2 : ℚ) ^ (j - v) * (2 : ℚ) ^ v := by
      rw [mul_assoc, ← pow_add, show j - v + v = j by omega, ← mul_pow]; congr 1; ring
    have hfq : (j.factorial : ℚ) = (2 : ℚ) ^ v * (u : ℚ) := mod_cast hfac.symm
    have : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ordCompl_pos 2 (Nat.factorial_ne_zero j)).ne'
    have : (2 : ℚ) ^ v ≠ 0 := by positivity
    simp only [b, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_natCast]; rw [hsp, hfq]; field_simp
/-- Monic Eisenstein lift over `ℤ_{(2)}` of `(binaryKrawtchouk (2 ^ k) (-1 : ℚ)).reverse`. -/
theorem exists_isEisensteinAt_reverse_binaryKrawtchouk_two_pow_neg_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X], F.Monic ∧
      F.map twoLocalizationToRat = (binaryKrawtchouk (2 ^ k) (-1 : ℚ)).reverse ∧
      F.IsEisensteinAt
        (IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) := by
  let N := 2 ^ k; have hNp : 1 ≤ N := Nat.one_le_pow k 2 (by omega)
  let p : ℚ[X] := binaryKrawtchouk N (-1 : ℚ); have hp_c0 : p.coeff 0 = 1 := coeff_zero_two_pow hk
  choose r hr_m hr_ns hr_q using fun j (hj : 1 ≤ j) ↦ exists_loc_neg_two_pow hj
  let r₀ : ℕ → TwoLoc := fun j ↦ if hj : 1 ≤ j then r j hj else 0
  let cl : ℕ → TwoLoc := fun m ↦ ∑ j ∈ Finset.Ico m (N + 1), r₀ j *
    algebraMap ℤ TwoLoc ((-1 : ℤ) ^ (N - j) * (N.choose j : ℤ) * (descPochhammer ℤ j).coeff m)
  let F : TwoLoc[X] := X ^ N + ∑ i ∈ Finset.range N, C (cl (N - i)) * X ^ i
  have hslt : (∑ i ∈ Finset.range N, C (cl (N - i)) * X ^ i).degree < (X ^ N : TwoLoc[X]).degree :=
    (degree_X_pow (R := TwoLoc) N).symm ▸ (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff
      (WithBot.bot_lt_coe N)).mpr fun i hi ↦ (degree_C_mul_X_pow_le i _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)))
  have hFm : F.Monic := (monic_X_pow N).add_of_left hslt
  have hFd : F.natDegree = N := natDegree_eq_of_degree_eq_some
    ((degree_add_eq_left_of_degree_lt hslt).trans (degree_X_pow N))
  have hFc : ∀ {i : ℕ}, i < N → F.coeff i = cl (N - i) := fun {i} hi ↦ by
    dsimp only [F]; rw [coeff_add, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ (hi.ne h).elim,
      zero_add, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]; simp_rw [eq_comm (a := i)]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr hi)).elim]
  refine ⟨F, hFm, ?_, hFm.isEisensteinAt_of_mem_of_notMem (IsLocalRing.maximalIdeal.isMaximal
    TwoLoc).ne_top (fun {i} hi ↦ by
      rw [hFd] at hi; rw [hFc hi]; exact Ideal.sum_mem maxId fun j hj ↦ Ideal.mul_mem_right _
        maxId (by have hj1 : 1 ≤ j := (by omega : 1 ≤ N - i).trans (Finset.mem_Ico.mp hj).1
                  simp [r₀, hj1, hr_m j hj1])) (by
      rw [hFc (by omega), Nat.sub_zero]
      have hdp : (descPochhammer ℤ N).coeff N = 1 := by
        simpa [leadingCoeff, TauCeti.descPochhammer_natDegree] using
          (TauCeti.monic_descPochhammer (R := ℤ) N).leadingCoeff
      rw [show cl N = r N hNp by
        simp [cl, r₀, show Finset.Ico N (N + 1) = {N} by ext x; simp, hdp, hNp]]
      exact hr_ns N hNp ⟨k, hk, rfl⟩)⟩
  have hrd : p.reverse.natDegree = N := by rw [reverse_natDegree, natDegree_binaryKrawtchouk,
    natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hp_c0]; exact one_ne_zero)), Nat.sub_zero]
  ext i; rw [coeff_map]; rcases lt_trichotomy i N with hi | rfl | hi
  · rw [hFc hi, coeff_reverse, natDegree_binaryKrawtchouk, revAt_le hi.le]
    dsimp only [cl, p]; rw [map_sum, coeff_binaryKrawtchouk_eq_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_m := Finset.mem_Ico.mp hj; have hj1 : 1 ≤ j := by omega
    rw [_root_.map_mul, show twoLocalizationToRat (r₀ j) = (-2 : ℚ) ^ j * (j.factorial : ℚ)⁻¹ by
      simp [r₀, hj1, hr_q j hj1], twoLocalizationToRat_algebraMap,
      choose_neg_one_sub (R := ℚ) (Nat.lt_succ_iff.mp hj_m.2)]
    push_cast; simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
  · rw [← hFd, hFm.coeff_natDegree, map_one, hFd, coeff_reverse, natDegree_binaryKrawtchouk,
      revAt_le le_rfl, Nat.sub_self, hp_c0]
  · rw [coeff_eq_zero_of_natDegree_lt (hFd ▸ hi), map_zero,
      coeff_eq_zero_of_natDegree_lt (hrd ▸ hi)]
private theorem irr_of_irr_reverse {p : ℚ[X]} (hc0 : p.coeff 0 ≠ 0)
    (hirr : Irreducible p.reverse) : Irreducible p := by
  have hu : ∀ {q : ℚ[X]}, q.coeff 0 ≠ 0 → IsUnit q.reverse → IsUnit q := fun {q} hqc h ↦ by
    have hq0 : q ≠ 0 := fun h0 ↦ hqc (by simp [h0]); have hd0 := natDegree_eq_zero_of_isUnit h
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hqc), Nat.sub_zero] at hd0
    exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq0, hd0]; rfl)
  refine ⟨fun h ↦ hirr.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit h), reverse_C]
    exact isUnit_C.mpr (IsUnit.mk0 _ hc0)
  · have hab0 : a.coeff 0 * b.coeff 0 ≠ 0 := by rwa [← mul_coeff_zero, ← hab]
    exact (hirr.isUnit_or_isUnit (by rw [hab, reverse_mul_of_domain])).imp
      (hu (left_ne_zero_of_mul hab0)) (hu (right_ne_zero_of_mul hab0))
/-- Irreducibility of `binaryKrawtchouk (2 ^ k) (-1 : ℚ)` over `ℚ` for every `k : ℕ`. -/
theorem irreducible_binaryKrawtchouk_two_pow_neg_one (k : ℕ) :
    Irreducible (binaryKrawtchouk (2 ^ k) (-1 : ℚ)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pow_zero]; exact irreducible_of_degree_eq_one (by
      rw [degree_eq_natDegree (binaryKrawtchouk_ne_zero 1 (-1 : ℚ)), natDegree_binaryKrawtchouk]
      rfl)
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0; obtain ⟨F, hFm, hF_map, hF_eis⟩ :=
      exists_isEisensteinAt_reverse_binaryKrawtchouk_two_pow_neg_one hk
    let P : Ideal ℤ := Ideal.span {(2 : ℤ)}; have hc0 := coeff_zero_two_pow hk
    have hFi : Irreducible F := hF_eis.irreducible
      (IsLocalRing.maximalIdeal.isMaximal TwoLoc).isPrime hFm.isPrimitive (by
        have hd := congrArg natDegree hF_map
        rw [natDegree_map_eq_of_injective twoLocalizationToRat_injective, reverse_natDegree,
          natDegree_binaryKrawtchouk, natTrailingDegree_eq_zero.mpr
            (Or.inr (by rw [hc0]; exact one_ne_zero)), Nat.sub_zero] at hd
        have : 0 < 2 ^ k := by positivity
        omega)
    let _ : Algebra TwoLoc ℚ := twoLocalizationToRat.toAlgebra
    have : FaithfulSMul TwoLoc ℚ :=
      (faithfulSMul_iff_algebraMap_injective TwoLoc ℚ).mpr twoLocalizationToRat_injective
    have : IsFractionRing TwoLoc ℚ := IsFractionRing.of_field TwoLoc ℚ fun q ↦
      ⟨algebraMap ℤ TwoLoc q.num, algebraMap ℤ TwoLoc q.den,
        by change q = twoLocalizationToRat _ / twoLocalizationToRat _; simp [Rat.num_div_den]⟩
    have : IsIntegrallyClosed TwoLoc :=
      isIntegrallyClosed_of_isLocalization TwoLoc P.primeCompl P.primeCompl_le_nonZeroDivisors
    have hm := (hFm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hFi
    rw [show algebraMap TwoLoc ℚ = twoLocalizationToRat from rfl, hF_map] at hm
    exact irr_of_irr_reverse (by rw [hc0]; exact one_ne_zero) hm
private theorem irr_comp_X_add_C {p : ℚ[X]} (c : ℚ) (hirr : Irreducible p) :
    Irreducible (p.comp (X + C c)) := by
  have : Fact (Irreducible p) := ⟨hirr⟩; exact Polynomial.irreducible_comp hirr
    (irreducible_of_degree_eq_one
      (by rw [Polynomial.map_add, map_X, map_C, add_sub_assoc, ← map_sub, degree_X_add_C]))
/-- Irreducibility of `(underlyingKrawtchouk (2 ^ (k - 1)) 0 (-1 : ℚ)).comp (X ^ 2)` for
`k ≥ 1`. -/
theorem irreducible_underlyingKrawtchouk_two_pow_pred_comp_sq {k : ℕ} (hk : 1 ≤ k) :
    Irreducible ((underlyingKrawtchouk (2 ^ (k - 1)) 0 (-1 : ℚ)).comp (X ^ 2)) := by
  rcases k with _ | m; · omega
  simp only [Nat.add_sub_cancel]; rw [underlyingKrawtchouk_zero_comp_sq,
    show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ, mul_comm]]
  exact irr_comp_X_add_C _ (irreducible_binaryKrawtchouk_two_pow_neg_one (m + 1))
/-- Irreducibility of `underlyingKrawtchouk (2 ^ (k - 1)) 0 (-1 : ℚ)` for `k ≥ 1`. -/
theorem irreducible_underlyingKrawtchouk_two_pow_pred {k : ℕ} (hk : 1 ≤ k) :
    Irreducible (underlyingKrawtchouk (2 ^ (k - 1)) 0 (-1 : ℚ)) :=
  irreducible_of_irreducible_underlyingKrawtchouk_comp_sq
    (irreducible_underlyingKrawtchouk_two_pow_pred_comp_sq hk)

/-! ### 4. Three-Term Recurrence, Root Loci, and Non-Maximal 2-Rank at `t = -1` -/
/-- The shifted binary Krawtchouk polynomial `S_n(X) = K_n^{(-1)}(X - 1 / 2)` over `ℚ`. -/
noncomputable def shiftedBinaryKrawtchoukNegOne (n : ℕ) : ℚ[X] :=
  (binaryKrawtchouk n (-1 : ℚ)).comp (X - C (1 / 2 : ℚ))
private noncomputable abbrev S_ (n : ℕ) : ℚ[X] := shiftedBinaryKrawtchoukNegOne n
/-- Definitional expansion of `shiftedBinaryKrawtchoukNegOne`. -/
theorem shiftedBinaryKrawtchoukNegOne_def (n : ℕ) : shiftedBinaryKrawtchoukNegOne n =
    (binaryKrawtchouk n (-1 : ℚ)).comp (X - C (1 / 2 : ℚ)) := by rfl
/-- At `n = 0`, `shiftedBinaryKrawtchoukNegOne 0 = 1`. -/
@[simp] theorem shiftedBinaryKrawtchoukNegOne_zero : shiftedBinaryKrawtchoukNegOne 0 = 1 := by
  rw [shiftedBinaryKrawtchoukNegOne_def, binaryKrawtchouk_zero, one_comp]
/-- At `n = 1`, `shiftedBinaryKrawtchoukNegOne 1 = -C 2 * X`. -/
theorem shiftedBinaryKrawtchoukNegOne_one : shiftedBinaryKrawtchoukNegOne 1 = -C 2 * X := by
  apply Polynomial.funext; intro x; simp [shiftedBinaryKrawtchoukNegOne_def,
    eval_binaryKrawtchouk, krawtchoukEval_def, Finset.sum_range_succ]; ring
/-- Even parity specialization `(K_m^{(0, -1)}).comp (X^2) = shiftedBinaryKrawtchoukNegOne (2m)`.
-/
theorem underlyingKrawtchouk_zero_neg_one_comp_sq (m : ℕ) :
    (underlyingKrawtchouk m 0 (-1 : ℚ)).comp (X ^ 2) = shiftedBinaryKrawtchoukNegOne (2 * m) := by
  rw [underlyingKrawtchouk_zero_comp_sq, shiftedBinaryKrawtchoukNegOne_def]; congr 2; simp; ring
private def delannoySum (n m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), 2 ^ j * n.choose j * m.choose j
private theorem eval_neg_one_nat (n m : ℕ) :
    (binaryKrawtchouk n (-1 : ℚ)).eval (m : ℚ) = (-1 : ℚ) ^ n * (delannoySum n m : ℚ) := by
  rw [eval_binaryKrawtchouk, krawtchoukEval_def, delannoySum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hp : (-2 : ℚ) ^ j * (-1 : ℚ) ^ (n - j) = (-1 : ℚ) ^ n * (2 : ℚ) ^ j := by
    rw [show (-2 : ℚ) = 2 * (-1) by ring, mul_pow, mul_assoc, ← pow_add,
      Nat.add_sub_of_le hjn, mul_comm]
  rw [choose_neg_one_sub (R := ℚ) hjn, Ring.choose_natCast]; push_cast
  rw [show (2 - 1 : ℚ) = 1 by ring, one_pow, mul_one]
  linear_combination (n.choose j : ℚ) * (m.choose j : ℚ) * hp
private theorem delannoy_rec (d m : ℕ) :
    ((d + 2 : ℕ) : ℚ) * (delannoySum (d + 2) m : ℚ) = (2 * (m : ℚ) + 1) *
      (delannoySum (d + 1) m : ℚ) + ((d + 1 : ℕ) : ℚ) * (delannoySum d m : ℚ) := by
  let c : ℕ → ℕ → ℚ := fun k j ↦ (2 : ℚ) ^ j * (k.choose j : ℚ) * (m.choose j : ℚ)
  have hext : ∀ k ≤ d + 2, (delannoySum k m : ℚ) = ∑ j ∈ Finset.range (d + 3), c k j :=
    fun k hk ↦ by
      rw [delannoySum, Nat.cast_sum]; push_cast
      exact Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj ↦ by
        rw [Finset.mem_range] at hj; simp [Nat.choose_eq_zero_of_lt (by omega : k < j)]
  have hm_ch : ∀ j : ℕ, ((j : ℚ) + 1) * (m.choose (j + 1) : ℚ) =
      ((m : ℚ) - (j : ℚ)) * (m.choose j : ℚ) := fun j ↦ by
    by_cases hjm : j ≤ m
    · have hc : ((m.choose (j + 1) * (j + 1) : ℕ) : ℚ) = ((m.choose j * (m - j) : ℕ) : ℚ) :=
        mod_cast Nat.choose_succ_right_eq m j; push_cast [Nat.cast_sub hjm] at hc; linarith
    · simp [Nat.choose_eq_zero_of_lt (by omega : m < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : m < j)]
  let F : ℕ → ℚ := fun j ↦ (j : ℚ) * (2 : ℚ) ^ j * ((d + 1).choose (j - 1) : ℚ) * (m.choose j : ℚ)
  have htel : ∑ j ∈ Finset.range (d + 3), (F (j + 1) - F j) = 0 := by
    rw [Finset.sum_range_sub F (d + 3)]; simp [F]
  have hpt : ∑ j ∈ Finset.range (d + 3), ((((d + 2 : ℕ) : ℚ) * c (d + 2) j -
      (2 * (m : ℚ) + 1) * c (d + 1) j - ((d + 1 : ℕ) : ℚ) * c d j) + (F (j + 1) - F j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rcases j with _ | i; · simp [c, F, Nat.choose_one_right]; ring
      · have h1 : ((d : ℚ) + 1) * (d.choose i : ℚ) = ((d + 1).choose (i + 1) : ℚ) *
            ((i : ℚ) + 1) := mod_cast Nat.add_one_mul_choose_eq d i
        have h2 : ((d : ℚ) + 2) * ((d + 1).choose i : ℚ) = ((d + 2).choose (i + 1) : ℚ) *
            ((i : ℚ) + 1) := mod_cast Nat.add_one_mul_choose_eq (d + 1) i
        have hp1 : ((d + 1).choose (i + 1) : ℚ) = (d.choose i : ℚ) + (d.choose (i + 1) : ℚ) :=
          mod_cast Nat.choose_succ_succ d i
        have hp2 : ((d + 2).choose (i + 1) : ℚ) = ((d + 1).choose i : ℚ) +
            ((d + 1).choose (i + 1) : ℚ) := mod_cast Nat.choose_succ_succ (d + 1) i
        have hm1 := hm_ch (i + 1); dsimp only [c, F]
        simp only [Nat.add_sub_cancel, pow_succ _ (i + 1)]; push_cast at h2 hm1 ⊢
        linear_combination (2 : ℚ) ^ (i + 1) * (m.choose (i + 1) : ℚ) *
          (h1 + h2 + ((d : ℚ) + 1) * hp1 + ((d : ℚ) + (i : ℚ) + 3) * hp2) +
          2 * (2 : ℚ) ^ (i + 1) * ((d + 1).choose (i + 1) : ℚ) * hm1
  rw [Finset.sum_add_distrib, htel, add_zero, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← hext (d + 2) le_rfl,
    ← hext (d + 1) (by omega), ← hext d (by omega)] at hpt; linarith
/-- Three-term recurrence `(n + 1) S_{n + 1}(X) + 2 X S_n(X) - n S_{n - 1}(X) = 0` (`n ≥ 1`). -/
theorem shiftedBinaryKrawtchoukNegOne_recurrence {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℚ[X]) * shiftedBinaryKrawtchoukNegOne (n + 1) +
      C 2 * X * shiftedBinaryKrawtchoukNegOne n -
      (n : ℚ[X]) * shiftedBinaryKrawtchoukNegOne (n - 1) = 0 := by
  rcases n with _ | d; · omega
  simp only [Nat.add_sub_cancel]; let Q : ℚ[X] :=
    ((d + 2 : ℕ) : ℚ[X]) * S_ (d + 2) + C 2 * X * S_ (d + 1) - ((d + 1 : ℕ) : ℚ[X]) * S_ d
  suffices hQ : ∀ m : ℕ, Q.eval ((m : ℚ) + 1 / 2) = 0 by
    by_contra hne
    have h1 := Finset.card_le_card (s := (Finset.range (Q.natDegree + 1)).image
      (fun m : ℕ ↦ (m : ℚ) + 1 / 2)) (t := Q.roots.toFinset) fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]; exact hQ m
    rw [Finset.card_image_of_injOn (fun _ _ _ _ hab ↦ Nat.cast_injective (add_right_cancel hab)),
      Finset.card_range] at h1
    have := (Multiset.toFinset_card_le Q.roots).trans (card_roots' Q); omega
  intro m; dsimp only [Q]; simp only [eval_sub, eval_add, eval_mul, eval_natCast, eval_C, eval_X,
    shiftedBinaryKrawtchoukNegOne_def, eval_comp, add_sub_cancel_right, eval_neg_one_nat]
  rw [show (-1 : ℚ) ^ (d + 1) = -((-1 : ℚ) ^ d) by rw [pow_succ]; ring,
    show (-1 : ℚ) ^ (d + 2) = (-1 : ℚ) ^ d by rw [pow_add]; norm_num]
  linear_combination ((-1 : ℚ) ^ d) * delannoy_rec d m
/-- Constant term formula `(K_m^{(0, -1)}).coeff 0 = (2m)! / (4^m (m!)^2)`. -/
theorem coeff_zero_underlyingKrawtchouk_zero_neg_one (m : ℕ) :
    (underlyingKrawtchouk m 0 (-1 : ℚ)).coeff 0 =
      ((2 * m).factorial : ℚ) / (4 ^ m * (m.factorial : ℚ) ^ 2) := by
  have hev : ∀ k : ℕ, (U_ k 0 (-1 : ℚ)).coeff 0 = (S_ (2 * k)).eval 0 := fun k ↦ by
    simpa [coeff_zero_eq_eval_zero] using
      congrArg (·.eval 0) (underlyingKrawtchouk_zero_neg_one_comp_sq k)
  rw [hev]; induction m with | zero => simp | succ m ih =>
  have hrec := congrArg (·.eval 0)
    (shiftedBinaryKrawtchoukNegOne_recurrence (n := 2 * m + 1) (by omega))
  simp only [Nat.add_sub_cancel, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, eval_sub, eval_add,
    eval_mul, eval_natCast, eval_C, eval_X, mul_zero, zero_mul, add_zero, eval_zero,
    sub_eq_zero] at hrec
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : ((2 * (m + 1) : ℕ) : ℚ) ≠ 0)
  rw [hrec, ih, show 2 * (m + 1) = 2 * m + 2 by omega, Nat.factorial_succ (2 * m + 1),
    Nat.factorial_succ (2 * m), Nat.factorial_succ m, pow_succ 4 m]
  have := Nat.factorial_pos m; push_cast; field_simp; ring
private theorem sign_coeff_shifted (n : ℕ) : ∀ j : ℕ,
    0 ≤ (-1 : ℚ) ^ j * (S_ n).coeff j ∧
      (j ≤ n → Even (n - j) → 0 < (-1 : ℚ) ^ j * (S_ n).coeff j) := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro j; rcases n with _ | _ | d
  · rcases j with _ | i <;> simp [S_, coeff_one]
  · rw [S_, shiftedBinaryKrawtchoukNegOne_one]; rcases j with _ | _ | i
    · exact ⟨by simp, fun _ ⟨k, hk⟩ ↦ by omega⟩
    · norm_num
    · simp
  · have hrec := congrArg (·.coeff j)
      (shiftedBinaryKrawtchoukNegOne_recurrence (n := d + 1) (by omega))
    simp only [Nat.add_sub_cancel, coeff_sub, coeff_add, coeff_natCast_mul, mul_assoc,
      coeff_C_mul, coeff_zero, sub_eq_zero] at hrec
    have hd1 : (0 : ℚ) < ((d + 1 : ℕ) : ℚ) := by positivity
    have hd2 : (0 : ℚ) < ((d + 2 : ℕ) : ℚ) := by positivity
    rcases j with _ | i
    · simp only [pow_zero, one_mul, coeff_X_mul_zero, mul_zero, add_zero] at hrec ⊢
      obtain ⟨hnn, hpos⟩ := ih d (by omega) 0; refine ⟨by nlinarith, fun _ ⟨k, hk⟩ ↦ ?_⟩
      have := hpos (Nat.zero_le d) ⟨k - 1, by omega⟩; nlinarith
    · rw [coeff_X_mul] at hrec
      have heq : ((d + 2 : ℕ) : ℚ) * ((-1 : ℚ) ^ (i + 1) * (S_ (d + 2)).coeff (i + 1)) =
          2 * ((-1 : ℚ) ^ i * (S_ (d + 1)).coeff i) +
          ((d + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (i + 1) * (S_ d).coeff (i + 1)) := by
        rw [pow_succ (-1 : ℚ) i]; linear_combination (-1 : ℚ) ^ i * (-1 : ℚ) * hrec
      obtain ⟨h1n, h1p⟩ := ih (d + 1) (by omega) i; obtain ⟨h0n, _⟩ := ih d (by omega) (i + 1)
      have := mul_nonneg hd1.le h0n; refine ⟨by nlinarith, fun hj hev ↦ ?_⟩
      have := h1p (by omega) (by rwa [show d + 1 - i = d + 2 - (i + 1) by omega]); nlinarith
/-- Strict positivity of every coefficient `j ≤ m` of `underlyingKrawtchouk m 0 (-1 : ℚ)`. -/
theorem coeff_underlyingKrawtchouk_zero_neg_one_pos (m : ℕ) {j : ℕ} (hj : j ≤ m) :
    0 < (underlyingKrawtchouk m 0 (-1 : ℚ)).coeff j := by
  have hs := (sign_coeff_shifted (2 * m) (2 * j)).2 (by omega) ⟨m - j, by omega⟩
  rw [pow_mul, neg_one_sq, one_pow, one_mul, S_, shiftedBinaryKrawtchoukNegOne_def] at hs
  rw [coeff_underlyingKrawtchouk_of_le m 0 (-1 : ℚ) hj]; simpa [sub_eq_add_neg] using hs
private theorem eval_S_rec (z : ℂ) (d : ℕ) :
    ((d + 2 : ℕ) : ℂ) * aeval z (S_ (d + 2)) + 2 * z * aeval z (S_ (d + 1)) -
      ((d + 1 : ℕ) : ℂ) * aeval z (S_ d) = 0 := by
  simpa only [Nat.add_sub_cancel, map_sub, map_add, map_mul, map_natCast, aeval_X, map_zero,
    map_ofNat] using congrArg (aeval z)
    (shiftedBinaryKrawtchoukNegOne_recurrence (n := d + 1) (by omega))
private theorem re_mul_star_lt_zero {z : ℂ} (hz : z.re ≠ 0) (d : ℕ) :
    z.re * (aeval z (S_ (d + 1)) * starRingEnd ℂ (aeval z (S_ d))).re < 0 := by
  let s : ℕ → ℂ := fun k ↦ aeval z (S_ k); have hz2 : 0 < z.re * z.re := mul_self_pos.mpr hz
  induction d with
  | zero => dsimp [s, S_]; rw [shiftedBinaryKrawtchoukNegOne_zero,
      shiftedBinaryKrawtchoukNegOne_one]; simp; nlinarith
  | succ d ih =>
    have hq : 0 < Complex.normSq (s (d + 1)) := Complex.normSq_pos.mpr fun h0 ↦ by
      change s (d + 1) = 0 at h0; simp [s, h0] at ih
    have hm : ((d + 2 : ℕ) : ℂ) * (s (d + 2) * starRingEnd ℂ (s (d + 1))) =
        -2 * z * (Complex.normSq (s (d + 1)) : ℂ) +
        ((d + 1 : ℕ) : ℂ) * (s d * starRingEnd ℂ (s (d + 1))) := by
      rw [← Complex.mul_conj (s (d + 1))]
      linear_combination eval_S_rec z d * starRingEnd ℂ (s (d + 1))
    have hc1 : (s d * starRingEnd ℂ (s (d + 1))).re = (s (d + 1) * starRingEnd ℂ (s d)).re := by
      simp [Complex.mul_re]; ring
    have hre := congrArg Complex.re hm
    rw [Complex.add_re, Complex.re_mul_ofReal, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
      ← Complex.ofReal_natCast, Complex.re_ofReal_mul, show (-2 * z).re = -2 * z.re by simp, hc1]
      at hre
    have := congrArg (z.re * ·) hre; have hp1 : 0 ≤ ((d + 1 : ℕ) : ℝ) := by positivity
    have : 0 < 2 * (z.re * z.re) * Complex.normSq (s (d + 1)) := by positivity
    have : 0 < ((d + 2 : ℕ) : ℝ) := by positivity
    have := mul_nonpos_of_nonneg_of_nonpos hp1 ih.le; change _ < 0; nlinarith
private theorem wronskian_pos_of_re_zero {z : ℂ} (hz : z.re = 0) (k : ℕ) :
    0 < ((-1 : ℂ) ^ (k + 1) * (aeval z (derivative (S_ (k + 1))) * aeval z (S_ k) -
      aeval z (S_ (k + 1)) * aeval z (derivative (S_ k)))).re := by
  let u : ℕ → ℂ := fun n ↦ aeval z (S_ n); let v : ℕ → ℂ := fun n ↦ aeval z (derivative (S_ n))
  have hsz : starRingEnd ℂ z = -z := Complex.ext (by simp [hz]) (by simp)
  have hsu : ∀ n : ℕ, starRingEnd ℂ (u n) = (-1 : ℂ) ^ n * u n := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | d
    · simp [u, S_]
    · dsimp [u, S_]; rw [shiftedBinaryKrawtchoukNegOne_one]
      simp [map_neg, map_mul, map_ofNat, aeval_X, hsz]
    · have hr0 := eval_S_rec z d; have hr := congrArg (starRingEnd ℂ) hr0
      simp only [map_sub, map_add, map_mul, map_natCast, map_zero, map_ofNat, hsz] at hr
      dsimp only [u] at hr0 hr ⊢; rw [ih (d + 1) (by omega), ih d (by omega)] at hr
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : ((d + 2 : ℕ) : ℂ) ≠ 0)
      rw [show d + 1 + 1 = d + 2 by omega, show (-1 : ℂ) ^ (d + 2) = (-1 : ℂ) ^ d by
        rw [pow_add]; norm_num]
      rw [pow_succ (-1 : ℂ) d] at hr; linear_combination hr - (-1 : ℂ) ^ d * hr0
  let D : ℕ → ℂ := fun n ↦ v (n + 1) * u n - u (n + 1) * v n
  change 0 < ((-1 : ℂ) ^ (k + 1) * D k).re; induction k with
  | zero => dsimp [D, u, v, S_]; rw [shiftedBinaryKrawtchoukNegOne_zero,
      shiftedBinaryKrawtchoukNegOne_one]; simp
  | succ k ih =>
    have h1 := eval_S_rec z k; have h2 := congrArg (aeval z ∘ derivative)
      (shiftedBinaryKrawtchoukNegOne_recurrence (n := k + 1) (by omega))
    simp only [Function.comp_apply, Nat.add_sub_cancel, derivative_mul, derivative_natCast,
      derivative_ofNat, derivative_X, zero_mul, zero_add, mul_one, map_sub, map_add, map_mul,
      map_natCast, aeval_X, map_zero, map_ofNat] at h2
    have hD : ((k + 2 : ℕ) : ℂ) * ((-1 : ℂ) ^ (k + 2) * D (k + 1)) = 2 *
        (Complex.normSq (u (k + 1)) : ℂ) + ((k + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ (k + 1) * D k) := by
      dsimp [D, u, v] at h1 h2 ⊢; rw [← Complex.mul_conj (u (k + 1)), hsu (k + 1),
        show (-1 : ℂ) ^ (k + 2) = -((-1 : ℂ) ^ (k + 1)) by rw [pow_succ]; ring]
      linear_combination (-1 : ℂ) ^ (k + 1) * (aeval z (derivative (S_ (k + 1))) * h1 -
        aeval z (S_ (k + 1)) * h2)
    have hre := congrArg Complex.re hD
    rw [Complex.add_re, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
      Complex.ofReal_re] at hre
    have := Complex.normSq_nonneg (u (k + 1)); have : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have : 0 < ((k + 2 : ℕ) : ℝ) := by positivity
    change 0 < ((-1 : ℂ) ^ (k + 2) * D (k + 1)).re; nlinarith
/-- Every complex root of `shiftedBinaryKrawtchoukNegOne (2 * m)` is purely imaginary (`z.re = 0`
and `z.im ≠ 0`), and `shiftedBinaryKrawtchoukNegOne (2 * m)` is separable over `ℚ`. -/
theorem roots_shiftedBinaryKrawtchoukNegOne_two_mul_purely_imaginary (m : ℕ) :
    (shiftedBinaryKrawtchoukNegOne (2 * m)).Separable ∧
      ∀ z ∈ (shiftedBinaryKrawtchoukNegOne (2 * m)).rootSet ℂ, z.re = 0 ∧ z.im ≠ 0 := by
  rcases eq_or_ne m 0 with rfl | hm0; · simp [separable_one]
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 * m ≠ 0 by omega)
  let S := S_ (d + 1); rw [hd]
  have hre0 : ∀ {z : ℂ}, aeval z S = 0 → z.re = 0 := fun {z} hz0 ↦ by
    by_contra h; have := re_mul_star_lt_zero h d; simp [S, hz0] at this
  refine ⟨?_, fun z hz ↦ ?_⟩
  · by_contra hns; let Sc : ℂ[X] := S.map (algebraMap ℚ ℂ)
    rw [← separable_map (algebraMap ℚ ℂ), separable_def, ← EuclideanDomain.gcd_isUnit_iff] at hns
    obtain ⟨z, hz⟩ := (IsAlgClosed.splits (EuclideanDomain.gcd Sc
      (derivative Sc))).exists_eval_eq_zero (mt isUnit_iff_degree_eq_zero.mpr hns)
    have hdv : ∀ {q : ℂ[X]}, EuclideanDomain.gcd Sc (derivative Sc) ∣ q → q.eval z = 0 :=
      fun hq ↦ eval_eq_zero_of_dvd_of_eval_eq_zero hq hz
    have hu0 : aeval z S = 0 := by
      rw [aeval_def, ← eval_map]; exact hdv (EuclideanDomain.gcd_dvd_left _ _)
    have hv0 : aeval z (derivative S) = 0 := by
      rw [aeval_def, ← eval_map, ← derivative_map]; exact hdv (EuclideanDomain.gcd_dvd_right _ _)
    have hw := wronskian_pos_of_re_zero (hre0 hu0) d; simp [S, hu0, hv0] at hw
  · have hz0 := aeval_eq_zero_of_mem_rootSet hz; have hzr := hre0 hz0; refine ⟨hzr, fun hzi ↦ ?_⟩
    have hzz : z = 0 := Complex.ext hzr hzi; rw [hzz] at hz0
    have heq := congrArg (aeval (0 : ℂ)) (underlyingKrawtchouk_zero_neg_one_comp_sq m)
    rw [hd, hz0, aeval_comp, map_pow, aeval_X, zero_pow two_ne_zero, aeval_def, eval₂_at_zero,
      ← map_zero (algebraMap ℚ ℂ), (algebraMap ℚ ℂ).injective.eq_iff] at heq
    exact (coeff_underlyingKrawtchouk_zero_neg_one_pos m (Nat.zero_le m)).ne' heq
/-- Every complex root of `underlyingKrawtchouk m 0 (-1 : ℚ)` is a strictly negative real number,
and `underlyingKrawtchouk m 0 (-1 : ℚ)` has `m` distinct negative real roots. -/
theorem roots_underlyingKrawtchouk_zero_neg_one_neg_real (m : ℕ) :
    (∀ z ∈ (underlyingKrawtchouk m 0 (-1 : ℚ)).rootSet ℂ, z.im = 0 ∧ z.re < 0) ∧
      Fintype.card ((underlyingKrawtchouk m 0 (-1 : ℚ)).rootSet ℝ) = m ∧
      ∀ r ∈ (underlyingKrawtchouk m 0 (-1 : ℚ)).rootSet ℝ, r < 0 := by
  obtain ⟨hsep_S, him_S⟩ := roots_shiftedBinaryKrawtchoukNegOne_two_mul_purely_imaginary m
  let p := U_ m 0 (-1 : ℚ); have hp0 := underlyingKrawtchouk_ne_zero m 0 (-1 : ℚ)
  have hpc := underlyingKrawtchouk_zero_neg_one_comp_sq m
  have hnc : ∀ z ∈ p.rootSet ℂ, z.im = 0 ∧ z.re < 0 := fun z hz ↦ by
    obtain ⟨w, hw⟩ := (IsAlgClosed.splits (X ^ 2 - C z : ℂ[X])).exists_eval_eq_zero
      (by rw [degree_X_pow_sub_C two_pos z]; decide)
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hw
    obtain ⟨hre, him⟩ := him_S w (by
      rw [← hpc, mem_rootSet_of_ne (comp_ne_zero_of_ne_zero hp0 dX2p), aeval_comp, map_pow,
        aeval_X, hw]; exact aeval_eq_zero_of_mem_rootSet hz)
    rw [← hw, sq]; exact ⟨by simp [hre], by simpa [hre] using mul_self_pos.mpr him⟩
  have hsp_R : (p.map (algebraMap ℚ ℝ)).Splits :=
    Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) fun z hz ↦ by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hz
      exact ⟨z.re, Complex.ext rfl (hnc z ((mem_rootSet_of_ne hp0).mpr (by
        rw [aeval_def, ← eval_map]; exact (mem_roots (map_ne_zero hp0)).mp hz))).1.symm⟩
  refine ⟨hnc, by rw [card_rootSet_eq_natDegree ((hpc ▸ hsep_S).of_comp_left dX2p) hsp_R,
    natDegree_underlyingKrawtchouk], fun r hr ↦ by simpa using (hnc (r : ℂ) (by
      rw [mem_rootSet_of_ne hp0]; change aeval (IsScalarTower.toAlgHom ℚ ℝ ℂ r) p = 0
      rw [aeval_algHom_apply, aeval_eq_zero_of_mem_rootSet hr, map_zero])).2⟩
/-- For positive even `m`, `Nat.card (elementaryTwoGroup m 0 (-1 : ℚ))` divides `2 ^ (m - 1)`. -/
theorem natCard_elementaryTwoGroup_even_neg_one_dvd {m : ℕ} (hm : 1 ≤ m) (heven : Even m) :
    Nat.card (elementaryTwoGroup m 0 (-1 : ℚ)) ∣ 2 ^ (m - 1) := by
  classical
  let p := U_ m 0 (-1 : ℚ); have hp0 := underlyingKrawtchouk_ne_zero m 0 (-1 : ℚ)
  have hsep : (p.comp (X ^ 2)).Separable := (underlyingKrawtchouk_zero_neg_one_comp_sq m).symm ▸
    (roots_shiftedBinaryKrawtchoukNegOne_two_mul_purely_imaginary m).1
  let M := (p.comp (X ^ 2)).SplittingField; let α := p.rootSet M
  have hp_sp := Gal.splits_in_splittingField_of_comp p (X ^ 2) dX2
  have hps := hsep.of_comp_left dX2p
  have hcp : Fintype.card α = m := by
    dsimp [α]; rw [card_rootSet_eq_natDegree hps hp_sp, natDegree_underlyingKrawtchouk]
  let r : ℚ := ((2 * m).factorial : ℚ) / (4 ^ m * (m.factorial : ℚ))
  have hpr : ∏ ξ : α, (ξ : M) = (algebraMap ℚ M r) ^ 2 := by
    have hv := hp_sp.coeff_zero_eq_leadingCoeff_mul_prod_roots
    have hprod : (p.map (algebraMap ℚ M)).roots.prod = ∏ ξ : α, (ξ : M) := by
      rw [← Multiset.dedup_eq_self.mpr (nodup_roots hps.map), ← Multiset.toFinset_val,
        Finset.prod_val, Finset.prod_subtype (p.map (algebraMap ℚ M)).roots.toFinset
          (p := fun x ↦ x ∈ p.rootSet M) fun x ↦ by
            rw [Multiset.mem_toFinset, mem_roots (map_ne_zero hp0), IsRoot.def, eval_map,
              ← aeval_def, mem_rootSet_of_ne hp0]]; rfl
    rw [coeff_map, leadingCoeff_map_of_injective (algebraMap ℚ M).injective, natDegree_map,
      natDegree_underlyingKrawtchouk, heven.neg_one_pow, one_mul, hprod] at hv
    have hrat : p.coeff 0 = p.leadingCoeff * r ^ 2 := by
      dsimp only [p, r]; rw [coeff_zero_underlyingKrawtchouk_zero_neg_one,
        leadingCoeff_underlyingKrawtchouk]
      simp only [Fin.val_zero, add_zero, Algebra.algebraMap_self, RingHom.id_apply]
      have h4 : (-2 : ℚ) ^ (2 * m) = 4 ^ m := by rw [pow_mul, show (-2 : ℚ) ^ 2 = 4 by norm_num]
      have := Nat.factorial_pos (2 * m); have := Nat.factorial_pos m; rw [h4]; field_simp
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap ℚ M).injective).mpr
      (leadingCoeff_ne_zero.mpr hp0)) (hv.symm.trans (by
        have := congrArg (algebraMap ℚ M) hrat; rwa [map_mul, map_pow] at this))
  choose θ hθ using nonempty_compRootFiber_of_splits_map_comp (q := (X ^ 2 : ℚ[X])) (E := M)
    hp0 dX2p (SplittingField.splits _)
  have hθ2 : ∀ ξ : α, (θ ξ : M) ^ 2 = (ξ : M) := fun ξ ↦ by
    simpa [map_pow, aeval_X] using (mem_compRootFiber_iff_aeval hp0 ξ (θ ξ)).mp (hθ ξ)
  let P : M := ∏ ξ : α, (θ ξ : M)
  have hP2 : P ^ 2 = (algebraMap ℚ M r) ^ 2 := by
    dsimp [P]; rw [← Finset.prod_pow, ← hpr]; exact Finset.prod_congr rfl fun ξ _ ↦ hθ2 ξ
  have hPn : P ≠ 0 := fun h0 ↦ pow_ne_zero 2 ((map_ne_zero_iff _ (algebraMap ℚ M).injective).mpr
    (by positivity : r ≠ 0)) (by rw [← hP2, h0, zero_pow two_ne_zero])
  let K := (rc m 0 (-1 : ℚ)).ker; let sf : K → α → ℤˣ :=
    fun σ ξ ↦ if σ.1 (θ ξ : M) = (θ ξ : M) then 1 else -1
  have hact : ∀ (σ : K) (ξ : α), σ.1 (θ ξ : M) = ((sf σ ξ : ℤ) : M) * (θ ξ : M) := fun σ ξ ↦ by
    have hpm : σ.1 (θ ξ : M) = (θ ξ : M) ∨ σ.1 (θ ξ : M) = -(θ ξ : M) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hθ2 ξ,
        (Gal.mem_ker_restrictComp_iff_forall_rootSet dX2 σ.1).mp σ.2 ξ])
    dsimp only [sf]; split_ifs with h <;> [simp [h]; simp [hpm.resolve_left h]]
  let sh : K →* (α → ℤˣ) :=
    { toFun := sf
      map_one' := funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ (h (AlgEquiv.one_apply _)).elim
      map_mul' := fun σ τ ↦ funext fun ξ ↦ Units.ext <| Int.cast_injective (α := M) <|
        mul_right_cancel₀ (Finset.prod_ne_zero_iff.mp hPn ξ (Finset.mem_univ ξ)) <| by
          have h1 := hact (σ * τ) ξ; have h2 := hact σ ξ; have h3 := hact τ ξ
          change σ.1 (τ.1 (θ ξ : M)) = _ at h1; rw [h3, _root_.map_mul, map_intCast, h2] at h1
          rw [Pi.mul_apply, Units.val_mul, Int.cast_mul]; linear_combination -h1 }
  have hsinj : Function.Injective sh := fun σ τ hab ↦ Subtype.ext <| by
    ext z hz; rw [mem_rootSet_of_ne (comp_ne_zero_of_ne_zero hp0 dX2p), aeval_comp, map_pow,
      aeval_X] at hz
    let ξ : α := ⟨z ^ 2, (mem_rootSet_of_ne hp0).mpr hz⟩
    have hθe : σ.1 (θ ξ : M) = τ.1 (θ ξ : M) := by
      rw [hact σ ξ, hact τ ξ, show sf σ ξ = sf τ ξ from congrFun hab ξ]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hθ2 ξ).symm with hze | hze <;>
      [rw [hze, hθe]; rw [hze, map_neg, map_neg, hθe]]
  have hp1 : ∀ σ : K, ∏ ξ : α, sh σ ξ = 1 := fun σ ↦ by
    let cu : ℤˣ →* M := (Int.castRingHom M).toMonoidHom.comp (Units.coeHom ℤ)
    have hPf : σ.1 P = P := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hP2 with hP | hP
      · rw [hP]; exact σ.1.commutes r
      · rw [hP, map_neg]; exact neg_inj.mpr (σ.1.commutes r)
    have hmP : σ.1 P = cu (∏ ξ : α, sh σ ξ) * P := by
      dsimp [P]; rw [map_prod, map_prod cu, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun ξ _ ↦ hact σ ξ
    rw [hPf] at hmP; exact Units.ext <| Int.cast_injective (α := M) <|
      mul_right_cancel₀ hPn (by simpa [cu] using hmP.symm)
  obtain ⟨ξ₀⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let res : K →* ({ξ : α // ξ ≠ ξ₀} → ℤˣ) :=
    { toFun := fun σ ξ ↦ sh σ ξ.1, map_one' := funext fun _ ↦ by rw [map_one]; rfl
      map_mul' := fun _ _ ↦ funext fun _ ↦ by rw [map_mul]; rfl }
  have hri : Function.Injective res := fun σ τ h ↦ hsinj <| funext fun ξ ↦ by
    by_cases hξ : ξ = ξ₀
    · subst hξ
      have hs := (Finset.mul_prod_erase Finset.univ (sh σ) (Finset.mem_univ ξ)).trans (hp1 σ)
      have ht := (Finset.mul_prod_erase Finset.univ (sh τ) (Finset.mem_univ ξ)).trans (hp1 τ)
      have he : ∏ x ∈ Finset.univ.erase ξ, sh σ x = ∏ x ∈ Finset.univ.erase ξ, sh τ x :=
        Finset.prod_congr rfl fun x hx ↦ congrFun h ⟨x, Finset.ne_of_mem_erase hx⟩
      exact mul_right_cancel (he ▸ hs.trans ht.symm)
    · exact congrFun h ⟨ξ, hξ⟩
  have hcc : Nat.card ({ξ : α // ξ ≠ ξ₀} → ℤˣ) = 2 ^ (m - 1) := by
    rw [Nat.card_fun, show Nat.card ℤˣ = 2 by rw [Nat.card_eq_fintype_card]; decide,
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq ξ₀, hcp]
  rw [elementaryTwoGroup_def (hq0 := dX2), ← hcc]; exact Subgroup.card_dvd_of_injective res hri
/-- For `k ≥ 2`, `Nat.card (elementaryTwoGroup (2 ^ (k - 1)) 0 (-1))` divides
`2 ^ (2 ^ (k - 1) - 1)`. -/
theorem natCard_elementaryTwoGroup_two_pow_pred_dvd {k : ℕ} (hk : 2 ≤ k) :
    Nat.card (elementaryTwoGroup (2 ^ (k - 1)) 0 (-1 : ℚ)) ∣ 2 ^ (2 ^ (k - 1) - 1) :=
  natCard_elementaryTwoGroup_even_neg_one_dvd (Nat.one_le_pow _ 2 (by omega))
    ⟨2 ^ (k - 2), by rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring⟩
/-- For `k ≥ 2`, `elementaryTwoGroup (2 ^ (k - 1)) 0 (-1 : ℚ)` has order `< 2 ^ (2 ^ (k - 1))`. -/
theorem natCard_elementaryTwoGroup_two_pow_pred_lt {k : ℕ} (hk : 2 ≤ k) :
    Nat.card (elementaryTwoGroup (2 ^ (k - 1)) 0 (-1 : ℚ)) < 2 ^ (2 ^ (k - 1)) :=
  (Nat.le_of_dvd (by positivity) (natCard_elementaryTwoGroup_two_pow_pred_dvd hk)).trans_lt
    (Nat.pow_lt_pow_right (by omega) (Nat.sub_lt (Nat.one_le_pow _ 2 (by omega)) one_pos))
/-- For `k ≥ 1`, `elementaryTwoGroup (2 ^ k) 0 (-1 : ℚ)` has order `< 2 ^ (2 ^ k)`. -/
theorem natCard_elementaryTwoGroup_two_pow_lt {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (elementaryTwoGroup (2 ^ k) 0 (-1 : ℚ)) < 2 ^ (2 ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (Nat.le_of_dvd (by positivity) (natCard_elementaryTwoGroup_even_neg_one_dvd
    (Nat.one_le_pow _ 2 (by omega)) ⟨2 ^ m, by rw [pow_succ]; ring⟩)).trans_lt
    (Nat.pow_lt_pow_right (by omega) (Nat.sub_lt (Nat.one_le_pow _ 2 (by omega)) one_pos))
/-- Sharpness at `k = 1` (`m = 1`): `elementaryTwoGroup 1 0 (-1 : ℚ)` has maximal order `2`. -/
theorem natCard_elementaryTwoGroup_one_zero_neg_one :
    Nat.card (elementaryTwoGroup 1 0 (-1 : ℚ)) = 2 := by
  let p := U_ 1 0 (-1 : ℚ); let f := p.comp (X ^ 2)
  have hfc : Nat.card f.Gal = 2 := natCard_gal_deg_two
    (irreducible_underlyingKrawtchouk_two_pow_pred_comp_sq (k := 1) le_rfl)
    (by dsimp [f, p]; rw [natDegree_comp, natDegree_underlyingKrawtchouk, natDegree_X_pow])
  have : Unique p.Gal := Gal.uniqueGalOfSplits p (Splits.of_degree_le_one
    (degree_le_natDegree.trans_eq (by dsimp [p]; rw [natDegree_underlyingKrawtchouk]; rfl)))
  have hq : Nat.card (f.Gal ⧸ elementaryTwoGroup 1 0 (-1 : ℚ)) = 1 := by
    rw [Nat.card_congr (quotientElementaryTwoGroupMulEquiv 1 0 (-1 : ℚ)).toEquiv, Nat.card_unique]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (elementaryTwoGroup 1 0 (-1 : ℚ))
  change Nat.card f.Gal = Nat.card (f.Gal ⧸ elementaryTwoGroup 1 0 (-1 : ℚ)) * _ at hlag
  rw [hfc, hq, one_mul] at hlag; exact hlag.symm

end Papers.arxiv_2212_07539
