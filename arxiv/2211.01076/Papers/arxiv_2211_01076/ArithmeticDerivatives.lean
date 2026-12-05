module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh S Thakur, "Fermat-Wilson
   Supercongruences, arithmetic derivatives and strange factorizations", arXiv:2211.01076,
   https://arxiv.org/abs/2211.01076v1, DOI: https://doi.org/10.5802/jtnb.1285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PrincipalIdealDomain

import PaperLib.Algebra.Polynomial.HasseDeriv
import PaperLib.FieldTheory.Finite.IrreducibleCount
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.Polynomial.DivX

/-!
# Arithmetic Derivatives, Residue Fields, and Elementary Properties

Formalization of Sections 2–3 (basic definitions, residue fields, Teichmüller representatives, the
usual derivative, Fermat quotients, Teichmüller difference quotients, and Remarks (I)–(V)) of
Dinesh S. Thakur, *Fermat-Wilson Supercongruences, arithmetic derivatives and strange
factorizations*, Journal de Théorie des Nombres de Bordeaux (2024), `arXiv:2211.01076`.

## Main declarations

* `IsWieferich`, `isWieferich_iff`, `isWieferich_C`, `isWieferich_iff_dvd_fermatQuotient`,
  `pow_natCard_pow_eq_self_iff`: Wieferich primes base `a` in `K[X]` and constant
  characterization.
* `ResField`, `teichmullerRep`, `resFieldField`, `finite_resField`, `natCard_resField_eq`,
  `eval_map_teichmullerRep`, `minpoly_teichmullerRep`, `map_eq_prod_teichmullerRep_pow`: residue
  field and Teichmüller representative `θ`.
* `fermatQuotient`, `fermatQuotientLinearMap`, `fermatQuotientExt`,
  `fermatQuotientExtLinearMap`: Fermat quotient derivatives on `K[X]` and `L[X]`, divisibility,
  and scalar-extension compatibility.
* `teichDiffQuot`, `teichDiffQuotLinearMap`, `teichDiffQuotIter`, `teichDiffQuotIterLinearMap`,
  `taylor_teichDiffQuot`, `taylor_teichDiffQuotIter`: Teichmüller difference quotient `a^{[i]}`
  and its Taylor–`divX` bridge.
* `derivative_comp_C_mul_X_add_C`, `fermatQuotient_comp_C_mul_X_add_C`,
  `fermatQuotientExt_comp_C_mul_X_add_C`, `teichDiffQuot_comp_C_mul_X_add_C`,
  `teichDiffQuotIter_comp_C_mul_X_add_C`: dependence of all three arithmetic derivatives on the
  generator `t ↦ α * t + β` only through the leading sign `α` (Remark 3.4(I)).
* Linearity, restriction, constant/`p`-power vanishing, degree formulas, explicit summation
  expansions, and evaluation at `θ` for all three derivatives (Remarks (I)–(V)), plus
  `arithmeticDerivatives_nonvacuity_zmod_three`.

## Source correspondence

* `main.tex` (Section 2, lines 116–129; Section 3, lines 135–164):
  * Section 2: `ResField`, `teichmullerRep`, `resFieldField`, `finite_resField`,
    `natCard_resField_eq`, `eval_map_teichmullerRep`, `minpoly_teichmullerRep`,
    `map_eq_prod_teichmullerRep_pow`, `pow_natCard_pow_eq_self_iff`, `IsWieferich`,
    `isWieferich_def`, `isWieferich_iff`, `isWieferich_C`,
    `isWieferich_iff_dvd_fermatQuotient`.
  * Subsections 3.1–3.3: `derivative`, `fermatQuotient`, `fermatQuotientExt`,
    `dvd_pow_natCard_pow_sub_self`, `mul_fermatQuotient_eq`,
    `map_dvd_pow_natCard_pow_sub_self`, `mul_fermatQuotientExt_eq`, `map_fermatQuotient`,
    `teichDiffQuot`, `teichDiffQuotLinearMap`, `teichDiffQuotIter`, `X_sub_C_mul_teichDiffQuot`,
    `taylor_teichDiffQuot`, `taylor_teichDiffQuotIter`.
  * Subsection 3.4 (Remarks (I)–(V)):
    * (I): `fermatQuotientLinearMap`, `fermatQuotientExtLinearMap`, `teichDiffQuotLinearMap`,
      `teichDiffQuotIterLinearMap`, `derivative_mem_range_map`,
      `fermatQuotientExt_mem_range_map`, `map_fermatQuotient`,
      `derivative_comp_C_mul_X_add_C`, `fermatQuotient_comp_C_mul_X_add_C`,
      `fermatQuotientExt_comp_C_mul_X_add_C`, `teichDiffQuot_comp_C_mul_X_add_C`,
      `teichDiffQuotIter_comp_C_mul_X_add_C`.
    * (II): `fermatQuotient_C`, `fermatQuotientExt_C`, `teichDiffQuot_C`, `teichDiffQuotIter_C`,
      `derivative_pow_char`, `fermatQuotient_pow_char`, `dvd_fermatQuotient_pow_char`,
      `aeval_teichmullerRep_fermatQuotient_pow_char`, `fermatQuotientExt_pow_char`,
      `map_dvd_fermatQuotientExt_pow_char`, `eval_fermatQuotientExt_pow_char_eq_zero`,
      `eval_teichDiffQuot_pow_char_eq_zero`.
    * (III): `degree_derivative_le_sub_one` (complementing Mathlib's `degree_derivative_le` and
      `natDegree_derivative_le`), `degree_derivative_lt_iff_char_dvd`,
      `natDegree_fermatQuotient`, `natDegree_fermatQuotientExt`, `natDegree_teichDiffQuot`,
      `natDegree_teichDiffQuotIter`.
    * (IV): `derivative_eq_sum_range`, `fermatQuotient_eq_sum_range`,
      `fermatQuotientExt_eq_sum_range`, `teichDiffQuot_X_pow`, `teichDiffQuot_eq_sum_range`.
    * (V): `eval_teichDiffQuot_eq_eval_derivative`, `eval_teichDiffQuotIter_eq_eval_hasseDeriv`,
      `eval_teichDiffQuotIter_X_pow`, `factorial_mul_eval_teichDiffQuotIter`.
  * Concrete witness: `arithmeticDerivatives_nonvacuity_zmod_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_01076

open Polynomial
open scoped Nat

section Section2

/-- A polynomial `℘ : K[X]` over a field `K` is a Wieferich prime base `a` (or
`a`-Wieferich) when `℘ ^ 2 ∣ a ^ (Nat.card K ^ ℘.natDegree) - a`. -/
def IsWieferich (K : Type*) [Field K] (℘ a : K[X]) : Prop :=
  ℘ ^ 2 ∣ a ^ (Nat.card K ^ ℘.natDegree) - a

/-- Unfolding identity for `IsWieferich`. -/
theorem isWieferich_def (K : Type*) [Field K] (℘ a : K[X]) :
    IsWieferich K ℘ a = (℘ ^ 2 ∣ a ^ (Nat.card K ^ ℘.natDegree) - a) := rfl

/-- Characterization of `IsWieferich`. -/
@[simp, grind =]
theorem isWieferich_iff (K : Type*) [Field K] (℘ a : K[X]) :
    IsWieferich K ℘ a ↔ ℘ ^ 2 ∣ a ^ (Nat.card K ^ ℘.natDegree) - a := Iff.rfl

/-- Over a finite field `K` and for `d ≥ 1`, a polynomial `a : K[X]` satisfies
`a ^ (Nat.card K ^ d) = a` if and only if `a` is a constant `C c`. -/
theorem pow_natCard_pow_eq_self_iff {K : Type*} [Field K] [Finite K] {d : ℕ} (hd : 1 ≤ d)
    (a : K[X]) : a ^ (Nat.card K ^ d) = a ↔ ∃ c : K, a = C c := by
  let _ := Fintype.ofFinite K
  constructor
  · intro ha
    rcases eq_or_ne a 0 with rfl | ha0
    · exact ⟨0, C_0.symm⟩
    · have hdeg_eq : Nat.card K ^ d * a.natDegree = a.natDegree := by
        have h := congrArg Polynomial.natDegree ha
        rwa [natDegree_pow' (pow_ne_zero _ (leadingCoeff_ne_zero.mpr ha0))] at h
      have hq : 1 < Nat.card K ^ d := Nat.one_lt_pow (Nat.ne_of_gt hd) Finite.one_lt_card
      have ha_deg : a.natDegree = 0 := by
        by_contra hne
        exact (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hne) hq).ne hdeg_eq.symm
      exact ⟨a.coeff 0, eq_C_of_natDegree_eq_zero ha_deg⟩
  · rintro ⟨c, rfl⟩
    rw [← C_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]

/-- Every polynomial `℘ : K[X]` over a finite field `K` is `C c`-Wieferich for every constant
`c : K`. -/
theorem isWieferich_C (K : Type*) [Field K] [Finite K] (℘ : K[X]) (c : K) :
    IsWieferich K ℘ (C c) := by
  let _ := Fintype.ofFinite K
  have hc : c ^ (Nat.card K ^ ℘.natDegree) = c := by
    rw [Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
  rw [isWieferich_iff, ← C_pow, hc, sub_self]
  exact dvd_zero _

/-- The residue ring `K[X] ⧸ Ideal.span {℘}` of a polynomial `℘ : K[X]`; when `K` is a field and
`℘` is irreducible, this is the residue field of `℘`. -/
abbrev ResField (K : Type*) [CommRing K] (℘ : K[X]) : Type _ := K[X] ⧸ Ideal.span {℘}

/-- The Teichmüller representative of `X` modulo `℘` in `ResField K ℘`. -/
noncomputable def teichmullerRep (K : Type*) [CommRing K] (℘ : K[X]) : ResField K ℘ :=
  Ideal.Quotient.mk (Ideal.span {℘}) X

/-- Unfolding identity for `teichmullerRep`. -/
theorem teichmullerRep_def (K : Type*) [CommRing K] (℘ : K[X]) :
    teichmullerRep K ℘ = Ideal.Quotient.mk (Ideal.span {℘}) X := rfl

/-- Evaluating `a : K[X]` at `teichmullerRep K ℘` equals the quotient class of `a`. -/
theorem aeval_teichmullerRep {K : Type*} [CommRing K] (℘ a : K[X]) :
    aeval (teichmullerRep K ℘) a = Ideal.Quotient.mk (Ideal.span {℘}) a := by
  have hhom : aeval (teichmullerRep K ℘) = Ideal.Quotient.mkₐ K (Ideal.span {℘}) := by
    ext; simp [teichmullerRep_def]
  exact congrArg (fun f : K[X] →ₐ[K] ResField K ℘ ↦ f a) hhom

/-- When `℘ : K[X]` is irreducible over a field `K`, `ResField K ℘` is a field. -/
@[instance_reducible]
noncomputable def resFieldField {K : Type*} [Field K] {℘ : K[X]} (hirr : Irreducible ℘) :
    Field (ResField K ℘) :=
  let _ : (Ideal.span {℘}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  Ideal.Quotient.field (Ideal.span {℘})

/-- When `K` is a finite field and `℘ ≠ 0`, `ResField K ℘` is finite. -/
theorem finite_resField {K : Type*} [Field K] [Finite K] {℘ : K[X]} (h℘ : ℘ ≠ 0) :
    Finite (ResField K ℘) := by
  rcases Nat.eq_zero_or_pos ℘.natDegree with hdeg | hdeg
  · have hu : IsUnit ℘ :=
      isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree h℘, hdeg]; rfl)
    have _ : Subsingleton (ResField K ℘) :=
      Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hu)
    exact Finite.of_subsingleton
  · have _ : Module.Finite K (ResField K ℘) :=
      Module.finite_of_finrank_pos (by rw [finrank_quotient_span_eq_natDegree]; exact hdeg)
    exact Module.finite_of_finite K

/-- Over a field `K`, for any nonzero `℘ : K[X]`, `ResField K ℘` has cardinality
`Nat.card K ^ ℘.natDegree`. -/
theorem natCard_resField_eq {K : Type*} [Field K] {℘ : K[X]} (h℘ : ℘ ≠ 0) :
    Nat.card (ResField K ℘) = Nat.card K ^ ℘.natDegree := by
  rcases Nat.eq_zero_or_pos ℘.natDegree with hdeg | hdeg
  · have hu : IsUnit ℘ :=
      isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree h℘, hdeg]; rfl)
    have _ : Subsingleton (ResField K ℘) :=
      Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hu)
    let _ : Unique (ResField K ℘) := ⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩
    rw [Nat.card_unique, hdeg, pow_zero]
  · have _ : Module.Finite K (ResField K ℘) :=
      Module.finite_of_finrank_pos (by rw [finrank_quotient_span_eq_natDegree]; exact hdeg)
    rw [Module.natCard_eq_pow_finrank (K := K) (V := ResField K ℘),
      finrank_quotient_span_eq_natDegree]

/-- The Teichmüller representative `teichmullerRep K ℘` is a root of `℘` over `ResField K ℘`. -/
theorem eval_map_teichmullerRep (K : Type*) [CommRing K] (℘ : K[X]) :
    (℘.map (algebraMap K (ResField K ℘))).eval (teichmullerRep K ℘) = 0 := by
  rw [eval_map_algebraMap, aeval_teichmullerRep, Ideal.Quotient.mk_singleton_self]

/-- For a monic irreducible polynomial `℘ : K[X]` over a field `K`, `℘` is the minimal polynomial
of `teichmullerRep K ℘` over `K`. -/
theorem minpoly_teichmullerRep {K : Type*} [Field K] {℘ : K[X]}
    (hmon : ℘.Monic) (hirr : Irreducible ℘) :
    minpoly K (teichmullerRep K ℘) = ℘ := by
  have hmax : (Ideal.span {℘}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  have _ : Nontrivial (ResField K ℘) := Ideal.Quotient.nontrivial_iff.mpr hmax.ne_top
  refine (minpoly.eq_of_irreducible_of_monic hirr ?_ hmon).symm
  rw [aeval_teichmullerRep, Ideal.Quotient.mk_singleton_self]

/-- Over a finite field `K`, for a monic irreducible `℘ : K[X]` of degree `d`, the image of `℘`
in `(ResField K ℘)[X]` factors as `∏ i ∈ Finset.range d, (X - C (θ ^ (Nat.card K ^ i)))`. -/
theorem map_eq_prod_teichmullerRep_pow {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hmon : ℘.Monic) (hirr : Irreducible ℘) :
    ℘.map (algebraMap K (ResField K ℘)) =
      ∏ i ∈ Finset.range ℘.natDegree,
        (X - C (teichmullerRep K ℘ ^ (Nat.card K ^ i))) := by
  let _ : Field (ResField K ℘) := resFieldField hirr
  have _ : Finite (ResField K ℘) := finite_resField hirr.ne_zero
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite (ResField K ℘)
  set θ : ResField K ℘ := teichmullerRep K ℘
  set q : ℕ := Nat.card K
  set d : ℕ := ℘.natDegree
  have hθpow : θ ^ (q ^ d) = θ := by
    have hcard_res : Fintype.card (ResField K ℘) = q ^ d := by
      rw [Fintype.card_eq_nat_card, natCard_resField_eq hirr.ne_zero]
    simpa only [← hcard_res] using FiniteField.pow_card θ
  have hinj : Set.InjOn (fun i : ℕ ↦ θ ^ (q ^ i)) (Finset.range d) := by
    intro i hi j hj hij
    dsimp only at hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    wlog hle : i ≤ j generalizing i j
    · exact (this hj hi hij.symm (le_of_not_ge hle)).symm
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    exfalso
    set m : ℕ := j - i
    have hm_pos : 0 < m := Nat.sub_pos_of_lt hlt
    have hm_lt : m < d := by omega
    have hpow_eq : θ ^ (q ^ m) = θ := by
      have h1 : (θ ^ (q ^ i)) ^ (q ^ (d - i)) = θ := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hi.le, hθpow]
      have h2 : (θ ^ (q ^ j)) ^ (q ^ (d - i)) = θ ^ (q ^ m) := by
        have hij_add : j + (d - i) = d + m := by omega
        rw [← pow_mul, ← pow_add, hij_add, pow_add, pow_mul, hθpow]
      calc θ ^ (q ^ m) = (θ ^ (q ^ j)) ^ (q ^ (d - i)) := h2.symm
        _ = (θ ^ (q ^ i)) ^ (q ^ (d - i)) := by rw [hij]
        _ = θ := h1
    have hdvd_X : ℘ ∣ X ^ (q ^ m) - X := by
      rw [← minpoly_teichmullerRep hmon hirr]
      exact minpoly.dvd K θ (by simp [hpow_eq])
    exact (Nat.le_of_dvd hm_pos (hirr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hdvd_X)).not_gt
      hm_lt
  have hroot : ∀ i, (℘.map (algebraMap K (ResField K ℘))).IsRoot (θ ^ (q ^ i)) := by
    intro i
    let frob : ResField K ℘ →ₐ[K] ResField K ℘ := FiniteField.frobeniusAlgHom K (ResField K ℘)
    have hfi : (frob ^ i) θ = θ ^ (q ^ i) := by
      rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
        ← Nat.card_eq_fintype_card]
    rw [IsRoot.def, eval_map_algebraMap, ← hfi, aeval_algHom_apply]
    have hθ : aeval θ ℘ = 0 := by rw [← eval_map_algebraMap]; exact eval_map_teichmullerRep K ℘
    rw [hθ, map_zero]
  set P : (ResField K ℘)[X] := ∏ i ∈ Finset.range d, (X - C (θ ^ (q ^ i)))
  have hPmon : P.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
  have hdvd : P ∣ ℘.map (algebraMap K (ResField K ℘)) := by
    refine Finset.prod_dvd_of_coprime (fun i hi j hj hne ↦ ?_) (fun i _ ↦ ?_)
    · exact isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr fun heq ↦ hne (hinj hi hj heq)).isUnit
    · exact dvd_iff_isRoot.mpr (hroot i)
  have hdeg : (℘.map (algebraMap K (ResField K ℘))).natDegree ≤ P.natDegree := by
    rw [natDegree_map, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _]
    simp only [d, natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      le_refl]
  exact eq_of_monic_of_dvd_of_natDegree_le hPmon (hmon.map _) hdvd hdeg

end Section2

private lemma pow_natCard_pow_add {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    (℘ : K[X]) (a b : L[X]) :
    (a + b) ^ (Nat.card K ^ ℘.natDegree) =
      a ^ (Nat.card K ^ ℘.natDegree) + b ^ (Nat.card K ^ ℘.natDegree) := by
  let _ := Fintype.ofFinite K
  obtain ⟨p, _, k, hp, hcardK⟩ := FiniteField.card' K
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP L p := charP_of_injective_algebraMap' K p
  have _ : CharP L[X] p := Polynomial.charP
  have hexp : Nat.card K ^ ℘.natDegree = p ^ ((k : ℕ) * ℘.natDegree) := by
    rw [Nat.card_eq_fintype_card, hcardK, ← pow_mul]
  rw [hexp, add_pow_char_pow]

section FermatQuotient

/-- The Fermat quotient derivative `Q_℘(a) = (a ^ (Nat.card K ^ ℘.natDegree) - a) /ₘ ℘` in
`K[X]`. -/
noncomputable def fermatQuotient (K : Type*) [Field K] (℘ a : K[X]) : K[X] :=
  (a ^ (Nat.card K ^ ℘.natDegree) - a) /ₘ ℘

/-- Unfolding identity for `Polynomial.fermatQuotient`. -/
theorem fermatQuotient_def (K : Type*) [Field K] (℘ a : K[X]) :
    fermatQuotient K ℘ a = (a ^ (Nat.card K ^ ℘.natDegree) - a) /ₘ ℘ := rfl

/-- Over a finite field `K`, every irreducible `℘ : K[X]` divides
`a ^ (Nat.card K ^ ℘.natDegree) - a` for every `a : K[X]`. -/
theorem dvd_pow_natCard_pow_sub_self {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hirr : Irreducible ℘) (a : K[X]) :
    ℘ ∣ a ^ (Nat.card K ^ ℘.natDegree) - a := by
  let _ : Field (ResField K ℘) := resFieldField hirr
  have _ : Finite (ResField K ℘) := finite_resField hirr.ne_zero
  let _ := Fintype.ofFinite (ResField K ℘)
  rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, map_pow, ← natCard_resField_eq hirr.ne_zero,
    Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]

/-- For a monic irreducible `℘ : K[X]` over a finite field `K`, multiplying `fermatQuotient K ℘ a`
by `℘` recovers `a ^ (Nat.card K ^ ℘.natDegree) - a`. -/
theorem mul_fermatQuotient_eq {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hmon : ℘.Monic) (hirr : Irreducible ℘) (a : K[X]) :
    ℘ * fermatQuotient K ℘ a = a ^ (Nat.card K ^ ℘.natDegree) - a := by
  have hmod : (a ^ (Nat.card K ^ ℘.natDegree) - a) %ₘ ℘ = 0 :=
    (modByMonic_eq_zero_iff_dvd hmon).mpr (dvd_pow_natCard_pow_sub_self hirr a)
  rw [fermatQuotient_def]
  simpa [hmod] using modByMonic_add_div (a ^ (Nat.card K ^ ℘.natDegree) - a) ℘

/-- A monic irreducible `℘ : K[X]` is `a`-Wieferich if and only if `℘ ∣ fermatQuotient K ℘ a`. -/
theorem isWieferich_iff_dvd_fermatQuotient {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hmon : ℘.Monic) (hirr : Irreducible ℘) (a : K[X]) :
    IsWieferich K ℘ a ↔ ℘ ∣ fermatQuotient K ℘ a := by
  rw [isWieferich_iff, ← mul_fermatQuotient_eq hmon hirr a, sq, mul_dvd_mul_iff_left hirr.ne_zero]

@[simp]
theorem fermatQuotient_zero (K : Type*) [Field K] [Finite K] (℘ : K[X]) :
    fermatQuotient K ℘ 0 = 0 := by
  simp [fermatQuotient_def, zero_pow (pow_pos Nat.card_pos _).ne']

@[simp]
theorem fermatQuotient_add {K : Type*} [Field K] [Finite K] (℘ a b : K[X]) :
    fermatQuotient K ℘ (a + b) = fermatQuotient K ℘ a + fermatQuotient K ℘ b := by
  rw [fermatQuotient_def, pow_natCard_pow_add]
  have hsub : a ^ (Nat.card K ^ ℘.natDegree) + b ^ (Nat.card K ^ ℘.natDegree) - (a + b) =
      (a ^ (Nat.card K ^ ℘.natDegree) - a) + (b ^ (Nat.card K ^ ℘.natDegree) - b) := by ring
  rw [hsub, add_divByMonic, fermatQuotient_def, fermatQuotient_def]

@[simp]
theorem fermatQuotient_smul {K : Type*} [Field K] [Finite K] (℘ : K[X]) (c : K) (a : K[X]) :
    fermatQuotient K ℘ (c • a) = c • fermatQuotient K ℘ a := by
  let _ := Fintype.ofFinite K
  have hc : c ^ (Nat.card K ^ ℘.natDegree) = c := by
    rw [Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
  rw [fermatQuotient_def, smul_eq_C_mul, mul_pow, ← C_pow, hc, ← smul_eq_C_mul,
    ← smul_eq_C_mul, ← smul_sub, smul_divByMonic, fermatQuotient_def]

/-- The Fermat quotient derivative vanishes on constants `C c`. -/
@[simp]
theorem fermatQuotient_C (K : Type*) [Field K] [Finite K] (℘ : K[X]) (c : K) :
    fermatQuotient K ℘ (C c) = 0 := by
  let _ := Fintype.ofFinite K
  have hc : c ^ (Nat.card K ^ ℘.natDegree) = c := by
    rw [Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
  rw [fermatQuotient_def, ← C_pow, hc, sub_self, zero_divByMonic]

/-- The Fermat quotient derivative `Q_℘` as a `K`-linear map on `K[X]`. -/
noncomputable def fermatQuotientLinearMap (K : Type*) [Field K] [Finite K] (℘ : K[X]) :
    K[X] →ₗ[K] K[X] where
  toFun := fermatQuotient K ℘
  map_add' := fermatQuotient_add ℘
  map_smul' := fermatQuotient_smul ℘

@[simp]
theorem fermatQuotientLinearMap_apply (K : Type*) [Field K] [Finite K] (℘ a : K[X]) :
    fermatQuotientLinearMap K ℘ a = fermatQuotient K ℘ a := rfl

end FermatQuotient

section FermatQuotientExt

/-- The extended Fermat quotient derivative `Q_℘(a) = (a ^ (Nat.card K ^ ℘.natDegree) - a) /ₘ
(℘.map (algebraMap K L))` for polynomials `a : L[X]` over a `K`-algebra field `L`. -/
noncomputable def fermatQuotientExt (K L : Type*) [Field K] [Field L] [Algebra K L]
    (℘ : K[X]) (a : L[X]) : L[X] :=
  (a ^ (Nat.card K ^ ℘.natDegree) - a) /ₘ (℘.map (algebraMap K L))

/-- Unfolding identity for `Polynomial.fermatQuotientExt`. -/
theorem fermatQuotientExt_def (K L : Type*) [Field K] [Field L] [Algebra K L]
    (℘ : K[X]) (a : L[X]) :
    fermatQuotientExt K L ℘ a =
      (a ^ (Nat.card K ^ ℘.natDegree) - a) /ₘ (℘.map (algebraMap K L)) := rfl

/-- Compatibility of `fermatQuotient` with scalar extension `K[X] → L[X]` for monic `℘`. -/
theorem map_fermatQuotient {K L : Type*} [Field K] [Field L] [Algebra K L]
    {℘ : K[X]} (hmon : ℘.Monic) (a : K[X]) :
    (fermatQuotient K ℘ a).map (algebraMap K L) =
      fermatQuotientExt K L ℘ (a.map (algebraMap K L)) := by
  rw [fermatQuotient_def, fermatQuotientExt_def, map_divByMonic (algebraMap K L) hmon,
    Polynomial.map_sub, Polynomial.map_pow]

/-- For an irreducible `℘ : K[X]` over a finite field `K` and an extension field `L / K` of
cardinality `Nat.card K ^ ℘.natDegree`, `℘.map (algebraMap K L)` divides
`a ^ (Nat.card K ^ ℘.natDegree) - a` for all `a : L[X]`. -/
theorem map_dvd_pow_natCard_pow_sub_self {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    {℘ : K[X]} (hcard : Nat.card L = Nat.card K ^ ℘.natDegree) (hirr : Irreducible ℘)
    (a : L[X]) :
    ℘.map (algebraMap K L) ∣ a ^ (Nat.card K ^ ℘.natDegree) - a := by
  classical
  have _ : Finite L := (Nat.card_pos_iff.mp (by rw [hcard]; exact pow_pos Nat.card_pos _)).2
  let _ := Fintype.ofFinite L
  set P : L[X] := X ^ Nat.card L - X
  have hPne : P ≠ 0 := by
    dsimp only [P]; rw [Nat.card_eq_fintype_card]; exact X_pow_sub_X_ne_zero Fintype.one_lt_card
  have hPsplits : P.Splits := by
    simpa [P] using (Polynomial.splits_X_pow_nat_card_sub_X (K := L))
  have hPsep : P.Separable := by simpa [P] using separable_X_pow_natCard_pow_sub_X L one_pos
  have h℘dvd : ℘.map (algebraMap K L) ∣ P := by
    have hdvdK : ℘ ∣ X ^ Nat.card K ^ ℘.natDegree - X :=
      hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
    simpa only [P, ← hcard, Polynomial.map_sub, Polynomial.map_pow, map_X] using
      Polynomial.map_dvd (algebraMap K L) hdvdK
  have hspl : (℘.map (algebraMap K L)).Splits := hPsplits.of_dvd hPne h℘dvd
  have hnodup : (℘.map (algebraMap K L)).roots.Nodup := nodup_roots (hPsep.of_dvd h℘dvd)
  set Q : L[X] := a ^ (Nat.card K ^ ℘.natDegree) - a
  rcases eq_or_ne Q 0 with hQ | hQ
  · simp [hQ]
  have hle : (℘.map (algebraMap K L)).roots ≤ Q.roots := by
    refine Multiset.le_iff_count.mpr fun r ↦ ?_
    by_cases hr : r ∈ (℘.map (algebraMap K L)).roots
    · have hr_root : r ∈ Q.roots := by
        rw [mem_roots hQ, IsRoot.def, eval_sub, eval_pow, ← hcard, Nat.card_eq_fintype_card,
          FiniteField.pow_card, sub_self]
      rw [Multiset.count_eq_one_of_mem hnodup hr]
      exact Multiset.one_le_count_iff_mem.mpr hr_root
    · simp [Multiset.count_eq_zero_of_notMem hr]
  have hprod_dvd : ((℘.map (algebraMap K L)).roots.map (X - C ·)).prod ∣ Q :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hQ _).mpr hle
  have hmap_ne : ℘.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hirr.ne_zero
  obtain ⟨u, hu⟩ := isUnit_C.mpr (leadingCoeff_ne_zero.mpr hmap_ne).isUnit
  conv_lhs => rw [hspl.eq_prod_roots, ← hu]
  exact dvd_trans ⟨(u⁻¹ : L[X]ˣ), by rw [mul_right_comm, Units.mul_inv, one_mul]⟩ hprod_dvd

/-- For a monic irreducible `℘ : K[X]` and extension `L / K` with `Nat.card L = Nat.card K ^
℘.natDegree`, `(℘.map (algebraMap K L)) * fermatQuotientExt K L ℘ a = a ^ (Nat.card K ^
℘.natDegree) - a`. -/
theorem mul_fermatQuotientExt_eq {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    {℘ : K[X]} (hcard : Nat.card L = Nat.card K ^ ℘.natDegree) (hmon : ℘.Monic)
    (hirr : Irreducible ℘) (a : L[X]) :
    ℘.map (algebraMap K L) * fermatQuotientExt K L ℘ a =
      a ^ (Nat.card K ^ ℘.natDegree) - a := by
  have hmod : (a ^ (Nat.card K ^ ℘.natDegree) - a) %ₘ (℘.map (algebraMap K L)) = 0 :=
    (modByMonic_eq_zero_iff_dvd (hmon.map _)).mpr
      (map_dvd_pow_natCard_pow_sub_self hcard hirr a)
  rw [fermatQuotientExt_def]
  simpa [hmod] using
    modByMonic_add_div (a ^ (Nat.card K ^ ℘.natDegree) - a) (℘.map (algebraMap K L))

@[simp]
theorem fermatQuotientExt_zero (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    (℘ : K[X]) : fermatQuotientExt K L ℘ 0 = 0 := by
  simp [fermatQuotientExt_def, zero_pow (pow_pos Nat.card_pos _).ne']

@[simp]
theorem fermatQuotientExt_add {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    (℘ : K[X]) (a b : L[X]) :
    fermatQuotientExt K L ℘ (a + b) = fermatQuotientExt K L ℘ a + fermatQuotientExt K L ℘ b := by
  rw [fermatQuotientExt_def, pow_natCard_pow_add]
  have hsub : a ^ (Nat.card K ^ ℘.natDegree) + b ^ (Nat.card K ^ ℘.natDegree) - (a + b) =
      (a ^ (Nat.card K ^ ℘.natDegree) - a) + (b ^ (Nat.card K ^ ℘.natDegree) - b) := by ring
  rw [hsub, add_divByMonic, fermatQuotientExt_def, fermatQuotientExt_def]

@[simp]
theorem fermatQuotientExt_smul {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    {℘ : K[X]} (hcard : Nat.card L = Nat.card K ^ ℘.natDegree) (c : L) (a : L[X]) :
    fermatQuotientExt K L ℘ (c • a) = c • fermatQuotientExt K L ℘ a := by
  have _ : Finite L := (Nat.card_pos_iff.mp (by rw [hcard]; exact pow_pos Nat.card_pos _)).2
  let _ := Fintype.ofFinite L
  have hc : c ^ (Nat.card K ^ ℘.natDegree) = c := by
    rw [← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]
  rw [fermatQuotientExt_def, smul_eq_C_mul, mul_pow, ← C_pow, hc, ← smul_eq_C_mul,
    ← smul_eq_C_mul, ← smul_sub, smul_divByMonic, fermatQuotientExt_def]

/-- The extended Fermat quotient derivative vanishes on constants `C c`. -/
@[simp]
theorem fermatQuotientExt_C {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    {℘ : K[X]} (hcard : Nat.card L = Nat.card K ^ ℘.natDegree) (c : L) :
    fermatQuotientExt K L ℘ (C c) = 0 := by
  have _ : Finite L := (Nat.card_pos_iff.mp (by rw [hcard]; exact pow_pos Nat.card_pos _)).2
  let _ := Fintype.ofFinite L
  have hc : c ^ (Nat.card K ^ ℘.natDegree) = c := by
    rw [← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]
  rw [fermatQuotientExt_def, ← C_pow, hc, sub_self, zero_divByMonic]

/-- The extended Fermat quotient derivative `Q_℘` as an `L`-linear map on `L[X]` when
`Nat.card L = Nat.card K ^ ℘.natDegree`. -/
noncomputable def fermatQuotientExtLinearMap (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] (℘ : K[X]) (hcard : Nat.card L = Nat.card K ^ ℘.natDegree) :
    L[X] →ₗ[L] L[X] where
  toFun := fermatQuotientExt K L ℘
  map_add' := fermatQuotientExt_add ℘
  map_smul' := fermatQuotientExt_smul hcard

@[simp]
theorem fermatQuotientExtLinearMap_apply (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] (℘ : K[X]) (hcard : Nat.card L = Nat.card K ^ ℘.natDegree) (a : L[X]) :
    fermatQuotientExtLinearMap K L ℘ hcard a = fermatQuotientExt K L ℘ a := rfl

end FermatQuotientExt

section TeichDiffQuot

/-- The Teichmüller difference quotient derivative `(a - C (a.eval θ)) /ₘ (X - C θ)`. -/
noncomputable def teichDiffQuot {E : Type*} [CommRing E] (θ : E) (a : E[X]) : E[X] :=
  (a - C (a.eval θ)) /ₘ (X - C θ)

/-- Unfolding identity for `Polynomial.teichDiffQuot`. -/
theorem teichDiffQuot_def {E : Type*} [CommRing E] (θ : E) (a : E[X]) :
    teichDiffQuot θ a = (a - C (a.eval θ)) /ₘ (X - C θ) := rfl

/-- Exact division identity `(X - C θ) * teichDiffQuot θ a = a - C (a.eval θ)`. -/
theorem X_sub_C_mul_teichDiffQuot {E : Type*} [CommRing E] (θ : E) (a : E[X]) :
    (X - C θ) * teichDiffQuot θ a = a - C (a.eval θ) := by
  have hmod : (a - C (a.eval θ)) %ₘ (X - C θ) = 0 :=
    (modByMonic_eq_zero_iff_dvd (monic_X_sub_C θ)).mpr X_sub_C_dvd_sub_C_eval
  have hdiv := modByMonic_add_div (a - C (a.eval θ)) (X - C θ)
  rw [hmod, zero_add] at hdiv
  exact hdiv

/-- `teichDiffQuot θ a` coincides with the polynomial quotient `a /ₘ (X - C θ)`. -/
theorem teichDiffQuot_eq_divByMonic {E : Type*} [CommRing E] (θ : E) (a : E[X]) :
    teichDiffQuot θ a = a /ₘ (X - C θ) := by
  nontriviality E
  rw [teichDiffQuot_def]
  refine (div_modByMonic_unique (a /ₘ (X - C θ)) 0 (monic_X_sub_C θ) ⟨?_, ?_⟩).1
  · have h := modByMonic_add_div a (X - C θ)
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    rw [zero_add]
    exact eq_sub_of_add_eq' h
  · rw [degree_zero, degree_X_sub_C]; exact WithBot.bot_lt_coe 1

@[simp]
theorem teichDiffQuot_zero {E : Type*} [CommRing E] (θ : E) :
    teichDiffQuot θ (0 : E[X]) = 0 := by simp [teichDiffQuot_def]

/-- The Teichmüller difference quotient vanishes on constants `C c`. -/
@[simp]
theorem teichDiffQuot_C {E : Type*} [CommRing E] (θ c : E) :
    teichDiffQuot θ (C c) = 0 := by simp [teichDiffQuot_def]

@[simp]
theorem teichDiffQuot_X {E : Type*} [CommRing E] (θ : E) :
    teichDiffQuot θ X = 1 := by
  nontriviality E
  rw [teichDiffQuot_def, eval_X]
  simpa using mul_divByMonic_cancel_left (1 : E[X]) (monic_X_sub_C θ)

@[simp]
theorem teichDiffQuot_add {E : Type*} [CommRing E] (θ : E) (a b : E[X]) :
    teichDiffQuot θ (a + b) = teichDiffQuot θ a + teichDiffQuot θ b := by
  have hsub : a + b - C ((a + b).eval θ) = (a - C (a.eval θ)) + (b - C (b.eval θ)) := by
    rw [eval_add, map_add]; ring
  rw [teichDiffQuot_def, hsub, add_divByMonic, teichDiffQuot_def, teichDiffQuot_def]

@[simp]
theorem teichDiffQuot_smul {E : Type*} [CommRing E] (θ c : E) (a : E[X]) :
    teichDiffQuot θ (c • a) = c • teichDiffQuot θ a := by
  have hsub : c • a - C ((c • a).eval θ) = c • (a - C (a.eval θ)) := by
    rw [eval_smul, smul_eq_mul, smul_eq_C_mul, smul_eq_C_mul, map_mul]; ring
  rw [teichDiffQuot_def, hsub, smul_divByMonic, teichDiffQuot_def]

/-- The Teichmüller difference quotient `teichDiffQuot θ` as an `E`-linear map on `E[X]`. -/
noncomputable def teichDiffQuotLinearMap {E : Type*} [CommRing E] (θ : E) : E[X] →ₗ[E] E[X] where
  toFun := teichDiffQuot θ
  map_add' := teichDiffQuot_add θ
  map_smul' := teichDiffQuot_smul θ

@[simp]
theorem teichDiffQuotLinearMap_apply {E : Type*} [CommRing E] (θ : E) (a : E[X]) :
    teichDiffQuotLinearMap θ a = teichDiffQuot θ a := rfl

/-- The `i`-th iterated Teichmüller difference quotient `a^{[i]}` at `θ`. -/
noncomputable def teichDiffQuotIter {E : Type*} [CommRing E] (θ : E) (i : ℕ) (a : E[X]) : E[X] :=
  (teichDiffQuotLinearMap θ)^[i] a

/-- Unfolding identity for `Polynomial.teichDiffQuotIter`. -/
theorem teichDiffQuotIter_def {E : Type*} [CommRing E] (θ : E) (i : ℕ) (a : E[X]) :
    teichDiffQuotIter θ i a = (teichDiffQuotLinearMap θ)^[i] a := rfl

@[simp]
theorem teichDiffQuotIter_zero {E : Type*} [CommRing E] (θ : E) (a : E[X]) :
    teichDiffQuotIter θ 0 a = a := rfl

@[simp]
theorem teichDiffQuotIter_one {E : Type*} [CommRing E] (θ : E) (a : E[X]) :
    teichDiffQuotIter θ 1 a = teichDiffQuot θ a := rfl

/-- Step identity `(i + 1)`-st iterated Teichmüller difference quotient:
`teichDiffQuotIter θ (i + 1) a = teichDiffQuot θ (teichDiffQuotIter θ i a)`. -/
theorem teichDiffQuotIter_succ {E : Type*} [CommRing E] (θ : E) (i : ℕ) (a : E[X]) :
    teichDiffQuotIter θ (i + 1) a = teichDiffQuot θ (teichDiffQuotIter θ i a) :=
  Function.iterate_succ_apply' _ i a

@[simp]
theorem teichDiffQuotIter_apply_zero {E : Type*} [CommRing E] (θ : E) (i : ℕ) :
    teichDiffQuotIter θ i (0 : E[X]) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [teichDiffQuotIter_succ, ih, teichDiffQuot_zero]

@[simp]
theorem teichDiffQuotIter_add {E : Type*} [CommRing E] (θ : E) (i : ℕ) (a b : E[X]) :
    teichDiffQuotIter θ i (a + b) = teichDiffQuotIter θ i a + teichDiffQuotIter θ i b := by
  induction i with
  | zero => rfl
  | succ i ih => rw [teichDiffQuotIter_succ, ih, teichDiffQuot_add, teichDiffQuotIter_succ,
      teichDiffQuotIter_succ]

@[simp]
theorem teichDiffQuotIter_smul {E : Type*} [CommRing E] (θ c : E) (i : ℕ) (a : E[X]) :
    teichDiffQuotIter θ i (c • a) = c • teichDiffQuotIter θ i a := by
  induction i with
  | zero => rfl
  | succ i ih => rw [teichDiffQuotIter_succ, ih, teichDiffQuot_smul, teichDiffQuotIter_succ]

/-- The `i`-th iterated Teichmüller difference quotient as an `E`-linear map on `E[X]`. -/
noncomputable def teichDiffQuotIterLinearMap {E : Type*} [CommRing E] (θ : E) (i : ℕ) :
    E[X] →ₗ[E] E[X] := (teichDiffQuotLinearMap θ) ^ i

@[simp]
theorem teichDiffQuotIterLinearMap_apply {E : Type*} [CommRing E] (θ : E) (i : ℕ) (a : E[X]) :
    teichDiffQuotIterLinearMap θ i a = teichDiffQuotIter θ i a := by
  rw [teichDiffQuotIterLinearMap, pow_apply_eq_iterate, teichDiffQuotIter_def]

/-- Taylor-shift bridge: `taylor θ (teichDiffQuot θ a) = (taylor θ a).divX`. -/
theorem taylor_teichDiffQuot {E : Type*} [CommRing E] (θ : E) (a : E[X]) :
    taylor θ (teichDiffQuot θ a) = (taylor θ a).divX := by
  have hmul := congrArg (taylor θ) (X_sub_C_mul_teichDiffQuot θ a)
  rw [taylor_mul, map_sub, taylor_X, taylor_C, add_sub_cancel_right, map_sub, taylor_C,
    ← taylor_coeff_zero θ a] at hmul
  have hEq : X * taylor θ (teichDiffQuot θ a) = X * (taylor θ a).divX := by
    rw [hmul]; exact (eq_sub_of_add_eq (X_mul_divX_add (taylor θ a))).symm
  ext n
  simpa [coeff_X_mul] using congrArg (fun p : E[X] ↦ p.coeff (n + 1)) hEq

/-- Iterated Taylor-shift bridge: `taylor θ (teichDiffQuotIter θ i a) = divX^[i] (taylor θ a)`. -/
theorem taylor_teichDiffQuotIter {E : Type*} [CommRing E] (θ : E) (i : ℕ) (a : E[X]) :
    taylor θ (teichDiffQuotIter θ i a) = divX^[i] (taylor θ a) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [teichDiffQuotIter_succ, taylor_teichDiffQuot, ih, Function.iterate_succ_apply']

end TeichDiffQuot

section Remarks

/-- The formal derivative preserves polynomials with coefficients in the base subring `K`. -/
theorem derivative_mem_range_map {K L : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]
    {a : L[X]} (ha : a ∈ Set.range (Polynomial.map (algebraMap K L))) :
    derivative a ∈ Set.range (Polynomial.map (algebraMap K L)) := by
  rcases ha with ⟨b, rfl⟩
  exact ⟨derivative b, (derivative_map b (algebraMap K L)).symm⟩

/-- For monic `℘ : K[X]`, the extended Fermat quotient preserves the image of `K[X]` in `L[X]`. -/
theorem fermatQuotientExt_mem_range_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    {℘ : K[X]} (hmon : ℘.Monic) {a : L[X]}
    (ha : a ∈ Set.range (Polynomial.map (algebraMap K L))) :
    fermatQuotientExt K L ℘ a ∈ Set.range (Polynomial.map (algebraMap K L)) := by
  rcases ha with ⟨b, rfl⟩
  exact ⟨fermatQuotient K ℘ b, map_fermatQuotient hmon b⟩

/-- Under an affine generator change `X ↦ C α * X + C β`, the formal derivative depends only on
the leading sign `α` (Remark 3.4(I)). -/
theorem derivative_comp_C_mul_X_add_C {E : Type*} [CommSemiring E] (α β : E) (a : E[X]) :
    derivative (a.comp (C α * X + C β)) = C α * (derivative a).comp (C α * X + C β) := by
  rw [derivative_comp, derivative_add, derivative_C_mul, derivative_X, derivative_C, mul_one,
    add_zero, mul_comm]

/-- Under an affine generator change `X ↦ C α * X + C β` (`α ≠ 0`), renormalizing `℘` to be monic
yields `℘' = C (α⁻¹ ^ ℘.natDegree) * ℘.comp (C α * X + C β)` of the same degree, and the Fermat
quotient depends on the generator only through the leading sign `α` (Remark 3.4(I)). -/
theorem fermatQuotient_comp_C_mul_X_add_C {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hmon : ℘.Monic) (hirr : Irreducible ℘) {α : K} (hα : α ≠ 0) (β : K) (a : K[X]) :
    let ℘' : K[X] := C (α⁻¹ ^ ℘.natDegree) * ℘.comp (C α * X + C β)
    ℘'.Monic ∧ ℘'.natDegree = ℘.natDegree ∧
      fermatQuotient K ℘' (a.comp (C α * X + C β)) =
        C (α ^ ℘.natDegree) * (fermatQuotient K ℘ a).comp (C α * X + C β) := by
  intro ℘'
  set t : K[X] := C α * X + C β
  have h1 : (C α * X).natDegree = 1 := natDegree_C_mul_X α hα
  have hdeg_lt : (C β).degree < (C α * X).degree := by
    rw [degree_C_mul_X hα]
    exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr one_pos)
  have ht_deg : t.natDegree = 1 :=
    (natDegree_add_eq_left_of_degree_lt hdeg_lt).trans h1
  have ht_lc : t.leadingCoeff = α := by
    rw [leadingCoeff_add_of_degree_lt' hdeg_lt, leadingCoeff_C_mul_X]
  have hcomp_deg : (℘.comp t).natDegree = ℘.natDegree := by
    rw [natDegree_comp, ht_deg, mul_one]
  have hcomp_lc : (℘.comp t).leadingCoeff = α ^ ℘.natDegree := by
    rw [leadingCoeff_comp (by rw [ht_deg]; exact one_ne_zero), hmon.leadingCoeff, ht_lc, one_mul]
  have hinv : α⁻¹ ^ ℘.natDegree ≠ 0 := pow_ne_zero _ (inv_ne_zero hα)
  have h℘'mon : ℘'.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hcomp_lc, ← mul_pow, inv_mul_cancel₀ hα, one_pow]
  have h℘'deg : ℘'.natDegree = ℘.natDegree := by
    rw [natDegree_C_mul hinv, hcomp_deg]
  refine ⟨h℘'mon, h℘'deg, ?_⟩
  have hmul : ℘' * (C (α ^ ℘.natDegree) * (fermatQuotient K ℘ a).comp t) =
      (a.comp t) ^ (Nat.card K ^ ℘'.natDegree) - a.comp t := by
    calc ℘' * (C (α ^ ℘.natDegree) * (fermatQuotient K ℘ a).comp t)
        = (C (α⁻¹ ^ ℘.natDegree) * C (α ^ ℘.natDegree)) *
            (℘.comp t * (fermatQuotient K ℘ a).comp t) := by
          dsimp only [℘']; ring
      _ = ℘.comp t * (fermatQuotient K ℘ a).comp t := by
          rw [← C_mul, ← mul_pow, inv_mul_cancel₀ hα, one_pow, C_1, one_mul]
      _ = (℘ * fermatQuotient K ℘ a).comp t := (mul_comp _ _ _).symm
      _ = (a ^ (Nat.card K ^ ℘.natDegree) - a).comp t := by
          rw [mul_fermatQuotient_eq hmon hirr a]
      _ = (a.comp t) ^ (Nat.card K ^ ℘'.natDegree) - a.comp t := by
          rw [sub_comp, pow_comp, h℘'deg]
  rw [fermatQuotient_def, ← hmul, mul_divByMonic_cancel_left _ h℘'mon]

/-- Under an affine generator change `X ↦ C α * X + C β` (`α ≠ 0`), the extended Fermat quotient
over `L / K` depends on the generator only through the leading sign `α` (Remark 3.4(I)). -/
theorem fermatQuotientExt_comp_C_mul_X_add_C {K L : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] {℘ : K[X]} (hcard : Nat.card L = Nat.card K ^ ℘.natDegree) (hmon : ℘.Monic)
    (hirr : Irreducible ℘) {α : K} (hα : α ≠ 0) (β : K) (a : L[X]) :
    let ℘' : K[X] := C (α⁻¹ ^ ℘.natDegree) * ℘.comp (C α * X + C β)
    fermatQuotientExt K L ℘' (a.comp (C (algebraMap K L α) * X + C (algebraMap K L β))) =
      C (algebraMap K L (α ^ ℘.natDegree)) *
        (fermatQuotientExt K L ℘ a).comp (C (algebraMap K L α) * X + C (algebraMap K L β)) := by
  intro ℘'
  obtain ⟨h℘'mon, h℘'deg, _⟩ := fermatQuotient_comp_C_mul_X_add_C hmon hirr hα β (0 : K[X])
  set tL : L[X] := C (algebraMap K L α) * X + C (algebraMap K L β)
  have htmap : (C α * X + C β).map (algebraMap K L) = tL := by
    simp only [tL, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_X]
  have h℘'map : ℘'.map (algebraMap K L) =
      C (algebraMap K L (α⁻¹ ^ ℘.natDegree)) * (℘.map (algebraMap K L)).comp tL := by
    dsimp only [℘']
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, htmap]
  have hmul : ℘'.map (algebraMap K L) *
      (C (algebraMap K L (α ^ ℘.natDegree)) * (fermatQuotientExt K L ℘ a).comp tL) =
      (a.comp tL) ^ (Nat.card K ^ ℘'.natDegree) - a.comp tL := by
    calc ℘'.map (algebraMap K L) *
          (C (algebraMap K L (α ^ ℘.natDegree)) * (fermatQuotientExt K L ℘ a).comp tL)
        = (C (algebraMap K L (α⁻¹ ^ ℘.natDegree)) * C (algebraMap K L (α ^ ℘.natDegree))) *
            ((℘.map (algebraMap K L)).comp tL * (fermatQuotientExt K L ℘ a).comp tL) := by
          rw [h℘'map]; ring
      _ = (℘.map (algebraMap K L)).comp tL * (fermatQuotientExt K L ℘ a).comp tL := by
          rw [← C_mul, ← map_mul, ← mul_pow, inv_mul_cancel₀ hα, one_pow, map_one, C_1, one_mul]
      _ = (℘.map (algebraMap K L) * fermatQuotientExt K L ℘ a).comp tL := (mul_comp _ _ _).symm
      _ = (a ^ (Nat.card K ^ ℘.natDegree) - a).comp tL := by
          rw [mul_fermatQuotientExt_eq hcard hmon hirr a]
      _ = (a.comp tL) ^ (Nat.card K ^ ℘'.natDegree) - a.comp tL := by
          rw [sub_comp, pow_comp, h℘'deg]
  rw [fermatQuotientExt_def, ← hmul, mul_divByMonic_cancel_left _ (h℘'mon.map (algebraMap K L))]

/-- Under an affine generator change `X ↦ C α * X + C β` with `α * θ' + β = θ`, the Teichmüller
difference quotient depends on the generator only through the leading sign `α` (Remark 3.4(I)). -/
theorem teichDiffQuot_comp_C_mul_X_add_C {E : Type*} [CommRing E] {α β θ θ' : E}
    (hθ : α * θ' + β = θ) (a : E[X]) :
    teichDiffQuot θ' (a.comp (C α * X + C β)) =
      C α * (teichDiffQuot θ a).comp (C α * X + C β) := by
  set t : E[X] := C α * X + C β
  have heval : (a.comp t).eval θ' = a.eval θ := by
    simp only [t, eval_comp, eval_add, eval_mul, eval_C, eval_X, hθ]
  have hX : (X - C θ).comp t = C α * (X - C θ') := by
    have hC : C θ = C α * C θ' + C β := by rw [← hθ, map_add, map_mul]
    simp only [t, sub_comp, X_comp, C_comp]
    rw [hC]
    ring
  have hmul : (X - C θ') * (C α * (teichDiffQuot θ a).comp t) =
      a.comp t - C ((a.comp t).eval θ') := by
    calc (X - C θ') * (C α * (teichDiffQuot θ a).comp t)
        = (C α * (X - C θ')) * (teichDiffQuot θ a).comp t := by ring
      _ = (X - C θ).comp t * (teichDiffQuot θ a).comp t := by rw [hX]
      _ = ((X - C θ) * teichDiffQuot θ a).comp t := (mul_comp _ _ _).symm
      _ = (a - C (a.eval θ)).comp t := by rw [X_sub_C_mul_teichDiffQuot]
      _ = a.comp t - C ((a.comp t).eval θ') := by rw [sub_comp, C_comp, heval]
  rw [teichDiffQuot_def, ← hmul, mul_divByMonic_cancel_left _ (monic_X_sub_C θ')]

/-- Under an affine generator change `X ↦ C α * X + C β` with `α * θ' + β = θ`, the `i`-th
iterated Teichmüller difference quotient scales by `C (α ^ i)`, depending on the generator only
through the leading sign `α` (Remark 3.4(I)). -/
theorem teichDiffQuotIter_comp_C_mul_X_add_C {E : Type*} [CommRing E] {α β θ θ' : E}
    (hθ : α * θ' + β = θ) (i : ℕ) (a : E[X]) :
    teichDiffQuotIter θ' i (a.comp (C α * X + C β)) =
      C (α ^ i) * (teichDiffQuotIter θ i a).comp (C α * X + C β) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [teichDiffQuotIter_succ, ih, ← smul_eq_C_mul, teichDiffQuot_smul,
      teichDiffQuot_comp_C_mul_X_add_C hθ, smul_eq_C_mul, ← mul_assoc, ← C_mul, ← pow_succ,
      ← teichDiffQuotIter_succ]

/-- The Teichmüller difference quotient `teichDiffQuot θ a` evaluates at `θ` to
`a.derivative.eval θ`. -/
theorem eval_teichDiffQuot_eq_eval_derivative {E : Type*} [CommRing E] (θ : E) (a : E[X]) :
    (teichDiffQuot θ a).eval θ = a.derivative.eval θ := by
  rw [← taylor_coeff_zero θ, taylor_teichDiffQuot, coeff_divX, zero_add, taylor_coeff_one]

/-- The `i`-th iterated Teichmüller difference quotient `teichDiffQuotIter θ i a` evaluates at `θ`
to `(hasseDeriv i a).eval θ`. -/
theorem eval_teichDiffQuotIter_eq_eval_hasseDeriv {E : Type*} [CommRing E] (θ : E) (i : ℕ)
    (a : E[X]) : (teichDiffQuotIter θ i a).eval θ = (hasseDeriv i a).eval θ := by
  rw [← taylor_coeff_zero θ, taylor_teichDiffQuotIter, coeff_iterate_divX, zero_add, taylor_coeff]

/-- Monomial evaluation of `teichDiffQuotIter θ i (X ^ m)` at `θ`. -/
theorem eval_teichDiffQuotIter_X_pow {E : Type*} [CommRing E] (θ : E) (i m : ℕ) :
    (teichDiffQuotIter θ i (X ^ m)).eval θ = (m.choose i : E) * θ ^ (m - i) := by
  rw [eval_teichDiffQuotIter_eq_eval_hasseDeriv, hasseDeriv_X_pow, eval_mul, eval_C, eval_pow,
    eval_X]

/-- Factorial bridge `(i ! : E) * (teichDiffQuotIter θ i a).eval θ = (derivative^[i] a).eval θ`. -/
theorem factorial_mul_eval_teichDiffQuotIter {E : Type*} [CommRing E] (θ : E) (i : ℕ)
    (a : E[X]) : (i ! : E) * (teichDiffQuotIter θ i a).eval θ = (derivative^[i] a).eval θ := by
  rw [eval_teichDiffQuotIter_eq_eval_hasseDeriv, ← nsmul_eq_mul, ← eval_smul,
    ← LinearMap.smul_apply, factorial_smul_hasseDeriv]

/-- On constants, every positive-order iterated Teichmüller difference quotient vanishes. -/
theorem teichDiffQuotIter_C {E : Type*} [CommRing E] (θ c : E) {i : ℕ} (hi : 0 < i) :
    teichDiffQuotIter θ i (C c) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [teichDiffQuotIter_def, Function.iterate_succ_apply, teichDiffQuotLinearMap_apply,
    teichDiffQuot_C, ← teichDiffQuotIter_def, teichDiffQuotIter_apply_zero]

/-- Over a commutative ring of characteristic `p`, the formal derivative of `b ^ p` vanishes. -/
theorem derivative_pow_char {E : Type*} [CommRing E] {p : ℕ} [CharP E p] (b : E[X]) :
    derivative (b ^ p) = 0 := by
  rw [derivative_pow, C_eq_natCast, CharP.cast_eq_zero, zero_mul, zero_mul]

/-- In prime characteristic `p`,
`fermatQuotient K ℘ (b ^ p) = ℘ ^ (p - 1) * (fermatQuotient K ℘ b) ^ p`. -/
theorem fermatQuotient_pow_char {K : Type*} [Field K] [Finite K] {℘ : K[X]} (hmon : ℘.Monic)
    (hirr : Irreducible ℘) {p : ℕ} [Fact p.Prime] [CharP K p] (b : K[X]) :
    fermatQuotient K ℘ (b ^ p) = ℘ ^ (p - 1) * (fermatQuotient K ℘ b) ^ p := by
  have _ : CharP K[X] p := Polynomial.charP
  have h1 : (b ^ p) ^ (Nat.card K ^ ℘.natDegree) - b ^ p =
      (b ^ (Nat.card K ^ ℘.natDegree) - b) ^ p := by
    rw [sub_pow_char, ← pow_mul, mul_comm p, pow_mul]
  have h2 : (b ^ (Nat.card K ^ ℘.natDegree) - b) ^ p =
      ℘ * (℘ ^ (p - 1) * (fermatQuotient K ℘ b) ^ p) := by
    rw [← mul_fermatQuotient_eq hmon hirr b, mul_pow, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  rw [fermatQuotient_def, h1, h2, mul_divByMonic_cancel_left _ hmon]

/-- In prime characteristic `p`, `℘` divides `fermatQuotient K ℘ (b ^ p)`. -/
theorem dvd_fermatQuotient_pow_char {K : Type*} [Field K] [Finite K] {℘ : K[X]} (hmon : ℘.Monic)
    (hirr : Irreducible ℘) {p : ℕ} [Fact p.Prime] [CharP K p] (b : K[X]) :
    ℘ ∣ fermatQuotient K ℘ (b ^ p) := by
  rw [fermatQuotient_pow_char hmon hirr b]
  exact dvd_mul_of_dvd_left (dvd_pow_self ℘ (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)) _

/-- In prime characteristic `p`, `fermatQuotient K ℘ (b ^ p)` evaluates to `0` at the
Teichmüller representative `teichmullerRep K ℘`. -/
theorem aeval_teichmullerRep_fermatQuotient_pow_char {K : Type*} [Field K] [Finite K]
    {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘) {p : ℕ} [Fact p.Prime] [CharP K p]
    (b : K[X]) : (fermatQuotient K ℘ (b ^ p)).aeval (teichmullerRep K ℘) = 0 := by
  rw [aeval_teichmullerRep, Ideal.Quotient.eq_zero_iff_dvd]
  exact dvd_fermatQuotient_pow_char hmon hirr b

/-- Over `L / K` with `Nat.card L = Nat.card K ^ ℘.natDegree`,
`fermatQuotientExt K L ℘ (b ^ p) = (℘.map (algebraMap K L)) ^ (p - 1) *
(fermatQuotientExt K L ℘ b) ^ p`. -/
theorem fermatQuotientExt_pow_char {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    {℘ : K[X]} (hcard : Nat.card L = Nat.card K ^ ℘.natDegree) (hmon : ℘.Monic)
    (hirr : Irreducible ℘) {p : ℕ} [Fact p.Prime] [CharP K p] (b : L[X]) :
    fermatQuotientExt K L ℘ (b ^ p) =
      (℘.map (algebraMap K L)) ^ (p - 1) * (fermatQuotientExt K L ℘ b) ^ p := by
  have _ : CharP L p := charP_of_injective_algebraMap' K p
  have _ : CharP L[X] p := Polynomial.charP
  have h1 : (b ^ p) ^ (Nat.card K ^ ℘.natDegree) - b ^ p =
      (b ^ (Nat.card K ^ ℘.natDegree) - b) ^ p := by
    rw [sub_pow_char, ← pow_mul, mul_comm p, pow_mul]
  have h2 : (b ^ (Nat.card K ^ ℘.natDegree) - b) ^ p =
      ℘.map (algebraMap K L) *
        ((℘.map (algebraMap K L)) ^ (p - 1) * (fermatQuotientExt K L ℘ b) ^ p) := by
    rw [← mul_fermatQuotientExt_eq hcard hmon hirr b, mul_pow, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  rw [fermatQuotientExt_def, h1, h2, mul_divByMonic_cancel_left _ (hmon.map _)]

/-- Over `L / K` with `Nat.card L = Nat.card K ^ ℘.natDegree`, `℘.map (algebraMap K L)` divides
`fermatQuotientExt K L ℘ (b ^ p)`. -/
theorem map_dvd_fermatQuotientExt_pow_char {K L : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] {℘ : K[X]} (hcard : Nat.card L = Nat.card K ^ ℘.natDegree) (hmon : ℘.Monic)
    (hirr : Irreducible ℘) {p : ℕ} [Fact p.Prime] [CharP K p] (b : L[X]) :
    ℘.map (algebraMap K L) ∣ fermatQuotientExt K L ℘ (b ^ p) := by
  rw [fermatQuotientExt_pow_char hcard hmon hirr b]
  exact dvd_mul_of_dvd_left
    (dvd_pow_self _ (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)) _

/-- Over `L / K` with `Nat.card L = Nat.card K ^ ℘.natDegree`, if `θ : L` is a root of `℘`, then
`(fermatQuotientExt K L ℘ (b ^ p)).eval θ = 0`. -/
theorem eval_fermatQuotientExt_pow_char_eq_zero {K L : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] {℘ : K[X]} (hcard : Nat.card L = Nat.card K ^ ℘.natDegree) (hmon : ℘.Monic)
    (hirr : Irreducible ℘) {p : ℕ} [Fact p.Prime] [CharP K p] (b : L[X]) {θ : L}
    (hθ : (℘.map (algebraMap K L)).eval θ = 0) :
    (fermatQuotientExt K L ℘ (b ^ p)).eval θ = 0 :=
  eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd_fermatQuotientExt_pow_char hcard hmon hirr b) hθ

/-- Over a commutative ring `E` of characteristic `p`, `(teichDiffQuot θ (b ^ p)).eval θ = 0`. -/
theorem eval_teichDiffQuot_pow_char_eq_zero {E : Type*} [CommRing E] (θ : E) {p : ℕ} [CharP E p]
    (b : E[X]) : (teichDiffQuot θ (b ^ p)).eval θ = 0 := by
  rw [eval_teichDiffQuot_eq_eval_derivative, derivative_pow_char, eval_zero]

/-- The formal derivative satisfies `(derivative a).degree ≤ (a.natDegree - 1 : ℕ)` over any
semiring (complementing Mathlib's `Polynomial.degree_derivative_le` and
`Polynomial.natDegree_derivative_le`). -/
theorem degree_derivative_le_sub_one {E : Type*} [Semiring E] (a : E[X]) :
    (derivative a).degree ≤ ((a.natDegree - 1 : ℕ) : WithBot ℕ) := by
  rcases eq_or_ne (derivative a) 0 with h0 | h0
  · simp [h0]
  · rw [degree_eq_natDegree h0]; exact WithBot.coe_le_coe.mpr (natDegree_derivative_le a)

/-- Over a semiring without zero divisors, for `0 < a.natDegree`, the derivative degree drops
strictly below `a.natDegree - 1` (or `derivative a = 0`) if and only if `ringChar E ∣ a.natDegree`.
-/
theorem degree_derivative_lt_iff_char_dvd {E : Type*} [Semiring E] [NoZeroDivisors E]
    {a : E[X]} (ha : 0 < a.natDegree) :
    (derivative a = 0 ∨ (derivative a).natDegree < a.natDegree - 1) ↔
      ringChar E ∣ a.natDegree := by
  have hlc : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt ha)
  have hcoeff : (derivative a).coeff (a.natDegree - 1) = a.leadingCoeff * (a.natDegree : E) := by
    have hm : a.natDegree - 1 + 1 = a.natDegree := Nat.sub_add_cancel ha
    rw [coeff_derivative, hm, leadingCoeff, ← Nat.cast_add_one, hm]
  have hdrop : (derivative a = 0 ∨ (derivative a).natDegree < a.natDegree - 1) ↔
      (derivative a).coeff (a.natDegree - 1) = 0 := by
    constructor
    · rintro (h0 | hlt)
      · simp [h0]
      · exact coeff_eq_zero_of_natDegree_lt hlt
    · intro hcz
      rcases eq_or_ne (derivative a) 0 with h0 | hne
      · exact Or.inl h0
      · exact Or.inr <| lt_of_le_of_ne (natDegree_derivative_le a) fun heq ↦
          leadingCoeff_ne_zero.mpr hne (by rw [leadingCoeff, heq, hcz])
  rw [hdrop, hcoeff, mul_eq_zero, or_iff_right hlc, ringChar.spec]

private lemma natDegree_pow_sub_self_divByMonic {K L : Type*} [Field K] [Finite K] [Field L]
    {℘ : K[X]} {g : L[X]} (hg : g.Monic) (hdeg_g : g.natDegree = ℘.natDegree)
    (h℘ : 0 < ℘.natDegree) {a : L[X]} (ha : 0 < a.natDegree) :
    ((a ^ (Nat.card K ^ ℘.natDegree) - a) /ₘ g).natDegree =
      Nat.card K ^ ℘.natDegree * a.natDegree - ℘.natDegree := by
  have hqd : 1 < Nat.card K ^ ℘.natDegree := Nat.one_lt_pow h℘.ne' Finite.one_lt_card
  have ha0 : a ≠ 0 := ne_zero_of_natDegree_gt ha
  have hlt : a.natDegree < (a ^ (Nat.card K ^ ℘.natDegree)).natDegree := by
    rw [natDegree_pow' (pow_ne_zero _ (leadingCoeff_ne_zero.mpr ha0))]
    exact lt_mul_of_one_lt_left ha hqd
  rw [natDegree_divByMonic _ hg, natDegree_sub_eq_left_of_natDegree_lt hlt,
    natDegree_pow' (pow_ne_zero _ (leadingCoeff_ne_zero.mpr ha0)), hdeg_g]

/-- Degree formula for `fermatQuotient K ℘ a` when `0 < ℘.natDegree` and `0 < a.natDegree`. -/
theorem natDegree_fermatQuotient {K : Type*} [Field K] [Finite K] {℘ a : K[X]}
    (hmon : ℘.Monic) (h℘ : 0 < ℘.natDegree) (ha : 0 < a.natDegree) :
    (fermatQuotient K ℘ a).natDegree = Nat.card K ^ ℘.natDegree * a.natDegree - ℘.natDegree :=
  natDegree_pow_sub_self_divByMonic hmon rfl h℘ ha

/-- Degree formula for `fermatQuotientExt K L ℘ a` when `0 < ℘.natDegree` and `0 < a.natDegree`. -/
theorem natDegree_fermatQuotientExt {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    {℘ : K[X]} (hmon : ℘.Monic) (h℘ : 0 < ℘.natDegree) {a : L[X]} (ha : 0 < a.natDegree) :
    (fermatQuotientExt K L ℘ a).natDegree =
      Nat.card K ^ ℘.natDegree * a.natDegree - ℘.natDegree :=
  natDegree_pow_sub_self_divByMonic (hmon.map _) (natDegree_map (algebraMap K L)) h℘ ha

/-- Degree formula for `teichDiffQuot θ a` over any commutative ring. -/
theorem natDegree_teichDiffQuot {E : Type*} [CommRing E] (θ : E) (a : E[X]) :
    (teichDiffQuot θ a).natDegree = a.natDegree - 1 := by
  rw [← natDegree_taylor (teichDiffQuot θ a) θ, taylor_teichDiffQuot,
    natDegree_divX_eq_natDegree_tsub_one, natDegree_taylor]

/-- Iterated degree formula for `teichDiffQuotIter θ i a` over any commutative ring. -/
theorem natDegree_teichDiffQuotIter {E : Type*} [CommRing E] (θ : E) (i : ℕ) (a : E[X]) :
    (teichDiffQuotIter θ i a).natDegree = a.natDegree - i := by
  induction i with
  | zero => simp
  | succ i ih => rw [teichDiffQuotIter_succ, natDegree_teichDiffQuot, ih, Nat.sub_sub]

/-- Explicit summation expansion for `Polynomial.derivative`. -/
theorem derivative_eq_sum_range {E : Type*} [Semiring E] (a : E[X]) :
    derivative a =
      ∑ i ∈ Finset.range (a.natDegree + 1), C (a.coeff i * (i : E)) * X ^ (i - 1) := by
  conv_lhs => rw [a.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [derivative_C_mul_X_pow]

/-- Explicit summation expansion for `fermatQuotient`. -/
theorem fermatQuotient_eq_sum_range {K : Type*} [Field K] [Finite K] (℘ a : K[X]) :
    fermatQuotient K ℘ a =
      ∑ i ∈ Finset.range (a.natDegree + 1), C (a.coeff i) * fermatQuotient K ℘ (X ^ i) := by
  conv_lhs => rw [a.as_sum_range_C_mul_X_pow]
  simp only [← smul_eq_C_mul, ← fermatQuotientLinearMap_apply K ℘, map_sum, map_smul]

/-- Explicit summation expansion for `fermatQuotientExt`. -/
theorem fermatQuotientExt_eq_sum_range {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    {℘ : K[X]} (hcard : Nat.card L = Nat.card K ^ ℘.natDegree) (f : L[X]) :
    fermatQuotientExt K L ℘ f =
      ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * fermatQuotientExt K L ℘ (X ^ i) := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
  simp only [← smul_eq_C_mul, ← fermatQuotientExtLinearMap_apply K L ℘ hcard, map_sum, map_smul]

/-- Monomial formula for `teichDiffQuot θ (X ^ i)`. -/
theorem teichDiffQuot_X_pow {E : Type*} [CommRing E] (θ : E) (i : ℕ) :
    teichDiffQuot θ (X ^ i) = ∑ j ∈ Finset.range i, X ^ (i - 1 - j) * C (θ ^ j) := by
  nontriviality E
  let S : ℕ → E[X] := fun n ↦ ∑ j ∈ Finset.range n, X ^ (n - 1 - j) * C (θ ^ j)
  have hS : ∀ n, (X - C θ) * S n = X ^ n - C (θ ^ n) := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      have hsplit : S (n + 1) = X ^ n + C θ * S n := by
        dsimp [S]
        rw [Finset.sum_range_succ']
        simp only [pow_zero, map_one, mul_one, tsub_zero]
        rw [add_comm, Finset.mul_sum]
        refine congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun j hj ↦ ?_)
        have hjlt : j < n := Finset.mem_range.mp hj
        have hexp : n - (j + 1) = n - 1 - j := by omega
        rw [hexp, pow_succ, map_mul]; ring
      rw [hsplit, mul_add, mul_left_comm (X - C θ), ih, pow_succ', pow_succ', map_mul]; ring
  rw [teichDiffQuot_def]
  refine (div_modByMonic_unique (S i) 0 (monic_X_sub_C θ) ⟨?_, ?_⟩).1
  · rw [zero_add, hS, eval_pow, eval_X]
  · rw [degree_zero, degree_X_sub_C]; exact WithBot.bot_lt_coe 1

/-- Explicit summation expansion for `teichDiffQuot`. -/
theorem teichDiffQuot_eq_sum_range {E : Type*} [CommRing E] (θ : E) (a : E[X]) :
    teichDiffQuot θ a =
      ∑ i ∈ Finset.range (a.natDegree + 1),
        C (a.coeff i) * ∑ j ∈ Finset.range i, X ^ (i - 1 - j) * C (θ ^ j) := by
  conv_lhs => rw [a.as_sum_range_C_mul_X_pow]
  rw [← teichDiffQuotLinearMap_apply θ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [teichDiffQuotLinearMap_apply, ← smul_eq_C_mul, teichDiffQuot_smul, smul_eq_C_mul,
    teichDiffQuot_X_pow]

end Remarks

section Benchmarks

/-- Concrete non-vacuity and separation check over `ZMod 3` with the monic irreducible quadratic
`℘ = X ^ 2 + 1`: `X ^ 3` is `℘`-Wieferich whereas `X` is not, and `ResField` has cardinality `9`. -/
theorem arithmeticDerivatives_nonvacuity_zmod_three :
    (X ^ 2 + 1 : (ZMod 3)[X]).Monic ∧ Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) ∧
    Nat.card (ResField (ZMod 3) (X ^ 2 + 1)) = 9 ∧
    IsWieferich (ZMod 3) (X ^ 2 + 1) (X ^ 3) ∧ ¬ IsWieferich (ZMod 3) (X ^ 2 + 1) X := by
  have hc1 : (X ^ 2 + 1 : (ZMod 3)[X]) = X ^ 2 + C 1 := by rw [C_1]
  have hmon : (X ^ 2 + 1 : (ZMod 3)[X]).Monic := by
    rw [hc1]; exact monic_X_pow_add_C 1 (by decide)
  have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by rw [hc1]; exact natDegree_X_pow_add_C
  have hirr : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x hx ↦ ?_
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    fin_cases x <;> exact absurd hx (by decide)
  refine ⟨hmon, hirr, ?_, ?_, ?_⟩
  · rw [natCard_resField_eq hirr.ne_zero, Nat.card_zmod, hdeg]; rfl
  · rw [isWieferich_iff_dvd_fermatQuotient hmon hirr]
    exact dvd_fermatQuotient_pow_char hmon hirr (p := 3) X
  · rw [isWieferich_iff, Nat.card_zmod, hdeg]
    intro hdvd
    have hexp : (X ^ (3 ^ 2) - X : (ZMod 3)[X]) =
        (X ^ 2 + 1) * (X ^ 7 - X ^ 5 + X ^ 3 - X) := by ring
    rw [hexp, sq, mul_dvd_mul_iff_left hirr.ne_zero] at hdvd
    have h3 : (3 : (ZMod 3)[X]) = 0 := by rw [← map_ofNat C, show (3 : ZMod 3) = 0 from rfl, C_0]
    have hsub : (X ^ 7 - X ^ 5 + X ^ 3 - X : (ZMod 3)[X]) -
        ((X ^ 2 + 1) * (X ^ 5 + X ^ 3) - X) = -(3 : (ZMod 3)[X]) * X ^ 5 := by ring
    rw [h3, neg_zero, zero_mul, sub_eq_zero] at hsub
    have hX : (X ^ 2 + 1 : (ZMod 3)[X]) ∣ X := by
      rwa [hsub, dvd_sub_right (dvd_mul_right _ _)] at hdvd
    have hle := natDegree_le_of_dvd hX X_ne_zero
    rw [hdeg, natDegree_X] at hle; omega

end Benchmarks

end Papers.arxiv_2211_01076

end
