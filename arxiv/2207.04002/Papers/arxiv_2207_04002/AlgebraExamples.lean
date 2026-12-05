module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernanda D. de Melo Hernández, Cesar A.
   Hernández Melo, Horacio Tapia-Recillas, "About quadratic residues in a class of rings",
   arXiv:2207.04002 (v1), https://arxiv.org/abs/2207.04002v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04002.Applications
public import Papers.arxiv_2207_04002.ModularExamples
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Dual-Number and Group-Ring Examples of Quadratic Residue Lifting

This module formalizes Examples `\label{Horacio}` (`main.tex`, lines 567–594) and
`\label{destricta}` (`main.tex`, lines 712–748) of Fernanda D. de Melo Hernández, César A.
Hernández Melo, and Horacio Tapia-Recillas, *About quadratic residues in a class of rings*
(`arXiv:2207.04002v1`), over the canonical carriers `DualNumber (ZMod (p ^ i))`,
`MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2))`, `Ring.quadResUnits`, and
`Ring.sqSolutions`, wired directly to `geralNil_*` and `geralNilGR_*` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_04002.dualNumberEquivPolynomialQuot`,
  `Papers.arxiv_2207_04002.dualZModPowEquivPolynomialQuot`,
  `Papers.arxiv_2207_04002.dualZModPow_card`,
  `Papers.arxiv_2207_04002.dualZModPow_isUnit_iff`,
  `Papers.arxiv_2207_04002.dualZModPow_isUnit_inl_add_inr_iff`,
  `Papers.arxiv_2207_04002.dualZModPow_card_units`,
  `Papers.arxiv_2207_04002.dualZModPow_card_units_totient`,
  `Papers.arxiv_2207_04002.dualZModPow_quotEquiv`,
  `Papers.arxiv_2207_04002.dualZModPow_ideal_isMaximal`,
  `Papers.arxiv_2207_04002.dualZModPow_quot_ringChar`,
  `Papers.arxiv_2207_04002.dualZModPow_quot_card_units`,
  `Papers.arxiv_2207_04002.dualZModPow_ideal_nilpotencyClass`,
  `Papers.arxiv_2207_04002.dualZModPow_card_ideal`,
  `Papers.arxiv_2207_04002.horacio_bullet1`,
  `Papers.arxiv_2207_04002.horacio_bullet2`,
  `Papers.arxiv_2207_04002.horacio_bullet3`,
  `Papers.arxiv_2207_04002.horacio_bullet4`:
  the dual-number ring `DualNumber (ZMod (p ^ i))` modulo `Ideal.span {p, DualNumber.eps}`.
* `Papers.arxiv_2207_04002.groupRingC2_card`,
  `Papers.arxiv_2207_04002.groupRingC2EquivPolynomialQuot`,
  `Papers.arxiv_2207_04002.groupRingZModPowC2EquivPolynomialQuot`,
  `Papers.arxiv_2207_04002.groupRingZModPC2EquivProd`,
  `Papers.arxiv_2207_04002.groupRingZModPC2_isUnit_iff`,
  `Papers.arxiv_2207_04002.groupRingZModPC2_card_units`,
  `Papers.arxiv_2207_04002.groupRingZModPowC2_quotEquiv`,
  `Papers.arxiv_2207_04002.groupRingZModPowC2_card_units`,
  `Papers.arxiv_2207_04002.destricta_bullet1`,
  `Papers.arxiv_2207_04002.destricta_bullet2`,
  `Papers.arxiv_2207_04002.destricta_bullet3`,
  `Papers.arxiv_2207_04002.destricta_bullet4`,
  `Papers.arxiv_2207_04002.destricta_bullet4_const`,
  `Papers.arxiv_2207_04002.destricta_p3_quot`,
  `Papers.arxiv_2207_04002.destricta_p3_inst`,
  `Papers.arxiv_2207_04002.horacio_and_destricta_nondegenerate_witness`:
  the cyclic-group-of-order-2 group ring `(ZMod (p ^ i))[C₂]` and its `p = 3` specialization.

## Source correspondence

* `main.tex` (`arXiv:2207.04002v1`):
  * Example `\label{Horacio}` (lines 567–594).
  * Example `\label{destricta}` (lines 712–748).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_04002

open scoped Polynomial

/-! ### Shared Prime-Power and `ZMod` Helpers -/

section Helpers

private lemma ringEquiv_isUnit_iff {A B : Type*} [Semiring A] [Semiring B] (e : A ≃+* B) {x : A} :
    IsUnit (e x) ↔ IsUnit x :=
  ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩

private lemma zmod_prime_isUnit_iff_ne_zero {p : ℕ} (hp : p.Prime) {a : ZMod p} :
    IsUnit a ↔ a ≠ 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  conv_rhs => rw [← ZMod.natCast_zmod_val a]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  exact not_congr (ZMod.natCast_eq_zero_iff a.val p).symm

private lemma zmod_prime_isField {p : ℕ} (hp : p.Prime) : IsField (ZMod p) where
  exists_pair_ne := ⟨0, 1, by
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one] at h1
    exact zero_ne_one h1⟩
  mul_comm := mul_comm
  mul_inv_cancel := fun {a} ha ↦
    ⟨a⁻¹, ZMod.mul_inv_of_unit a ((zmod_prime_isUnit_iff_ne_zero hp).mpr ha)⟩

private lemma zmod_prime_pow_pred_ne_zero {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    ((p ^ (i - 1) : ℕ) : ZMod (p ^ i)) ≠ 0 := by
  intro h0
  have hdvd : p ^ i ∣ p ^ (i - 1) := (ZMod.natCast_eq_zero_iff (p ^ (i - 1)) (p ^ i)).mp h0
  have hle : p ^ i ≤ p ^ (i - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
  have hlt : p ^ (i - 1) < p ^ i := Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

private lemma zmod_castHom_val_mod {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (a : ZMod (p ^ i)) :
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) ((a.val % p : ℕ) : ZMod (p ^ i)) =
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) a := by
  have : NeZero (p ^ i) := ⟨pow_ne_zero i hp.ne_zero⟩
  rw [map_natCast, ZMod.natCast_mod]
  conv_rhs => rw [← ZMod.natCast_zmod_val a, map_natCast]

private lemma ringChar_eq_of_ringEquiv_zmod {S : Type*} [Ring S] {p : ℕ} (e : S ≃+* ZMod p) :
    ringChar S = p := by
  rw [ringChar.eq_iff]
  refine ⟨fun n ↦ ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  have h := e.injective.eq_iff (a := (n : S)) (b := 0)
  simpa only [map_natCast, map_zero] using h.symm

end Helpers

/-! ### Example `\label{Horacio}`: Dual Numbers over `ZMod (p ^ i)` -/

section Horacio

private noncomputable def dualNumberToPolyQuot (A : Type*) [CommRing A] :
    DualNumber A →+* A[X] ⧸ Ideal.span {(Polynomial.X : A[X]) ^ 2} :=
  let I : Ideal A[X] := Ideal.span {(Polynomial.X : A[X]) ^ 2}
  let xBar : A[X] ⧸ I := Ideal.Quotient.mk I Polynomial.X
  have hxBar_sq : xBar * xBar = 0 := by
    change Ideal.Quotient.mk I Polynomial.X * Ideal.Quotient.mk I Polynomial.X = 0
    rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  (DualNumber.lift ⟨(Algebra.ofId A (A[X] ⧸ I), xBar), hxBar_sq,
    fun _ ↦ Commute.all _ _⟩).toRingHom

private lemma dualNumberToPolyQuot_inl {A : Type*} [CommRing A] (a : A) :
    dualNumberToPolyQuot A (TrivSqZeroExt.inl a) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X]) ^ 2}) (Polynomial.C a) := by
  change DualNumber.lift _ (TrivSqZeroExt.inl a) = _
  rw [DualNumber.lift_apply_inl]
  rfl

private lemma dualNumberToPolyQuot_eps (A : Type*) [CommRing A] :
    dualNumberToPolyQuot A DualNumber.eps =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X]) ^ 2}) Polynomial.X :=
  DualNumber.lift_apply_eps _

private noncomputable def polyQuotToDualNumber (A : Type*) [CommRing A] :
    (A[X] ⧸ Ideal.span {(Polynomial.X : A[X]) ^ 2}) →+* DualNumber A :=
  let I : Ideal A[X] := Ideal.span {(Polynomial.X : A[X]) ^ 2}
  let ev : A[X] →+* DualNumber A :=
    Polynomial.eval₂RingHom (TrivSqZeroExt.inlHom A A) DualNumber.eps
  have hker : ∀ q ∈ I, ev q = 0 := by
    intro q hq
    rw [Ideal.mem_span_singleton'] at hq
    obtain ⟨r, rfl⟩ := hq
    simp [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X]
  Ideal.Quotient.lift I ev hker

/-- General ring isomorphism `DualNumber A ≃+* A[X] ⧸ Ideal.span {X ^ 2}` for any commutative
ring `A`. -/
noncomputable def dualNumberEquivPolynomialQuot (A : Type*) [CommRing A] :
    DualNumber A ≃+* A[X] ⧸ Ideal.span {(Polynomial.X : A[X]) ^ 2} :=
  let I : Ideal A[X] := Ideal.span {(Polynomial.X : A[X]) ^ 2}
  have hgf : (polyQuotToDualNumber A).comp (dualNumberToPolyQuot A) =
      RingHom.id (DualNumber A) := by
    apply DualNumber.ringHom_ext
    · apply RingHom.ext
      intro a
      change polyQuotToDualNumber A (dualNumberToPolyQuot A (TrivSqZeroExt.inl a)) =
        TrivSqZeroExt.inl a
      rw [dualNumberToPolyQuot_inl]
      simp [polyQuotToDualNumber, Polynomial.coe_eval₂RingHom]
    · change polyQuotToDualNumber A (dualNumberToPolyQuot A DualNumber.eps) = DualNumber.eps
      rw [dualNumberToPolyQuot_eps]
      simp [polyQuotToDualNumber, Polynomial.coe_eval₂RingHom]
  have hfg : (dualNumberToPolyQuot A).comp (polyQuotToDualNumber A) =
      RingHom.id (A[X] ⧸ I) := by
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change dualNumberToPolyQuot A
          (polyQuotToDualNumber A (Ideal.Quotient.mk I (Polynomial.C a))) =
        Ideal.Quotient.mk I (Polynomial.C a)
      have hgC : polyQuotToDualNumber A (Ideal.Quotient.mk I (Polynomial.C a)) =
          TrivSqZeroExt.inl a := by
        dsimp only [I]
        simp [polyQuotToDualNumber, Polynomial.coe_eval₂RingHom]
      rw [hgC, dualNumberToPolyQuot_inl]
    · change dualNumberToPolyQuot A
          (polyQuotToDualNumber A (Ideal.Quotient.mk I Polynomial.X)) =
        Ideal.Quotient.mk I Polynomial.X
      have hgX : polyQuotToDualNumber A (Ideal.Quotient.mk I Polynomial.X) = DualNumber.eps := by
        dsimp only [I]
        simp [polyQuotToDualNumber, Polynomial.coe_eval₂RingHom]
      rw [hgX, dualNumberToPolyQuot_eps]
  RingEquiv.ofRingHom (dualNumberToPolyQuot A) (polyQuotToDualNumber A) hfg hgf

/-- Evaluation of `dualNumberEquivPolynomialQuot` on `TrivSqZeroExt.inl a`. -/
@[simp]
theorem dualNumberEquivPolynomialQuot_inl {A : Type*} [CommRing A] (a : A) :
    dualNumberEquivPolynomialQuot A (TrivSqZeroExt.inl a) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X]) ^ 2}) (Polynomial.C a) :=
  dualNumberToPolyQuot_inl a

/-- Evaluation of `dualNumberEquivPolynomialQuot` on `DualNumber.eps`. -/
@[simp]
theorem dualNumberEquivPolynomialQuot_eps (A : Type*) [CommRing A] :
    dualNumberEquivPolynomialQuot A DualNumber.eps =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X]) ^ 2}) Polynomial.X :=
  dualNumberToPolyQuot_eps A

/-- Ring isomorphism `DualNumber (ZMod (p ^ i)) ≃+* (ZMod (p ^ i))[X] ⧸ Ideal.span {X ^ 2}`. -/
noncomputable def dualZModPowEquivPolynomialQuot (p i : ℕ) :
    DualNumber (ZMod (p ^ i)) ≃+*
      (ZMod (p ^ i))[X] ⧸ Ideal.span {(Polynomial.X : (ZMod (p ^ i))[X]) ^ 2} :=
  dualNumberEquivPolynomialQuot (ZMod (p ^ i))

/-- Definitional expansion of `dualZModPowEquivPolynomialQuot`. -/
theorem dualZModPowEquivPolynomialQuot_def (p i : ℕ) :
    dualZModPowEquivPolynomialQuot p i = dualNumberEquivPolynomialQuot (ZMod (p ^ i)) := by
  rfl

private def dualNumberEquivProd (A : Type*) [Semiring A] : DualNumber A ≃ A × A where
  toFun x := (x.fst, x.snd)
  invFun q := TrivSqZeroExt.inl q.1 + TrivSqZeroExt.inr q.2
  left_inv x := by ext <;> simp
  right_inv q := by ext <;> simp

private lemma dualZModPow_finite {p i : ℕ} (hp : p.Prime) :
    Finite (DualNumber (ZMod (p ^ i))) := by
  have : NeZero (p ^ i) := ⟨pow_ne_zero i hp.ne_zero⟩
  exact Finite.of_equiv (ZMod (p ^ i) × ZMod (p ^ i))
    (dualNumberEquivProd (ZMod (p ^ i))).symm

/-- Cardinality of `DualNumber (ZMod (p ^ i))`:
`Nat.card (DualNumber (ZMod (p ^ i))) = p ^ (2 * i)`. -/
theorem dualZModPow_card (p i : ℕ) :
    Nat.card (DualNumber (ZMod (p ^ i))) = p ^ (2 * i) := by
  rw [Nat.card_congr (dualNumberEquivProd (ZMod (p ^ i))), Nat.card_prod, Nat.card_zmod,
    ← pow_add, two_mul]

/-- Unit characterization in `DualNumber (ZMod (p ^ i))`: an element `x` is a unit if and only
if its scalar part `x.fst` is a unit in `ZMod (p ^ i)`. -/
theorem dualZModPow_isUnit_iff {p i : ℕ} (x : DualNumber (ZMod (p ^ i))) :
    IsUnit x ↔ IsUnit x.fst :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst

/-- Unit characterization in `DualNumber (ZMod (p ^ i))` for `inl a + inr b`. -/
theorem dualZModPow_isUnit_inl_add_inr_iff {p i : ℕ} (a b : ZMod (p ^ i)) :
    IsUnit (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : DualNumber (ZMod (p ^ i))) ↔
      IsUnit a := by
  rw [dualZModPow_isUnit_iff]
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

/-- Cardinality of the unit group `(DualNumber (ZMod (p ^ i)))ˣ` for prime `p` and `1 ≤ i`:
`Nat.card (DualNumber (ZMod (p ^ i)))ˣ = (p - 1) * p ^ (2 * i - 1)`. -/
theorem dualZModPow_card_units {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    Nat.card (DualNumber (ZMod (p ^ i)))ˣ = (p - 1) * p ^ (2 * i - 1) := by
  let e : (DualNumber (ZMod (p ^ i)))ˣ ≃ (ZMod (p ^ i))ˣ × ZMod (p ^ i) :=
    { toFun := fun u ↦ (Units.map (TrivSqZeroExt.fstHom (ZMod (p ^ i)) (ZMod (p ^ i))
        (ZMod (p ^ i))).toRingHom.toMonoidHom u, (u : DualNumber (ZMod (p ^ i))).snd)
      invFun := fun q ↦
        (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by
          rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
          exact q.1.isUnit :
            IsUnit (TrivSqZeroExt.inl (q.1 : ZMod (p ^ i)) +
              TrivSqZeroExt.inr q.2 : DualNumber (ZMod (p ^ i))).fst)).unit
      left_inv := fun u ↦ by
        apply Units.ext
        ext <;> simp
      right_inv := fun q ↦ by
        ext <;> simp }
  rw [Nat.card_congr e, Nat.card_prod, card_units_zmod_pow hp hi, Nat.card_zmod]
  calc
    p ^ (i - 1) * (p - 1) * p ^ i
      = (p - 1) * (p ^ (i - 1) * p ^ i) := by ring
    _ = (p - 1) * p ^ (i - 1 + i) := by rw [← pow_add]
    _ = (p - 1) * p ^ (2 * i - 1) := by congr 2; omega

/-- Totient factorization of the unit-group cardinality `(DualNumber (ZMod (p ^ i)))ˣ` for
prime `p` and `1 ≤ i`:
`Nat.card (DualNumber (ZMod (p ^ i)))ˣ = Nat.totient (p ^ i) * p ^ i`. -/
theorem dualZModPow_card_units_totient {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    Nat.card (DualNumber (ZMod (p ^ i)))ˣ = Nat.totient (p ^ i) * p ^ i := by
  rw [dualZModPow_card_units hp hi, Nat.totient_prime_pow hp hi]
  calc
    (p - 1) * p ^ (2 * i - 1)
      = (p - 1) * p ^ (i - 1 + i) := by congr 2; omega
    _ = (p - 1) * (p ^ (i - 1) * p ^ i) := by rw [← pow_add]
    _ = p ^ (i - 1) * (p - 1) * p ^ i := by ring

private def dualZModPowProjHom {p i : ℕ} (hi : 1 ≤ i) :
    DualNumber (ZMod (p ^ i)) →+* ZMod p :=
  (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)).comp
    (TrivSqZeroExt.fstHom (ZMod (p ^ i)) (ZMod (p ^ i)) (ZMod (p ^ i))).toRingHom

private lemma dualZModPowProjHom_apply {p i : ℕ} (hi : 1 ≤ i) (x : DualNumber (ZMod (p ^ i))) :
    dualZModPowProjHom hi x = ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x.fst :=
  rfl

private lemma dualZModPowProjHom_surjective {p i : ℕ} (hi : 1 ≤ i) :
    Function.Surjective (dualZModPowProjHom (p := p) (i := i) hi) := by
  intro z
  obtain ⟨a, rfl⟩ := castHom_zmod_pow_surjective (p := p) (k := i) hi z
  exact ⟨TrivSqZeroExt.inl a, by simp [dualZModPowProjHom_apply]⟩

private lemma dualZModPowProjHom_ker {p i : ℕ} (hi : 1 ≤ i) :
    RingHom.ker (dualZModPowProjHom (p := p) (i := i) hi) =
      Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps} := by
  let R := DualNumber (ZMod (p ^ i))
  let N : Ideal R := Ideal.span {(p : R), DualNumber.eps}
  ext x
  rw [RingHom.mem_ker, dualZModPowProjHom_apply]
  constructor
  · intro hx
    have hfst : x.fst ∈ Ideal.span {(p : ZMod (p ^ i))} := by
      rw [← ker_castHom_zmod_pow hi, RingHom.mem_ker]
      exact hx
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp hfst
    have hdecomp :
        x = TrivSqZeroExt.inl k * (p : R) + TrivSqZeroExt.inl x.snd * DualNumber.eps := by
      ext
      · change x.fst = k * (p : ZMod (p ^ i)) + x.snd * 0
        rw [mul_zero, add_zero, hk]
      · change x.snd = (k * 0 + 0 * (p : ZMod (p ^ i))) + (x.snd * 1 + 0 * 0)
        ring
    rw [hdecomp]
    refine N.add_mem ?_ ?_
    · exact Ideal.mul_mem_left N _ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.mul_mem_left N _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · intro hx
    have hle : N ≤ RingHom.ker (dualZModPowProjHom hi) := by
      rw [Ideal.span_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · change dualZModPowProjHom hi (p : R) = 0
        rw [map_natCast, ZMod.natCast_self]
      · change ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (DualNumber.eps.fst) = 0
        simp
    exact hle hx

/-- Ring isomorphism `DualNumber (ZMod (p ^ i)) ⧸ Ideal.span {p, DualNumber.eps} ≃+* ZMod p`
for `1 ≤ i`. -/
noncomputable def dualZModPow_quotEquiv {p i : ℕ} (hi : 1 ≤ i) :
    (DualNumber (ZMod (p ^ i)) ⧸
        Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps}) ≃+*
      ZMod p :=
  (Ideal.quotEquivOfEq (dualZModPowProjHom_ker hi).symm).trans
    (RingHom.quotientKerEquivOfSurjective (dualZModPowProjHom_surjective hi))

/-- Evaluation of `dualZModPow_quotEquiv` on a quotient residue class. -/
@[simp]
theorem dualZModPow_quotEquiv_mk {p i : ℕ} (hi : 1 ≤ i)
    (x : DualNumber (ZMod (p ^ i))) :
    dualZModPow_quotEquiv hi
        (Ideal.Quotient.mk (Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps}) x) =
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x.fst := by
  rw [dualZModPow_quotEquiv]
  rfl

/-- The ideal `Ideal.span {p, DualNumber.eps}` in `DualNumber (ZMod (p ^ i))` is maximal for
prime `p` and `1 ≤ i`. -/
theorem dualZModPow_ideal_isMaximal {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    (Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps}).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (dualZModPow_quotEquiv hi).toMulEquiv.isField (zmod_prime_isField hp)

/-- The quotient ring `DualNumber (ZMod (p ^ i)) ⧸ Ideal.span {p, DualNumber.eps}` has
characteristic `p` for `1 ≤ i`. -/
theorem dualZModPow_quot_ringChar {p i : ℕ} (hi : 1 ≤ i) :
    ringChar (DualNumber (ZMod (p ^ i)) ⧸
      Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps}) = p :=
  ringChar_eq_of_ringEquiv_zmod (dualZModPow_quotEquiv hi)

/-- Cardinality of the unit group of
`DualNumber (ZMod (p ^ i)) ⧸ Ideal.span {p, DualNumber.eps}` for prime `p` and `1 ≤ i`:
it equals `p - 1`. -/
theorem dualZModPow_quot_card_units {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    Nat.card (DualNumber (ZMod (p ^ i)) ⧸
      Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps})ˣ = p - 1 := by
  rw [Nat.card_congr (Units.mapEquiv (dualZModPow_quotEquiv hi).toMulEquiv).toEquiv]
  exact card_units_zmod_prime hp

private lemma dualZModPow_ideal_pow_mem {p i : ℕ} (hi : 1 ≤ i) :
    ∀ m : ℕ, ∀ x ∈ (Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps}) ^ m,
      x.fst ∈ Ideal.span {(p : ZMod (p ^ i)) ^ m} ∧
        x.snd ∈ Ideal.span {(p : ZMod (p ^ i)) ^ (m - 1)} := by
  let R := DualNumber (ZMod (p ^ i))
  let N : Ideal R := Ideal.span {(p : R), DualNumber.eps}
  let J : ℕ → Ideal R := fun k ↦
    { carrier := {x : R | x.fst ∈ Ideal.span {(p : ZMod (p ^ i)) ^ k} ∧
        x.snd ∈ Ideal.span {(p : ZMod (p ^ i)) ^ (k - 1)}}
      zero_mem' := ⟨Ideal.zero_mem _, Ideal.zero_mem _⟩
      add_mem' := fun ha hb ↦ ⟨Ideal.add_mem _ ha.1 hb.1, Ideal.add_mem _ ha.2 hb.2⟩
      smul_mem' := fun c _ ha ↦ by
        refine ⟨?_, ?_⟩
        · change c.fst * _ ∈ _
          exact Ideal.mul_mem_left _ c.fst ha.1
        · change c.fst * _ + c.snd * _ ∈ _
          refine Ideal.add_mem _ (Ideal.mul_mem_left _ c.fst ha.2) ?_
          have hle : Ideal.span {(p : ZMod (p ^ i)) ^ k} ≤
              Ideal.span {(p : ZMod (p ^ i)) ^ (k - 1)} := by
            rw [Ideal.span_singleton_le_span_singleton]
            exact pow_dvd_pow _ (Nat.sub_le k 1)
          exact Ideal.mul_mem_left _ c.snd (hle ha.1) }
  intro m
  change N ^ m ≤ J m
  induction m with
  | zero =>
    intro x _
    simp [J, Ideal.span_singleton_one]
  | succ m ih =>
    rw [pow_succ]
    refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
    have hx' := ih hx
    have hy_fst : y.fst ∈ Ideal.span {(p : ZMod (p ^ i))} := by
      rw [← ker_castHom_zmod_pow hi, RingHom.mem_ker]
      have hker := dualZModPowProjHom_ker (p := p) hi
      have hy_ker : y ∈ RingHom.ker (dualZModPowProjHom hi) := hker.symm ▸ hy
      exact hy_ker
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx'.1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hy_fst
    refine ⟨?_, ?_⟩
    · change x.fst * y.fst ∈ Ideal.span {(p : ZMod (p ^ i)) ^ (m + 1)}
      rw [Ideal.mem_span_singleton']
      refine ⟨a * b, ?_⟩
      rw [← ha, ← hb, pow_succ]
      ring
    · change x.fst * y.snd + x.snd * y.fst ∈ Ideal.span {(p : ZMod (p ^ i)) ^ m}
      refine Ideal.add_mem _ (Ideal.mul_mem_right y.snd _ hx'.1) ?_
      cases m with
      | zero => simp [Ideal.span_singleton_one]
      | succ m' =>
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx'.2
        rw [Nat.add_sub_cancel] at hc
        rw [Ideal.mem_span_singleton']
        refine ⟨c * b, ?_⟩
        rw [← hc, ← hb, pow_succ]
        ring

private lemma dualZModPow_ideal_pow_eq_bot {p i : ℕ} (hi : 1 ≤ i) :
    (Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps}) ^ (i + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hmem := dualZModPow_ideal_pow_mem hi (i + 1) x hx
  have hpi : (p : ZMod (p ^ i)) ^ i = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hfst : x.fst = 0 := by
    have h1 := hmem.1
    rw [pow_succ, hpi, zero_mul, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at h1
    exact h1
  have hsnd : x.snd = 0 := by
    have h2 := hmem.2
    rw [Nat.add_sub_cancel, hpi, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at h2
    exact h2
  rw [Ideal.mem_bot]
  exact TrivSqZeroExt.ext hfst hsnd

private lemma dualZModPow_ideal_isNilpotent {p i : ℕ} (hi : 1 ≤ i) :
    IsNilpotent (Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps}) :=
  ⟨i + 1, by rw [Ideal.zero_eq_bot]; exact dualZModPow_ideal_pow_eq_bot hi⟩

/-- Nilpotency index of `Ideal.span {p, DualNumber.eps}` in `DualNumber (ZMod (p ^ i))` for prime
`p` and `1 ≤ i`: it equals `i + 1`. -/
theorem dualZModPow_ideal_nilpotencyClass {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    (Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps}).nilpotencyClass = i + 1 := by
  have hnilp : IsNilpotent (Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps}) :=
    dualZModPow_ideal_isNilpotent hi
  have hle : (Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps}).nilpotencyClass ≤
      i + 1 :=
    Ideal.IsNilpotent.nilpotencyClass_le_iff hnilp |>.mpr (dualZModPow_ideal_pow_eq_bot hi)
  have hlt :
      i < (Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps}).nilpotencyClass := by
    rw [Ideal.IsNilpotent.lt_nilpotencyClass_iff hnilp]
    intro hbot
    let R := DualNumber (ZMod (p ^ i))
    let N : Ideal R := Ideal.span {(p : R), DualNumber.eps}
    let w : R := (p : R) ^ (i - 1) * DualNumber.eps
    have hw_mem : w ∈ N ^ i := by
      have hp_mem : (p : R) ∈ N := Ideal.subset_span (Set.mem_insert _ _)
      have heps_mem : DualNumber.eps ∈ N := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hpow_mem : (p : R) ^ (i - 1) ∈ N ^ (i - 1) := Ideal.pow_mem_pow hp_mem (i - 1)
      have hmul : w ∈ N ^ (i - 1) * N := Ideal.mul_mem_mul hpow_mem heps_mem
      rwa [← pow_succ, Nat.sub_add_cancel hi] at hmul
    have hw_zero : w = 0 := Ideal.mem_bot.mp (hbot ▸ hw_mem)
    have hsnd : w.snd = ((p ^ (i - 1) : ℕ) : ZMod (p ^ i)) := by
      change ((p : R) ^ (i - 1)).fst * 1 + ((p : R) ^ (i - 1)).snd * 0 = _
      rw [mul_one, mul_zero, add_zero, ← Nat.cast_pow]
      change ((p ^ (i - 1) : ℕ) : DualNumber (ZMod (p ^ i))).fst = _
      simp
    have h0 : ((p ^ (i - 1) : ℕ) : ZMod (p ^ i)) = 0 := by
      rw [← hsnd, hw_zero]
      rfl
    exact zmod_prime_pow_pred_ne_zero hp hi h0
  omega

/-- Cardinality of the maximal nilpotent ideal `Ideal.span {p, DualNumber.eps}` in
`DualNumber (ZMod (p ^ i))` for prime `p` and `1 ≤ i`: it equals `p ^ (2 * i - 1)`. -/
theorem dualZModPow_card_ideal {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    Nat.card (Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps}) = p ^ (2 * i - 1) := by
  let R := DualNumber (ZMod (p ^ i))
  let N : Ideal R := Ideal.span {(p : R), DualNumber.eps}
  have hnil : N.IsNil := Ideal.IsNil.of_isNilpotent (dualZModPow_ideal_isNilpotent hi)
  have hcard := card_units_eq_mul_card_quotient hnil
  rw [dualZModPow_card_units hp hi, dualZModPow_quot_card_units hp hi] at hcard
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact Nat.mul_right_cancel hpos (by linarith)

private lemma dualZModPow_isUnit_two_quot {p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i) :
    IsUnit (Ideal.Quotient.mk
      (Ideal.span {(p : DualNumber (ZMod (p ^ i))), DualNumber.eps})
      (2 : DualNumber (ZMod (p ^ i)))) := by
  rw [← ringEquiv_isUnit_iff (dualZModPow_quotEquiv hi), map_ofNat, map_ofNat]
  exact isUnit_two_zmod_prime hp hp2

/-- Lifting criterion for invertible quadratic residues in `DualNumber (ZMod (p ^ i))`:
`inl a + inr b` is an invertible quadratic residue if and only if the residue of `a` in `ZMod p`
is an invertible quadratic residue (derived directly from `geralNil_part2a`). -/
theorem horacio_bullet1 {p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i)
    (a b : ZMod (p ^ i)) :
    TrivSqZeroExt.inl a + TrivSqZeroExt.inr b ∈ Ring.quadResUnits (DualNumber (ZMod (p ^ i))) ↔
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) a ∈ Ring.quadResUnits (ZMod p) := by
  let R := DualNumber (ZMod (p ^ i))
  let N : Ideal R := Ideal.span {(p : R), DualNumber.eps}
  let x : R := TrivSqZeroExt.inl a + TrivSqZeroExt.inr b
  have h2 := dualZModPow_isUnit_two_quot hp hp2 hi
  have hpart := geralNil_part2a (dualZModPow_ideal_isNilpotent hi)
    (dualZModPow_ideal_nilpotencyClass hp hi) (by omega) h2 (a := x)
  have hfst : x.fst = a := by
    dsimp only [x, R]
    rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  rw [← RingEquiv.map_quadResUnits_iff (dualZModPow_quotEquiv hi),
    dualZModPow_quotEquiv_mk, hfst] at hpart
  constructor
  · intro hx
    rw [← hfst, ← dualZModPow_quotEquiv_mk hi x,
      RingEquiv.map_quadResUnits_iff (dualZModPow_quotEquiv hi), Ring.mem_quadResUnits_iff]
    have hxq := Ring.mem_quadResUnits_iff.mp hx
    exact ⟨hxq.1.map (Ideal.Quotient.mk N), hxq.2.map (Ideal.Quotient.mk N)⟩
  · intro ha
    exact hpart.mp ha x rfl

/-- Power-lifting identity in `DualNumber (ZMod (p ^ i))`: if the residue of `a` in `ZMod p` is an
invertible quadratic residue, then `(inl a + inr b) ^ (p ^ i) = (inl (a.val % p)) ^ (p ^ i)` and
this element is an invertible quadratic residue in `DualNumber (ZMod (p ^ i))` (derived directly
from `geralNil_part1`). -/
theorem horacio_bullet2 {p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i)
    (a b : ZMod (p ^ i))
    (ha : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) a ∈ Ring.quadResUnits (ZMod p)) :
    (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : DualNumber (ZMod (p ^ i))) ^ (p ^ i) =
        (TrivSqZeroExt.inl ((a.val % p : ℕ) : ZMod (p ^ i))) ^ (p ^ i) ∧
      (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : DualNumber (ZMod (p ^ i))) ^ (p ^ i) ∈
        Ring.quadResUnits (DualNumber (ZMod (p ^ i))) := by
  let R := DualNumber (ZMod (p ^ i))
  let N : Ideal R := Ideal.span {(p : R), DualNumber.eps}
  let x : R := TrivSqZeroExt.inl a + TrivSqZeroExt.inr b
  let y : R := TrivSqZeroExt.inl ((a.val % p : ℕ) : ZMod (p ^ i))
  have hchar : ringChar (R ⧸ N) = p := dualZModPow_quot_ringChar hi
  have hs : 1 < ringChar (R ⧸ N) := by rw [hchar]; exact hp.one_lt
  have hmk_eq : Ideal.Quotient.mk N x = Ideal.Quotient.mk N y := by
    apply (dualZModPow_quotEquiv hi).injective
    rw [dualZModPow_quotEquiv_mk, dualZModPow_quotEquiv_mk]
    dsimp only [x, y, R]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      zmod_castHom_val_mod hp hi a]
  have hsq_q : IsSquare (Ideal.Quotient.mk N x) := by
    have hxq : Ideal.Quotient.mk N x ∈ Ring.quadResUnits (R ⧸ N) := by
      rw [← RingEquiv.map_quadResUnits_iff (dualZModPow_quotEquiv hi),
        dualZModPow_quotEquiv_mk]
      simpa only [x, R, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero] using ha
    exact (Ring.mem_quadResUnits_iff.mp hxq).1
  obtain ⟨q, hq⟩ := hsq_q
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hgx : (Ideal.Quotient.mk N g) ^ 2 = Ideal.Quotient.mk N x := by
    rw [sq, hq]
  have hgy : (Ideal.Quotient.mk N g) ^ 2 = Ideal.Quotient.mk N y := hgx.trans hmk_eq
  have hx_lift := (geralNil_part1 (dualZModPow_ideal_isNilpotent hi)
    (dualZModPow_ideal_nilpotencyClass hp hi) (by omega) hs hgx).1
  have hy_lift := (geralNil_part1 (dualZModPow_ideal_isNilpotent hi)
    (dualZModPow_ideal_nilpotencyClass hp hi) (by omega) hs hgy).1
  rw [hchar, Nat.add_sub_cancel] at hx_lift hy_lift
  have heq : x ^ (p ^ i) = y ^ (p ^ i) := hx_lift.symm.trans hy_lift
  have hmem : x ^ (p ^ i) ∈ Ring.quadResUnits R :=
    Ring.quadResUnits.pow_mem ((horacio_bullet1 hp hp2 hi a b).mpr ha) (p ^ i)
  exact ⟨heq, hmem⟩

/-- Cardinality of invertible quadratic residues in `DualNumber (ZMod (p ^ i))` for odd prime `p`
and `1 ≤ i`: both `Nat.card (Ring.quadResUnits R) = p ^ (2 * i - 1) * (p - 1) / 2` and the exact
multiplication identity `2 * Nat.card (Ring.quadResUnits R) = p ^ (2 * i - 1) * (p - 1)`
(derived directly from `geralNil_part2d`). -/
theorem horacio_bullet3 {p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i) :
    Nat.card (Ring.quadResUnits (DualNumber (ZMod (p ^ i)))) =
        p ^ (2 * i - 1) * (p - 1) / 2 ∧
      2 * Nat.card (Ring.quadResUnits (DualNumber (ZMod (p ^ i)))) =
        p ^ (2 * i - 1) * (p - 1) := by
  let R := DualNumber (ZMod (p ^ i))
  let N : Ideal R := Ideal.span {(p : R), DualNumber.eps}
  have : Finite R := dualZModPow_finite hp
  have h2 := dualZModPow_isUnit_two_quot hp hp2 hi
  have hconst : ∀ c ∈ Ring.quadResUnits (R ⧸ N),
      Nat.card (Ring.sqSolutions (R ⧸ N) c) = 2 := by
    intro c hc
    rw [RingEquiv.card_sqSolutions_eq (dualZModPow_quotEquiv hi) c]
    exact card_sqSolutions_zmod_prime hp hp2
      ((RingEquiv.map_quadResUnits_iff (dualZModPow_quotEquiv hi)).mpr hc)
  have hmul : 2 * Nat.card (Ring.quadResUnits R) = p ^ (2 * i - 1) * (p - 1) := by
    have h2d := (geralNil_part2d (dualZModPow_ideal_isNilpotent hi)
      (dualZModPow_ideal_nilpotencyClass hp hi) (by omega) h2 hconst).2
    rw [dualZModPow_card_units hp hi, mul_comm] at h2d
    exact h2d.symm
  have hdiv : Nat.card (Ring.quadResUnits R) = p ^ (2 * i - 1) * (p - 1) / 2 := by
    rw [← hmul, Nat.mul_div_cancel_left _ Nat.zero_lt_two]
  exact ⟨hdiv, hmul⟩

/-- Square-root solution count in `DualNumber (ZMod (p ^ i))`: if the residue of `a` in `ZMod p`
is an invertible quadratic residue, then `x ^ 2 = inl a + inr b` has exactly `2` solutions
(derived directly from `geralNil_part2c`). -/
theorem horacio_bullet4 {p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i)
    (a b : ZMod (p ^ i))
    (ha : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) a ∈ Ring.quadResUnits (ZMod p)) :
    Nat.card (Ring.sqSolutions (DualNumber (ZMod (p ^ i)))
      (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b)) = 2 := by
  let R := DualNumber (ZMod (p ^ i))
  let N : Ideal R := Ideal.span {(p : R), DualNumber.eps}
  have h2 := dualZModPow_isUnit_two_quot hp hp2 hi
  let x : R := TrivSqZeroExt.inl a + TrivSqZeroExt.inr b
  have hfst : x.fst = a := by
    dsimp only [x, R]
    rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  have hxq : Ideal.Quotient.mk N x ∈ Ring.quadResUnits (R ⧸ N) := by
    rw [← RingEquiv.map_quadResUnits_iff (dualZModPow_quotEquiv hi), dualZModPow_quotEquiv_mk,
      hfst]
    exact ha
  have h2c := geralNil_part2c (dualZModPow_ideal_isNilpotent hi)
    (dualZModPow_ideal_nilpotencyClass hp hi) (by omega) h2 hxq 1 le_rfl (by omega)
  rw [pow_one] at h2c
  rw [h2c, RingEquiv.card_sqSolutions_eq (dualZModPow_quotEquiv hi), dualZModPow_quotEquiv_mk,
    hfst]
  exact card_sqSolutions_zmod_prime hp hp2 ha

end Horacio

/-! ### Example `\label{destricta}`: Group Ring `(ZMod (p ^ i))[C₂]` -/

section Destricta

private lemma c2_gen_ne_one :
    (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) ≠ 1 := by
  intro h
  have h' : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
  exact (by decide : (1 : ZMod 2) ≠ 0) h'

private lemma c2_gen_mul_self :
    (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) *
      Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
  apply Multiplicative.toAdd.injective
  change (1 : ZMod 2) + 1 = 0
  decide

private lemma c2_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz (Multiplicative.toAdd g) with h0 | h1
  · exact Or.inl (congrArg Multiplicative.ofAdd h0)
  · exact Or.inr (congrArg Multiplicative.ofAdd h1)

private lemma c2_card : Nat.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma c2_coeff_one_single_gen {A : Type*} [Semiring A] (b : A) :
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b).coeff 1 = 0 := by
  rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne c2_gen_ne_one.symm]

private lemma c2_coeff_gen_single_one {A : Type*} [Semiring A] (a : A) :
    (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a).coeff
      (Multiplicative.ofAdd (1 : ZMod 2)) = 0 := by
  rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne c2_gen_ne_one]

private lemma c2_coeff_one_single_add_single {A : Type*} [Semiring A] (a b : A) :
    (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b).coeff 1 = a := by
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same, c2_coeff_one_single_gen, add_zero]

private lemma c2_coeff_gen_single_add_single {A : Type*} [Semiring A] (a b : A) :
    (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b).coeff
        (Multiplicative.ofAdd (1 : ZMod 2)) = b := by
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, c2_coeff_gen_single_one,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same, zero_add]

private lemma c2_eq_single_add_single {A : Type*} [Semiring A]
    (x : MonoidAlgebra A (Multiplicative (ZMod 2))) :
    x = MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) (x.coeff 1) +
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2))
        (x.coeff (Multiplicative.ofAdd (1 : ZMod 2))) := by
  rw [← MonoidAlgebra.coeff_inj]
  ext g
  rcases c2_cases g with rfl | rfl
  · exact (c2_coeff_one_single_add_single _ _).symm
  · exact (c2_coeff_gen_single_add_single _ _).symm

private lemma c2_mul_single_add_single {A : Type*} [Semiring A] (a b c d : A) :
    (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b) *
      (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) c +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) d) =
      MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) (a * c + b * d) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (a * d + b * c) := by
  rw [add_mul, mul_add, mul_add]
  simp only [MonoidAlgebra.single_mul_single, one_mul, mul_one, c2_gen_mul_self]
  rw [MonoidAlgebra.single_add, MonoidAlgebra.single_add]
  abel

private lemma c2_mul_coeff_one {A : Type*} [Semiring A]
    (x y : MonoidAlgebra A (Multiplicative (ZMod 2))) :
    (x * y).coeff 1 =
      x.coeff 1 * y.coeff 1 +
        x.coeff (Multiplicative.ofAdd (1 : ZMod 2)) *
          y.coeff (Multiplicative.ofAdd (1 : ZMod 2)) := by
  conv_lhs => rw [c2_eq_single_add_single x, c2_eq_single_add_single y, c2_mul_single_add_single]
  exact c2_coeff_one_single_add_single _ _

private lemma c2_mul_coeff_gen {A : Type*} [Semiring A]
    (x y : MonoidAlgebra A (Multiplicative (ZMod 2))) :
    (x * y).coeff (Multiplicative.ofAdd (1 : ZMod 2)) =
      x.coeff 1 * y.coeff (Multiplicative.ofAdd (1 : ZMod 2)) +
        x.coeff (Multiplicative.ofAdd (1 : ZMod 2)) * y.coeff 1 := by
  conv_lhs => rw [c2_eq_single_add_single x, c2_eq_single_add_single y, c2_mul_single_add_single]
  exact c2_coeff_gen_single_add_single _ _

/-- Cardinality of `MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2))`: it equals
`p ^ (2 * i)`. -/
theorem groupRingC2_card (p i : ℕ) :
    Nat.card (MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2))) = p ^ (2 * i) := by
  rw [MonoidAlgebra.card_monoidAlgebra, Nat.card_zmod, c2_card, ← pow_mul, mul_comm]

private noncomputable def groupRingC2ToPolyQuot (A : Type*) [CommRing A] :
    MonoidAlgebra A (Multiplicative (ZMod 2)) →+*
      A[X] ⧸ Ideal.span {(Polynomial.X : A[X]) ^ 2 - 1} :=
  let G := Multiplicative (ZMod 2)
  let u : G := Multiplicative.ofAdd (1 : ZMod 2)
  let I : Ideal A[X] := Ideal.span {(Polynomial.X : A[X]) ^ 2 - 1}
  let xBar : A[X] ⧸ I := Ideal.Quotient.mk I Polynomial.X
  have hxBar_sq : xBar * xBar = 1 := by
    have h0 : Ideal.Quotient.mk I ((Polynomial.X : A[X]) ^ 2 - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub, map_pow, map_one, sub_eq_zero, sq] at h0
    exact h0
  { toFun := fun x ↦
      Ideal.Quotient.mk I (Polynomial.C (x.coeff 1) + Polynomial.C (x.coeff u) * Polynomial.X)
    map_one' := by
      have h1 : ((1 : MonoidAlgebra A G).coeff 1) = 1 := by simp [MonoidAlgebra.one_def]
      have hu : ((1 : MonoidAlgebra A G).coeff u) = 0 := by
        rw [MonoidAlgebra.one_def]
        exact c2_coeff_gen_single_one 1
      rw [h1, hu]
      simp
    map_mul' := fun x y ↦ by
      rw [c2_mul_coeff_one, c2_mul_coeff_gen]
      simp only [map_add, map_mul]
      calc
        Ideal.Quotient.mk I (Polynomial.C (x.coeff 1)) *
              Ideal.Quotient.mk I (Polynomial.C (y.coeff 1)) +
            Ideal.Quotient.mk I (Polynomial.C (x.coeff u)) *
              Ideal.Quotient.mk I (Polynomial.C (y.coeff u)) +
          (Ideal.Quotient.mk I (Polynomial.C (x.coeff 1)) *
              Ideal.Quotient.mk I (Polynomial.C (y.coeff u)) +
            Ideal.Quotient.mk I (Polynomial.C (x.coeff u)) *
              Ideal.Quotient.mk I (Polynomial.C (y.coeff 1))) * xBar
          = Ideal.Quotient.mk I (Polynomial.C (x.coeff 1)) *
              Ideal.Quotient.mk I (Polynomial.C (y.coeff 1)) +
            Ideal.Quotient.mk I (Polynomial.C (x.coeff u)) *
              Ideal.Quotient.mk I (Polynomial.C (y.coeff u)) * (xBar * xBar) +
            (Ideal.Quotient.mk I (Polynomial.C (x.coeff 1)) *
                Ideal.Quotient.mk I (Polynomial.C (y.coeff u)) +
              Ideal.Quotient.mk I (Polynomial.C (x.coeff u)) *
                Ideal.Quotient.mk I (Polynomial.C (y.coeff 1))) * xBar := by
              rw [hxBar_sq, mul_one]
        _ = (Ideal.Quotient.mk I (Polynomial.C (x.coeff 1)) +
              Ideal.Quotient.mk I (Polynomial.C (x.coeff u)) * xBar) *
            (Ideal.Quotient.mk I (Polynomial.C (y.coeff 1)) +
              Ideal.Quotient.mk I (Polynomial.C (y.coeff u)) * xBar) := by ring
    map_zero' := by simp
    map_add' := fun x y ↦ by
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul]
      ring }

private noncomputable def polyQuotToGroupRingC2 (A : Type*) [CommRing A] :
    (A[X] ⧸ Ideal.span {(Polynomial.X : A[X]) ^ 2 - 1}) →+*
      MonoidAlgebra A (Multiplicative (ZMod 2)) :=
  let G := Multiplicative (ZMod 2)
  let u : G := Multiplicative.ofAdd (1 : ZMod 2)
  let I : Ideal A[X] := Ideal.span {(Polynomial.X : A[X]) ^ 2 - 1}
  let uRing : MonoidAlgebra A G := MonoidAlgebra.single u (1 : A)
  have huRing_sq : uRing ^ 2 = 1 := by
    rw [sq, MonoidAlgebra.single_mul_single, one_mul, c2_gen_mul_self, MonoidAlgebra.one_def]
  let ev : A[X] →+* MonoidAlgebra A G :=
    Polynomial.eval₂RingHom MonoidAlgebra.singleOneRingHom uRing
  have hker : ∀ q ∈ I, ev q = 0 := by
    intro q hq
    rw [Ideal.mem_span_singleton'] at hq
    obtain ⟨r, rfl⟩ := hq
    simp [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one, huRing_sq]
  Ideal.Quotient.lift I ev hker

/-- General ring isomorphism
`MonoidAlgebra A (Multiplicative (ZMod 2)) ≃+* A[X] ⧸ Ideal.span {X ^ 2 - 1}` for any
commutative ring `A`. -/
noncomputable def groupRingC2EquivPolynomialQuot (A : Type*) [CommRing A] :
    MonoidAlgebra A (Multiplicative (ZMod 2)) ≃+*
      A[X] ⧸ Ideal.span {(Polynomial.X : A[X]) ^ 2 - 1} :=
  let G := Multiplicative (ZMod 2)
  let u : G := Multiplicative.ofAdd (1 : ZMod 2)
  let I : Ideal A[X] := Ideal.span {(Polynomial.X : A[X]) ^ 2 - 1}
  let uRing : MonoidAlgebra A G := MonoidAlgebra.single u (1 : A)
  have hgf : (polyQuotToGroupRingC2 A).comp (groupRingC2ToPolyQuot A) =
      RingHom.id (MonoidAlgebra A G) := by
    apply RingHom.ext
    intro x
    change polyQuotToGroupRingC2 A (groupRingC2ToPolyQuot A x) = x
    have hgx :
        polyQuotToGroupRingC2 A (groupRingC2ToPolyQuot A x) =
          MonoidAlgebra.single (1 : G) (x.coeff 1) +
            MonoidAlgebra.single (1 : G) (x.coeff u) * uRing := by
      simp [groupRingC2ToPolyQuot, polyQuotToGroupRingC2, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X, uRing]
      rfl
    rw [hgx]
    have hmul : MonoidAlgebra.single (1 : G) (x.coeff u) * uRing =
        MonoidAlgebra.single u (x.coeff u) := by
      simp [uRing, MonoidAlgebra.single_mul_single]
    rw [hmul]
    exact (c2_eq_single_add_single x).symm
  have hfg : (groupRingC2ToPolyQuot A).comp (polyQuotToGroupRingC2 A) =
      RingHom.id (A[X] ⧸ I) := by
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change groupRingC2ToPolyQuot A
          (polyQuotToGroupRingC2 A (Ideal.Quotient.mk I (Polynomial.C a))) =
        Ideal.Quotient.mk I (Polynomial.C a)
      have hgC : polyQuotToGroupRingC2 A (Ideal.Quotient.mk I (Polynomial.C a)) =
          MonoidAlgebra.single (1 : G) a := by
        dsimp only [I]
        simp [polyQuotToGroupRingC2, Polynomial.coe_eval₂RingHom]
      rw [hgC]
      change Ideal.Quotient.mk I
          (Polynomial.C ((MonoidAlgebra.single (1 : G) a).coeff 1) +
            Polynomial.C ((MonoidAlgebra.single (1 : G) a).coeff u) * Polynomial.X) = _
      rw [c2_coeff_gen_single_one]
      simp
    · change groupRingC2ToPolyQuot A
          (polyQuotToGroupRingC2 A (Ideal.Quotient.mk I Polynomial.X)) =
        Ideal.Quotient.mk I Polynomial.X
      have hgX : polyQuotToGroupRingC2 A (Ideal.Quotient.mk I Polynomial.X) = uRing := by
        dsimp only [I]
        simp [polyQuotToGroupRingC2, Polynomial.coe_eval₂RingHom, uRing]
        rfl
      rw [hgX]
      change Ideal.Quotient.mk I
          (Polynomial.C (uRing.coeff 1) + Polynomial.C (uRing.coeff u) * Polynomial.X) = _
      rw [c2_coeff_one_single_gen]
      simp [uRing]
  RingEquiv.ofRingHom (groupRingC2ToPolyQuot A) (polyQuotToGroupRingC2 A) hfg hgf

/-- Evaluation of `groupRingC2EquivPolynomialQuot` on `single 1 a + single u b`. -/
@[simp]
theorem groupRingC2EquivPolynomialQuot_single_add_single {A : Type*} [CommRing A] (a b : A) :
    groupRingC2EquivPolynomialQuot A
        (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
          MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X]) ^ 2 - 1})
        (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
  change Ideal.Quotient.mk _ (Polynomial.C _ + Polynomial.C _ * Polynomial.X) = _
  rw [c2_coeff_one_single_add_single, c2_coeff_gen_single_add_single]

/-- Ring isomorphism between `MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2))` and the
polynomial quotient `(ZMod (p ^ i))[X] ⧸ Ideal.span {X ^ 2 - 1}`. -/
noncomputable def groupRingZModPowC2EquivPolynomialQuot (p i : ℕ) :
    MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2)) ≃+*
      (ZMod (p ^ i))[X] ⧸ Ideal.span {(Polynomial.X : (ZMod (p ^ i))[X]) ^ 2 - 1} :=
  groupRingC2EquivPolynomialQuot (ZMod (p ^ i))

/-- Definitional expansion of `groupRingZModPowC2EquivPolynomialQuot`. -/
theorem groupRingZModPowC2EquivPolynomialQuot_def (p i : ℕ) :
    groupRingZModPowC2EquivPolynomialQuot p i =
      groupRingC2EquivPolynomialQuot (ZMod (p ^ i)) := by
  rfl

/-- For an odd prime `p`, the group ring `MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2))` splits
as the direct product `ZMod p × ZMod p` via `x ↦ (x.coeff 1 + x.coeff u, x.coeff 1 - x.coeff u)`. -/
noncomputable def groupRingZModPC2EquivProd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2)) ≃+* ZMod p × ZMod p :=
  let G := Multiplicative (ZMod 2)
  let u : G := Multiplicative.ofAdd (1 : ZMod 2)
  have h2u : IsUnit (2 : ZMod p) := isUnit_two_zmod_prime hp hp2
  let inv2 : ZMod p := (h2u.unit⁻¹ : (ZMod p)ˣ)
  have h2_inv2 : (2 : ZMod p) * inv2 = 1 := h2u.unit.mul_inv
  { toFun := fun x ↦ (x.coeff 1 + x.coeff u, x.coeff 1 - x.coeff u)
    invFun := fun q ↦
      MonoidAlgebra.single (1 : G) ((q.1 + q.2) * inv2) +
        MonoidAlgebra.single u ((q.1 - q.2) * inv2)
    left_inv := fun x ↦ by
      dsimp only
      have h1 : (x.coeff 1 + x.coeff u + (x.coeff 1 - x.coeff u)) * inv2 = x.coeff 1 := by
        calc
          (x.coeff 1 + x.coeff u + (x.coeff 1 - x.coeff u)) * inv2
            = x.coeff 1 * ((2 : ZMod p) * inv2) := by ring
          _ = x.coeff 1 := by rw [h2_inv2, mul_one]
      have h2 : (x.coeff 1 + x.coeff u - (x.coeff 1 - x.coeff u)) * inv2 = x.coeff u := by
        calc
          (x.coeff 1 + x.coeff u - (x.coeff 1 - x.coeff u)) * inv2
            = x.coeff u * ((2 : ZMod p) * inv2) := by ring
          _ = x.coeff u := by rw [h2_inv2, mul_one]
      rw [h1, h2]
      exact (c2_eq_single_add_single x).symm
    right_inv := fun q ↦ by
      dsimp only
      rw [c2_coeff_one_single_add_single, c2_coeff_gen_single_add_single]
      ext
      · change (q.1 + q.2) * inv2 + (q.1 - q.2) * inv2 = q.1
        calc
          (q.1 + q.2) * inv2 + (q.1 - q.2) * inv2
            = q.1 * ((2 : ZMod p) * inv2) := by ring
          _ = q.1 := by rw [h2_inv2, mul_one]
      · change (q.1 + q.2) * inv2 - (q.1 - q.2) * inv2 = q.2
        calc
          (q.1 + q.2) * inv2 - (q.1 - q.2) * inv2
            = q.2 * ((2 : ZMod p) * inv2) := by ring
          _ = q.2 := by rw [h2_inv2, mul_one]
    map_mul' := fun x y ↦ by
      ext
      · change (x * y).coeff 1 + (x * y).coeff u =
          (x.coeff 1 + x.coeff u) * (y.coeff 1 + y.coeff u)
        rw [c2_mul_coeff_one, c2_mul_coeff_gen]
        ring
      · change (x * y).coeff 1 - (x * y).coeff u =
          (x.coeff 1 - x.coeff u) * (y.coeff 1 - y.coeff u)
        rw [c2_mul_coeff_one, c2_mul_coeff_gen]
        ring
    map_add' := fun x y ↦ by
      ext
      · change (x + y).coeff 1 + (x + y).coeff u =
          (x.coeff 1 + x.coeff u) + (y.coeff 1 + y.coeff u)
        simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply]
        ring
      · change (x + y).coeff 1 - (x + y).coeff u =
          (x.coeff 1 - x.coeff u) + (y.coeff 1 - y.coeff u)
        simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply]
        ring }

/-- Evaluation of `groupRingZModPC2EquivProd` on `x`. -/
@[simp]
theorem groupRingZModPC2EquivProd_apply {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (x : MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2))) :
    groupRingZModPC2EquivProd hp hp2 x =
      (x.coeff 1 + x.coeff (Multiplicative.ofAdd (1 : ZMod 2)),
        x.coeff 1 - x.coeff (Multiplicative.ofAdd (1 : ZMod 2))) := by
  rw [groupRingZModPC2EquivProd]
  rfl

/-- Evaluation of `groupRingZModPC2EquivProd` on `single 1 a + single u b`. -/
theorem groupRingZModPC2EquivProd_single_add_single {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (a b : ZMod p) :
    groupRingZModPC2EquivProd hp hp2
        (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
          MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b) =
      (a + b, a - b) := by
  rw [groupRingZModPC2EquivProd_apply, c2_coeff_one_single_add_single,
    c2_coeff_gen_single_add_single]

/-- Unit characterization in `MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2))` for an odd prime
`p`: `single 1 a + single u b` is a unit if and only if `a ≠ b ∧ a ≠ -b`. -/
theorem groupRingZModPC2_isUnit_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a b : ZMod p) :
    IsUnit (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b) ↔
      a ≠ b ∧ a ≠ -b := by
  rw [← ringEquiv_isUnit_iff (groupRingZModPC2EquivProd hp hp2),
    groupRingZModPC2EquivProd_single_add_single, Prod.isUnit_iff]
  dsimp only
  rw [zmod_prime_isUnit_iff_ne_zero hp, zmod_prime_isUnit_iff_ne_zero hp, and_comm]
  constructor
  · rintro ⟨hsub, hadd⟩
    exact ⟨fun h ↦ hsub (sub_eq_zero.mpr h), fun h ↦ hadd (by rw [h, neg_add_cancel])⟩
  · rintro ⟨hne1, hne2⟩
    exact ⟨sub_ne_zero.mpr hne1, fun h ↦ hne2 (eq_neg_of_add_eq_zero_left h)⟩

/-- Cardinality of the unit group of `MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2))` for an
odd prime `p`: it equals `(p - 1) ^ 2`. -/
theorem groupRingZModPC2_card_units {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2)))ˣ = (p - 1) ^ 2 := by
  let e : (MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2)))ˣ ≃ (ZMod p)ˣ × (ZMod p)ˣ :=
    (Units.mapEquiv (groupRingZModPC2EquivProd hp hp2).toMulEquiv).toEquiv.trans
      MulEquiv.prodUnits.toEquiv
  rw [Nat.card_congr e, Nat.card_prod, card_units_zmod_prime hp, sq]

/-- Ring isomorphism
`(MonoidAlgebra (ZMod (p ^ i)) G ⧸ MonoidAlgebra.idealExtension (Ideal.span {p}) G) ≃+*`
`MonoidAlgebra (ZMod p) G` for `G = Multiplicative (ZMod 2)` and `1 ≤ i`. -/
noncomputable def groupRingZModPowC2_quotEquiv {p i : ℕ} (hi : 1 ≤ i) :
    (MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2)) ⧸
        MonoidAlgebra.idealExtension (Ideal.span {(p : ZMod (p ^ i))})
          (Multiplicative (ZMod 2))) ≃+*
      MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2)) :=
  (MonoidAlgebra.quotientIdealExtensionEquiv (Ideal.span {(p : ZMod (p ^ i))})
      (Multiplicative (ZMod 2))).trans
    (MonoidAlgebra.mapRingEquiv (Multiplicative (ZMod 2)) (zmodPowQuotEquiv hi))

/-- Evaluation of `groupRingZModPowC2_quotEquiv` on a quotient residue class. -/
@[simp]
theorem groupRingZModPowC2_quotEquiv_mk {p i : ℕ} (hi : 1 ≤ i)
    (x : MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2))) :
    groupRingZModPowC2_quotEquiv hi
        (Ideal.Quotient.mk
          (MonoidAlgebra.idealExtension (Ideal.span {(p : ZMod (p ^ i))})
            (Multiplicative (ZMod 2))) x) =
      MonoidAlgebra.mapRingHom (Multiplicative (ZMod 2))
        (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) x := by
  change MonoidAlgebra.mapRingEquiv _ (zmodPowQuotEquiv hi)
      (MonoidAlgebra.quotientIdealExtensionEquiv _ _ (Ideal.Quotient.mk _ x)) = _
  rw [MonoidAlgebra.quotientIdealExtensionEquiv_mk, ← MonoidAlgebra.coeff_inj]
  ext g
  simp [MonoidAlgebra.mapRingEquiv]

/-- Cardinality of the unit group of `MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2))` for
an odd prime `p` and `1 ≤ i`: it equals `(p - 1) ^ 2 * p ^ (2 * (i - 1))`. -/
theorem groupRingZModPowC2_card_units {p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i) :
    Nat.card (MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2)))ˣ =
      (p - 1) ^ 2 * p ^ (2 * (i - 1)) := by
  let G := Multiplicative (ZMod 2)
  let N : Ideal (ZMod (p ^ i)) := Ideal.span {(p : ZMod (p ^ i))}
  let eQ : MonoidAlgebra (ZMod (p ^ i) ⧸ N) G ≃+* MonoidAlgebra (ZMod p) G :=
    MonoidAlgebra.mapRingEquiv G (zmodPowQuotEquiv hi)
  rw [MonoidAlgebra.card_units_idealExtension (zmodPow_ideal_isNil (p := p) (k := i)) G,
    card_span_p_zmod_pow hp hi, c2_card,
    Nat.card_congr (Units.mapEquiv eQ.toMulEquiv).toEquiv, groupRingZModPC2_card_units hp hp2,
    ← pow_mul, mul_comm (i - 1) 2, mul_comm]

private noncomputable def groupRingZModPowC2_quotMapEquiv {p i : ℕ} (hi : 1 ≤ i) :
    MonoidAlgebra (ZMod (p ^ i) ⧸ Ideal.span {(p : ZMod (p ^ i))}) (Multiplicative (ZMod 2)) ≃+*
      MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2)) :=
  MonoidAlgebra.mapRingEquiv (Multiplicative (ZMod 2)) (zmodPowQuotEquiv hi)

private lemma groupRingZModPowC2_isUnit_two {p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i) :
    IsUnit (2 : MonoidAlgebra (ZMod (p ^ i) ⧸ Ideal.span {(p : ZMod (p ^ i))})
      (Multiplicative (ZMod 2))) := by
  have h2 : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : ZMod (p ^ i))}) (2 : ZMod (p ^ i))) :=
    isUnit_mk_two_zmod_pow hp hp2 hi
  have hmap : IsUnit (MonoidAlgebra.singleOneRingHom
      (Ideal.Quotient.mk (Ideal.span {(p : ZMod (p ^ i))}) (2 : ZMod (p ^ i))) :
      MonoidAlgebra (ZMod (p ^ i) ⧸ Ideal.span {(p : ZMod (p ^ i))})
        (Multiplicative (ZMod 2))) :=
    h2.map MonoidAlgebra.singleOneRingHom
  simpa only [map_ofNat] using hmap

private lemma mapRingEquiv_mapRingHom_single_add_single {p i : ℕ} (hi : 1 ≤ i)
    (a b : ZMod (p ^ i)) :
    groupRingZModPowC2_quotMapEquiv hi
        (MonoidAlgebra.mapRingHom (Multiplicative (ZMod 2))
          (Ideal.Quotient.mk (Ideal.span {(p : ZMod (p ^ i))}))
          (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
            MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b)) =
      MonoidAlgebra.single (1 : Multiplicative (ZMod 2))
          (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) a) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2))
          (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) b) := by
  dsimp only [groupRingZModPowC2_quotMapEquiv]
  rw [map_add, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single, map_add]
  simp [MonoidAlgebra.mapRingEquiv]

/-- Lifting criterion for invertible quadratic residues in
`MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2))`: `single 1 a + single u b` is an
invertible quadratic residue if and only if its reduction modulo `p` is an invertible quadratic
residue in `MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2))` (derived directly from
`geralNilGR_part2a`). -/
theorem destricta_bullet1 {p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i)
    (a b : ZMod (p ^ i)) :
    MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b ∈
        Ring.quadResUnits (MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2))) ↔
      MonoidAlgebra.single (1 : Multiplicative (ZMod 2))
          (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) a) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2))
          (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) b) ∈
        Ring.quadResUnits (MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2))) := by
  let G := Multiplicative (ZMod 2)
  let N : Ideal (ZMod (p ^ i)) := Ideal.span {(p : ZMod (p ^ i))}
  let x : MonoidAlgebra (ZMod (p ^ i)) G :=
    MonoidAlgebra.single 1 a + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b
  have h2 := groupRingZModPowC2_isUnit_two hp hp2 hi
  have hpart := geralNilGR_part2a (zmodPow_ideal_isNilpotent (p := p) (k := i)) h2 (a := x)
  rw [← RingEquiv.map_quadResUnits_iff (groupRingZModPowC2_quotMapEquiv hi),
    mapRingEquiv_mapRingHom_single_add_single hi a b] at hpart
  constructor
  · intro hx
    rw [← mapRingEquiv_mapRingHom_single_add_single hi a b,
      RingEquiv.map_quadResUnits_iff (groupRingZModPowC2_quotMapEquiv hi),
      Ring.mem_quadResUnits_iff]
    have hxq := Ring.mem_quadResUnits_iff.mp hx
    exact ⟨hxq.1.map (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk N)),
      hxq.2.map (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk N))⟩
  · intro hab
    exact hpart.mp hab x rfl

/-- Power-lifting identity in `MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2))`: if the
reduction of `single 1 a + single u b` modulo `p` is an invertible quadratic residue, then
`(single 1 a + single u b) ^ (p ^ (i - 1)) =`
`(single 1 (a.val % p) + single u (b.val % p)) ^ (p ^ (i - 1))` and this element belongs to
`Ring.quadResUnits` (derived directly from `geralNilGR_part1`). -/
theorem destricta_bullet2 {p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i)
    (a b : ZMod (p ^ i))
    (hab : MonoidAlgebra.single (1 : Multiplicative (ZMod 2))
          (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) a) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2))
          (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) b) ∈
        Ring.quadResUnits (MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2)))) :
    (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b) ^ (p ^ (i - 1)) =
      (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) ((a.val % p : ℕ) : ZMod (p ^ i)) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2))
          ((b.val % p : ℕ) : ZMod (p ^ i))) ^ (p ^ (i - 1)) ∧
    (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b) ^ (p ^ (i - 1)) ∈
      Ring.quadResUnits (MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2))) := by
  let G := Multiplicative (ZMod 2)
  let N : Ideal (ZMod (p ^ i)) := Ideal.span {(p : ZMod (p ^ i))}
  let x : MonoidAlgebra (ZMod (p ^ i)) G :=
    MonoidAlgebra.single 1 a + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b
  let y : MonoidAlgebra (ZMod (p ^ i)) G :=
    MonoidAlgebra.single 1 ((a.val % p : ℕ) : ZMod (p ^ i)) +
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) ((b.val % p : ℕ) : ZMod (p ^ i))
  have hchar : ringChar (ZMod (p ^ i) ⧸ N) = p :=
    ringChar_eq_of_ringEquiv_zmod (zmodPowQuotEquiv hi)
  have hs : 1 < ringChar (ZMod (p ^ i) ⧸ N) := by rw [hchar]; exact hp.one_lt
  have hmk_eq :
      MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk N) x =
        MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk N) y := by
    apply (groupRingZModPowC2_quotMapEquiv hi).injective
    rw [mapRingEquiv_mapRingHom_single_add_single hi a b,
      mapRingEquiv_mapRingHom_single_add_single hi,
      zmod_castHom_val_mod hp hi a, zmod_castHom_val_mod hp hi b]
  have hsq_q : IsSquare (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk N) x) := by
    have hxq : MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk N) x ∈
        Ring.quadResUnits (MonoidAlgebra (ZMod (p ^ i) ⧸ N) G) := by
      rw [← RingEquiv.map_quadResUnits_iff (groupRingZModPowC2_quotMapEquiv hi),
        mapRingEquiv_mapRingHom_single_add_single hi a b]
      exact hab
    exact (Ring.mem_quadResUnits_iff.mp hxq).1
  obtain ⟨q, hq⟩ := hsq_q
  have hsurj : Function.Surjective (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk N)) := by
    rw [MonoidAlgebra.coe_mapRingHom]
    exact MonoidAlgebra.map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨g, rfl⟩ := hsurj q
  have hgx : (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk N) g) ^ 2 =
      MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk N) x := by
    rw [sq, hq]
  have hgy : (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk N) g) ^ 2 =
      MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk N) y := hgx.trans hmk_eq
  have hx_lift := (geralNilGR_part1 (zmodPow_ideal_isNilpotent (p := p) (k := i))
    (zmodPow_ideal_nilpotencyClass hp hi) hs hgx).1
  have hy_lift := (geralNilGR_part1 (zmodPow_ideal_isNilpotent (p := p) (k := i))
    (zmodPow_ideal_nilpotencyClass hp hi) hs hgy).1
  rw [hchar] at hx_lift hy_lift
  have heq : x ^ (p ^ (i - 1)) = y ^ (p ^ (i - 1)) := hx_lift.symm.trans hy_lift
  have hmem : x ^ (p ^ (i - 1)) ∈ Ring.quadResUnits (MonoidAlgebra (ZMod (p ^ i)) G) :=
    Ring.quadResUnits.pow_mem ((destricta_bullet1 hp hp2 hi a b).mpr hab) (p ^ (i - 1))
  exact ⟨heq, hmem⟩

/-- Cardinality of invertible quadratic residues in
`MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2))` for an odd prime `p` and `1 ≤ i`:
`Nat.card (Ring.quadResUnits _) = p ^ (2 * (i - 1)) * Nat.card (Ring.quadResUnits _)`
(derived directly from `geralNilGR_part2b`). -/
theorem destricta_bullet3 {p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i) :
    Nat.card (Ring.quadResUnits (MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2)))) =
      p ^ (2 * (i - 1)) *
        Nat.card (Ring.quadResUnits (MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2)))) := by
  rw [geralNilGR_part2b (zmodPow_ideal_isNilpotent (p := p) (k := i))
      (groupRingZModPowC2_isUnit_two hp hp2 hi),
    card_span_p_zmod_pow hp hi, c2_card, ← pow_mul, mul_comm (i - 1) 2,
    Nat.card_congr (RingEquiv.quadResUnitsEquiv (groupRingZModPowC2_quotMapEquiv hi))]

/-- Preservation of square-root solution counts in
`MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2))`: if the reduction of
`single 1 a + single u b` modulo `p` is an invertible quadratic residue with `β` square roots in
`MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2))`, then `single 1 a + single u b` also has `β`
square roots in `MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2))` (derived directly from
`geralNilGR_part2c`). -/
theorem destricta_bullet4 {p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i)
    (a b : ZMod (p ^ i)) {β : ℕ}
    (hab : MonoidAlgebra.single (1 : Multiplicative (ZMod 2))
          (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) a) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2))
          (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) b) ∈
        Ring.quadResUnits (MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2))))
    (hβ : Nat.card (Ring.sqSolutions (MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2)))
        (MonoidAlgebra.single (1 : Multiplicative (ZMod 2))
            (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) a) +
          MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2))
            (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) b))) = β) :
    Nat.card (Ring.sqSolutions (MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2)))
      (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b)) = β := by
  have hxq :
      MonoidAlgebra.mapRingHom (Multiplicative (ZMod 2))
          (Ideal.Quotient.mk (Ideal.span {(p : ZMod (p ^ i))}))
          (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
            MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b) ∈
        Ring.quadResUnits
          (MonoidAlgebra (ZMod (p ^ i) ⧸ Ideal.span {(p : ZMod (p ^ i))})
            (Multiplicative (ZMod 2))) := by
    rw [← RingEquiv.map_quadResUnits_iff (groupRingZModPowC2_quotMapEquiv hi),
      mapRingEquiv_mapRingHom_single_add_single hi a b]
    exact hab
  have h2c := geralNilGR_part2c (zmodPow_ideal_isNilpotent (p := p) (k := i))
    (groupRingZModPowC2_isUnit_two hp hp2 hi) hxq 1 le_rfl
  rw [pow_one] at h2c
  rw [h2c, RingEquiv.card_sqSolutions_eq (groupRingZModPowC2_quotMapEquiv hi),
    mapRingEquiv_mapRingHom_single_add_single hi a b]
  exact hβ

/-- Constant-fiber unit-count identity in
`MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2))`: if every invertible quadratic residue in
`MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2))` has `β` square roots, then
`Nat.card Rˣ = β * Nat.card (Ring.quadResUnits R)` (derived directly from `geralNilGR_part2d`). -/
theorem destricta_bullet4_const {p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i) {β : ℕ}
    (hβ : ∀ c ∈ Ring.quadResUnits (MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2))),
      Nat.card (Ring.sqSolutions (MonoidAlgebra (ZMod p) (Multiplicative (ZMod 2))) c) = β) :
    Nat.card (MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2)))ˣ =
      β * Nat.card (Ring.quadResUnits
        (MonoidAlgebra (ZMod (p ^ i)) (Multiplicative (ZMod 2)))) := by
  have : NeZero (p ^ i) := ⟨pow_ne_zero i hp.ne_zero⟩
  refine (geralNilGR_part2d (zmodPow_ideal_isNilpotent (p := p) (k := i))
    (groupRingZModPowC2_isUnit_two hp hp2 hi) fun c hc ↦ ?_).2
  rw [RingEquiv.card_sqSolutions_eq (groupRingZModPowC2_quotMapEquiv hi) c]
  exact hβ _ ((RingEquiv.map_quadResUnits_iff (groupRingZModPowC2_quotMapEquiv hi)).mpr hc)

/-- Specialization at `p = 3` in the quotient group ring
`MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2))`: the set of invertible quadratic residues is
`{1}`, and the equation `x ^ 2 = 1` has `4` solutions. -/
theorem destricta_p3_quot :
    Ring.quadResUnits (MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2))) = {1} ∧
      Nat.card (Ring.sqSolutions (MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2))) 1) = 4 := by
  let e := groupRingZModPC2EquivProd Nat.prime_three (by decide)
  have hq3 : ∀ z : ZMod 3, z ∈ Ring.quadResUnits (ZMod 3) ↔ z = 1 := by
    intro z
    rw [Ring.mem_quadResUnits_iff]
    constructor
    · rintro ⟨⟨r, rfl⟩, hu⟩
      have hne : r * r ≠ 0 := (zmod_prime_isUnit_iff_ne_zero Nat.prime_three).mp hu
      fin_cases r
      · exact (hne (by decide)).elim
      · rfl
      · decide
    · rintro rfl
      exact ⟨⟨1, by decide⟩, isUnit_one⟩
  constructor
  · ext x
    rw [← RingEquiv.map_quadResUnits_iff e, Set.mem_singleton_iff]
    constructor
    · intro hx
      obtain ⟨⟨⟨r, s⟩, hsq⟩, hu⟩ := Ring.mem_quadResUnits_iff.mp hx
      have h1 : (e x).1 ∈ Ring.quadResUnits (ZMod 3) :=
        Ring.mem_quadResUnits_iff.mpr ⟨⟨r, congrArg Prod.fst hsq⟩, (Prod.isUnit_iff.mp hu).1⟩
      have h2 : (e x).2 ∈ Ring.quadResUnits (ZMod 3) :=
        Ring.mem_quadResUnits_iff.mpr ⟨⟨s, congrArg Prod.snd hsq⟩, (Prod.isUnit_iff.mp hu).2⟩
      apply e.injective
      rw [map_one]
      exact Prod.ext ((hq3 _).mp h1) ((hq3 _).mp h2)
    · rintro rfl
      rw [map_one]
      exact Ring.one_mem_quadResUnits
  · rw [RingEquiv.card_sqSolutions_eq e 1, map_one]
    change Nat.card (Ring.sqSolutions (ZMod 3 × ZMod 3) (1, 1)) = 4
    let eS : Ring.sqSolutions (ZMod 3 × ZMod 3) (1, 1) ≃
        Ring.sqSolutions (ZMod 3) 1 × Ring.sqSolutions (ZMod 3) 1 :=
      { toFun := fun x ↦
          (⟨x.1.1, by
              rw [Ring.mem_sqSolutions_iff]
              exact congrArg Prod.fst (Ring.mem_sqSolutions_iff.mp x.2)⟩,
            ⟨x.1.2, by
              rw [Ring.mem_sqSolutions_iff]
              exact congrArg Prod.snd (Ring.mem_sqSolutions_iff.mp x.2)⟩)
        invFun := fun p ↦
          ⟨(p.1.1, p.2.1), by
            rw [Ring.mem_sqSolutions_iff]
            exact Prod.ext (Ring.mem_sqSolutions_iff.mp p.1.2)
              (Ring.mem_sqSolutions_iff.mp p.2.2)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
    rw [Nat.card_congr eS, Nat.card_prod,
      card_sqSolutions_zmod_prime Nat.prime_three (by decide) Ring.one_mem_quadResUnits]

/-- Full `p = 3` instantiation for `MonoidAlgebra (ZMod (3 ^ i)) (Multiplicative (ZMod 2))` with
`1 ≤ i`: for `a ≡ 1 (mod 3)` and `b ≡ 0 (mod 3)`, `(single 1 a + single u b) ^ (3 ^ (i - 1)) = 1`,
`Nat.card (Ring.sqSolutions _ (single 1 a + single u b)) = 4`,
`Nat.card (Ring.quadResUnits _) = 3 ^ (2 * (i - 1))`, and
`Nat.card Rˣ = 4 * 3 ^ (2 * (i - 1))`. -/
theorem destricta_p3_inst {i : ℕ} (hi : 1 ≤ i) (a b : ZMod (3 ^ i))
    (ha : ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3) a = 1)
    (hb : ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3) b = 0) :
    (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b) ^ (3 ^ (i - 1)) = 1 ∧
      Nat.card (Ring.sqSolutions (MonoidAlgebra (ZMod (3 ^ i)) (Multiplicative (ZMod 2)))
        (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
          MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b)) = 4 ∧
      Nat.card (Ring.quadResUnits
        (MonoidAlgebra (ZMod (3 ^ i)) (Multiplicative (ZMod 2)))) = 3 ^ (2 * (i - 1)) ∧
      Nat.card (MonoidAlgebra (ZMod (3 ^ i)) (Multiplicative (ZMod 2)))ˣ =
        4 * 3 ^ (2 * (i - 1)) := by
  have ha_mod : a.val % 3 = 1 := by
    have h1 : ((a.val % 3 : ℕ) : ZMod 3) = 1 := by
      have hcast := zmod_castHom_val_mod Nat.prime_three hi a
      rw [map_natCast, ha] at hcast
      exact hcast
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at hval
    exact hval
  have hb_mod : b.val % 3 = 0 := by
    have h0 : ((b.val % 3 : ℕ) : ZMod 3) = 0 := by
      have hcast := zmod_castHom_val_mod Nat.prime_three hi b
      rw [map_natCast, hb] at hcast
      exact hcast
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_zero] at hval
    exact hval
  have hab1 :
      MonoidAlgebra.single (1 : Multiplicative (ZMod 2))
          (ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3) a) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2))
          (ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3) b) = 1 := by
    rw [ha, hb, MonoidAlgebra.single_zero, add_zero, MonoidAlgebra.one_def]
  have hab_qru :
      MonoidAlgebra.single (1 : Multiplicative (ZMod 2))
          (ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3) a) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2))
          (ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3) b) ∈
        Ring.quadResUnits (MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2))) := by
    rw [hab1]
    exact Ring.one_mem_quadResUnits
  have hpow :
      (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b) ^ (3 ^ (i - 1)) = 1 := by
    have h2 := (destricta_bullet2 Nat.prime_three (by decide) hi a b hab_qru).1
    rw [ha_mod, hb_mod] at h2
    simpa only [Nat.cast_one, Nat.cast_zero, MonoidAlgebra.single_zero, add_zero,
      ← MonoidAlgebra.one_def, one_pow] using h2
  have hsq :
      Nat.card (Ring.sqSolutions (MonoidAlgebra (ZMod (3 ^ i)) (Multiplicative (ZMod 2)))
        (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) a +
          MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) b)) = 4 :=
    destricta_bullet4 Nat.prime_three (by decide) hi a b hab_qru (hab1 ▸ destricta_p3_quot.2)
  have hqru_card :
      Nat.card (Ring.quadResUnits
        (MonoidAlgebra (ZMod (3 ^ i)) (Multiplicative (ZMod 2)))) = 3 ^ (2 * (i - 1)) := by
    rw [destricta_bullet3 Nat.prime_three (by decide) hi, destricta_p3_quot.1,
      Nat.card_unique, mul_one]
  refine ⟨hpow, hsq, hqru_card, ?_⟩
  rw [groupRingZModPowC2_card_units Nat.prime_three (by decide) hi]
  norm_num

/-- Concrete unconditional non-degenerate witness at `p = 3` and `i = 2` for
`\label{Horacio}` on `DualNumber (ZMod 9)` and `\label{destricta}` on
`MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 2))`. -/
theorem horacio_and_destricta_nondegenerate_witness :
    Nontrivial (DualNumber (ZMod 9)) ∧
    Nat.card (DualNumber (ZMod 9)) = 81 ∧
    Nat.card (DualNumber (ZMod 9))ˣ = 54 ∧
    Nat.card (Ring.quadResUnits (DualNumber (ZMod 9))) = 27 ∧
    Nontrivial (MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 2))) ∧
    Nat.card (MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 2))) = 81 ∧
    Nat.card (MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 2)))ˣ = 36 ∧
    Nat.card (Ring.quadResUnits (MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 2)))) = 9 := by
  have hd_card : Nat.card (DualNumber (ZMod 9)) = 81 := by
    simpa using dualZModPow_card 3 2
  have hd_units : Nat.card (DualNumber (ZMod 9))ˣ = 54 := by
    simpa using dualZModPow_card_units Nat.prime_three (p := 3) (i := 2) (by decide)
  have hd_qru : Nat.card (Ring.quadResUnits (DualNumber (ZMod 9))) = 27 := by
    simpa using (horacio_bullet3 Nat.prime_three (p := 3) (i := 2) (by decide) (by decide)).1
  have hg_card : Nat.card (MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 2))) = 81 := by
    simpa using groupRingC2_card 3 2
  have hg_inst := destricta_p3_inst (i := 2) (by decide) 1 0 (by decide) (by decide)
  have hg_qru :
      Nat.card (Ring.quadResUnits (MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 2)))) = 9 := by
    simpa using hg_inst.2.2.1
  have hg_units : Nat.card (MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 2)))ˣ = 36 := by
    simpa using hg_inst.2.2.2
  have hd_nt : Nontrivial (DualNumber (ZMod 9)) :=
    ⟨⟨0, 1, fun h ↦ by
      have hf := congrArg TrivSqZeroExt.fst h
      exact (by decide : (0 : ZMod 9) ≠ 1) hf⟩⟩
  have hg_nt : Nontrivial (MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 2))) :=
    ⟨⟨0, 1, fun h ↦ by
      have hc := congrArg (fun x : MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 2)) ↦ x.coeff 1) h
      simp only [MonoidAlgebra.coeff_zero, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_same] at hc
      exact (by decide : (0 : ZMod 9) ≠ 1) hc⟩⟩
  exact ⟨hd_nt, hd_card, hd_units, hd_qru, hg_nt, hg_card, hg_units, hg_qru⟩

end Destricta

end Papers.arxiv_2207_04002
