module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankan Shaw, Sanjit Bhowmick, Satya Bagchi,
   "Classification and count of binary linear complementary dual group codes", arXiv:2201.08548
   (v1), https://arxiv.org/abs/2201.08548. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08548.Basic
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.CyclicIdempotent

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Abelian and Cyclic Binary LCD Group Codes and Enumeration

Formalization of Sections 3 and 4 of Ankan Shaw, Sanjit Bhowmick, and Satya Bagchi,
*Classification and count of binary linear complementary dual group codes* (`arXiv:2201.08548v1`),
under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2201_08548

open Polynomial

private theorem finsupp_sum_apply_aux {α β : Type*} [AddCommMonoid β] {ι : Type*}
    (s : Finset ι) (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx => simp [Finset.sum_insert hx]

/-! ### Abelian group algebras and even-order exclusion -/

section AbelianEvenOrder

variable {G : Type*} [CommGroup G]

private lemma indicator_eq_sum {H : Type*} (S : Finset H) :
    indicator S = ∑ g ∈ S, MonoidAlgebra.single g 1 := by
  classical
  ext x
  simp only [coeff_indicator, MonoidAlgebra.coeff_sum, finsupp_sum_apply_aux,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hx : x ∈ S
  · simp [hx]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, Finset.sum_eq_zero]
    exact fun g hg ↦ ite_eq_right_iff.mpr fun hxg ↦ absurd (hxg ▸ hg) hx

/-- In characteristic `2` over an abelian group `G`, squaring an indicator squares each term. -/
theorem indicator_sq (S : Finset G) :
    indicator S * indicator S = ∑ g ∈ S, MonoidAlgebra.single (g ^ 2) (1 : ZMod 2) := by
  classical
  have hadd_self : ∀ x : MonoidAlgebra (ZMod 2) G, x + x = 0 := fun x ↦ by
    ext g; simp [CharTwo.add_self_eq_zero]
  induction S using Finset.induction_on with
  | empty => simp [indicator_eq_sum]
  | insert a S ha ih =>
    have hins : indicator (insert a S) = MonoidAlgebra.single a (1 : ZMod 2) + indicator S := by
      simp [indicator_eq_sum, Finset.sum_insert ha]
    have hdiag : MonoidAlgebra.single a (1 : ZMod 2) * MonoidAlgebra.single a (1 : ZMod 2) =
        MonoidAlgebra.single (a ^ 2) (1 : ZMod 2) := by
      rw [MonoidAlgebra.single_mul_single, sq, mul_one]
    calc indicator (insert a S) * indicator (insert a S)
        = (MonoidAlgebra.single a 1 + indicator S) *
            (MonoidAlgebra.single a 1 + indicator S) := by rw [hins]
      _ = (MonoidAlgebra.single a 1 * MonoidAlgebra.single a 1 +
            (MonoidAlgebra.single a 1 * indicator S +
              MonoidAlgebra.single a 1 * indicator S)) +
            indicator S * indicator S := by
          rw [add_mul, mul_add, mul_add, mul_comm (indicator S) _]; abel
      _ = MonoidAlgebra.single (a ^ 2) (1 : ZMod 2) +
            ∑ g ∈ S, MonoidAlgebra.single (g ^ 2) (1 : ZMod 2) := by
          rw [hdiag, hadd_self, add_zero, ih]
      _ = ∑ g ∈ insert a S, MonoidAlgebra.single (g ^ 2) (1 : ZMod 2) := by
          rw [Finset.sum_insert ha]

/-- The image of the support of an idempotent `e` under squaring equals `e.coeff.support`. -/
theorem image_sq_support_of_isIdempotentElem {e : MonoidAlgebra (ZMod 2) G}
    (hidem : IsIdempotentElem e) [DecidableEq G] :
    e.coeff.support.image (· ^ 2) = e.coeff.support := by
  refine (Finset.eq_of_subset_of_card_le ?_ Finset.card_image_le).symm
  intro x hx
  have hx' : x ∈ (e * e).coeff.support := by rwa [hidem]
  rw [← indicator_support_coeff e, indicator_sq] at hx'
  by_contra hnot
  have hzero : (∑ g ∈ e.coeff.support, MonoidAlgebra.single (g ^ 2) (1 : ZMod 2)).coeff x = 0 := by
    rw [MonoidAlgebra.coeff_sum, finsupp_sum_apply_aux]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact ite_eq_right_iff.mpr fun hgx ↦ absurd (Finset.mem_image.mpr ⟨g, hg, hgx⟩) hnot
  exact Finsupp.mem_support_iff.mp hx' hzero

/-- If `e` is idempotent in `MonoidAlgebra (ZMod 2) G`, `g ∈ e.coeff.support` implies
`g ^ 2 ∈ e.coeff.support`. -/
theorem sq_mem_support_of_isIdempotentElem {e : MonoidAlgebra (ZMod 2) G}
    (hidem : IsIdempotentElem e) {g : G} (hg : g ∈ e.coeff.support) :
    g ^ 2 ∈ e.coeff.support := by
  classical
  rw [← image_sq_support_of_isIdempotentElem hidem]; exact Finset.mem_image_of_mem _ hg

/-- Every element in the support of an idempotent `e` over an abelian group `G` satisfies
`g ^ (2 ^ l) = g` for some `l ≥ 1`. -/
theorem exists_pow_two_pow_eq_self_of_isIdempotentElem {e : MonoidAlgebra (ZMod 2) G}
    (hidem : IsIdempotentElem e) {g : G} (hg : g ∈ e.coeff.support) :
    ∃ l ≥ 1, g ^ (2 ^ l) = g := by
  classical
  let S := e.coeff.support
  let f : S → S := fun x ↦ ⟨x.1 ^ 2, sq_mem_support_of_isIdempotentElem hidem x.2⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ e.coeff.support.image (· ^ 2) := by
      rw [image_sq_support_of_isIdempotentElem hidem]; exact hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy'
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let σ : Equiv.Perm S := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hpow_apply : ∀ m : ℕ, ((σ ^ m) ⟨g, hg⟩).1 = g ^ (2 ^ m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]; change (f ((σ ^ m) ⟨g, hg⟩)).1 = g ^ (2 ^ (m + 1))
      dsimp only [f]; rw [ih, ← pow_mul, ← pow_succ]
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  rw [← hpow_apply (orderOf σ), pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- Over an abelian group `G`, the support of an idempotent `e` in `MonoidAlgebra (ZMod 2) G`
contains no element of even order `2 * k` (`k ≥ 1`). -/
theorem not_mem_support_of_even_orderOf {e : MonoidAlgebra (ZMod 2) G}
    (hidem : IsIdempotentElem e) {g : G} (hg : g ∈ e.coeff.support) {k : ℕ} (_hk : 1 ≤ k) :
    orderOf g ≠ 2 * k := by
  intro hord
  obtain ⟨l, hl, hgl⟩ := exists_pow_two_pow_eq_self_of_isIdempotentElem hidem hg
  have hpow1 : g ^ (2 ^ l - 1) = 1 := by
    apply mul_right_cancel (b := g)
    rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, hgl, one_mul]
  have hdvd : 2 * k ∣ 2 ^ l - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hpow1
  obtain ⟨a, ha⟩ := dvd_trans ⟨k, rfl⟩ hdvd
  obtain ⟨b, hb⟩ := dvd_pow_self 2 (Nat.ne_of_gt hl)
  have hle : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  omega

end AbelianEvenOrder

/-! ### Polynomial-quotient algebra isomorphism and cyclic codes of length `2 ^ a` -/

noncomputable section CyclicGroupCodeEquiv

private lemma cyclicGen_pow (n k : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ k = Multiplicative.ofAdd (k : ZMod n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← ofAdd_add, Nat.cast_succ]
private lemma cyclicGen_pow_val (n : ℕ) [NeZero n] (x : Multiplicative (ZMod n)) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd x).val = x := by
  rw [cyclicGen_pow, ZMod.natCast_zmod_val, ofAdd_toAdd]
private lemma cyclicGen_pow_self (n : ℕ) : (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1 := by
  rw [cyclicGen_pow, ZMod.natCast_self, ofAdd_zero]
private lemma mk_X_pow_self (n : ℕ) :
    (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod 2)[X])) X) ^ n = 1 := by
  rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl
private lemma mk_X_pow_mod (n k : ℕ) :
    (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod 2)[X])) X) ^ (k % n) =
      (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod 2)[X])) X) ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, mk_X_pow_self, one_pow, one_mul]

/-- The canonical `ZMod 2`-algebra isomorphism between the cyclic group algebra
`MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))` and `(ZMod 2)[X] ⧸ Ideal.span {X ^ n - 1}`. -/
noncomputable def polyQuotAlgEquiv (n : ℕ) [NeZero n] :
    MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n)) ≃ₐ[ZMod 2]
      ((ZMod 2)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod 2)[X])) :=
  let g : Multiplicative (ZMod n) := Multiplicative.ofAdd (1 : ZMod n)
  let mhom : Multiplicative (ZMod n) →*
      ((ZMod 2)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (ZMod 2)[X])) :=
    { toFun := fun x ↦
        (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod 2)[X])) X) ^
          (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [toAdd_mul, ZMod.val_add, mk_X_pow_mod, pow_add] }
  let toHom := MonoidAlgebra.lift (ZMod 2) _ _ mhom
  let invHom := Ideal.Quotient.liftₐ (Ideal.span ({X ^ n - 1} : Set (ZMod 2)[X]))
    (aeval (MonoidAlgebra.single g (1 : ZMod 2))) fun f hf ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      rw [map_mul, map_sub, map_pow, aeval_X, map_one, MonoidAlgebra.single_pow,
        cyclicGen_pow_self, one_pow, MonoidAlgebra.one_def, sub_self, zero_mul]
  AlgEquiv.ofAlgHom toHom invHom
    (AlgHom.ext fun q ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      induction f using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq] at hp₁ hp₂ ⊢
        rw [map_add, map_add, map_add, hp₁, hp₂]
      | monomial k c =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        have hc : toHom (invHom (Ideal.Quotient.mk _ (C c))) = Ideal.Quotient.mk _ (C c) := by
          change toHom (aeval _ (C c)) = _; rw [aeval_C, AlgHom.commutes]; rfl
        have hX : toHom (invHom (Ideal.Quotient.mk _ X)) = Ideal.Quotient.mk _ X := by
          change toHom (aeval _ X) = _; rw [aeval_X]
          simp only [toHom, mhom, g, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
            one_smul, toAdd_ofAdd, ← map_pow]
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          rcases eq_or_ne n 1 with rfl | hn1
          · exact ⟨-1, by rw [Subsingleton.elim (1 : ZMod 1) 0, ZMod.val_zero]; simp⟩
          · rw [ZMod.val_one'' hn1, pow_one, sub_self]; exact dvd_zero _
        rw [map_mul, map_pow, hc, hX])
    (AlgHom.ext fun a ↦ by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq] at ha₁ ha₂ ⊢
        rw [map_add, map_add, ha₁, ha₂]
      | single x r =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
        rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, map_smul]; congr 1
        simp only [toHom, mhom, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
          one_smul, ← map_pow]
        change aeval (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : ZMod 2))
          (X ^ (Multiplicative.toAdd x).val) = MonoidAlgebra.single x 1
        rw [map_pow, aeval_X, MonoidAlgebra.single_pow, one_pow, cyclicGen_pow_val])

/-- Evaluation of `polyQuotAlgEquiv n` on a group element `MonoidAlgebra.single x 1`. -/
@[simp]
theorem polyQuotAlgEquiv_single (n : ℕ) [NeZero n] (x : Multiplicative (ZMod n)) :
    polyQuotAlgEquiv n (MonoidAlgebra.single x 1) =
      (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod 2)[X])) X) ^
        (Multiplicative.toAdd x).val := by
  dsimp only [polyQuotAlgEquiv]
  rw [AlgEquiv.ofAlgHom_apply, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
    one_smul]

/-- Evaluation of `(polyQuotAlgEquiv n).symm` on `Ideal.Quotient.mk _ X`. -/
@[simp]
theorem polyQuotAlgEquiv_symm_mk_X (n : ℕ) [NeZero n] :
    (polyQuotAlgEquiv n).symm (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod 2)[X])) X) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) 1 := by
  change aeval (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : ZMod 2)) X = _
  rw [aeval_X]

/-- For `i ≤ a`, `polyQuotAlgEquiv (2 ^ a)` sends `1 + g ^ (2 ^ i)` to `(X - 1) ^ (2 ^ i)`. -/
theorem polyQuotAlgEquiv_one_add_pow_two (a i : ℕ) (hi : i ≤ a) :
    polyQuotAlgEquiv (2 ^ a)
        (1 + MonoidAlgebra.single (Multiplicative.ofAdd ((2 ^ i : ℕ) : ZMod (2 ^ a))) 1) =
      Ideal.Quotient.mk (Ideal.span ({X ^ (2 ^ a) - 1} : Set (ZMod 2)[X])) ((X - 1) ^ (2 ^ i)) := by
  rw [map_add, map_one, polyQuotAlgEquiv_single, toAdd_ofAdd]
  rcases lt_or_eq_of_le hi with hlt | rfl
  · rw [ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by omega) hlt), ← map_pow,
      ← map_one (Ideal.Quotient.mk _), ← map_add]
    congr 1; rw [sub_pow_char_pow (p := 2), one_pow, sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  · rw [ZMod.natCast_self, ZMod.val_zero, pow_zero, ← map_one (Ideal.Quotient.mk _), ← map_add,
      CharTwo.add_self_eq_zero, map_zero, sub_pow_char_pow (p := 2), one_pow, sub_eq_add_neg,
      CharTwo.neg_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]

/-- The canonical index bijection `Fin n ≃ Multiplicative (ZMod n)`. -/
def cyclicIndexEquiv (n : ℕ) [NeZero n] : Fin n ≃ Multiplicative (ZMod n) where
  toFun i := Multiplicative.ofAdd (i.1 : ZMod n)
  invFun x := ⟨(Multiplicative.toAdd x).val, ZMod.val_lt _⟩
  left_inv i := Fin.ext (by simp [ZMod.val_natCast_of_lt i.2])
  right_inv x := by simp

/-- The canonical coordinate isomorphism
`MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n)) ≃ₗ[ZMod 2] (Fin n → ZMod 2)`. -/
noncomputable def cyclicCoordEquiv (n : ℕ) [NeZero n] :
    MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n)) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
  (polyQuotAlgEquiv n).toLinearEquiv.trans (TauCeti.cyclicQuotLinearEquiv (ZMod 2) n).symm

/-- `cyclicCoordEquiv n` agrees with `coordEquiv (cyclicIndexEquiv n)`. -/
theorem cyclicCoordEquiv_eq_coordEquiv (n : ℕ) [NeZero n] :
    cyclicCoordEquiv n = coordEquiv (cyclicIndexEquiv n) := by
  apply LinearEquiv.ext; intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ => simp [ha₁, ha₂]
  | single x r =>
    rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, map_smul]; congr 1
    obtain ⟨i, rfl⟩ := (cyclicIndexEquiv n).surjective x; ext j
    simp only [cyclicCoordEquiv, LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply,
      polyQuotAlgEquiv_single, cyclicIndexEquiv, Equiv.coe_fn_mk, toAdd_ofAdd,
      ZMod.val_natCast_of_lt i.2, ← map_pow, TauCeti.cyclicQuotLinearEquiv_symm_apply_mk,
      TauCeti.polyToCodeword_apply, coordEquiv_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    have hmon : (X ^ n - 1 : (ZMod 2)[X]).Monic := by
      simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod 2) (NeZero.ne n)
    have hmod : ((X ^ (i : ℕ) : (ZMod 2)[X]) %ₘ (X ^ n - 1)) = X ^ (i : ℕ) := by
      rw [Polynomial.modByMonic_eq_self_iff hmon,
        show (X ^ n - 1 : (ZMod 2)[X]).degree = (n : WithBot ℕ) by
          simpa only [C_1] using degree_X_pow_sub_C (NeZero.pos n) (1 : ZMod 2),
        Polynomial.degree_X_pow, Nat.cast_lt]
      exact i.2
    rw [hmod, coeff_X_pow]
    by_cases hij : i = j
    · subst hij; simp
    · have hval : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
      have hne : (i : ZMod n) ≠ (j : ZMod n) := fun h ↦ hij (Fin.ext (by
        simpa [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] using congrArg ZMod.val h))
      simp [hval, hne]

/-- Right multiplication by the cyclic generator corresponds under `cyclicCoordEquiv n` to
`TauCeti.cyclicShift (ZMod 2) n`. -/
theorem cyclicCoordEquiv_mul_gen (n : ℕ) [NeZero n]
    (a : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))) :
    cyclicCoordEquiv n (a * MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) 1) =
      TauCeti.cyclicShift (ZMod 2) n (cyclicCoordEquiv n a) := by
  apply (TauCeti.cyclicQuotLinearEquiv (ZMod 2) n).injective
  rw [TauCeti.cyclicQuotLinearEquiv_cyclicShift]
  simp only [cyclicCoordEquiv, LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply,
    LinearEquiv.apply_symm_apply, map_mul]
  have h1 : polyQuotAlgEquiv n (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) 1) =
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod 2)[X])) X := by
    rw [← polyQuotAlgEquiv_symm_mk_X, AlgEquiv.apply_symm_apply]
  rw [h1, mul_comm]

/-- A `ZMod 2`-subspace of `MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))` is a group code if
and only if its image under `cyclicCoordEquiv n` is a cyclic linear code. -/
theorem isGroupCode_iff_isCyclicCode_map (n : ℕ) [NeZero n]
    (C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n)))) :
    IsGroupCode C ↔ TauCeti.IsCyclicCode (C.map (cyclicCoordEquiv n).toLinearMap) := by
  refine ⟨fun hC ↦ ?_, fun hcyc ↦ ?_⟩
  · rw [TauCeti.isCyclicCode_iff]; rintro _ ⟨a, ha, rfl⟩
    change TauCeti.cyclicShift (ZMod 2) n (cyclicCoordEquiv n a) ∈ _
    rw [← cyclicCoordEquiv_mul_gen]
    exact ⟨a * MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) 1, hC a ha _, rfl⟩
  · have hgen : ∀ a ∈ C,
        a * MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : ZMod 2) ∈ C := by
      intro a ha
      have hshift := hcyc ((cyclicCoordEquiv n).toLinearMap a) ⟨a, ha, rfl⟩
      change TauCeti.cyclicShift (ZMod 2) n (cyclicCoordEquiv n a) ∈ _ at hshift
      rw [← cyclicCoordEquiv_mul_gen] at hshift; obtain ⟨b, hb, hba⟩ := hshift
      rwa [← (cyclicCoordEquiv n).injective hba]
    have hpow : ∀ (k : ℕ) {a : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))},
        a ∈ C →
          a * MonoidAlgebra.single ((Multiplicative.ofAdd (1 : ZMod n)) ^ k) (1 : ZMod 2) ∈ C := by
      intro k; induction k with
      | zero => intro a ha; rw [pow_zero, ← MonoidAlgebra.one_def, mul_one]; exact ha
      | succ k ih =>
        intro a ha
        rw [pow_succ, ← mul_one (1 : ZMod 2), ← MonoidAlgebra.single_mul_single, ← mul_assoc]
        exact hgen _ (ih ha)
    intro a ha r; induction r using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero]; exact C.zero_mem
    | add r₁ r₂ hr₁ hr₂ => rw [mul_add]; exact C.add_mem hr₁ hr₂
    | single x c =>
      rw [show MonoidAlgebra.single x c = c • MonoidAlgebra.single x (1 : ZMod 2) by simp,
        mul_smul_comm, ← cyclicGen_pow_val n x]
      exact C.smul_mem c (hpow _ ha)

/-- Order isomorphism between binary group codes in
`MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))` and binary cyclic codes of length `n`. -/
noncomputable def groupCodeCyclicCodeOrderIso (n : ℕ) [NeZero n] :
    {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))) // IsGroupCode C} ≃o
      {C : TauCeti.LinearCode (ZMod 2) (Fin n) // TauCeti.IsCyclicCode C} where
  toFun C := ⟨C.1.map (cyclicCoordEquiv n).toLinearMap,
    (isGroupCode_iff_isCyclicCode_map n C.1).mp C.2⟩
  invFun D := ⟨D.1.map (cyclicCoordEquiv n).symm.toLinearMap, by
    rw [isGroupCode_iff_isCyclicCode_map]
    have heq :
        (D.1.map (cyclicCoordEquiv n).symm.toLinearMap).map (cyclicCoordEquiv n).toLinearMap =
          D.1 := by ext x; simp
    rw [heq]; exact D.2⟩
  left_inv C := Subtype.ext (by ext x; simp)
  right_inv D := Subtype.ext (by ext x; simp)
  map_rel_iff' := fun {C D} ↦
    Submodule.map_le_map_iff_of_injective (cyclicCoordEquiv n).injective C.1 D.1

/-- Order isomorphism between binary group codes of order `2 ^ a` and binary cyclic codes of
length `2 ^ a`. -/
noncomputable def groupCodeCyclicCodeOrderIsoPowTwo (a : ℕ) :
    {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod (2 ^ a)))) //
      IsGroupCode C} ≃o
    {C : TauCeti.LinearCode (ZMod 2) (Fin (2 ^ a)) // TauCeti.IsCyclicCode C} :=
  groupCodeCyclicCodeOrderIso (2 ^ a)

/-- There exists no nontrivial binary cyclic LCD code of length `2 ^ a` for any `a : ℕ`. -/
theorem no_nontrivial_cyclic_isLCD_pow_two (a : ℕ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 ^ a)))
    (hcyc : TauCeti.IsCyclicCode C) (hlcd : C.IsLCD) : C = ⊥ ∨ C = ⊤ := by
  let n := 2 ^ a
  let C_grp := C.map (cyclicCoordEquiv n).symm.toLinearMap
  have hC_map : C_grp.map (cyclicCoordEquiv n).toLinearMap = C := by ext x; simp [C_grp]
  have hC_grp_code : IsGroupCode C_grp := ((groupCodeCyclicCodeOrderIsoPowTwo a).invFun ⟨C, hcyc⟩).2
  have hC_grp_lcd : IsLCDGroupCode C_grp := by
    rw [isLCDGroupCode_iff_map_coordEquiv_isLCD (cyclicIndexEquiv n) hC_grp_code,
      ← cyclicCoordEquiv_eq_coordEquiv, hC_map]
    exact hlcd
  obtain ⟨e, hidem, _, he_eq⟩ :=
    (isLCDGroupCode_iff_exists_selfAdjoint_idempotent hC_grp_code).mp hC_grp_lcd
  have hsupp : e.coeff.support ⊆ ({1} : Finset (Multiplicative (ZMod n))) := by
    intro g hg; rw [Finset.mem_singleton]; by_contra hg1
    have hdvd : orderOf g ∣ 2 ^ a := by
      rw [← show Fintype.card (Multiplicative (ZMod n)) = 2 ^ a by simp [n, ZMod.card]]
      exact orderOf_dvd_card
    obtain ⟨m, _, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hm_ne : m ≠ 0 := by
      rintro rfl; rw [pow_zero] at hord; exact hg1 (orderOf_eq_one_iff.mp hord)
    exact not_mem_support_of_even_orderOf hidem hg (k := 2 ^ (m - 1)) Nat.one_le_two_pow
      (by rw [hord, ← pow_succ', Nat.sub_add_cancel (by omega)])
  rcases Finset.subset_singleton_iff.mp hsupp with hemp | hsing
  · left
    have he0 : e = 0 := by rw [← indicator_support_coeff e, hemp]; simp [indicator_eq_sum]
    have hbot : C_grp = ⊥ := by rw [he_eq, he0]; ext x; simp [eq_comm]
    rw [← hC_map, hbot, Submodule.map_bot]
  · right
    have he1 : e = 1 := by
      rw [← indicator_support_coeff e, hsing]; simp [indicator_eq_sum, MonoidAlgebra.one_def]
    have htop : C_grp = ⊤ := by rw [he_eq, he1]; ext x; simp
    rw [← hC_map, htop, Submodule.map_top, LinearEquiv.range]

end CyclicGroupCodeEquiv

/-! ### `2`-cyclotomic cosets and enumeration of nonzero binary LCD cyclic group codes -/

section CyclotomicCosets

/-- The `2`-cyclotomic coset of `x` modulo `n`, defined as `{x * 2 ^ j : j < n}` in `ZMod n`. -/
def cyclotomicCoset (n : ℕ) (x : ZMod n) : Finset (ZMod n) :=
  (Finset.range n).image fun j ↦ x * (2 : ZMod n) ^ j

/-- The finite set of all distinct `2`-cyclotomic cosets modulo `n`. -/
def cyclotomicCosetSet (n : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  Finset.univ.image (cyclotomicCoset n)

/-- The number `t` of distinct `2`-cyclotomic cosets modulo `n`. -/
def numCyclotomicCosets (n : ℕ) [NeZero n] : ℕ := (cyclotomicCosetSet n).card

/-- The subset of `2`-cyclotomic cosets modulo `n` that are invariant under negation. -/
def selfNegCosetSet (n : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  (cyclotomicCosetSet n).filter fun C ↦ C.image (- ·) = C

/-- Every `x : ZMod n` (`n ≠ 0`) belongs to `cyclotomicCoset n x`. -/
theorem mem_cyclotomicCoset_self (n : ℕ) [NeZero n] (x : ZMod n) : x ∈ cyclotomicCoset n x :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (NeZero.pos n), by simp⟩

/-- When `Odd n`, `2` is a unit in `ZMod n`. -/
theorem isUnit_two_zmod {n : ℕ} (hn : Odd n) : IsUnit (2 : ZMod n) :=
  (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hn)

private lemma two_pow_mem_range_of_odd {n : ℕ} [NeZero n] (hn : Odd n) (j : ℕ) :
    ∃ r ∈ Finset.range n, (2 : ZMod n) ^ j = (2 : ZMod n) ^ r := by
  let u : (ZMod n)ˣ := (isUnit_two_zmod hn).unit
  have hcard_le : Fintype.card (ZMod n)ˣ ≤ n := by
    simpa [ZMod.card] using Fintype.card_le_of_injective _
      (Units.val_injective : Function.Injective (Units.val : (ZMod n)ˣ → ZMod n))
  have h := congrArg Units.val (pow_mod_orderOf u j).symm
  rw [Units.val_pow_eq_pow_val] at h
  refine ⟨j % orderOf u, Finset.mem_range.mpr
    (lt_of_lt_of_le (Nat.mod_lt j (orderOf_pos u)) ((orderOf_le_card_univ).trans hcard_le)), h⟩

/-- When `Odd n`, `y ∈ cyclotomicCoset n x` if and only if `y = x * 2 ^ j` for some `j : ℕ`. -/
theorem mem_cyclotomicCoset_iff {n : ℕ} (hn : Odd n) (x y : ZMod n) :
    y ∈ cyclotomicCoset n x ↔ ∃ j : ℕ, y = x * (2 : ZMod n) ^ j := by
  have : NeZero n := ⟨by rintro rfl; exact Nat.not_odd_zero hn⟩
  refine ⟨fun hy ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨j, rfl⟩, ?_⟩
  rintro ⟨j, rfl⟩; obtain ⟨r, hr, hpow⟩ := two_pow_mem_range_of_odd hn j
  exact Finset.mem_image.mpr ⟨r, hr, by rw [hpow]⟩

/-- When `Odd n`, `cyclotomicCoset n x` is closed under multiplication by `2`. -/
theorem mul_two_mem_cyclotomicCoset {n : ℕ} (hn : Odd n) {x y : ZMod n}
    (hy : y ∈ cyclotomicCoset n x) : y * 2 ∈ cyclotomicCoset n x := by
  rw [mem_cyclotomicCoset_iff hn] at hy ⊢; obtain ⟨j, rfl⟩ := hy
  exact ⟨j + 1, by rw [pow_succ, mul_assoc]⟩

/-- When `Odd n`, membership in `cyclotomicCoset n x` implies equality of cyclotomic cosets. -/
theorem cyclotomicCoset_eq_of_mem {n : ℕ} (hn : Odd n) {x y : ZMod n}
    (hy : y ∈ cyclotomicCoset n x) : cyclotomicCoset n y = cyclotomicCoset n x := by
  have : NeZero n := ⟨by rintro rfl; exact Nat.not_odd_zero hn⟩
  obtain ⟨j, rfl⟩ := (mem_cyclotomicCoset_iff hn x y).mp hy
  ext z; rw [mem_cyclotomicCoset_iff hn, mem_cyclotomicCoset_iff hn]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨j + k, by rw [hk, pow_add, mul_assoc]⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  let u : (ZMod n)ˣ := (isUnit_two_zmod hn).unit
  have hpow1 : (2 : ZMod n) ^ (j * orderOf u) = 1 := by
    have hu : u ^ (j * orderOf u) = 1 := by rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    simpa [u] using congrArg Units.val hu
  have hle : j ≤ j * orderOf u + k :=
    le_trans (Nat.le_mul_of_pos_right j (orderOf_pos u)) (Nat.le_add_right _ _)
  refine ⟨j * orderOf u + k - j, ?_⟩
  calc z = x * (2 : ZMod n) ^ k := hk
    _ = x * (2 : ZMod n) ^ (j * orderOf u) * (2 : ZMod n) ^ k := by rw [hpow1, mul_one]
    _ = x * (2 : ZMod n) ^ (j * orderOf u + k) := by rw [mul_assoc, ← pow_add]
    _ = x * (2 : ZMod n) ^ (j + (j * orderOf u + k - j)) := by rw [Nat.add_sub_of_le hle]
    _ = x * (2 : ZMod n) ^ j * (2 : ZMod n) ^ (j * orderOf u + k - j) := by rw [pow_add, mul_assoc]

/-- When `Odd n`, any two `2`-cyclotomic cosets are either equal or disjoint. -/
theorem cyclotomicCoset_eq_or_disjoint {n : ℕ} (hn : Odd n) (x y : ZMod n) :
    cyclotomicCoset n x = cyclotomicCoset n y ∨
      Disjoint (cyclotomicCoset n x) (cyclotomicCoset n y) := by
  by_cases hdisj : Disjoint (cyclotomicCoset n x) (cyclotomicCoset n y)
  · exact Or.inr hdisj
  · left; obtain ⟨z, hzx, hzy⟩ := Finset.not_disjoint_iff.mp hdisj
    rw [← cyclotomicCoset_eq_of_mem hn hzx, ← cyclotomicCoset_eq_of_mem hn hzy]

/-- Negating every element of `cyclotomicCoset n x` yields `cyclotomicCoset n (-x)`. -/
theorem neg_cyclotomicCoset_eq (n : ℕ) (x : ZMod n) :
    (cyclotomicCoset n x).image (- ·) = cyclotomicCoset n (-x) := by
  ext z; simp only [cyclotomicCoset, Finset.mem_image, Finset.mem_range]
  refine ⟨?_, fun ⟨j, hj, h⟩ ↦ ⟨x * (2 : ZMod n) ^ j, ⟨j, hj, rfl⟩, by rw [← h, neg_mul]⟩⟩
  rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, neg_mul x _⟩

/-- For `Odd n`, `-x ∈ cyclotomicCoset n x` iff `n ∣ x.val * (2 ^ m + 1)` for some `m`. -/
theorem mem_cyclotomicCoset_neg_self_iff {n : ℕ} (hn : Odd n) (x : ZMod n) :
    -x ∈ cyclotomicCoset n x ↔ ∃ m : ℕ, n ∣ x.val * (2 ^ m + 1) := by
  have : NeZero n := ⟨by rintro rfl; exact Nat.not_odd_zero hn⟩
  rw [mem_cyclotomicCoset_iff hn]; refine exists_congr fun m ↦ ?_
  rw [← ZMod.natCast_eq_zero_iff]; push_cast
  rw [ZMod.natCast_zmod_val, mul_add, mul_one, add_eq_zero_iff_eq_neg]; exact eq_comm

/-- For `Odd n`, `cyclotomicCoset n x` is closed under negation iff `n ∣ x.val * (2 ^ m + 1)`
for some `m : ℕ`. -/
theorem cyclotomicCoset_neg_eq_self_iff {n : ℕ} (hn : Odd n) (x : ZMod n) :
    (cyclotomicCoset n x).image (- ·) = cyclotomicCoset n x ↔
      ∃ m : ℕ, n ∣ x.val * (2 ^ m + 1) := by
  have : NeZero n := ⟨by rintro rfl; exact Nat.not_odd_zero hn⟩
  rw [neg_cyclotomicCoset_eq, ← mem_cyclotomicCoset_neg_self_iff hn]
  exact ⟨fun heq ↦ heq ▸ mem_cyclotomicCoset_self n (-x), cyclotomicCoset_eq_of_mem hn⟩

/-- Divisibility form of self-negation: for `Odd n`, `cyclotomicCoset n x` is closed under
negation if and only if `(n / Nat.gcd n x.val) ∣ 2 ^ m + 1` for some `m : ℕ`. -/
theorem cyclotomicCoset_neg_eq_self_iff_div_gcd {n : ℕ} (hn : Odd n) (x : ZMod n) :
    (cyclotomicCoset n x).image (- ·) = cyclotomicCoset n x ↔
      ∃ m : ℕ, (n / Nat.gcd n x.val) ∣ 2 ^ m + 1 := by
  have : NeZero n := ⟨by rintro rfl; exact Nat.not_odd_zero hn⟩
  rw [cyclotomicCoset_neg_eq_self_iff hn]
  let d := Nat.gcd n x.val
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (NeZero.pos n)
  have hdn : d * (n / d) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n x.val)
  have hdx : d * (x.val / d) = x.val := Nat.mul_div_cancel' (Nat.gcd_dvd_right n x.val)
  have hcop : Nat.Coprime (n / d) (x.val / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  refine exists_congr fun m ↦ ?_
  calc n ∣ x.val * (2 ^ m + 1)
        ↔ d * (n / d) ∣ d * ((x.val / d) * (2 ^ m + 1)) := by rw [hdn, ← mul_assoc, hdx]
    _ ↔ (n / d) ∣ (x.val / d) * (2 ^ m + 1) := Nat.mul_dvd_mul_iff_left hd_pos
    _ ↔ (n / d) ∣ 2 ^ m + 1 := hcop.dvd_mul_left

/-- If `e` is idempotent in `MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))` (`Odd n`) and
the group image of `cyclotomicCoset n x` meets `e.coeff.support`, the whole coset lies in it. -/
theorem cyclotomicCoset_subset_support_of_nonempty_inter {n : ℕ} (hn : Odd n)
    {e : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))} (hidem : IsIdempotentElem e)
    (x : ZMod n)
    (hne : ((cyclotomicCoset n x).image Multiplicative.ofAdd ∩ e.coeff.support).Nonempty) :
    (cyclotomicCoset n x).image Multiplicative.ofAdd ⊆ e.coeff.support := by
  obtain ⟨g₀, hg₀⟩ := hne; rw [Finset.mem_inter, Finset.mem_image] at hg₀
  obtain ⟨⟨y, hyx, rfl⟩, hysupp⟩ := hg₀
  have hpow : ∀ k : ℕ, Multiplicative.ofAdd (y * (2 : ZMod n) ^ k) ∈ e.coeff.support := by
    intro k; induction k with
    | zero => simpa using hysupp
    | succ k ih =>
      have hmul2 : y * (2 : ZMod n) ^ (k + 1) = y * (2 : ZMod n) ^ k + y * (2 : ZMod n) ^ k := by
        rw [pow_succ, ← mul_assoc, mul_two]
      rw [hmul2, ofAdd_add, ← sq]; exact sq_mem_support_of_isIdempotentElem hidem ih
  intro g hg; obtain ⟨z, hzx, rfl⟩ := Finset.mem_image.mp hg
  rw [← cyclotomicCoset_eq_of_mem hn hyx, mem_cyclotomicCoset_iff hn] at hzx
  obtain ⟨k, rfl⟩ := hzx; exact hpow k

end CyclotomicCosets

/-! ### General bijection and counting of nonzero binary LCD cyclic group codes -/

section CountingBridge

private def negCoset {n : ℕ} (C : Finset (ZMod n)) : Finset (ZMod n) := C.image (- ·)
private lemma negCoset_involutive {n : ℕ} (C : Finset (ZMod n)) :
    negCoset (negCoset C) = C := by ext z; simp [negCoset]
private lemma negCoset_mem_cyclotomicCosetSet {n : ℕ} [NeZero n] {C : Finset (ZMod n)}
    (hC : C ∈ cyclotomicCosetSet n) : negCoset C ∈ cyclotomicCosetSet n := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
  exact Finset.mem_image.mpr ⟨-x, Finset.mem_univ _, (neg_cyclotomicCoset_eq n x).symm⟩
private noncomputable local instance instFintypeInvSubsets {α : Type*} (f : α → α) (A : Finset α) :
    Fintype {U : Finset α // U ⊆ A ∧ ∀ x ∈ U, f x ∈ U} := by
  classical
  exact Fintype.ofInjective
    (fun U : {U : Finset α // U ⊆ A ∧ ∀ x ∈ U, f x ∈ U} ↦
      (⟨U.1, Finset.mem_powerset.mpr U.2.1⟩ : A.powerset))
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : A.powerset → Finset α) h))
private def invSplitEquiv {α : Type*} [DecidableEq α] (f : α → α)
    {A B : Finset α} (hdisj : Disjoint A B) (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ x ∈ B, f x ∈ B) :
    {U : Finset α // U ⊆ A ∪ B ∧ ∀ x ∈ U, f x ∈ U} ≃
      {V : Finset α // V ⊆ A ∧ ∀ x ∈ V, f x ∈ V} × {W : Finset α // W ⊆ B ∧ ∀ x ∈ W, f x ∈ W} where
  toFun U :=
    (⟨U.1 ∩ A, Finset.inter_subset_right, fun y hy ↦ Finset.mem_inter.mpr
        ⟨U.2.2 y (Finset.mem_inter.mp hy).1, hA y (Finset.mem_inter.mp hy).2⟩⟩,
     ⟨U.1 ∩ B, Finset.inter_subset_right, fun y hy ↦ Finset.mem_inter.mpr
        ⟨U.2.2 y (Finset.mem_inter.mp hy).1, hB y (Finset.mem_inter.mp hy).2⟩⟩)
  invFun p := ⟨p.1.1 ∪ p.2.1, Finset.union_subset_union p.1.2.1 p.2.2.1, fun y hy ↦
    (Finset.mem_union.mp hy).elim (fun h ↦ Finset.mem_union_left _ (p.1.2.2 y h))
      (fun h ↦ Finset.mem_union_right _ (p.2.2.2 y h))⟩
  left_inv U := Subtype.ext (by
    ext y; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hyU ↦
      (Finset.mem_union.mp (U.2.1 hyU)).imp (fun h ↦ ⟨hyU, h⟩) (fun h ↦ ⟨hyU, h⟩)⟩)
  right_inv p := Prod.ext
    (Subtype.ext (by
      ext y; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hyA⟩ ↦ h.elim id fun hyW ↦
          absurd hyA (Finset.disjoint_right.mp hdisj (p.2.2.1 hyW)),
        fun hyV ↦ ⟨Or.inl hyV, p.1.2.1 hyV⟩⟩))
    (Subtype.ext (by
      ext y; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hyB⟩ ↦ h.elim
          (fun hyV ↦ absurd hyB (Finset.disjoint_left.mp hdisj (p.1.2.1 hyV))) id,
        fun hyW ↦ ⟨Or.inr hyW, p.2.2.1 hyW⟩⟩))
private lemma card_inv_pair {α : Type*} [DecidableEq α] (f : α → α) (hinv : ∀ x, f (f x) = x)
    (x : α) :
    Fintype.card {V : Finset α // V ⊆ ({x, f x} : Finset α) ∧ ∀ y ∈ V, f y ∈ V} = 2 := by
  classical
  let φ : {V : Finset α // V ⊆ ({x, f x} : Finset α) ∧ ∀ y ∈ V, f y ∈ V} ≃ Bool :=
    { toFun := fun V ↦ decide (x ∈ V.1)
      invFun := fun b ↦ ⟨if b then {x, f x} else ∅, by split_ifs <;> simp, by
        split_ifs
        · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          rcases hy with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (hinv x)
        · simp⟩
      left_inv := fun V ↦ Subtype.ext (by
        dsimp only; split_ifs with hxV
        · have hx' : x ∈ V.1 := of_decide_eq_true hxV
          ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ V.2.1 hy⟩
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hx'
          · rw [Finset.mem_singleton.mp hy']; exact V.2.2 x hx'
        · have hx' : x ∉ V.1 := of_decide_eq_false (Bool.eq_false_iff.mpr hxV)
          ext y; simp only [Finset.notMem_empty]; refine ⟨False.elim, fun hy ↦ ?_⟩
          rcases Finset.mem_insert.mp (V.2.1 hy) with rfl | hy'
          · exact hx' hy
          · rw [Finset.mem_singleton.mp hy'] at hy
            have hfxV := V.2.2 (f x) hy; rw [hinv] at hfxV; exact hx' hfxV)
      right_inv := fun b ↦ by cases b <;> simp }
  rw [Fintype.card_congr φ, Fintype.card_bool]
private lemma invClosed_even_and_card {α : Type*} [DecidableEq α] (f : α → α)
    (hinv : ∀ x, f (f x) = x) (A : Finset α) (hclosed : ∀ x ∈ A, f x ∈ A) :
    Even (A.card - (A.filter fun x ↦ f x = x).card) ∧
      Fintype.card {U : Finset α // U ⊆ A ∧ ∀ x ∈ U, f x ∈ U} =
        2 ^ ((A.card + (A.filter fun x ↦ f x = x).card) / 2) := by
  classical
  have hmain : ∀ (m : ℕ) (B : Finset α), B.card = m → (∀ x ∈ B, f x ∈ B) →
      Even (B.card - (B.filter fun x ↦ f x = x).card) ∧
        Fintype.card {U : Finset α // U ⊆ B ∧ ∀ x ∈ U, f x ∈ U} =
          2 ^ ((B.card + (B.filter fun x ↦ f x = x).card) / 2) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro B hcard hcl
      rcases B.eq_empty_or_nonempty with rfl | ⟨x, hxB⟩
      · refine ⟨Even.zero, ?_⟩
        have : Unique {U : Finset α // U ⊆ ∅ ∧ ∀ x ∈ U, f x ∈ U} :=
          ⟨⟨⟨∅, Finset.empty_subset _, by simp⟩⟩,
            fun U ↦ Subtype.ext (Finset.subset_empty.mp U.2.1)⟩
        rw [@Fintype.card_unique _ this (instFintypeInvSubsets f ∅)]; simp
      · let O : Finset α := {x, f x}; let B' := B \ O
        have hO_sub : O ⊆ B :=
          Finset.insert_subset hxB (Finset.singleton_subset_iff.mpr (hcl x hxB))
        have hO_cl : ∀ y ∈ O, f y ∈ O := fun y hy ↦ by
          simp only [O, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          rcases hy with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (hinv x)
        have hB'_cl : ∀ y ∈ B', f y ∈ B' := fun y hy ↦ by
          rw [Finset.mem_sdiff] at hy ⊢
          exact ⟨hcl y hy.1, fun hfy ↦ hy.2 (hinv y ▸ hO_cl (f y) hfy)⟩
        have hB_eq : O ∪ B' = B := Finset.union_sdiff_of_subset hO_sub
        have hB_c : B.card = O.card + B'.card := by
          rw [← hB_eq, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
        have hB'_lt : B'.card < m := by
          have : 0 < O.card := Finset.card_pos.mpr ⟨x, Finset.mem_insert_self _ _⟩; omega
        obtain ⟨hev', hcd'⟩ := ih B'.card hB'_lt B' rfl hB'_cl
        have hcard_eq : Fintype.card {U : Finset α // U ⊆ B ∧ ∀ y ∈ U, f y ∈ U} =
            2 * Fintype.card {U : Finset α // U ⊆ B' ∧ ∀ y ∈ U, f y ∈ U} := by
          have heq : {U : Finset α // U ⊆ B ∧ ∀ y ∈ U, f y ∈ U} ≃
              {U : Finset α // U ⊆ O ∪ B' ∧ ∀ y ∈ U, f y ∈ U} :=
            Equiv.subtypeEquivRight fun U ↦ by rw [hB_eq]
          rw [Fintype.card_congr heq,
            Fintype.card_congr (invSplitEquiv f Finset.disjoint_sdiff hO_cl hB'_cl),
            Fintype.card_prod, card_inv_pair f hinv x]
        have hfix_c : (B.filter fun y ↦ f y = y).card =
            (O.filter fun y ↦ f y = y).card + (B'.filter fun y ↦ f y = y).card := by
          rw [← hB_eq, Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
        by_cases hfx : f x = x
        · have hOc : O.card = 1 := by simp [O, hfx]
          have hOfix : (O.filter fun y ↦ f y = y).card = 1 := by
            simp [O, hfx, Finset.filter_singleton]
          refine ⟨(show B.card - (B.filter fun y ↦ f y = y).card =
            B'.card - (B'.filter fun y ↦ f y = y).card by omega) ▸ hev', ?_⟩
          rw [hcard_eq, hcd', hB_c, hfix_c, hOc, hOfix,
            show (1 + B'.card + (1 + (B'.filter fun y ↦ f y = y).card)) / 2 =
              (B'.card + (B'.filter fun y ↦ f y = y).card) / 2 + 1 by omega, pow_succ']
        · have hOc : O.card = 2 := Finset.card_pair (Ne.symm hfx)
          have hOfix : (O.filter fun y ↦ f y = y).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro y hy; simp only [O, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hfx
            · exact fun h ↦ hfx (by simpa [hinv] using congrArg f h)
          have hle_fix : (B'.filter fun y ↦ f y = y).card ≤ B'.card := Finset.card_filter_le B' _
          refine ⟨(show B.card - (B.filter fun y ↦ f y = y).card =
            B'.card - (B'.filter fun y ↦ f y = y).card + 2 by omega) ▸ hev'.add ⟨1, rfl⟩, ?_⟩
          rw [hcard_eq, hcd', hB_c, hfix_c, hOc, hOfix,
            show (2 + B'.card + (0 + (B'.filter fun y ↦ f y = y).card)) / 2 =
              (B'.card + (B'.filter fun y ↦ f y = y).card) / 2 + 1 by omega, pow_succ']
  exact hmain A.card A rfl hclosed

/-- For `Odd n`, the difference `numCyclotomicCosets n - (selfNegCosetSet n).card` is even. -/
theorem two_dvd_numCyclotomicCosets_sub_card_selfNegCosetSet {n : ℕ} [NeZero n] (_hn : Odd n) :
    2 ∣ numCyclotomicCosets n - (selfNegCosetSet n).card :=
  even_iff_two_dvd.mp (invClosed_even_and_card (negCoset (n := n)) negCoset_involutive
    (cyclotomicCosetSet n) (fun _ hC ↦ negCoset_mem_cyclotomicCosetSet hC)).1

end CountingBridge

/-- Finite type structure on nonzero binary LCD cyclic group codes. -/
noncomputable local instance instFintypeBinaryCyclicCode (n : ℕ) [NeZero n] :
    Fintype {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))) //
      IsLCDGroupCode C ∧ C ≠ ⊥} := by
  classical
  have hfin_alg : Finite (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))) :=
    Finite.of_injective (fun a (g : Multiplicative (ZMod n)) ↦ a.coeff g)
      (fun a b h ↦ by ext g; exact congr_fun h g)
  have hfin_set := @Set.instFinite _ hfin_alg
  exact @Fintype.ofFinite _ (@Finite.of_injective _ _ hfin_set
    (fun C : {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))) //
      IsLCDGroupCode C ∧ C ≠ ⊥} ↦
      (C.1 : Set (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n)))))
    (fun _ _ h ↦ Subtype.ext (SetLike.coe_injective h)))

section CountingCodes

private lemma coset_subset_toAdd_support_of_mem {n : ℕ} [NeZero n] (hn : Odd n)
    {e : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))} (hidem : IsIdempotentElem e)
    {g : Multiplicative (ZMod n)} (hg : g ∈ e.coeff.support) :
    cyclotomicCoset n (Multiplicative.toAdd g) ⊆ e.coeff.support.image Multiplicative.toAdd := by
  intro z hz
  have hsub := cyclotomicCoset_subset_support_of_nonempty_inter hn hidem
    (Multiplicative.toAdd g) ⟨g, Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨Multiplicative.toAdd g, mem_cyclotomicCoset_self n _, ofAdd_toAdd g⟩,
        hg⟩⟩
  exact Finset.mem_image.mpr
    ⟨Multiplicative.ofAdd z, hsub (Finset.mem_image_of_mem _ hz), toAdd_ofAdd z⟩

/-- General counting formula for nonzero binary LCD cyclic group codes of odd length `n`:
there are `2 ^ ((t + t₁) / 2) - 1` such codes. -/
theorem card_nonzero_isLCDGroupCode_eq_two_pow_sub_one {n : ℕ} [NeZero n] (hn : Odd n) :
    Fintype.card
        {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))) //
          IsLCDGroupCode C ∧ C ≠ ⊥} =
      2 ^ ((numCyclotomicCosets n + (selfNegCosetSet n).card) / 2) - 1 := by
  classical
  let NonemptyInvU :=
    {U : Finset (Finset (ZMod n)) //
      (U ⊆ cyclotomicCosetSet n ∧ ∀ C ∈ U, negCoset C ∈ U) ∧ U.Nonempty}
  let NonzeroLCD :=
    {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))) //
      IsLCDGroupCode C ∧ C ≠ ⊥}
  let mkElem (U : Finset (Finset (ZMod n))) : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n)) :=
    indicator ((U.biUnion id).image Multiplicative.ofAdd)
  have hmk_idem : ∀ U : Finset (Finset (ZMod n)),
      U ⊆ cyclotomicCosetSet n → IsIdempotentElem (mkElem U) := by
    intro U hU; change mkElem U * mkElem U = mkElem U
    dsimp only [mkElem]; rw [indicator_sq, indicator_eq_sum]
    have hsq_mem : ∀ g ∈ (U.biUnion id).image Multiplicative.ofAdd,
        g ^ 2 ∈ (U.biUnion id).image Multiplicative.ofAdd := by
      intro g hg; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨C, hCU, hzC⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hU hCU); rw [sq, ← ofAdd_add, ← mul_two]
      exact Finset.mem_image.mpr ⟨z * 2, Finset.mem_biUnion.mpr
        ⟨cyclotomicCoset n x, hCU, mul_two_mem_cyclotomicCoset hn hzC⟩, rfl⟩
    have hsq_inj : Function.Injective (fun g : Multiplicative (ZMod n) ↦ g ^ 2) := fun g₁ g₂ h12 ↦
      Multiplicative.toAdd.injective ((isUnit_two_zmod hn).mul_right_cancel
        (by simpa [sq, mul_two] using congrArg Multiplicative.toAdd h12))
    have himg : ((U.biUnion id).image Multiplicative.ofAdd).image (· ^ 2) =
        (U.biUnion id).image Multiplicative.ofAdd :=
      Finset.eq_of_subset_of_card_le (fun y hy ↦ by
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy; exact hsq_mem g hg)
        (Finset.card_image_of_injective _ hsq_inj).ge
    conv_rhs => rw [← himg]
    rw [Finset.sum_image (fun g₁ _ g₂ _ h12 ↦ hsq_inj h12)]
  have hmk_adj : ∀ U : Finset (Finset (ZMod n)),
      (∀ C ∈ U, negCoset C ∈ U) → IsSelfAdjoint (mkElem U) := by
    intro U hU; dsimp only [mkElem]; rw [isSelfAdjoint_indicator_iff]; intro g hg
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hg; obtain ⟨C, hCU, hzC⟩ := Finset.mem_biUnion.mp hz
    rw [← ofAdd_neg]; exact Finset.mem_image.mpr
      ⟨-z, Finset.mem_biUnion.mpr ⟨negCoset C, hU C hCU, Finset.mem_image_of_mem _ hzC⟩, rfl⟩
  let Φ : NonemptyInvU ≃ NonzeroLCD :=
    { toFun := fun U ↦ ⟨rightIdealGen (mkElem U.1),
        isLCDGroupCode_rightIdealGen_of_isIdempotent_isSelfAdjoint
          (hmk_idem U.1 U.2.1.1) (hmk_adj U.1 U.2.1.2), by
        obtain ⟨C, hCU⟩ := U.2.2; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (U.2.1.1 hCU)
        have hmem : Multiplicative.ofAdd x ∈ (U.1.biUnion id).image Multiplicative.ofAdd :=
          Finset.mem_image.mpr ⟨x, Finset.mem_biUnion.mpr
            ⟨cyclotomicCoset n x, hCU, mem_cyclotomicCoset_self n x⟩, rfl⟩
        intro hbot
        have he0 : mkElem U.1 = 0 := by
          rw [← Submodule.mem_bot (R := ZMod 2), ← hbot]; exact self_mem_rightIdealGen _
        have hcoeff := congr_arg (fun a ↦ a.coeff (Multiplicative.ofAdd x)) he0
        simp only [mkElem, coeff_indicator, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
          MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
        exact one_ne_zero hcoeff⟩
      invFun := fun C ↦
        let e :=
          Classical.choose ((isLCDGroupCode_iff_exists_selfAdjoint_idempotent C.2.1.1).mp C.2.1)
        let U :=
          (cyclotomicCosetSet n).filter fun K ↦ K ⊆ e.coeff.support.image Multiplicative.toAdd
        have he_spec : IsIdempotentElem e ∧ IsSelfAdjoint e ∧ C.1 = rightIdealGen e :=
          Classical.choose_spec
            ((isLCDGroupCode_iff_exists_selfAdjoint_idempotent C.2.1.1).mp C.2.1)
        have hU_closed : ∀ K ∈ U, negCoset K ∈ U := by
          intro K hKU; simp only [U, Finset.mem_filter] at hKU ⊢
          refine ⟨negCoset_mem_cyclotomicCosetSet hKU.1, fun z hz ↦ ?_⟩
          obtain ⟨y, hyK, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨g, hgsupp, rfl⟩ := Finset.mem_image.mp (hKU.2 hyK)
          have hginv := (isSelfAdjoint_indicator_iff e.coeff.support).mp
            (by rw [indicator_support_coeff]; exact he_spec.2.1) g hgsupp
          exact Finset.mem_image.mpr ⟨g⁻¹, hginv, toAdd_inv g⟩
        have hU_ne : U.Nonempty := by
          have he_ne : e ≠ 0 := fun he0 ↦ C.2.2 (by rw [he_spec.2.2, he0]; ext x; simp [eq_comm])
          have hcoeff_ne : e.coeff ≠ 0 := fun hc ↦
            he_ne (by ext g; exact congr_fun (congrArg DFunLike.coe hc) g)
          obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.mpr hcoeff_ne
          exact ⟨cyclotomicCoset n (Multiplicative.toAdd g), Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
              coset_subset_toAdd_support_of_mem hn he_spec.1 hg⟩⟩
        ⟨U, ⟨Finset.filter_subset _ _, hU_closed⟩, hU_ne⟩
      left_inv := fun U ↦ Subtype.ext (by
        have hLCD := isLCDGroupCode_rightIdealGen_of_isIdempotent_isSelfAdjoint
          (hmk_idem U.1 U.2.1.1) (hmk_adj U.1 U.2.1.2)
        have hspec := Classical.choose_spec
          ((isLCDGroupCode_iff_exists_selfAdjoint_idempotent hLCD.1).mp hLCD)
        have hchoose_eq :
            Classical.choose ((isLCDGroupCode_iff_exists_selfAdjoint_idempotent hLCD.1).mp hLCD) =
              mkElem U.1 :=
          (rightIdealGen_eq_iff_of_isIdempotent_isSelfAdjoint hspec.1 hspec.2.1
            (hmk_idem U.1 U.2.1.1) (hmk_adj U.1 U.2.1.2)).mp hspec.2.2.symm
        ext K; simp only [Finset.mem_filter]
        refine ⟨?_, fun hKU ↦ ⟨U.2.1.1 hKU, fun z hz ↦ ?_⟩⟩
        · rintro ⟨hK_set, hK_sub⟩; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hK_set
          have hx_mem :
              x ∈ ((U.1.biUnion id).image Multiplicative.ofAdd).image Multiplicative.toAdd := by
            have h1 := hK_sub (mem_cyclotomicCoset_self n x)
            rwa [hchoose_eq, show (mkElem U.1).coeff.support =
              (U.1.biUnion id).image Multiplicative.ofAdd from support_coeff_indicator _] at h1
          obtain ⟨g, hg, hxg⟩ := Finset.mem_image.mp hx_mem
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hg; rw [toAdd_ofAdd] at hxg; subst hxg
          obtain ⟨C, hCU, hzC⟩ := Finset.mem_biUnion.mp hz
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (U.2.1.1 hCU)
          rwa [cyclotomicCoset_eq_of_mem hn hzC]
        · rw [hchoose_eq, show (mkElem U.1).coeff.support =
            (U.1.biUnion id).image Multiplicative.ofAdd from support_coeff_indicator _]
          exact Finset.mem_image.mpr ⟨Multiplicative.ofAdd z,
            Finset.mem_image.mpr ⟨z, Finset.mem_biUnion.mpr ⟨K, hKU, hz⟩, rfl⟩, toAdd_ofAdd z⟩)
      right_inv := fun C ↦ Subtype.ext (by
        have hspec := Classical.choose_spec
          ((isLCDGroupCode_iff_exists_selfAdjoint_idempotent C.2.1.1).mp C.2.1)
        let e :=
          Classical.choose ((isLCDGroupCode_iff_exists_selfAdjoint_idempotent C.2.1.1).mp C.2.1)
        have hsupp_eq :
            (((cyclotomicCosetSet n).filter fun K ↦
                K ⊆ e.coeff.support.image Multiplicative.toAdd).biUnion id).image
              Multiplicative.ofAdd = e.coeff.support := by
          ext g; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter, id_eq]
          refine ⟨?_, fun hg ↦ ⟨Multiplicative.toAdd g, ⟨cyclotomicCoset n (Multiplicative.toAdd g),
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
              coset_subset_toAdd_support_of_mem hn hspec.1 hg⟩,
            mem_cyclotomicCoset_self n _⟩, ofAdd_toAdd g⟩⟩
          rintro ⟨z, ⟨K, ⟨_, hK_sub⟩, hzK⟩, rfl⟩
          obtain ⟨g', hg', hzg'⟩ := Finset.mem_image.mp (hK_sub hzK); rwa [← hzg', ofAdd_toAdd]
        change rightIdealGen (mkElem _) = C.1
        dsimp only [mkElem]; rw [hsupp_eq, indicator_support_coeff, ← hspec.2.2]) }
  rw [← Fintype.card_congr Φ]
  let AllInvU :=
    {U : Finset (Finset (ZMod n)) // U ⊆ cyclotomicCosetSet n ∧ ∀ C ∈ U, negCoset C ∈ U}
  let ψ : AllInvU ≃ Option NonemptyInvU :=
    { toFun := fun U ↦ if hne : U.1.Nonempty then some ⟨U.1, U.2, hne⟩ else none
      invFun := fun o ↦ match o with
        | none => ⟨∅, Finset.empty_subset _, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
        | some U => ⟨U.1, U.2.1⟩
      left_inv := fun U ↦ by
        dsimp only; split_ifs with hne; · rfl
        · exact Subtype.ext (Finset.not_nonempty_iff_eq_empty.mp hne).symm
      right_inv := fun o ↦ by cases o with | none => rfl | some U => simp [U.2.2] }
  have hcard_all := (invClosed_even_and_card (negCoset (n := n)) negCoset_involutive
    (cyclotomicCosetSet n) (fun _ hC ↦ negCoset_mem_cyclotomicCosetSet hC)).2
  rw [@Fintype.card_congr _ (Option NonemptyInvU) (instFintypeInvSubsets _ _) _ ψ,
    Fintype.card_option] at hcard_all
  change Fintype.card NonemptyInvU + 1 =
    2 ^ ((numCyclotomicCosets n + (selfNegCosetSet n).card) / 2) at hcard_all
  omega

end CountingCodes

/-! ### Specializations, prime-power lifting, and exact odd-order enumeration -/

section EnumerationTheorems

/-- If `Odd n` and `n ∣ 2 ^ j + 1` for some `j : ℕ`, there are `2 ^ (numCyclotomicCosets n) - 1`
nonzero binary LCD cyclic group codes of length `n`. -/
theorem card_nonzero_isLCDGroupCode_of_dvd_two_pow_add_one {n : ℕ} [NeZero n] (hn : Odd n)
    (hdvd : ∃ j : ℕ, n ∣ 2 ^ j + 1) :
    Fintype.card
        {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))) //
          IsLCDGroupCode C ∧ C ≠ ⊥} =
      2 ^ (numCyclotomicCosets n) - 1 := by
  have hself : selfNegCosetSet n = cyclotomicCosetSet n := by
    ext C; simp only [selfNegCosetSet, Finset.mem_filter, and_iff_left_iff_imp]
    intro hC; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
    rw [cyclotomicCoset_neg_eq_self_iff hn]; obtain ⟨j, hj⟩ := hdvd
    exact ⟨j, dvd_mul_of_dvd_right hj _⟩
  rw [card_nonzero_isLCDGroupCode_eq_two_pow_sub_one hn, hself]
  change 2 ^ ((numCyclotomicCosets n + numCyclotomicCosets n) / 2) - 1 = _
  rw [← two_mul, Nat.mul_div_cancel_left _ (by omega)]

private lemma not_dvd_two_pow_add_one_of_pow_mod_eq_one {n : ℕ} (k : ℕ) (hk : 0 < k)
    (hpow1 : (2 ^ k) % n = 1) (hcheck : ∀ r ∈ Finset.range k, (2 ^ r + 1) % n ≠ 0) :
    ∀ m : ℕ, ¬ n ∣ 2 ^ m + 1 := by
  intro m hm; have hmod0 : (2 ^ m + 1) % n = 0 := Nat.mod_eq_zero_of_dvd hm
  have hpow : 2 ^ m % n = 2 ^ (m % k) % n := by
    conv_lhs => rw [← Nat.div_add_mod m k, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, hpow1, one_pow, ← Nat.mul_mod, one_mul]
  rw [Nat.add_mod, hpow, ← Nat.add_mod] at hmod0
  exact hcheck (m % k) (Finset.mem_range.mpr (Nat.mod_lt m hk)) hmod0

/-- `7` never divides `2 ^ m + 1` for any `m : ℕ`. -/
theorem seven_not_dvd_two_pow_add_one : ∀ m : ℕ, ¬ 7 ∣ 2 ^ m + 1 :=
  not_dvd_two_pow_add_one_of_pow_mod_eq_one 3 (by decide) (by decide) (by decide)

/-- There exists a prime `p` such that `p ∤ 2 ^ m + 1` for all `m : ℕ`. -/
theorem exists_prime_not_dvd_two_pow_add_one : ∃ p : ℕ, p.Prime ∧ ∀ m : ℕ, ¬ p ∣ 2 ^ m + 1 :=
  ⟨7, Nat.prime_seven, seven_not_dvd_two_pow_add_one⟩

private lemma prime_pow_dvd_two_pow_add_one_of_prime_dvd {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∀ k ≥ 1, (∃ m : ℕ, p ∣ 2 ^ m + 1) → ∃ m : ℕ, p ^ k ∣ 2 ^ m + 1 := by
  intro k; induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hbase; rcases eq_or_ne k 0 with rfl | hk0
    · simpa using hbase
    · obtain ⟨M, hM⟩ := ih (by omega) hbase; refine ⟨M * p, ?_⟩
      have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      rw [← ZMod.natCast_eq_zero_iff]; push_cast
      let y : ZMod (p ^ (k + 1)) := (2 : ZMod (p ^ (k + 1))) ^ M + 1
      have hy_dvd : (p ^ k : ℕ) ∣ y.val := by
        rw [show y = ((2 ^ M + 1 : ℕ) : ZMod (p ^ (k + 1))) by simp [y], ZMod.val_natCast]
        exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p (Nat.le_succ k))).mpr hM
      obtain ⟨z, hz⟩ := hy_dvd
      have hy_eq : y = (p : ZMod (p ^ (k + 1))) ^ k * (z : ZMod (p ^ (k + 1))) := by
        have h := congrArg (Nat.cast : ℕ → ZMod (p ^ (k + 1))) hz
        rw [ZMod.natCast_zmod_val] at h; push_cast at h; exact h
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hp.two_le
      have hp_eq : p = (m + 1) + 1 := by omega
      rw [pow_mul, show (2 : ZMod (p ^ (k + 1))) ^ M = y - 1 by simp [y], sub_eq_add_neg, add_pow,
        show Finset.range (p + 1) = Finset.range (((m + 1) + 1) + 1) by rw [hp_eq],
        Finset.sum_range_succ', Finset.sum_range_succ']
      have hterm0 :
          y ^ 0 * (-1 : ZMod (p ^ (k + 1))) ^ (p - 0) * (p.choose 0 : ZMod (p ^ (k + 1))) = -1 := by
        simp [hodd.neg_one_pow]
      have hterm1 :
          y ^ (0 + 1) * (-1 : ZMod (p ^ (k + 1))) ^ (p - (0 + 1)) *
            (p.choose (0 + 1) : ZMod (p ^ (k + 1))) = 0 := by
        rw [pow_one, hy_eq, Nat.choose_one_right]
        have hp_pow :
            (p : ZMod (p ^ (k + 1))) ^ k * (z : ZMod (p ^ (k + 1))) *
              (-1 : ZMod (p ^ (k + 1))) ^ (p - 1) * (p : ZMod (p ^ (k + 1))) =
              ((p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 1))) *
                ((z : ZMod (p ^ (k + 1))) * (-1 : ZMod (p ^ (k + 1))) ^ (p - 1)) := by
          rw [Nat.cast_pow, pow_succ]; ring
        rw [hp_pow, ZMod.natCast_self, zero_mul]
      have hrest :
          ∑ j ∈ Finset.range (m + 1),
            y ^ (j + 2) * (-1 : ZMod (p ^ (k + 1))) ^ (p - (j + 2)) *
              (p.choose (j + 2) : ZMod (p ^ (k + 1))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hy_eq, mul_pow, ← pow_mul]
        have hle : k + 1 ≤ k * (j + 2) := by
          calc k + 1 ≤ k + k := Nat.add_le_add_left (by omega) k
            _ = k * 2 := by ring
            _ ≤ k * (j + 2) := Nat.mul_le_mul_left k (by omega)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        have hp0 : (p : ZMod (p ^ (k + 1))) ^ (k + 1) = 0 := by
          rw [← Nat.cast_pow, ZMod.natCast_self]
        rw [hd, pow_add (p : ZMod (p ^ (k + 1))), hp0]; ring
      rw [hrest, hterm1, hterm0, zero_add, zero_add, neg_add_cancel]
private lemma eq_zero_of_div_gcd_eq_one {n : ℕ} [NeZero n] {x : ZMod n}
    (h1 : n / Nat.gcd n x.val = 1) : x = 0 := by
  have hd_eq : Nat.gcd n x.val = n := by
    have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_left n x.val); rwa [h1, mul_one] at hmul
  have hnx : n ∣ x.val := by convert Nat.gcd_dvd_right n x.val; exact hd_eq.symm
  rw [← ZMod.natCast_zmod_val x, (ZMod.natCast_eq_zero_iff x.val n).mpr hnx]

/-- If `n = p ^ s` for an odd prime `p` and `n ∤ 2 ^ m + 1` for all `m : ℕ`, there are
`2 ^ ((numCyclotomicCosets n + 1) / 2) - 1` nonzero binary LCD cyclic group codes of length `n`. -/
theorem card_nonzero_isLCDGroupCode_prime_pow {p s n : ℕ} [NeZero n] (hp : p.Prime)
    (hodd_p : Odd p) (hn_eq : n = p ^ s) (hndvd : ∀ m : ℕ, ¬ n ∣ 2 ^ m + 1) :
    Fintype.card
        {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))) //
          IsLCDGroupCode C ∧ C ≠ ⊥} =
      2 ^ ((numCyclotomicCosets n + 1) / 2) - 1 := by
  have hs_pos : 1 ≤ s := by
    by_contra hs0; exact hndvd 0 (by rw [hn_eq, show s = 0 by omega, pow_zero]; exact one_dvd _)
  have hn_odd : Odd n := hn_eq ▸ hodd_p.pow
  have hp_ndvd : ∀ m : ℕ, ¬ p ∣ 2 ^ m + 1 := fun m hpm ↦ by
    obtain ⟨M, hM⟩ := prime_pow_dvd_two_pow_add_one_of_prime_dvd hp hodd_p s hs_pos ⟨m, hpm⟩
    exact hndvd M (hn_eq ▸ hM)
  have hself : selfNegCosetSet n = {cyclotomicCoset n 0} := by
    ext C; simp only [selfNegCosetSet, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (cyclotomicCoset_neg_eq_self_iff hn_odd 0).mpr ⟨0, by simp⟩⟩⟩
    rintro ⟨hC, hneg⟩; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨m, hm⟩ := (cyclotomicCoset_neg_eq_self_iff_div_gcd hn_odd x).mp hneg
    have hdvd_ps : n / Nat.gcd n x.val ∣ p ^ s := by
      rw [← hn_eq]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n x.val)
    obtain ⟨r, _, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_ps
    rcases eq_or_ne r 0 with hr_zero | hr0
    · rw [hr_zero, pow_zero] at hr_eq; rw [eq_zero_of_div_gcd_eq_one hr_eq]
    · exact absurd (dvd_trans (dvd_pow_self p hr0) (hr_eq ▸ hm)) (hp_ndvd m)
  rw [card_nonzero_isLCDGroupCode_eq_two_pow_sub_one hn_odd, hself, Finset.card_singleton]

private lemma div_gcd_pq_eq {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hn_eq : n = p * q) :
    n / Nat.gcd n ((q : ZMod n)).val = p ∧ n / Nat.gcd n ((p : ZMod n)).val = q := by
  have hp_gt1 : 1 < p := hp.one_lt; have hq_gt1 : 1 < q := hq.one_lt
  have hq_val : ((q : ZMod n)).val = q := ZMod.val_natCast_of_lt (by rw [hn_eq]; nlinarith)
  have hp_val : ((p : ZMod n)).val = p := ZMod.val_natCast_of_lt (by rw [hn_eq]; nlinarith)
  exact ⟨by
      rw [hq_val, hn_eq, Nat.gcd_eq_right (dvd_mul_left q p), Nat.mul_div_cancel _ (by omega)],
    by
      rw [hp_val, hn_eq, Nat.gcd_eq_right (dvd_mul_right p q),
        Nat.mul_div_cancel_left _ (by omega)]⟩

/-- When `n = p * q` for odd primes `p` and `q`, `n ∤ 2 ^ l + 1` for all `l`, `q ∤ 2 ^ l + 1`
for all `l`, and `p ∣ 2 ^ m + 1` for some `m`, `cyclotomicCoset n (q : ZMod n)` is closed under
negation while `cyclotomicCoset n (p : ZMod n)` is not. -/
theorem cyclotomicCoset_neg_closed_pq {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hodd_p : Odd p) (hodd_q : Odd q) (hn_eq : n = p * q)
    (_hndvd_n : ∀ l : ℕ, ¬ n ∣ 2 ^ l + 1) (hndvd_q : ∀ l : ℕ, ¬ q ∣ 2 ^ l + 1)
    (hdvd_p : ∃ m : ℕ, p ∣ 2 ^ m + 1) :
    (cyclotomicCoset n (q : ZMod n)).image (- ·) = cyclotomicCoset n (q : ZMod n) ∧
      (cyclotomicCoset n (p : ZMod n)).image (- ·) ≠ cyclotomicCoset n (p : ZMod n) := by
  have hn_odd : Odd n := hn_eq ▸ hodd_p.mul hodd_q
  obtain ⟨hdiv_q, hdiv_p⟩ := div_gcd_pq_eq hp hq hn_eq
  refine ⟨by rw [cyclotomicCoset_neg_eq_self_iff_div_gcd hn_odd, hdiv_q]; exact hdvd_p, ?_⟩
  rw [ne_eq, cyclotomicCoset_neg_eq_self_iff_div_gcd hn_odd, hdiv_p]
  rintro ⟨l, hl⟩; exact hndvd_q l hl

/-- When `n = p * q` for odd primes `p` and `q`, `n ∤ 2 ^ l + 1` for all `l`, and neither `p`
nor `q` divides `2 ^ l + 1` for any `l`, neither `cyclotomicCoset n (p : ZMod n)` nor
`cyclotomicCoset n (q : ZMod n)` is closed under negation. -/
theorem cyclotomicCoset_not_neg_closed_pq {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hodd_p : Odd p) (hodd_q : Odd q) (hn_eq : n = p * q)
    (_hndvd_n : ∀ l : ℕ, ¬ n ∣ 2 ^ l + 1)
    (hndvd_p : ∀ l : ℕ, ¬ p ∣ 2 ^ l + 1) (hndvd_q : ∀ l : ℕ, ¬ q ∣ 2 ^ l + 1) :
    (cyclotomicCoset n (p : ZMod n)).image (- ·) ≠ cyclotomicCoset n (p : ZMod n) ∧
      (cyclotomicCoset n (q : ZMod n)).image (- ·) ≠ cyclotomicCoset n (q : ZMod n) := by
  have hn_odd : Odd n := hn_eq ▸ hodd_p.mul hodd_q
  obtain ⟨hdiv_q, hdiv_p⟩ := div_gcd_pq_eq hp hq hn_eq
  refine ⟨?_, ?_⟩
  · rw [ne_eq, cyclotomicCoset_neg_eq_self_iff_div_gcd hn_odd, hdiv_p]
    rintro ⟨l, hl⟩; exact hndvd_q l hl
  · rw [ne_eq, cyclotomicCoset_neg_eq_self_iff_div_gcd hn_odd, hdiv_q]
    rintro ⟨l, hl⟩; exact hndvd_p l hl

private lemma dvd_prime_mul_cases {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : d ∣ p * q) :
    d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime hp).mp ha with rfl | hpa <;> rcases (Nat.dvd_prime hq).mp hb with rfl | hqb
  · exact Or.inl rfl
  · rw [hqb]; exact Or.inr (Or.inr (Or.inl (one_mul q)))
  · rw [hpa]; exact Or.inr (Or.inl (mul_one p))
  · rw [hpa, hqb]; exact Or.inr (Or.inr (Or.inr rfl))

/-- When `n = p * q` for odd primes `p` and `q` with `n ∤ 2 ^ l + 1`, `p ∤ 2 ^ l + 1`, and
`q ∤ 2 ^ l + 1` for all `l : ℕ`, the number of nonzero binary LCD cyclic group codes of length
`n` is `2 ^ ((numCyclotomicCosets n + 1) / 2) - 1`. -/
theorem card_nonzero_isLCDGroupCode_pq_none_dvd {p q n : ℕ} [NeZero n] (hp : p.Prime)
    (hq : q.Prime) (hodd_p : Odd p) (hodd_q : Odd q) (hn_eq : n = p * q)
    (hndvd_n : ∀ l : ℕ, ¬ n ∣ 2 ^ l + 1)
    (hndvd_p : ∀ l : ℕ, ¬ p ∣ 2 ^ l + 1) (hndvd_q : ∀ l : ℕ, ¬ q ∣ 2 ^ l + 1) :
    Fintype.card
        {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))) //
          IsLCDGroupCode C ∧ C ≠ ⊥} =
      2 ^ ((numCyclotomicCosets n + 1) / 2) - 1 := by
  have hn_odd : Odd n := hn_eq ▸ hodd_p.mul hodd_q
  have hself : selfNegCosetSet n = {cyclotomicCoset n 0} := by
    ext C; simp only [selfNegCosetSet, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (cyclotomicCoset_neg_eq_self_iff hn_odd 0).mpr ⟨0, by simp⟩⟩⟩
    rintro ⟨hC, hneg⟩; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨m, hm⟩ := (cyclotomicCoset_neg_eq_self_iff_div_gcd hn_odd x).mp hneg
    have hdvd_pq : n / Nat.gcd n x.val ∣ p * q := by
      rw [← hn_eq]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n x.val)
    rcases dvd_prime_mul_cases hp hq hdvd_pq with h1 | hp' | hq' | hpq'
    · rw [eq_zero_of_div_gcd_eq_one h1]
    · exact absurd (hp' ▸ hm) (hndvd_p m)
    · exact absurd (hq' ▸ hm) (hndvd_q m)
    · exact absurd (hn_eq ▸ hpq' ▸ hm) (hndvd_n m)
  rw [card_nonzero_isLCDGroupCode_eq_two_pow_sub_one hn_odd, hself, Finset.card_singleton]

/-- The paper's candidate divisor set `U` for odd `n`: divisors `d₁` of `n` such that
`d₁ ∤ 2 ^ l + 1` for all `l` while `(n / d₁) ∣ 2 ^ m + 1` for some `m`. -/
noncomputable def paperU (n : ℕ) : Finset ℕ := by
  classical
  exact (Nat.divisors n).filter fun d₁ ↦
    (∀ l : ℕ, ¬ d₁ ∣ 2 ^ l + 1) ∧ (∃ m : ℕ, (n / d₁) ∣ 2 ^ m + 1)

private lemma mem_paperU_iff {n d₁ : ℕ} :
    d₁ ∈ paperU n ↔ d₁ ∈ Nat.divisors n ∧
      (∀ l : ℕ, ¬ d₁ ∣ 2 ^ l + 1) ∧ (∃ m : ℕ, (n / d₁) ∣ 2 ^ m + 1) := by
  classical
  dsimp only [paperU]; exact Finset.mem_filter

/-- The repaired divisor set `U_sharp` for odd `n`: divisors `d` of `n` such that
`(n / d) ∣ 2 ^ m + 1` for some `m : ℕ`. -/
noncomputable def sharpU (n : ℕ) : Finset ℕ := by
  classical
  exact (Nat.divisors n).filter fun d ↦ ∃ m : ℕ, (n / d) ∣ 2 ^ m + 1

private lemma mem_sharpU_iff {n d : ℕ} :
    d ∈ sharpU n ↔ d ∈ Nat.divisors n ∧ ∃ m : ℕ, (n / d) ∣ 2 ^ m + 1 := by
  classical
  dsimp only [sharpU]; exact Finset.mem_filter

/-- The exact number of self-negate `2`-cyclotomic cosets modulo odd `n`, obtained by summing
`φ(n / d) / orderOf (2 : ZMod (n / d))` over `d ∈ sharpU n`. -/
noncomputable def sharpSelfNegCosetCount (n : ℕ) : ℕ :=
  ∑ d ∈ sharpU n, Nat.totient (n / d) / orderOf (2 : ZMod (n / d))

private def cosetGcd (n : ℕ) (C : Finset (ZMod n)) : ℕ := C.sup fun x ↦ Nat.gcd n x.val
private lemma gcd_val_eq_of_mem_cyclotomicCoset {n : ℕ} [NeZero n] (hn : Odd n) {x y : ZMod n}
    (hy : y ∈ cyclotomicCoset n x) : Nat.gcd n y.val = Nat.gcd n x.val := by
  obtain ⟨j, rfl⟩ := (mem_cyclotomicCoset_iff hn x y).mp hy
  have hcop : Nat.Coprime n (2 ^ j) := (Nat.coprime_two_right.mpr hn).pow_right j
  have hcast : x * (2 : ZMod n) ^ j = ((x.val * 2 ^ j : ℕ) : ZMod n) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast, Nat.gcd_comm n _, ← Nat.gcd_rec n (x.val * 2 ^ j),
    Nat.gcd_comm n _, hcop.symm.gcd_mul_right_cancel, Nat.gcd_comm]
private lemma cosetGcd_cyclotomicCoset {n : ℕ} [NeZero n] (hn : Odd n) (x : ZMod n) :
    cosetGcd n (cyclotomicCoset n x) = Nat.gcd n x.val :=
  le_antisymm (Finset.sup_le fun _ hy ↦ (gcd_val_eq_of_mem_cyclotomicCoset hn hy).le)
    (Finset.le_sup (f := fun y : ZMod n ↦ Nat.gcd n y.val) (mem_cyclotomicCoset_self n x))
private lemma cyclotomicCoset_pow_inj_of_le {n d q : ℕ} [NeZero n] (hq_odd : Odd q)
    (hd_pos : 0 < d) (hdn : d * q = n) {x : ZMod n} (hdx : d * (x.val / d) = x.val)
    (hcop : Nat.Coprime q (x.val / d)) (u₂ : (ZMod q)ˣ) (hu₂_val : (u₂ : ZMod q) = (2 : ZMod q))
    {j₁ j₂ : ℕ} (hj₂ : j₂ < orderOf u₂) (hle : j₁ ≤ j₂)
    (h12 : x * (2 : ZMod n) ^ j₁ = x * (2 : ZMod n) ^ j₂) : j₁ = j₂ := by
  have hdvd_n : n ∣ x.val * 2 ^ j₁ * (2 ^ (j₂ - j₁) - 1) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub Nat.one_le_two_pow, ZMod.natCast_zmod_val]
    push_cast; rw [mul_sub, mul_one, mul_assoc, ← pow_add, Nat.add_sub_of_le hle, h12, sub_self]
  conv_lhs at hdvd_n => rw [← hdn]
  rw [← hdx, mul_assoc, mul_assoc, ← mul_assoc (x.val / d)] at hdvd_n
  have hdvd_q2 : q ∣ 2 ^ (j₂ - j₁) - 1 :=
    (hcop.mul_right ((Nat.coprime_two_right.mpr hq_odd).pow_right j₁)).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left hd_pos).mp hdvd_n)
  have hu_pow : u₂ ^ (j₂ - j₁) = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, hu₂_val, Units.val_one, ← sub_eq_zero]
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow] at hdvd_q2
    push_cast at hdvd_q2; exact hdvd_q2
  obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one hu_pow
  rcases eq_or_ne c 0 with rfl | hc0
  · omega
  · have : orderOf u₂ ≤ j₂ - j₁ := by rw [hc]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
private lemma card_cyclotomicCoset_eq_orderOf {n : ℕ} [NeZero n] (hn : Odd n) (x : ZMod n) :
    (cyclotomicCoset n x).card = orderOf (2 : ZMod (n / Nat.gcd n x.val)) := by
  let d := Nat.gcd n x.val; let q := n / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (NeZero.pos n)
  have hdn : d * q = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n x.val)
  have hdx : d * (x.val / d) = x.val := Nat.mul_div_cancel' (Nat.gcd_dvd_right n x.val)
  have hq_pos : 0 < q :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n x.val)) hd_pos
  have : NeZero q := ⟨by omega⟩
  have hq_odd : Odd q := hn.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n x.val))
  have hcop : Nat.Coprime q (x.val / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  let u₂ : (ZMod q)ˣ := (isUnit_two_zmod hq_odd).unit
  have hu₂_val : (u₂ : ZMod q) = (2 : ZMod q) := rfl
  change (cyclotomicCoset n x).card = orderOf (2 : ZMod q)
  rw [show orderOf (2 : ZMod q) = orderOf u₂ by rw [← hu₂_val, orderOf_units]]
  let k := orderOf u₂; have hk_pos : 0 < k := orderOf_pos u₂
  have hpow_eq : ∀ j : ℕ, x * (2 : ZMod n) ^ j = x * (2 : ZMod n) ^ (j % k) := by
    intro j
    have hu' : (2 : ZMod q) ^ j = (2 : ZMod q) ^ (j % k) := by
      have h := congrArg Units.val (pow_mod_orderOf u₂ j).symm
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu₂_val] at h; exact h
    have hle : 2 ^ (j % k) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (Nat.mod_le j k)
    have hdvd_q : q ∣ 2 ^ j - 2 ^ (j % k) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, sub_eq_zero]; push_cast; exact hu'
    have hdvd_n : n ∣ x.val * (2 ^ j - 2 ^ (j % k)) := by
      conv_lhs => rw [← hdn]
      rw [← hdx, mul_assoc]; exact mul_dvd_mul_left d (dvd_mul_of_dvd_right hdvd_q _)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hle,
      ZMod.natCast_zmod_val, mul_sub, sub_eq_zero] at hdvd_n
    push_cast at hdvd_n; exact hdvd_n
  have himg : cyclotomicCoset n x = (Finset.range k).image fun j ↦ x * (2 : ZMod n) ^ j := by
    ext y; rw [mem_cyclotomicCoset_iff hn, Finset.mem_image]
    refine ⟨?_, fun ⟨j, _, hy⟩ ↦ ⟨j, hy.symm⟩⟩
    rintro ⟨j, rfl⟩; exact ⟨j % k, Finset.mem_range.mpr (Nat.mod_lt j hk_pos), (hpow_eq j).symm⟩
  rw [himg, Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ h12 ↦ by
    simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
    rcases le_total j₁ j₂ with hle | hle
    · exact cyclotomicCoset_pow_inj_of_le hq_odd hd_pos hdn hdx hcop u₂ hu₂_val hj₂ hle h12
    · exact (cyclotomicCoset_pow_inj_of_le hq_odd hd_pos hdn hdx hcop u₂ hu₂_val hj₁ hle
        h12.symm).symm]
  exact Finset.card_range k

/-- For every odd `n`, `(selfNegCosetSet n).card = sharpSelfNegCosetCount n`. -/
theorem card_selfNegCosetSet_eq_sharpSelfNegCosetCount {n : ℕ} [NeZero n] (hn : Odd n) :
    (selfNegCosetSet n).card = sharpSelfNegCosetCount n := by
  have hmaps : ∀ C ∈ selfNegCosetSet n, cosetGcd n C ∈ sharpU n := by
    intro C hC; simp only [selfNegCosetSet, Finset.mem_filter] at hC
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC.1
    rw [cosetGcd_cyclotomicCoset hn, mem_sharpU_iff, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_left n x.val, NeZero.ne n⟩,
      (cyclotomicCoset_neg_eq_self_iff_div_gcd hn x).mp hC.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, sharpSelfNegCosetCount]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [mem_sharpU_iff, Nat.mem_divisors] at hd; obtain ⟨⟨hdn_dvd, _⟩, hqm⟩ := hd
  let q := n / d
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn_dvd (NeZero.pos n)
  have hdn : d * q = n := Nat.mul_div_cancel' hdn_dvd
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hdn_dvd) hd_pos
  have : NeZero q := ⟨by omega⟩
  have hq_odd : Odd q := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdn_dvd)
  let layer : Finset (ZMod n) := Finset.univ.filter fun x : ZMod n ↦ Nat.gcd n x.val = d
  let fiber : Finset (Finset (ZMod n)) := (selfNegCosetSet n).filter fun C ↦ cosetGcd n C = d
  have hpart : fiber.biUnion id = layer := by
    ext x; simp only [fiber, layer, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, id_eq, selfNegCosetSet]
    refine ⟨?_, fun hgcd ↦ ⟨cyclotomicCoset n x,
      ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (cyclotomicCoset_neg_eq_self_iff_div_gcd hn x).mpr (hgcd.symm ▸ hqm)⟩,
        by rw [cosetGcd_cyclotomicCoset hn, hgcd]⟩, mem_cyclotomicCoset_self n x⟩⟩
    rintro ⟨C, ⟨⟨hC_set, _⟩, hC_gcd⟩, hxC⟩; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hC_set
    rw [cosetGcd_cyclotomicCoset hn] at hC_gcd
    rw [gcd_val_eq_of_mem_cyclotomicCoset hn hxC, hC_gcd]
  have hdisj : (fiber : Set (Finset (ZMod n))).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne; simp only [fiber, selfNegCosetSet] at hC₁ hC₂
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC₁).1).1
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC₂).1).1
    exact (cyclotomicCoset_eq_or_disjoint hn x₁ x₂).resolve_left hne
  have hcard_layer_sum : layer.card = fiber.card * orderOf (2 : ZMod q) := by
    rw [← hpart, Finset.card_biUnion hdisj]
    have hconst : ∀ C ∈ fiber, C.card = orderOf (2 : ZMod q) := by
      intro C hC; simp only [fiber, selfNegCosetSet] at hC
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
      have hgcd_x : Nat.gcd n x.val = d := by
        have h1 := (Finset.mem_filter.mp hC).2; rwa [cosetGcd_cyclotomicCoset hn] at h1
      rw [card_cyclotomicCoset_eq_orderOf hn x]
      exact congrArg (fun m ↦ orderOf (2 : ZMod m)) (by rw [hgcd_x])
    simp only [id_eq]; rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  let φ : (ZMod q)ˣ ≃ layer :=
    { toFun := fun u ↦
        ⟨((d * u.val.val : ℕ) : ZMod n), by
          simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and]
          have hlt := hdn ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u.val) hd_pos
          have hcop : Nat.Coprime u.val.val q := (ZMod.isUnit_iff_coprime u.val.val q).mp (by simp)
          rw [ZMod.val_natCast_of_lt hlt, ← hdn, Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]⟩
      invFun := fun x ↦
        have hgcd : Nat.gcd n x.1.val = d := (Finset.mem_filter.mp x.2).2
        have hgcd' : Nat.gcd x.1.val n = d := by rw [Nat.gcd_comm]; exact hgcd
        have hcop : Nat.Coprime q (x.1.val / d) := by
          have h := Nat.coprime_div_gcd_div_gcd (hgcd'.symm ▸ hd_pos); rw [hgcd'] at h; exact h.symm
        ((ZMod.isUnit_iff_coprime (x.1.val / d) q).mpr hcop.symm).unit
      left_inv := fun u ↦ Units.ext (by
        change (((((d * u.val.val : ℕ) : ZMod n).val / d : ℕ)) : ZMod q) = u.val
        have hlt := hdn ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u.val) hd_pos
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ hd_pos, ZMod.natCast_zmod_val])
      right_inv := fun x ↦ Subtype.ext (by
        change ((d * ((((x.1.val / d : ℕ) : ZMod q)).val) : ℕ) : ZMod n) = x.1
        have hgcd : Nat.gcd n x.1.val = d := (Finset.mem_filter.mp x.2).2
        have hdx : d ∣ x.1.val := hgcd ▸ Nat.gcd_dvd_right n x.1.val
        have hq_val : (((x.1.val / d : ℕ) : ZMod q)).val = x.1.val / d :=
          ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (by rw [hdn]; exact ZMod.val_lt x.1))
        rw [hq_val, Nat.mul_div_cancel' hdx, ZMod.natCast_zmod_val]) }
  rw [← Fintype.card_coe layer, ← Fintype.card_congr φ, ZMod.card_units_eq_totient q]
    at hcard_layer_sum
  have hord_pos : 0 < orderOf (2 : ZMod q) := by
    have hu : (2 : ZMod q) = (isUnit_two_zmod hq_odd).unit := rfl
    rw [hu, orderOf_units]; exact orderOf_pos _
  rw [hcard_layer_sum, Nat.mul_div_cancel _ hord_pos]

/-- **Sharp Odd-Order Counting Theorem**: for every odd `n`, the number of nonzero binary LCD
cyclic group codes in `MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))` equals
`2 ^ ((numCyclotomicCosets n + sharpSelfNegCosetCount n) / 2) - 1`. -/
theorem card_nonzero_isLCDGroupCode_odd {n : ℕ} [NeZero n] (hn : Odd n) :
    Fintype.card
        {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))) //
          IsLCDGroupCode C ∧ C ≠ ⊥} =
      2 ^ ((numCyclotomicCosets n + sharpSelfNegCosetCount n) / 2) - 1 := by
  rw [card_nonzero_isLCDGroupCode_eq_two_pow_sub_one hn,
    card_selfNegCosetSet_eq_sharpSelfNegCosetCount hn]

/-- General semiprime `n = p * q` counting formula when `p ∣ 2 ^ m + 1` for some `m` and
`q ∤ 2 ^ l + 1` for all `l`. -/
theorem card_nonzero_isLCDGroupCode_pq_one_dvd_general {p q n : ℕ} [NeZero n] (hp : p.Prime)
    (hq : q.Prime) (hodd_p : Odd p) (hodd_q : Odd q) (hn_eq : n = p * q)
    (hndvd_n : ∀ l : ℕ, ¬ n ∣ 2 ^ l + 1) (hndvd_q : ∀ l : ℕ, ¬ q ∣ 2 ^ l + 1)
    (hdvd_p : ∃ m : ℕ, p ∣ 2 ^ m + 1) :
    Fintype.card
        {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))) //
          IsLCDGroupCode C ∧ C ≠ ⊥} =
      2 ^ ((numCyclotomicCosets n + 1 + (p - 1) / orderOf (2 : ZMod p)) / 2) - 1 := by
  have hn_odd : Odd n := hn_eq ▸ hodd_p.mul hodd_q
  have hp_pos : 0 < p := hp.pos; have hq_pos : 0 < q := hq.pos
  have hsharpU : sharpU n = {q, p * q} := by
    ext d; rw [mem_sharpU_iff, Nat.mem_divisors]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨⟨hd_dvd, _⟩, hm⟩
      rcases dvd_prime_mul_cases hp hq (hn_eq ▸ hd_dvd) with rfl | rfl | rfl | rfl
      · exfalso; rw [hn_eq, Nat.div_one] at hm; obtain ⟨m, hm'⟩ := hm; exact hndvd_n m (hn_eq ▸ hm')
      · exfalso; rw [hn_eq, Nat.mul_div_cancel_left _ hp_pos] at hm
        obtain ⟨m, hm'⟩ := hm; exact hndvd_q m hm'
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases h with hd_eq | hd_eq
      · rw [hd_eq]; refine ⟨⟨hn_eq ▸ dvd_mul_left q p, NeZero.ne n⟩, ?_⟩
        rw [hn_eq, Nat.mul_div_cancel _ hq_pos]; exact hdvd_p
      · rw [hd_eq]; refine ⟨⟨hn_eq ▸ dvd_rfl, NeZero.ne n⟩, ?_⟩
        rw [hn_eq, Nat.div_self (Nat.mul_pos hp_pos hq_pos)]; exact ⟨0, one_dvd _⟩
  have hcount : sharpSelfNegCosetCount n = 1 + (p - 1) / orderOf (2 : ZMod p) := by
    rw [sharpSelfNegCosetCount, hsharpU, Finset.sum_pair (fun h ↦
      hp.ne_one (Nat.mul_right_cancel hq_pos (by simpa using h)).symm)]
    have hq_div : n / q = p := by rw [hn_eq, Nat.mul_div_cancel _ hq_pos]
    have hpq_div : n / (p * q) = 1 := by rw [hn_eq, Nat.div_self (Nat.mul_pos hp_pos hq_pos)]
    rw [hq_div, hpq_div, Nat.totient_prime hp, Nat.totient_one,
      orderOf_eq_one_iff.mpr (Subsingleton.elim (2 : ZMod 1) 1), Nat.div_one, add_comm]
  rw [card_nonzero_isLCDGroupCode_odd hn_odd, hcount, ← add_assoc]

/-- When `n = p * q` for odd primes `p` and `q` with `n ∤ 2 ^ l + 1`, `q ∤ 2 ^ l + 1`,
`p ∣ 2 ^ m + 1`, and `orderOf (2 : ZMod p) = p - 1`, the count is
`2 ^ (numCyclotomicCosets n / 2 + 1) - 1`. -/
theorem card_nonzero_isLCDGroupCode_pq_one_dvd {p q n : ℕ} [NeZero n] (hp : p.Prime)
    (hq : q.Prime) (hodd_p : Odd p) (hodd_q : Odd q) (hn_eq : n = p * q)
    (hndvd_n : ∀ l : ℕ, ¬ n ∣ 2 ^ l + 1) (hndvd_q : ∀ l : ℕ, ¬ q ∣ 2 ^ l + 1)
    (hdvd_p : ∃ m : ℕ, p ∣ 2 ^ m + 1) (hprim : orderOf (2 : ZMod p) = p - 1) :
    Fintype.card
        {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod n))) //
          IsLCDGroupCode C ∧ C ≠ ⊥} =
      2 ^ (numCyclotomicCosets n / 2 + 1) - 1 := by
  rw [card_nonzero_isLCDGroupCode_pq_one_dvd_general hp hq hodd_p hodd_q hn_eq
    hndvd_n hndvd_q hdvd_p, hprim, Nat.div_self (Nat.sub_pos_of_lt hp.one_lt)]
  congr 2; omega

private lemma orderOf_two_zmod_eq_of_pow_eq_one {q k : ℕ} (hk : 1 ≤ k)
    (hpow : (2 : ZMod q) ^ k = 1) (hmin : ∀ d ∈ Finset.Ico 1 k, (2 : ZMod q) ^ d ≠ 1) :
    orderOf (2 : ZMod q) = k := by
  have hle := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
  have hpos : 1 ≤ orderOf (2 : ZMod q) := by
    by_contra h0; have heq0 : orderOf (2 : ZMod q) = 0 := by omega
    rw [orderOf_eq_zero_iff'] at heq0; exact heq0 k (by omega) hpow
  by_contra hne
  exact hmin (orderOf (2 : ZMod q)) (Finset.mem_Ico.mpr ⟨hpos, by omega⟩) (pow_orderOf_eq_one _)

/-- Concrete counterexample to Theorem 4.7 at `n = 15` showing that excluding divisors `d₁` with
`d₁ ∣ 2 ^ l + 1` in `paperU` undercounts the self-negate cyclotomic cosets (`1` vs `3`) and
the nonzero binary LCD cyclic group codes (`7` vs `15`). -/
theorem counterexample_theorem_4_7_mod_fifteen :
    Odd 15 ∧
      (∀ m : ℕ, ¬ 15 ∣ 2 ^ m + 1) ∧
      numCyclotomicCosets 15 = 5 ∧
      ((paperU 15).image fun d : ℕ ↦ cyclotomicCoset 15 (d : ZMod 15)).card = 1 ∧
      2 ^ ((numCyclotomicCosets 15 +
        ((paperU 15).image fun d : ℕ ↦ cyclotomicCoset 15 (d : ZMod 15)).card) / 2) - 1 = 7 ∧
      sharpSelfNegCosetCount 15 = 3 ∧
      Fintype.card
          {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 15))) //
            IsLCDGroupCode C ∧ C ≠ ⊥} = 15 := by
  have hodd : Odd 15 := by decide
  have h15_ndvd : ∀ m : ℕ, ¬ 15 ∣ 2 ^ m + 1 :=
    not_dvd_two_pow_add_one_of_pow_mod_eq_one 4 (by decide) (by decide) (by decide)
  have hnum : numCyclotomicCosets 15 = 5 := by decide
  have hpaperU15 : paperU 15 = {15} := by
    ext d; rw [mem_paperU_iff, Nat.mem_divisors, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ by rw [h]; exact ⟨⟨dvd_rfl, by decide⟩, h15_ndvd, ⟨0, by decide⟩⟩⟩
    rintro ⟨⟨hd, _⟩, hndvd, _⟩; have hle := Nat.le_of_dvd (by decide) hd
    interval_cases d <;> simp at hd
    · exact absurd (by decide) (hndvd 0)
    · exact absurd (by decide) (hndvd 1)
    · exact absurd (by decide) (hndvd 2)
    · rfl
  have hpaper_card : ((paperU 15).image fun d : ℕ ↦ cyclotomicCoset 15 (d : ZMod 15)).card = 1 := by
    rw [hpaperU15, Finset.image_singleton, Finset.card_singleton]
  have hsharpU15 : sharpU 15 = {3, 5, 15} := by
    ext d; rw [mem_sharpU_iff, Nat.mem_divisors]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨⟨hd, _⟩, ⟨m, hm⟩⟩; have hle := Nat.le_of_dvd (by decide) hd
      interval_cases d <;> simp at hd
      · exact absurd hm (h15_ndvd m)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rcases h with rfl | rfl | rfl
      · exact ⟨⟨by decide, by decide⟩, ⟨2, by decide⟩⟩
      · exact ⟨⟨by decide, by decide⟩, ⟨1, by decide⟩⟩
      · exact ⟨⟨by decide, by decide⟩, ⟨0, by decide⟩⟩
  have hsharp_card : sharpSelfNegCosetCount 15 = 3 := by
    rw [sharpSelfNegCosetCount, hsharpU15, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hord5 :=
      orderOf_two_zmod_eq_of_pow_eq_one (q := 5) (k := 4) (by decide) (by decide) (by decide)
    have hord3 :=
      orderOf_two_zmod_eq_of_pow_eq_one (q := 3) (k := 2) (by decide) (by decide) (by decide)
    have hord1 : orderOf (2 : ZMod 1) = 1 :=
      orderOf_eq_one_iff.mpr (Subsingleton.elim (2 : ZMod 1) 1)
    have h3 : Nat.totient (15 / 3) / orderOf (2 : ZMod (15 / 3)) = 1 := by
      change Nat.totient 5 / orderOf (2 : ZMod 5) = 1; rw [hord5]; decide
    have h5 : Nat.totient (15 / 5) / orderOf (2 : ZMod (15 / 5)) = 1 := by
      change Nat.totient 3 / orderOf (2 : ZMod 3) = 1; rw [hord3]; decide
    have h15 : Nat.totient (15 / 15) / orderOf (2 : ZMod (15 / 15)) = 1 := by
      change Nat.totient 1 / orderOf (2 : ZMod 1) = 1; rw [hord1]; decide
    rw [h3, h5, h15]; decide
  refine ⟨hodd, h15_ndvd, hnum, hpaper_card, ?_, hsharp_card, ?_⟩
  · rw [hnum, hpaper_card]; decide
  · rw [card_nonzero_isLCDGroupCode_odd hodd, hnum, hsharp_card]; decide

/-- Concrete counterexample to Theorem 4.5 at `n = 119 = 17 * 7` showing that when
`orderOf (2 : ZMod p) < p - 1` (here `orderOf (2 : ZMod 17) = 8`), `numCyclotomicCosets 119 = 9`
is odd and the count of nonzero binary LCD cyclic group codes is `2 ^ ((9 + 3) / 2) - 1 = 63`
rather than `2 ^ (9 / 2 + 1) - 1 = 31`. -/
theorem counterexample_theorem_4_5_mod_one_nineteen :
    Nat.Prime 17 ∧ Nat.Prime 7 ∧ Odd 17 ∧ Odd 7 ∧
      (∀ l : ℕ, ¬ 119 ∣ 2 ^ l + 1) ∧
      (∀ l : ℕ, ¬ 7 ∣ 2 ^ l + 1) ∧
      (∃ m : ℕ, 17 ∣ 2 ^ m + 1) ∧
      orderOf (2 : ZMod 17) = 8 ∧
      numCyclotomicCosets 119 = 9 ∧
      2 ^ (numCyclotomicCosets 119 / 2 + 1) - 1 = 31 ∧
      Fintype.card
          {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 119))) //
            IsLCDGroupCode C ∧ C ≠ ⊥} = 63 := by
  have h119_ndvd : ∀ l : ℕ, ¬ 119 ∣ 2 ^ l + 1 :=
    not_dvd_two_pow_add_one_of_pow_mod_eq_one 24 (by decide) (by decide) (by decide)
  have hord17 : orderOf (2 : ZMod 17) = 8 :=
    orderOf_two_zmod_eq_of_pow_eq_one (by decide) (by decide) (by decide)
  have hmem_iff : ∀ (r x : ZMod 119),
      x ∈ cyclotomicCoset 119 r ↔ ∃ j ∈ Finset.range 24, x = r * (2 : ZMod 119) ^ j := by
    intro r x; rw [mem_cyclotomicCoset_iff (by decide)]
    refine ⟨?_, fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩
    rintro ⟨j, rfl⟩
    refine ⟨j % 24, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    conv_lhs => rw [← Nat.div_add_mod j 24, pow_add, pow_mul,
      show (2 : ZMod 119) ^ 24 = 1 by decide, one_pow, one_mul]
  have hnum : numCyclotomicCosets 119 = 9 := by
    let repsList : List ℕ := [0, 1, 3, 7, 11, 13, 17, 21, 51]
    let reps : Finset (ZMod 119) := repsList.toFinset.image Nat.cast
    have hlt : ∀ a ∈ repsList, a < 119 := by decide
    have hcov_fin : ∀ x : Fin 119,
        ∃ r ∈ repsList, ∃ j : Fin 24, x.1 = (r * 2 ^ j.1) % 119 := by decide
    have hset : cyclotomicCosetSet 119 = reps.image (cyclotomicCoset 119) := by
      ext C; simp only [cyclotomicCosetSet, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩⟩
      obtain ⟨r, hr, j, hj⟩ := hcov_fin ⟨x.val, x.val_lt⟩
      have hcast : x = (r : ZMod 119) * (2 : ZMod 119) ^ j.1 := by
        have hc := congrArg (Nat.cast : ℕ → ZMod 119) hj
        rw [ZMod.natCast_zmod_val, ZMod.natCast_mod] at hc
        simpa [Nat.cast_mul, Nat.cast_pow] using hc
      exact ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hr),
        hx ▸ (cyclotomicCoset_eq_of_mem (by decide)
          ((hmem_iff _ x).mpr ⟨j.1, Finset.mem_range.mpr j.2, hcast⟩)).symm⟩
    have hinj_list : ∀ a ∈ repsList, ∀ b ∈ repsList, a ≠ b →
        ∀ j : Fin 24, a ≠ (b * 2 ^ j.1) % 119 := by decide
    have hinj : Set.InjOn (cyclotomicCoset 119) (reps : Set (ZMod 119)) := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have ha' := List.mem_toFinset.mp ha; have hb' := List.mem_toFinset.mp hb
      by_contra hne
      obtain ⟨j, hj, hcast⟩ := (hmem_iff _ _).mp (hxy ▸ mem_cyclotomicCoset_self 119 _)
      have hcast' : ((a : ℕ) : ZMod 119) = ((b * 2 ^ j : ℕ) : ZMod 119) := by
        simpa [Nat.cast_mul, Nat.cast_pow] using hcast
      have hval := congrArg ZMod.val hcast'
      rw [ZMod.val_natCast_of_lt (hlt a ha'), ZMod.val_natCast] at hval
      exact hinj_list a ha' b hb' (fun h ↦ hne (congrArg Nat.cast h))
        ⟨j, Finset.mem_range.mp hj⟩ hval
    have hreps_card : reps.card = 9 := by
      rw [Finset.card_image_of_injOn (fun a ha b hb hc ↦ by
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast_of_lt (hlt a (List.mem_toFinset.mp ha)),
          ZMod.val_natCast_of_lt (hlt b (List.mem_toFinset.mp hb))] at hv)]; decide
    rw [numCyclotomicCosets, hset, Finset.card_image_of_injOn hinj, hreps_card]
  have hcard63 := card_nonzero_isLCDGroupCode_pq_one_dvd_general (p := 17) (q := 7) (n := 119)
    (by decide) (by decide) (by decide) (by decide) rfl h119_ndvd
    seven_not_dvd_two_pow_add_one ⟨4, by decide⟩
  rw [hord17, hnum] at hcard63
  refine ⟨by decide, by decide, by decide, by decide, h119_ndvd, seven_not_dvd_two_pow_add_one,
    ⟨4, by decide⟩, hord17, hnum, by rw [hnum]; decide, by simpa using hcard63⟩

end EnumerationTheorems

end Papers.arxiv_2201_08548
