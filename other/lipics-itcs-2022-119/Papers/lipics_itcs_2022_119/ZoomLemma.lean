module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter van Melkebeek and Andrew Morgan,
   "Polynomial Identity Testing via Evaluation of Rational Functions", lipics-itcs-2022-119, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.119. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_119.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Zoom Lemma (Lemma 13) and its multilinear corollary (Lemma 16)

This module proves **Lemma 13 (Zoom Lemma)** unconditionally for all `K, L ⊆ Fin n` (including
non-disjoint `K, L`) and all scalars `z : F` (including `z = 0`), by clearing denominators over the
polynomial ring in root perturbations `t_i = a_i - σ_i` (`i ∈ K`), `s_j = a_j - τ_j` (`j ∈ L`),
and a formal scaling parameter `ζ`, and extracting the exact monomial coefficient
`∏_{i ∈ K} t_i^{m* i} * ∏_{j ∈ L} s_j^{M - m* j}`.

It also derives **Lemma 16** (the disjoint multilinear form of the Zoom Lemma in terms of iterated
partial derivatives and zero-substitutions).
-/

public section

open scoped Polynomial

namespace Papers.lipics_itcs_2022_119

universe u

variable {F : Type u} [Field F] {n : ℕ}

/-- The Zoom Lemma substitution point (Equation 13):
`x_i ↦ z * (∏_{i' ∈ K \ L} (a_i - a_{i'})) / (∏_{i' ∈ L \ K} (a_i - a_{i'}))`. -/
@[expose] noncomputable def zoomPoint (a : Fin n → F) (K L : Finset (Fin n)) (z : F) :
    Fin n → F :=
  fun i => z * (∏ i' ∈ K \ L, (a i - a i')) / (∏ i' ∈ L \ K, (a i - a i'))

/-- Entrywise formula for `zoomPoint`. -/
theorem zoomPoint_apply (a : Fin n → F) (K L : Finset (Fin n)) (z : F) (i : Fin n) :
    zoomPoint a K L z i = z * (∏ i' ∈ K \ L, (a i - a i')) / (∏ i' ∈ L \ K, (a i - a i')) :=
  rfl

/-- Variable index type for the root-perturbation ring of the Zoom Lemma: `t_i` for `i ∈ K` and
`s_j` for `j ∈ L`. -/
private abbrev ZoomVar (n : ℕ) (K L : Finset (Fin n)) : Type :=
  {i : Fin n // i ∈ K} ⊕ {j : Fin n // j ∈ L}

/-- Polynomial factor for the numerator at abscissa `a r`, after factoring out `t_r` if `r ∈ K`:
`P_r(t, s) = ∏_{i ∈ K \ {r}} ((a r - a i) + t_i)`. -/
private noncomputable def zoomNumRest (a : Fin n → F) (K L : Finset (Fin n)) (r : Fin n) :
    MvPolynomial (ZoomVar n K L) F[X] :=
  ∏ i ∈ (K.erase r).attach,
    (MvPolynomial.C (Polynomial.C (a r - a i.1)) +
      MvPolynomial.X (Sum.inl ⟨i.1, Finset.mem_of_mem_erase i.2⟩))

/-- Polynomial factor for the denominator at abscissa `a r`, after factoring out `s_r` if `r ∈ L`:
`Q_r(t, s) = ∏_{j ∈ L \ {r}} ((a r - a j) + s_j)`. -/
private noncomputable def zoomDenRest (a : Fin n → F) (K L : Finset (Fin n)) (r : Fin n) :
    MvPolynomial (ZoomVar n K L) F[X] :=
  ∏ j ∈ (L.erase r).attach,
    (MvPolynomial.C (Polynomial.C (a r - a j.1)) +
      MvPolynomial.X (Sum.inr ⟨j.1, Finset.mem_of_mem_erase j.2⟩))

private theorem eval_zero_zoomNumRest (a : Fin n → F) (K L : Finset (Fin n)) (r : Fin n) :
    MvPolynomial.eval 0 (zoomNumRest a K L r) =
      Polynomial.C (∏ i ∈ K.erase r, (a r - a i)) := by
  rw [zoomNumRest, map_prod, map_prod]
  have h1 : ∏ i ∈ (K.erase r).attach, MvPolynomial.eval (0 : ZoomVar n K L → F[X])
      (MvPolynomial.C (Polynomial.C (a r - a i.1)) +
        MvPolynomial.X (Sum.inl ⟨i.1, Finset.mem_of_mem_erase i.2⟩)) =
      ∏ i ∈ (K.erase r).attach, Polynomial.C (a r - a i.1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [map_add, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.zero_apply, add_zero]
  rw [h1, Finset.prod_attach (K.erase r) (fun i => Polynomial.C (a r - a i))]

private theorem eval_zero_zoomDenRest (a : Fin n → F) (K L : Finset (Fin n)) (r : Fin n) :
    MvPolynomial.eval 0 (zoomDenRest a K L r) =
      Polynomial.C (∏ j ∈ L.erase r, (a r - a j)) := by
  rw [zoomDenRest, map_prod, map_prod]
  have h1 : ∏ j ∈ (L.erase r).attach, MvPolynomial.eval (0 : ZoomVar n K L → F[X])
      (MvPolynomial.C (Polynomial.C (a r - a j.1)) +
        MvPolynomial.X (Sum.inr ⟨j.1, Finset.mem_of_mem_erase j.2⟩)) =
      ∏ j ∈ (L.erase r).attach, Polynomial.C (a r - a j.1) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [map_add, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.zero_apply, add_zero]
  rw [h1, Finset.prod_attach (L.erase r) (fun j => Polynomial.C (a r - a j))]

/-- Constant term of a polynomial in `MvPolynomial σ R` equals evaluation at `0`. -/
private theorem coeff_zero_eq_eval_zero {σ R : Type*} [CommSemiring R] (q : MvPolynomial σ R) :
    q.coeff 0 = MvPolynomial.eval 0 q := by
  rw [MvPolynomial.eval_eq]
  rw [Finset.sum_eq_single (0 : σ →₀ ℕ)]
  · rw [Finsupp.support_zero, Finset.prod_empty, mul_one]
  · intro d _ hd
    have hne : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd
    rcases hne with ⟨v, hv⟩
    have hprod : (∏ i ∈ d.support, (0 : σ → R) i ^ d i) = 0 :=
      Finset.prod_eq_zero hv (zero_pow (Finsupp.mem_support_iff.mp hv))
    rw [hprod, mul_zero]
  · intro hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]

/-- The `natDegree` of a finite product of polynomials is at most the sum of their `natDegree`s. -/
private theorem natDegree_prod_le {ι R : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X]) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Polynomial.natDegree_one, Finset.sum_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add_left ih _)

/-- Single coordinate bound from `MvPolynomial.totalDegree`. -/
private theorem apply_le_totalDegree {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    {d : σ →₀ ℕ} (hd : d ∈ p.support) (r : σ) : d r ≤ p.totalDegree := by
  by_cases hr : r ∈ d.support
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr : d r ≤ d.sum fun _ e => e).trans
      (MvPolynomial.le_totalDegree hd)
  · rw [Finsupp.notMem_support_iff.mp hr]
    exact Nat.zero_le _

/-- Pointwise evaluation of a finite sum of `Finsupp`s. -/
private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (x : α) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finsupp.zero_apply]
  | insert a s ha ih => simp only [Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- Monomial of a finite sum of exponents equals product of monomials. -/
private theorem monomial_finset_sum_one {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → σ →₀ ℕ) :
    MvPolynomial.monomial (∑ i ∈ s, f i) (1 : R) =
      ∏ i ∈ s, MvPolynomial.monomial (f i) (1 : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, MvPolynomial.monomial_zero', map_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, MvPolynomial.monomial_mul_monomial,
      mul_one]

/-- **Lemma 13 (Zoom Lemma, formal polynomial form)**: Let `a : Fin n → F` be injective abscissas,
`K, L ⊆ Fin n`, `p ∈ F[x_1, ..., x_n]`, and `m*` a `(K, L)`-unminored monomial in `p`. If
evaluating `proj (K ∪ L) m* p` at the `F[X]`-valued point
`r ↦ X * (∏_{i ∈ K \ L} (a_r - a_i)) / (∏_{j ∈ L \ K} (a_r - a_j))` is nonzero, then
`RFE_{|L|}^{|K|}` hits `p`. This stronger form holds unconditionally even over small finite fields
where a nonzero polynomial in `z` could vanish at every `z ∈ F`. -/
theorem lemma13_zoom_poly {a : Fin n → F} (ha : Function.Injective a)
    {K L : Finset (Fin n)} {mStar : Fin n →₀ ℕ} {p : MvPolynomial (Fin n) F}
    (hunm : IsUnminored K L mStar p)
    (hne : MvPolynomial.aeval
      (fun r => Polynomial.X *
        Polynomial.C ((∏ i' ∈ K \ L, (a r - a i')) / (∏ i' ∈ L \ K, (a r - a i'))))
      (proj (K ∪ L) mStar p) ≠ 0) :
    rfeHits a K.card L.card p := by
  classical
  set σ := ZoomVar n K L
  set R := MvPolynomial σ F[X]
  set E := FractionRing R
  let algFE : Algebra F E :=
    ((algebraMap R E).comp ((MvPolynomial.C : F[X] →+* R).comp Polynomial.C)).toAlgebra
  have halgFE : ∀ c : F, @algebraMap F E _ _ algFE c =
      algebraMap R E (MvPolynomial.C (Polynomial.C c)) := fun _ => rfl
  -- Construct the formal root-parameterized seed `(g, h)` over `E`:
  -- `g(α) = ζ * ∏_{i ∈ K} (α - (a_i - t_i))` and `h(α) = ∏_{j ∈ L} (α - (a_j - s_j))`.
  let ζE : E := algebraMap R E (MvPolynomial.C Polynomial.X)
  let gE : E[X] :=
    Polynomial.C ζE *
      ∏ i ∈ K.attach,
        (Polynomial.X -
          Polynomial.C (algebraMap R E
            (MvPolynomial.C (Polynomial.C (a i.1)) - MvPolynomial.X (Sum.inl i))))
  let hE : E[X] :=
    ∏ j ∈ L.attach,
      (Polynomial.X -
        Polynomial.C (algebraMap R E
          (MvPolynomial.C (Polynomial.C (a j.1)) - MvPolynomial.X (Sum.inr j))))
  -- Evaluate `gE` and `hE` at `a r` in terms of `t_r`, `s_r`, `zoomNumRest`, `zoomDenRest`.
  let numPoly : Fin n → R := fun r =>
    MvPolynomial.C Polynomial.X *
      (if hr : r ∈ K then MvPolynomial.X (Sum.inl ⟨r, hr⟩) else 1) *
      zoomNumRest a K L r
  let denPoly : Fin n → R := fun r =>
    (if hr : r ∈ L then MvPolynomial.X (Sum.inr ⟨r, hr⟩) else 1) *
      zoomDenRest a K L r
  have hgE_eval : ∀ r : Fin n,
      gE.eval (@algebraMap F E _ _ algFE (a r)) = algebraMap R E (numPoly r) := by
    intro r
    simp only [gE, numPoly, ζE, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, map_mul, halgFE]
    rw [mul_assoc]
    congr 1
    by_cases hr : r ∈ K
    · rw [dite_eq_left hr]
      have hsplit :
          ∏ i ∈ K.attach,
            (algebraMap R E (MvPolynomial.C (Polynomial.C (a r))) -
              algebraMap R E (MvPolynomial.C (Polynomial.C (a i.1)) - MvPolynomial.X (Sum.inl i))) =
          (algebraMap R E (MvPolynomial.C (Polynomial.C (a r))) -
            algebraMap R E (MvPolynomial.C (Polynomial.C (a r)) -
              MvPolynomial.X (Sum.inl ⟨r, hr⟩))) *
          ∏ i ∈ K.attach.erase ⟨r, hr⟩,
            (algebraMap R E (MvPolynomial.C (Polynomial.C (a r))) -
              algebraMap R E (MvPolynomial.C (Polynomial.C (a i.1)) -
                MvPolynomial.X (Sum.inl i))) :=
        (Finset.mul_prod_erase K.attach _ (Finset.mem_attach K ⟨r, hr⟩)).symm
      rw [hsplit]
      congr 1
      · rw [← map_sub, sub_sub_cancel]
      · rw [zoomNumRest, map_prod]
        refine Finset.prod_bij (fun i hi => ⟨i.1, Finset.mem_erase.mpr
            ⟨fun heq => (Finset.mem_erase.mp hi).1 (Subtype.ext heq), i.2⟩⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun j _ => ⟨⟨j.1, Finset.mem_of_mem_erase j.2⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val h),
              Finset.mem_attach _ _⟩,
            Subtype.ext rfl⟩)
          (fun i _ => by
            rw [← map_sub]
            congr 1
            rw [map_sub, map_sub]
            ring)
    · rw [dite_eq_right hr, map_one, one_mul, zoomNumRest, map_prod]
      have herase : K.erase r = K := Finset.erase_eq_of_notMem hr
      refine Finset.prod_bij (fun i _ => ⟨i.1, herase.symm ▸ i.2⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun j _ => ⟨⟨j.1, Finset.mem_of_mem_erase j.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
        (fun i _ => by
          rw [← map_sub]
          congr 1
          rw [map_sub, map_sub]
          ring)
  have hhE_eval : ∀ r : Fin n,
      hE.eval (@algebraMap F E _ _ algFE (a r)) = algebraMap R E (denPoly r) := by
    intro r
    simp only [hE, denPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, map_mul, halgFE]
    by_cases hr : r ∈ L
    · rw [dite_eq_left hr]
      have hsplit :
          ∏ j ∈ L.attach,
            (algebraMap R E (MvPolynomial.C (Polynomial.C (a r))) -
              algebraMap R E (MvPolynomial.C (Polynomial.C (a j.1)) - MvPolynomial.X (Sum.inr j))) =
          (algebraMap R E (MvPolynomial.C (Polynomial.C (a r))) -
            algebraMap R E (MvPolynomial.C (Polynomial.C (a r)) -
              MvPolynomial.X (Sum.inr ⟨r, hr⟩))) *
          ∏ j ∈ L.attach.erase ⟨r, hr⟩,
            (algebraMap R E (MvPolynomial.C (Polynomial.C (a r))) -
              algebraMap R E (MvPolynomial.C (Polynomial.C (a j.1)) -
                MvPolynomial.X (Sum.inr j))) :=
        (Finset.mul_prod_erase L.attach _ (Finset.mem_attach L ⟨r, hr⟩)).symm
      rw [hsplit]
      congr 1
      · rw [← map_sub, sub_sub_cancel]
      · rw [zoomDenRest, map_prod]
        refine Finset.prod_bij (fun j hj => ⟨j.1, Finset.mem_erase.mpr
            ⟨fun heq => (Finset.mem_erase.mp hj).1 (Subtype.ext heq), j.2⟩⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun j _ => ⟨⟨j.1, Finset.mem_of_mem_erase j.2⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val h),
              Finset.mem_attach _ _⟩,
            Subtype.ext rfl⟩)
          (fun j _ => by
            rw [← map_sub]
            congr 1
            rw [map_sub, map_sub]
            ring)
    · rw [dite_eq_right hr, map_one, one_mul, zoomDenRest, map_prod]
      have herase : L.erase r = L := Finset.erase_eq_of_notMem hr
      refine Finset.prod_bij (fun j _ => ⟨j.1, herase.symm ▸ j.2⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun j _ => ⟨⟨j.1, Finset.mem_of_mem_erase j.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
        (fun j _ => by
          rw [← map_sub]
          congr 1
          rw [map_sub, map_sub]
          ring)
  have hdenRest_ne : ∀ r : Fin n, zoomDenRest a K L r ≠ 0 := by
    intro r h0
    have hev := congrArg (MvPolynomial.eval 0) h0
    rw [map_zero, eval_zero_zoomDenRest] at hev
    have hprod_ne : (∏ j ∈ L.erase r, (a r - a j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hj).1 (ha h).symm
    exact hprod_ne (Polynomial.C_eq_zero.mp hev)
  have hdenPoly_ne : ∀ r : Fin n, denPoly r ≠ 0 := by
    intro r
    refine mul_ne_zero ?_ (hdenRest_ne r)
    split_ifs
    · exact MvPolynomial.X_ne_zero _
    · exact one_ne_zero
  -- Check that `(gE, hE)` is a valid `RFE_{|L|}^{|K|}` seed over `E`.
  have hseed : @IsRFESeed F _ n E _ algFE a K.card L.card gE hE := by
    refine ⟨?_, ?_, ?_⟩
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (natDegree_prod_le _ _).trans ?_
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_attach, smul_eq_mul,
        mul_one, le_refl]
    · refine (natDegree_prod_le _ _).trans ?_
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_attach, smul_eq_mul,
        mul_one, le_refl]
    · intro r
      rw [hhE_eval r]
      intro h0
      exact hdenPoly_ne r ((IsFractionRing.injective R E) (h0.trans (map_zero _).symm))
  -- Assume for contradiction that `p ∈ Van[RFE_{|L|}^{|K|}]`.
  intro hp_van
  have hpE : @MvPolynomial.aeval F E (Fin n) _ _ algFE (@rfePoint F _ n E _ algFE a gE hE) p = 0 :=
    @hp_van E _ algFE gE hE hseed
  -- Clear denominators in `R` by multiplying by `D = ∏ r, denPoly r ^ M` where `M = p.totalDegree`.
  set M := p.totalDegree
  let P_R : R := ∑ d ∈ p.support,
    MvPolynomial.C (Polynomial.C (p.coeff d)) *
      ∏ r : Fin n, numPoly r ^ d r * denPoly r ^ (M - d r)
  have hP_R_zero : P_R = 0 := by
    apply IsFractionRing.injective R E
    rw [map_zero]
    have hD_mul : algebraMap R E P_R =
        (∏ r : Fin n, algebraMap R E (denPoly r) ^ M) *
          @MvPolynomial.aeval F E (Fin n) _ _ algFE (@rfePoint F _ n E _ algFE a gE hE) p := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
      simp only [P_R, map_sum, map_mul, map_prod, map_pow, ← halgFE]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hle : ∀ r, d r ≤ M := fun r => apply_le_totalDegree hd r
      have hfprod : (∏ r ∈ d.support, (@rfePoint F _ n E _ algFE a gE hE r) ^ d r) =
          ∏ r : Fin n, (algebraMap R E (numPoly r) / algebraMap R E (denPoly r)) ^ d r := by
        rw [Finset.prod_subset (Finset.subset_univ d.support)
          (fun r _ hr => by rw [Finsupp.notMem_support_iff.mp hr, pow_zero])]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [rfePoint_apply, hgE_eval r, hhE_eval r]
      rw [hfprod, ← mul_assoc, mul_comm (∏ r : Fin n, algebraMap R E (denPoly r) ^ M), mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hdenE : algebraMap R E (denPoly r) ≠ 0 := by
        rw [← hhE_eval r]
        exact hseed.2.2 r
      rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero _ hdenE)]
      have hadd : M - d r + d r = M := Nat.sub_add_cancel (hle r)
      calc algebraMap R E (numPoly r) ^ d r * algebraMap R E (denPoly r) ^ (M - d r) *
              algebraMap R E (denPoly r) ^ d r
          = algebraMap R E (numPoly r) ^ d r *
              (algebraMap R E (denPoly r) ^ (M - d r) * algebraMap R E (denPoly r) ^ d r) := by ring
        _ = algebraMap R E (denPoly r) ^ M * algebraMap R E (numPoly r) ^ d r := by
              rw [← pow_add, hadd, mul_comm]
    rw [hD_mul, hpE, mul_zero]
  -- Now extract the coefficient of `eStar = ∑_{i ∈ K} single (inl i) (mStar i) + ∑_{j ∈ L} single
  -- (inr j) (M - mStar j)` in `P_R`.
  have hmStar_le : ∀ r : Fin n, mStar r ≤ M := by
    intro r
    have hproj_ne : proj (K ∪ L) mStar p ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    rcases (proj_ne_zero_iff (K ∪ L) mStar p).mp hproj_ne with ⟨d₀, hd₀, hd₀_eq⟩
    by_cases hr : r ∈ K ∪ L
    · rw [← hd₀_eq r hr]
      exact apply_le_totalDegree hd₀ r
    · rw [hunm.1 r hr]
      exact Nat.zero_le M
  let eStar : σ →₀ ℕ :=
    (∑ i ∈ K.attach, Finsupp.single (Sum.inl i : σ) (mStar i.1)) +
    (∑ j ∈ L.attach, Finsupp.single (Sum.inr j : σ) (M - mStar j.1))
  have heStar_inl : ∀ i : {i : Fin n // i ∈ K}, eStar (Sum.inl i) = mStar i.1 := by
    intro i
    simp only [eStar, Finsupp.add_apply, finsupp_finset_sum_apply]
    have h1 : ∑ i' ∈ K.attach, Finsupp.single (Sum.inl i' : σ) (mStar i'.1) (Sum.inl i) =
        mStar i.1 := by
      rw [Finset.sum_eq_single i]
      · exact Finsupp.single_eq_same
      · intro i' _ hne'
        exact Finsupp.single_eq_of_ne (fun h => hne' (Sum.inl.inj h.symm))
      · intro hmem
        exact absurd (Finset.mem_attach _ _) hmem
    have h2 : ∑ j ∈ L.attach, Finsupp.single (Sum.inr j : σ) (M - mStar j.1) (Sum.inl i) = 0 :=
      Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (by simp)
    rw [h1, h2, add_zero]
  have heStar_inr : ∀ j : {j : Fin n // j ∈ L}, eStar (Sum.inr j) = M - mStar j.1 := by
    intro j
    simp only [eStar, Finsupp.add_apply, finsupp_finset_sum_apply]
    have h1 : ∑ i ∈ K.attach, Finsupp.single (Sum.inl i : σ) (mStar i.1) (Sum.inr j) = 0 :=
      Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (by simp)
    have h2 : ∑ j' ∈ L.attach, Finsupp.single (Sum.inr j' : σ) (M - mStar j'.1) (Sum.inr j) =
        M - mStar j.1 := by
      rw [Finset.sum_eq_single j]
      · exact Finsupp.single_eq_same
      · intro j' _ hne'
        exact Finsupp.single_eq_of_ne (fun h => hne' (Sum.inr.inj h.symm))
      · intro hmem
        exact absurd (Finset.mem_attach _ _) hmem
    rw [h1, h2, zero_add]
  -- Factor each summand `d ∈ p.support` as `monomial (e_d) 1 * rest_d`.
  let eOf : (Fin n →₀ ℕ) → (σ →₀ ℕ) := fun d =>
    (∑ i ∈ K.attach, Finsupp.single (Sum.inl i : σ) (d i.1)) +
    (∑ j ∈ L.attach, Finsupp.single (Sum.inr j : σ) (M - d j.1))
  let restOf : (Fin n →₀ ℕ) → R := fun d =>
    MvPolynomial.C (Polynomial.C (p.coeff d)) *
      ∏ r : Fin n,
        (MvPolynomial.C Polynomial.X * zoomNumRest a K L r) ^ d r *
          zoomDenRest a K L r ^ (M - d r)
  have hterm_factor : ∀ d ∈ p.support,
      MvPolynomial.C (Polynomial.C (p.coeff d)) *
          ∏ r : Fin n, numPoly r ^ d r * denPoly r ^ (M - d r) =
        MvPolynomial.monomial (eOf d) 1 * restOf d := by
    intro d _
    have hmon : MvPolynomial.monomial (eOf d) (1 : F[X]) =
        (∏ r : Fin n, (if hr : r ∈ K then MvPolynomial.X (Sum.inl ⟨r, hr⟩) else 1) ^ d r) *
        (∏ r : Fin n, (if hr : r ∈ L then MvPolynomial.X (Sum.inr ⟨r, hr⟩) else 1) ^ (M -
          d r)) := by
      dsimp only [eOf]
      rw [← mul_one (1 : F[X]), ← MvPolynomial.monomial_mul_monomial]
      congr 1
      · rw [monomial_finset_sum_one]
        have hK : ∏ r : Fin n,
            (if hr : r ∈ K then (MvPolynomial.X (Sum.inl ⟨r, hr⟩) : R) else 1) ^ d r =
            ∏ i ∈ K.attach, (MvPolynomial.X (Sum.inl i) : R) ^ d i.1 := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r => r ∈ K)]
          have hnot : ∏ r ∈ Finset.univ.filter (fun r => r ∉ K),
              (if hr : r ∈ K then (MvPolynomial.X (Sum.inl ⟨r, hr⟩) : R) else 1) ^ d r = 1 :=
            Finset.prod_eq_one fun r hr => by
              rw [dite_eq_right (Finset.mem_filter.mp hr).2, one_pow]
          rw [hnot, mul_one]
          refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun _ _ _ _ h => Subtype.mk.inj h)
            (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Subtype.ext rfl⟩)
            (fun r hr => by rw [dite_eq_left (Finset.mem_filter.mp hr).2])
        rw [hK]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [MvPolynomial.X_pow_eq_monomial]
      · rw [monomial_finset_sum_one]
        have hL : ∏ r : Fin n,
            (if hr : r ∈ L then (MvPolynomial.X (Sum.inr ⟨r, hr⟩) : R) else 1) ^ (M - d r) =
            ∏ j ∈ L.attach, (MvPolynomial.X (Sum.inr j) : R) ^ (M - d j.1) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r => r ∈ L)]
          have hnot : ∏ r ∈ Finset.univ.filter (fun r => r ∉ L),
              (if hr : r ∈ L then (MvPolynomial.X (Sum.inr ⟨r, hr⟩) : R) else 1) ^ (M - d r) = 1 :=
            Finset.prod_eq_one fun r hr => by
              rw [dite_eq_right (Finset.mem_filter.mp hr).2, one_pow]
          rw [hnot, mul_one]
          refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun _ _ _ _ h => Subtype.mk.inj h)
            (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩)
            (fun r hr => by rw [dite_eq_left (Finset.mem_filter.mp hr).2])
        rw [hL]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [MvPolynomial.X_pow_eq_monomial]
    rw [hmon]
    dsimp only [restOf, numPoly, denPoly]
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  -- Compute `(P_R).coeff eStar = 0`: only monomials `d` agreeing with `mStar` on `K ∪ L` survive!
  have hcoeff0 : P_R.coeff eStar = 0 := by rw [hP_R_zero]; rfl
  rw [MvPolynomial.coeff_sum] at hcoeff0
  have hsum_filt :
      ∑ d ∈ p.support,
          (MvPolynomial.C (Polynomial.C (p.coeff d)) *
            ∏ r : Fin n, numPoly r ^ d r * denPoly r ^ (M - d r)).coeff eStar =
      ∑ d ∈ p.support.filter (fun d => ∀ r ∈ K ∪ L, d r = mStar r),
          MvPolynomial.eval 0 (restOf d) := by
    rw [← Finset.sum_filter_add_sum_filter_not p.support (fun d => ∀ r ∈ K ∪ L, d r = mStar r)]
    have hzero_rest :
        ∑ d ∈ p.support.filter (fun d => ¬ ∀ r ∈ K ∪ L, d r = mStar r),
          (MvPolynomial.C (Polynomial.C (p.coeff d)) *
            ∏ r : Fin n, numPoly r ^ d r * denPoly r ^ (M - d r)).coeff eStar = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_filter] at hd
      rw [hterm_factor d hd.1, MvPolynomial.coeff_monomial_mul']
      have hnotle : ¬ eOf d ≤ eStar := by
        intro hle
        rcases hunm.2 d hd.1 with hsame | ⟨i, hiK, hgt⟩ | ⟨j, hjL, hlt⟩
        · exact hd.2 hsame
        · have h1 := hle (Sum.inl ⟨i, hiK⟩)
          rw [heStar_inl ⟨i, hiK⟩] at h1
          have h2 : eOf d (Sum.inl ⟨i, hiK⟩) = d i := by
            simp only [eOf, Finsupp.add_apply, finsupp_finset_sum_apply]
            have ha1 : ∑ i' ∈ K.attach, Finsupp.single (Sum.inl i' : σ) (d i'.1) (Sum.inl ⟨i,
              hiK⟩) = d i := by
              rw [Finset.sum_eq_single ⟨i, hiK⟩]
              · exact Finsupp.single_eq_same
              · intro i' _ hne'
                exact Finsupp.single_eq_of_ne (fun h => hne' (Sum.inl.inj h.symm))
              · intro hmem
                exact absurd (Finset.mem_attach _ _) hmem
            have ha2 : ∑ j' ∈ L.attach, Finsupp.single (Sum.inr j' : σ) (M -
              d j'.1) (Sum.inl ⟨i, hiK⟩) = 0 :=
              Finset.sum_eq_zero fun _ _ => Finsupp.single_eq_of_ne (by simp)
            rw [ha1, ha2, add_zero]
          rw [h2] at h1
          exact not_lt_of_ge h1 hgt
        · have h1 := hle (Sum.inr ⟨j, hjL⟩)
          rw [heStar_inr ⟨j, hjL⟩] at h1
          have h2 : eOf d (Sum.inr ⟨j, hjL⟩) = M - d j := by
            simp only [eOf, Finsupp.add_apply, finsupp_finset_sum_apply]
            have ha1 : ∑ i' ∈ K.attach, Finsupp.single (Sum.inl i' : σ) (d i'.1) (Sum.inr ⟨j,
              hjL⟩) = 0 :=
              Finset.sum_eq_zero fun _ _ => Finsupp.single_eq_of_ne (by simp)
            have ha2 : ∑ j' ∈ L.attach, Finsupp.single (Sum.inr j' : σ) (M -
              d j'.1) (Sum.inr ⟨j, hjL⟩) = M - d j := by
              rw [Finset.sum_eq_single ⟨j, hjL⟩]
              · exact Finsupp.single_eq_same
              · intro j' _ hne'
                exact Finsupp.single_eq_of_ne (fun h => hne' (Sum.inr.inj h.symm))
              · intro hmem
                exact absurd (Finset.mem_attach _ _) hmem
            rw [ha1, ha2, zero_add]
          rw [h2] at h1
          dsimp only at h1
          have hle_m : mStar j ≤ M := hmStar_le j
          omega
      rw [ite_eq_right hnotle]
    rw [hzero_rest, add_zero]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_filter] at hd
    rw [hterm_factor d hd.1, MvPolynomial.coeff_monomial_mul']
    have heq : eOf d = eStar := by
      simp only [eOf, eStar]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hd.2 i.1 (Finset.mem_union_left L i.2)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hd.2 j.1 (Finset.mem_union_right K j.2)]
    rw [heq, ite_eq_left (le_refl _), tsub_self, one_mul, coeff_zero_eq_eval_zero]
  rw [hsum_filt] at hcoeff0
  -- Relate `∑ d, eval 0 (restOf d)` to `proj (K ∪ L) mStar p` evaluated at `zoomPoint a K L X`.
  let cDen : F := ∏ r : Fin n, (∏ j ∈ L.erase r, (a r - a j)) ^ M
  have hcDen_ne : cDen ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _
      (Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hj).1 (ha h).symm)
  let cCore : F := ∏ r ∈ K ∪ L,
    ((∏ i ∈ K.erase r, (a r - a i)) / (∏ j ∈ L.erase r, (a r - a j))) ^ mStar r
  have hcCore_ne : cCore ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (div_ne_zero ?_ ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hi).1 (ha h).symm
    · exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hj).1 (ha h).symm
  let degCore : ℕ := ∑ r ∈ K ∪ L, mStar r
  -- Evaluate the projection at the `F[X]`-valued point `r ↦ Polynomial.X * C (zoomRatio r)`.
  let zoomRatio : Fin n → F := fun r =>
    (∏ i' ∈ K \ L, (a r - a i')) / (∏ i' ∈ L \ K, (a r - a i'))
  have hratio_eq : ∀ r ∉ K ∪ L,
      (∏ i ∈ K.erase r, (a r - a i)) / (∏ j ∈ L.erase r, (a r - a j)) = zoomRatio r := by
    intro r hr
    have hrK : r ∉ K := fun h => hr (Finset.mem_union_left L h)
    have hrL : r ∉ L := fun h => hr (Finset.mem_union_right K h)
    rw [Finset.erase_eq_of_notMem hrK, Finset.erase_eq_of_notMem hrL]
    dsimp only [zoomRatio]
    have hKsplit : K = (K \ L) ∪ (K ∩ L) := (Finset.sdiff_union_inter K L).symm
    have hLsplit : L = (L \ K) ∪ (K ∩ L) := by
      rw [Finset.inter_comm, Finset.sdiff_union_inter]
    have hKdisj : Disjoint (K \ L) (K ∩ L) := Finset.disjoint_sdiff_inter K L
    have hLdisj : Disjoint (L \ K) (K ∩ L) := by
      rw [Finset.inter_comm]
      exact Finset.disjoint_sdiff_inter L K
    have hinter_ne : (∏ i ∈ K ∩ L, (a r - a i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr fun h =>
        hrK ((ha h) ▸ (Finset.mem_inter.mp hi).1)
    have hnum : ∏ i ∈ K, (a r - a i) =
        (∏ i ∈ K \ L, (a r - a i)) * (∏ i ∈ K ∩ L, (a r - a i)) := by
      conv_lhs => rw [hKsplit]
      exact Finset.prod_union hKdisj
    have hden : ∏ j ∈ L, (a r - a j) =
        (∏ j ∈ L \ K, (a r - a j)) * (∏ j ∈ K ∩ L, (a r - a j)) := by
      conv_lhs => rw [hLsplit]
      exact Finset.prod_union hLdisj
    rw [hnum, hden, mul_div_mul_right _ _ hinter_ne]
  have hpoly_eq :
      ∑ d ∈ p.support.filter (fun d => ∀ r ∈ K ∪ L, d r = mStar r),
          MvPolynomial.eval 0 (restOf d) =
        Polynomial.C (cDen * cCore) * Polynomial.X ^ degCore *
          MvPolynomial.aeval (fun r => Polynomial.X * Polynomial.C (zoomRatio r))
            (proj (K ∪ L) mStar p) := by
    rw [proj_eq_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_filter] at hd
    have hle : ∀ r, d r ≤ M := fun r => apply_le_totalDegree hd.1 r
    dsimp only [restOf, σ]
    simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, eval_zero_zoomNumRest,
      eval_zero_zoomDenRest]
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    have hfprod :
        (d.filter (· ∉ K ∪ L)).prod (fun r e => (Polynomial.X * Polynomial.C (zoomRatio r)) ^ e) =
        ∏ r ∈ (K ∪ L)ᶜ, (Polynomial.X * Polynomial.C (zoomRatio r)) ^ d r := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r => r ∈ (K ∪ L)ᶜ)]
      have h1 : ∏ r ∈ Finset.univ.filter (fun r => r ∉ (K ∪ L)ᶜ),
          (Polynomial.X * Polynomial.C (zoomRatio r)) ^ (d.filter (· ∉ K ∪ L)) r = 1 :=
        Finset.prod_eq_one fun r hr => by
          have hr' : r ∈ K ∪ L := by
            have := (Finset.mem_filter.mp hr).2
            simpa only [Finset.mem_compl, not_not] using this
          rw [Finsupp.filter_apply_neg (fun x => x ∉ K ∪ L) d (not_not.mpr hr'), pow_zero]
      rw [h1, mul_one]
      have hfilt_eq : Finset.univ.filter (fun r => r ∈ (K ∪ L)ᶜ) = (K ∪ L)ᶜ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfilt_eq]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hr' : r ∉ K ∪ L := Finset.mem_compl.mp hr
      rw [Finsupp.filter_apply_pos (fun x => x ∉ K ∪ L) d hr']
    rw [hfprod]
    -- Split the `∏ r : Fin n` on the LHS into `r ∈ K ∪ L` and `r ∈ (K ∪ L)ᶜ`.
    have hsplit_univ : ∀ f : Fin n → F[X],
        ∏ r : Fin n, f r = (∏ r ∈ K ∪ L, f r) * (∏ r ∈ (K ∪ L)ᶜ, f r) := fun f => by
      rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
    have hden_split : ∀ r : Fin n,
        Polynomial.C (∏ i ∈ K.erase r, (a r - a i)) ^ d r *
          Polynomial.C (∏ j ∈ L.erase r, (a r - a j)) ^ (M - d r) =
        Polynomial.C ((∏ j ∈ L.erase r, (a r - a j)) ^ M) *
          Polynomial.C (((∏ i ∈ K.erase r, (a r - a i)) /
            (∏ j ∈ L.erase r, (a r - a j))) ^ d r) := by
      intro r
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
      congr 1
      have hden_r : (∏ j ∈ L.erase r, (a r - a j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
          (Finset.mem_erase.mp hj).1 (ha h).symm
      rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero _ hden_r)]
      have hadd : M - d r + d r = M := Nat.sub_add_cancel (hle r)
      calc (∏ i ∈ K.erase r, (a r - a i)) ^ d r * (∏ j ∈ L.erase r, (a r - a j)) ^ (M - d r) *
            (∏ j ∈ L.erase r, (a r - a j)) ^ d r
          = (∏ i ∈ K.erase r, (a r - a i)) ^ d r *
              ((∏ j ∈ L.erase r, (a r - a j)) ^ (M - d r) *
                (∏ j ∈ L.erase r, (a r - a j)) ^ d r) := by ring
        _ = (∏ j ∈ L.erase r, (a r - a j)) ^ M * (∏ i ∈ K.erase r, (a r - a i)) ^ d r := by
              rw [← pow_add, hadd, mul_comm]
    have hterm_r : ∀ r : Fin n,
        (Polynomial.X * Polynomial.C (∏ i ∈ K.erase r, (a r - a i))) ^ d r *
          Polynomial.C (∏ j ∈ L.erase r, (a r - a j)) ^ (M - d r) =
        Polynomial.C ((∏ j ∈ L.erase r, (a r - a j)) ^ M) *
          (Polynomial.X * Polynomial.C ((∏ i ∈ K.erase r, (a r - a i)) /
            (∏ j ∈ L.erase r, (a r - a j)))) ^ d r := by
      intro r
      rw [mul_pow, mul_pow, mul_assoc, hden_split r]
      have hcpow :
          Polynomial.C (((∏ i ∈ K.erase r, (a r - a i)) / (∏ j ∈ L.erase r, (a r - a j))) ^ d r) =
          Polynomial.C ((∏ i ∈ K.erase r, (a r - a i)) / (∏ j ∈ L.erase r, (a r - a j))) ^ d r :=
        map_pow Polynomial.C _ _
      rw [hcpow]
      ring
    have houter :
        (∏ r : Fin n,
          (Polynomial.X * ∏ i ∈ K.erase r, Polynomial.C (a r - a i)) ^ d r *
            (∏ j ∈ L.erase r, Polynomial.C (a r - a j)) ^ (M - d r)) =
        (∏ r : Fin n, Polynomial.C ((∏ j ∈ L.erase r, (a r - a j)) ^ M)) *
        (∏ r : Fin n, (Polynomial.X * Polynomial.C ((∏ i ∈ K.erase r, (a r - a i)) /
          (∏ j ∈ L.erase r, (a r - a j)))) ^ d r) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← map_prod Polynomial.C, ← map_prod Polynomial.C]
      exact hterm_r r
    rw [houter]
    rw [← map_prod Polynomial.C, show (∏ r : Fin n, (∏ j ∈ L.erase r, (a r - a j)) ^ M) =
      cDen from rfl]
    rw [hsplit_univ (fun r => (Polynomial.X * Polynomial.C ((∏ i ∈ K.erase r, (a r - a i)) /
      (∏ j ∈ L.erase r, (a r - a j)))) ^ d r)]
    have hpart1 : ∏ r ∈ K ∪ L,
        (Polynomial.X * Polynomial.C ((∏ i ∈ K.erase r, (a r - a i)) /
          (∏ j ∈ L.erase r, (a r - a j)))) ^ d r =
        Polynomial.X ^ degCore * Polynomial.C cCore := by
      have hcongr : ∏ r ∈ K ∪ L,
          (Polynomial.X * Polynomial.C ((∏ i ∈ K.erase r, (a r - a i)) /
            (∏ j ∈ L.erase r, (a r - a j)))) ^ d r =
          ∏ r ∈ K ∪ L,
            (Polynomial.X ^ mStar r *
              Polynomial.C (((∏ i ∈ K.erase r, (a r - a i)) /
                (∏ j ∈ L.erase r, (a r - a j))) ^ mStar r)) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [hd.2 r hr, mul_pow, ← map_pow]
      rw [hcongr, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, ← map_prod]
    have hpart2 : ∏ r ∈ (K ∪ L)ᶜ,
        (Polynomial.X * Polynomial.C ((∏ i ∈ K.erase r, (a r - a i)) /
          (∏ j ∈ L.erase r, (a r - a j)))) ^ d r =
        ∏ r ∈ (K ∪ L)ᶜ, (Polynomial.X * Polynomial.C (zoomRatio r)) ^ d r := by
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [hratio_eq r (Finset.mem_compl.mp hr)]
    rw [hpart1, hpart2]
    ring
  rw [hpoly_eq] at hcoeff0
  have hfac_ne : Polynomial.C (cDen * cCore) * Polynomial.X ^ degCore ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero hcDen_ne hcCore_ne))
      (pow_ne_zero _ Polynomial.X_ne_zero)
  have hproj_poly_zero :
      MvPolynomial.aeval (fun r => Polynomial.X * Polynomial.C (zoomRatio r))
        (proj (K ∪ L) mStar p) = 0 :=
    (mul_eq_zero.mp hcoeff0).resolve_left hfac_ne
  exact hne hproj_poly_zero

/-- **Lemma 13 (Zoom Lemma)**: Let `a : Fin n → F` be injective abscissas, `K, L ⊆ Fin n`,
`p ∈ F[x_1, ..., x_n]`, and `m*` a `(K, L)`-unminored monomial in `p`. If the `(K ∪ L)`-projection
`proj (K ∪ L) m* p` is nonzero at `zoomPoint a K L z` for some `z : F`, then `RFE_{|L|}^{|K|}` hits
`p`. -/
theorem lemma13_zoom {a : Fin n → F} (ha : Function.Injective a)
    {K L : Finset (Fin n)} {mStar : Fin n →₀ ℕ} {p : MvPolynomial (Fin n) F}
    (hunm : IsUnminored K L mStar p) {z : F}
    (hne : MvPolynomial.aeval (zoomPoint a K L z) (proj (K ∪ L) mStar p) ≠ 0) :
    rfeHits a K.card L.card p := by
  refine lemma13_zoom_poly ha hunm ?_
  intro hpoly
  apply hne
  have hev := congrArg (Polynomial.evalRingHom z) hpoly
  rw [map_zero] at hev
  have hcomm :
      Polynomial.evalRingHom z
        (MvPolynomial.aeval
          (fun r => Polynomial.X *
            Polynomial.C ((∏ i' ∈ K \ L, (a r - a i')) / (∏ i' ∈ L \ K, (a r - a i'))))
          (proj (K ∪ L) mStar p)) =
      MvPolynomial.aeval (zoomPoint a K L z) (proj (K ∪ L) mStar p) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    congr 1
    · ext c
      simp only [RingHom.comp_apply, Polynomial.algebraMap_eq, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Algebra.algebraMap_self, RingHom.id_apply]
    · funext r
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, zoomPoint, mul_div_assoc]
  rw [hcomm] at hev
  exact hev

/-- Iterated partial derivative with respect to a finset `L` of variables. -/
@[expose] noncomputable def pderivFinset (L : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    MvPolynomial (Fin n) F :=
  L.toList.foldr (fun i q => MvPolynomial.pderiv i q) p

/-- Fold expansion of `pderivFinset`. -/
theorem pderivFinset_eq_fold (L : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    pderivFinset L p = L.toList.foldr (fun i q => MvPolynomial.pderiv i q) p :=
  rfl

/-- Zero-substitution of all variables in a finset `K`. -/
@[expose] noncomputable def evalZeroOn (K : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    MvPolynomial (Fin n) F :=
  MvPolynomial.aeval (fun i => if i ∈ K then 0 else MvPolynomial.X i) p

/-- Evaluation formula for `evalZeroOn`. -/
theorem evalZeroOn_apply (K : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    evalZeroOn K p = MvPolynomial.aeval (fun i => if i ∈ K then 0 else MvPolynomial.X i) p :=
  rfl

/-- A polynomial `p` is multilinear when every variable has degree at most `1` in `p`. -/
@[expose] def IsMultilinear (p : MvPolynomial (Fin n) F) : Prop :=
  ∀ i : Fin n, p.degreeOf i ≤ 1

/-- Coefficient formula for `evalZeroOn K p`. -/
theorem coeff_evalZeroOn (K : Finset (Fin n)) (p : MvPolynomial (Fin n) F) (d : Fin n →₀ ℕ) :
    (evalZeroOn K p).coeff d = if ∀ i ∈ K, d i = 0 then p.coeff d else 0 := by
  classical
  rw [evalZeroOn, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.coeff_sum]
  have hterm : ∀ m ∈ p.support,
      (MvPolynomial.C (p.coeff m) * m.prod fun i e =>
        (if i ∈ K then (0 : MvPolynomial (Fin n) F) else MvPolynomial.X i) ^ e).coeff d =
      if (∀ i ∈ K, m i = 0) ∧ m = d then p.coeff m else 0 := by
    intro m _
    by_cases hmK : ∀ i ∈ K, m i = 0
    · have hprod : (m.prod fun i e =>
          (if i ∈ K then (0 : MvPolynomial (Fin n) F) else MvPolynomial.X i) ^ e) =
          MvPolynomial.monomial m 1 := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
        refine Finsupp.prod_congr fun i hi => ?_
        have hiK : i ∉ K := fun h => (Finsupp.mem_support_iff.mp hi) (hmK i h)
        rw [ite_eq_right hiK]
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      by_cases hmd : m = d
      · rw [ite_eq_left hmd, ite_eq_left ⟨hmK, hmd⟩]
      · rw [ite_eq_right hmd, ite_eq_right (fun h => hmd h.2)]
    · push Not at hmK
      rcases hmK with ⟨i, hiK, hmi⟩
      have hprod0 : (m.prod fun j e =>
          (if j ∈ K then (0 : MvPolynomial (Fin n) F) else MvPolynomial.X j) ^ e) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmi) ?_
        rw [ite_eq_left hiK, zero_pow hmi]
      rw [hprod0, mul_zero]
      have hnot : ¬ ((∀ j ∈ K, m j = 0) ∧ m = d) := fun h => hmi (h.1 i hiK)
      rw [ite_eq_right hnot]
      rfl
  have hsum :
      ∑ x ∈ p.support,
          ((algebraMap F (MvPolynomial (Fin n) F)) (p.coeff x) *
            ∏ i ∈ x.support,
              (if i ∈ K then (0 : MvPolynomial (Fin n) F) else MvPolynomial.X i) ^ x i).coeff d =
      ∑ x ∈ p.support, if (∀ i ∈ K, x i = 0) ∧ x = d then p.coeff x else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.algebraMap_eq]
    exact hterm m hm
  rw [hsum]
  split_ifs with hdK
  · by_cases hdmem : d ∈ p.support
    · rw [Finset.sum_eq_single d]
      · rw [ite_eq_left ⟨hdK, rfl⟩]
      · intro m _ hne
        rw [ite_eq_right (fun h => hne h.2)]
      · intro hnot
        exact absurd hdmem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hdmem]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [ite_eq_right (fun (h : (∀ i ∈ K, m i = 0) ∧ m = d) => hdmem (h.2 ▸ hm))]
  · refine Finset.sum_eq_zero fun m _ => ?_
    rw [ite_eq_right (fun (h : (∀ i ∈ K, m i = 0) ∧ m = d) => hdK (h.2 ▸ h.1))]

/-- Coefficient of a single partial derivative of a multilinear polynomial. -/
theorem coeff_pderiv_of_isMultilinear {p : MvPolynomial (Fin n) F} (hp : IsMultilinear p)
    (i : Fin n) (d : Fin n →₀ ℕ) :
    (MvPolynomial.pderiv i p).coeff d =
      if d i = 0 then p.coeff (d + Finsupp.single i 1) else 0 := by
  rw [MvPolynomial.coeff_pderiv]
  split_ifs with hdi
  · rw [hdi, Nat.cast_zero, zero_add, mul_one]
  · have hgt : 1 < (d + Finsupp.single i (1 : ℕ)) i := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    have hcoeff0 : p.coeff (d + Finsupp.single i (1 : ℕ)) = 0 := by
      by_contra hne
      have hle : (d + Finsupp.single i (1 : ℕ)) i ≤ 1 :=
        (MvPolynomial.degreeOf_le_iff.mp (hp i)) _ (MvPolynomial.mem_support_iff.mpr hne)
      exact not_lt_of_ge hle hgt
    rw [hcoeff0, zero_mul]

/-- Partial derivative preserves multilinearity. -/
theorem isMultilinear_pderiv {p : MvPolynomial (Fin n) F} (hp : IsMultilinear p) (i : Fin n) :
    IsMultilinear (MvPolynomial.pderiv i p) := by
  intro j
  rw [MvPolynomial.degreeOf_le_iff]
  intro d hd
  rw [MvPolynomial.mem_support_iff, coeff_pderiv_of_isMultilinear hp] at hd
  split_ifs at hd with hdi
  · have hle : (d + Finsupp.single i (1 : ℕ)) j ≤ 1 :=
      (MvPolynomial.degreeOf_le_iff.mp (hp j)) _ (MvPolynomial.mem_support_iff.mpr hd)
    rw [Finsupp.add_apply] at hle
    exact (Nat.le_add_right _ _).trans hle
  · exact absurd rfl hd

/-- Helper for iterated partial derivatives along a duplicate-free list. -/
private theorem coeff_foldr_pderiv_of_isMultilinear :
    ∀ (l : List (Fin n)) (_hl : l.Nodup) {p : MvPolynomial (Fin n) F} (_hp : IsMultilinear p)
      (d : Fin n →₀ ℕ),
      (l.foldr (fun i q => MvPolynomial.pderiv i q) p).coeff d =
        if ∀ j ∈ l, d j = 0 then p.coeff (d + (l.map fun j => Finsupp.single j 1).sum) else 0
  | [], _, p, _, d => by
    simp only [List.foldr_nil, List.not_mem_nil, false_implies, implies_true, ↓reduceIte,
      List.map_nil, List.sum_nil, add_zero]
  | i :: l, hl, p, hp, d => by
    rw [List.nodup_cons] at hl
    have hmult_tail : IsMultilinear (l.foldr (fun j q => MvPolynomial.pderiv j q) p) := by
      clear hl
      induction l with
      | nil => exact hp
      | cons j t ih => exact isMultilinear_pderiv ih j
    rw [List.foldr_cons, coeff_pderiv_of_isMultilinear hmult_tail,
      coeff_foldr_pderiv_of_isMultilinear l hl.2 hp]
    by_cases hdi : d i = 0
    · rw [ite_eq_left hdi]
      by_cases hdl : ∀ j ∈ l, d j = 0
      · have hdl' : ∀ j ∈ l, (d + Finsupp.single i (1 : ℕ)) j = 0 := by
          intro j hj
          have hij : j ≠ i := fun h => hl.1 (h ▸ hj)
          rw [Finsupp.add_apply, hdl j hj, Finsupp.single_eq_of_ne hij, add_zero]
        rw [ite_eq_left hdl', ite_eq_left (by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact hdi
          · exact hdl j hj')]
        simp only [List.map_cons, List.sum_cons, add_assoc]
      · have hdl' : ¬ ∀ j ∈ l, (d + Finsupp.single i (1 : ℕ)) j = 0 := by
          intro h
          apply hdl
          intro j hj
          have hij : j ≠ i := fun heq => hl.1 (heq ▸ hj)
          have := h j hj
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, add_zero] at this
          exact this
        rw [ite_eq_right hdl',
          ite_eq_right (fun h => hdl fun j hj => h j (List.mem_cons_of_mem _ hj))]
    · rw [ite_eq_right hdi, ite_eq_right (fun h => hdi (h i List.mem_cons_self))]

/-- Coefficient formula for `pderivFinset L p` when `p` is multilinear. -/
theorem coeff_pderivFinset_of_isMultilinear {p : MvPolynomial (Fin n) F} (hp : IsMultilinear p)
    (L : Finset (Fin n)) (d : Fin n →₀ ℕ) :
    (pderivFinset L p).coeff d =
      if ∀ j ∈ L, d j = 0 then p.coeff (d + ∑ j ∈ L, Finsupp.single j 1) else 0 := by
  rw [pderivFinset, coeff_foldr_pderiv_of_isMultilinear L.toList L.nodup_toList hp d]
  have hmem : (∀ j ∈ L.toList, d j = 0) ↔ (∀ j ∈ L, d j = 0) :=
    ⟨fun h j hj => h j (Finset.mem_toList.mpr hj), fun h j hj => h j (Finset.mem_toList.mp hj)⟩
  have hsum : (L.toList.map fun j => Finsupp.single j 1).sum = ∑ j ∈ L, Finsupp.single j 1 := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum]
  by_cases h : ∀ j ∈ L, d j = 0
  · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hmem.mp h')), ite_eq_right h]

/-- For a multilinear polynomial `p` and sets `K, L ⊆ Fin n`, taking `L`-partial
derivatives and setting `K` to zero equals the `(K ∪ L)`-projection onto `∏_{j ∈ L} x_j`. -/
theorem evalZeroOn_pderivFinset_eq_proj {p : MvPolynomial (Fin n) F} (hp : IsMultilinear p)
    (K L : Finset (Fin n)) :
    evalZeroOn K (pderivFinset L p) = proj (K ∪ L) (∑ j ∈ L, Finsupp.single j 1) p := by
  ext d
  rw [coeff_evalZeroOn, coeff_pderivFinset_of_isMultilinear hp, coeff_proj_of_supported]
  · by_cases hKL : ∀ i ∈ K ∪ L, d i = 0
    · have hK : ∀ i ∈ K, d i = 0 := fun i hi => hKL i (Finset.mem_union_left L hi)
      have hL : ∀ j ∈ L, d j = 0 := fun j hj => hKL j (Finset.mem_union_right K hj)
      rw [ite_eq_left hK, ite_eq_left hL, ite_eq_left hKL, add_comm]
    · rw [ite_eq_right hKL]
      by_cases hK : ∀ i ∈ K, d i = 0
      · have hnotL : ¬ ∀ j ∈ L, d j = 0 := fun hL => hKL fun i hi =>
          (Finset.mem_union.mp hi).elim (hK i) (hL i)
        rw [ite_eq_left hK, ite_eq_right hnotL]
      · rw [ite_eq_right hK]
  · intro i hi
    simp only [finsupp_finset_sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : j ≠ i := fun heq => hi (Finset.mem_union_right K (heq ▸ hj))
    exact Finsupp.single_eq_of_ne hne.symm

/-- **Lemma 16 (Disjoint Multilinear Zoom Lemma)**: Let `p` be a multilinear polynomial and let
`K, L ⊆ Fin n` be disjoint subsets. If `evalZeroOn K (pderivFinset L p)` does not vanish at
`zoomPoint a K L z` for some `z : F`, then `RFE_{|L|}^{|K|}` hits `p`. -/
theorem lemma16_zoom_multilinear {a : Fin n → F} (ha : Function.Injective a)
    {p : MvPolynomial (Fin n) F} (hp : IsMultilinear p)
    {K L : Finset (Fin n)} (hdisj : Disjoint K L) {z : F}
    (hne : MvPolynomial.aeval (zoomPoint a K L z) (evalZeroOn K (pderivFinset L p)) ≠ 0) :
    rfeHits a K.card L.card p := by
  let mStar : Fin n →₀ ℕ := ∑ j ∈ L, Finsupp.single j 1
  have hmStar_apply : ∀ r : Fin n, mStar r = if r ∈ L then 1 else 0 := by
    intro r
    simp only [mStar, finsupp_finset_sum_apply]
    by_cases hr : r ∈ L
    · rw [ite_eq_left hr, Finset.sum_eq_single r]
      · exact Finsupp.single_eq_same
      · intro j _ hne'; exact Finsupp.single_eq_of_ne hne'.symm
      · intro hnot; exact absurd hr hnot
    · rw [ite_eq_right hr]
      exact Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne (fun h => hr (h ▸ hj))
  have hunm : IsUnminored K L mStar p := by
    refine ⟨fun r hr => by
        rw [hmStar_apply, ite_eq_right (fun h => hr (Finset.mem_union_right K h))],
      fun d hd => ?_⟩
    by_cases hsame : ∀ r ∈ K ∪ L, d r = mStar r
    · exact Or.inl hsame
    · right
      push Not at hsame
      rcases hsame with ⟨r, hrKL, hdr⟩
      rcases Finset.mem_union.mp hrKL with hrK | hrL
      · left
        refine ⟨r, hrK, ?_⟩
        have hrL : r ∉ L := Finset.disjoint_left.mp hdisj hrK
        rw [hmStar_apply, ite_eq_right hrL] at hdr ⊢
        exact Nat.pos_of_ne_zero hdr
      · right
        refine ⟨r, hrL, ?_⟩
        rw [hmStar_apply, ite_eq_left hrL] at hdr ⊢
        have hle : d r ≤ 1 := (MvPolynomial.degreeOf_le_iff.mp (hp r)) d hd
        omega
  rw [evalZeroOn_pderivFinset_eq_proj hp K L] at hne
  exact lemma13_zoom ha hunm hne

end Papers.lipics_itcs_2022_119

