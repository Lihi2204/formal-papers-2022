module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zahraa Mohsen and Hussein Mourtada,
"Neighborly partitions and the numerators of Rogers-Ramanujan identities",
arXiv:2201.02481v1 (2022-01-07), https://arxiv.org/abs/2201.02481.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularElement
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Weighted Monomial Quotients, Hilbert-Poincare Series, and One-Step Polarization

This module develops the positive-weight monomial-ideal quotient theory and one-step square
polarization regular-element theorem underlying Section 2.3 of Zahraa Mohsen and Hussein Mourtada,
*Neighborly partitions and the numerators of Rogers-Ramanujan identities* (`arXiv:2201.02481v1`).

## Main declarations

* `Papers.arxiv_2201_02481.isHomogeneous_weightedHomogeneousSubmodule_of_isMonomialIdeal`,
  `Papers.arxiv_2201_02481.isInternal_quotientPiece_weighted_of_isMonomialIdeal`,
  `Papers.arxiv_2201_02481.gradedAlgebraWeightedMonomialQuotient`: weighted homogeneity.
* `Papers.arxiv_2201_02481.quotientPieceMonomialBasis`,
  `Papers.arxiv_2201_02481.finrank_quotientPiece_weighted_of_isMonomialIdeal`: monomial basis.
* `Papers.arxiv_2201_02481.hilbertPoincareSeries`, `Papers.arxiv_2201_02481.polarizeExpAt`,
  `Papers.arxiv_2201_02481.isLeftRegular_mk_X_none_sub_X_some_polarize`,
  `Papers.arxiv_2201_02481.hilbertPoincareSeries_polarize_step`: Hilbert-Poincare polarization.

## Source correspondence

* Section 2.3 (`arXiv:2201.02481v1`, `main.tex` lines 345–350, 392–399):
  `Papers.arxiv_2201_02481.isInternal_quotientPiece_weighted_of_isMonomialIdeal`,
  `Papers.arxiv_2201_02481.quotientPieceMonomialBasis`,
  `Papers.arxiv_2201_02481.finrank_quotientPiece_weighted_of_isMonomialIdeal`,
  `Papers.arxiv_2201_02481.hilbertPoincareSeries`.
* Section 2.3 (`arXiv:2201.02481v1`, `main.tex` lines 362–374, Herzog-Hibi Corollary 1.6.3):
  `Papers.arxiv_2201_02481.polarizeExpAt`,
  `Papers.arxiv_2201_02481.isLeftRegular_mk_X_none_sub_X_some_polarize`,
  `Papers.arxiv_2201_02481.polarizeStepQuotientPieceEquiv`,
  `Papers.arxiv_2201_02481.hilbertPoincareSeries_polarize_step`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02481

open MvPolynomial TauCeti.GradedAlgebra
open scoped PowerSeries PowerSeries.WithPiTopology

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-! ### 1. Weighted homogeneity and graded quotient algebra for monomial ideals -/

/-- Every monomial ideal `I` of `MvPolynomial σ K` is homogeneous for
`weightedHomogeneousSubmodule K w`. -/
theorem isHomogeneous_weightedHomogeneousSubmodule_of_isMonomialIdeal
    {σ M K : Type*} [DecidableEq M] [AddCommMonoid M] [CommSemiring K]
    (w : σ → M) {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) :
    I.IsHomogeneous (weightedHomogeneousSubmodule K w) := by
  rw [hI.eq_span_monomial]
  refine Ideal.homogeneous_span (weightedHomogeneousSubmodule K w) _ fun _ ⟨d, _, hd⟩ ↦ ?_
  exact hd ▸ ⟨Finsupp.weight w d, isWeightedHomogeneous_monomial w d 1 rfl⟩

/-- Descended pieces `quotientPiece (weightedHomogeneousSubmodule K w) I` form an internal direct
sum for any monomial ideal `I`. -/
theorem isInternal_quotientPiece_weighted_of_isMonomialIdeal
    {σ M K : Type*} [DecidableEq M] [AddCommMonoid M] [CommRing K]
    (w : σ → M) {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) :
    DirectSum.IsInternal (quotientPiece (weightedHomogeneousSubmodule K w) I) :=
  isInternal_quotientPiece (weightedHomogeneousSubmodule K w) I
    (isHomogeneous_weightedHomogeneousSubmodule_of_isMonomialIdeal w hI)

/-- Induced `GradedAlgebra` structure on `MvPolynomial σ K ⧸ I` for a monomial ideal `I`. -/
@[instance_reducible]
noncomputable def gradedAlgebraWeightedMonomialQuotient
    {σ M K : Type*} [DecidableEq M] [AddCommMonoid M] [CommRing K]
    (w : σ → M) {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) :
    GradedAlgebra (quotientPiece (weightedHomogeneousSubmodule K w) I) :=
  gradedAlgebraQuotientPiece (weightedHomogeneousSubmodule K w) I
    (isHomogeneous_weightedHomogeneousSubmodule_of_isMonomialIdeal w hI)

/-! ### 2. Finite weight fibers, standard-monomial basis, and `Module.finrank` -/

private lemma mapDomain_apply_of_injective {σ τ : Type*} {f : σ → τ}
    (hf : Function.Injective f) (d : σ →₀ ℕ) (a : σ) : (d.mapDomain f) (f a) = d a :=
  Finsupp.mapDomain_apply' Set.univ d (Set.subset_univ _) hf.injOn (Set.mem_univ a)

private lemma weight_mapDomain {σ τ M : Type*} [AddCommMonoid M] (w : τ → M) (f : σ → τ)
    (d : σ →₀ ℕ) : Finsupp.weight w (d.mapDomain f) = Finsupp.weight (w ∘ f) d := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _)

/-- Positive weights `w : σ → ℕ` with finite sublevel sets have finite weight fibers. -/
theorem finite_weight_eq {σ : Type*} {w : σ → ℕ} (hw_pos : ∀ v, 0 < w v)
    (hw_fin : ∀ m, {v : σ | w v ≤ m}.Finite) (h : ℕ) :
    {d : σ →₀ ℕ | Finsupp.weight w d = h}.Finite := by
  let S : Set σ := {v : σ | w v ≤ h}; let _ : Finite S := (hw_fin h).to_subtype
  have hS_fin : {e : S →₀ ℕ | Finsupp.weight (w ∘ Subtype.val) e = h}.Finite :=
    Finsupp.finite_of_nat_weight_eq (w ∘ Subtype.val) (fun v ↦ (hw_pos v.1).ne') h
  refine (hS_fin.image (Finsupp.mapDomain Subtype.val)).subset fun d hd ↦ ?_
  classical
  have hsupp : ∀ v ∈ d.support, v ∈ S := fun v hv ↦
    (Finsupp.le_weight_of_ne_zero' (w := w) (Finsupp.mem_support_iff.mp hv)).trans_eq hd
  let e : S →₀ ℕ := d.subtypeDomain (· ∈ S)
  have hmap : e.mapDomain Subtype.val = d := by
    ext v; by_cases hv : v ∈ S
    · exact mapDomain_apply_of_injective Subtype.val_injective e ⟨v, hv⟩
    · rw [Finsupp.mapDomain_of_notMem_range,
        Finsupp.notMem_support_iff.mp fun hds ↦ hv (hsupp v hds)]
      rintro ⟨⟨_, hu⟩, rfl⟩; exact hv hu
  exact ⟨e, by change Finsupp.weight _ e = h; rw [← weight_mapDomain, hmap]; exact hd, hmap⟩

/-- Exponents of weight `h` with `monomial d 1 ∉ I` form a finite set under positive weights. -/
theorem finite_weight_notMem {σ K : Type*} [CommSemiring K] {w : σ → ℕ} (hw_pos : ∀ v, 0 < w v)
    (hw_fin : ∀ m, {v : σ | w v ≤ m}.Finite) (I : Ideal (MvPolynomial σ K)) (h : ℕ) :
    {d : σ →₀ ℕ | Finsupp.weight w d = h ∧ monomial d (1 : K) ∉ I}.Finite :=
  (finite_weight_eq hw_pos hw_fin h).subset fun _ hd ↦ hd.1

/-- Under positive weights with finite sublevel sets, `weightedHomogeneousSubmodule K w h` is
`Module.Finite`. -/
theorem moduleFinite_weightedHomogeneousSubmodule (K : Type*) [CommSemiring K] {σ : Type*}
    {w : σ → ℕ} (hw_pos : ∀ v, 0 < w v) (hw_fin : ∀ m, {v : σ | w v ≤ m}.Finite) (h : ℕ) :
    Module.Finite K (weightedHomogeneousSubmodule K w h) := by
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  let _ : Finite {d : σ →₀ ℕ | Finsupp.weight w d = h} :=
    (finite_weight_eq hw_pos hw_fin h).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K {d | Finsupp.weight w d = h})

/-- Under positive finite weights, `quotientPiece (weightedHomogeneousSubmodule K w) I h` is
`Module.Finite`. -/
theorem moduleFinite_quotientPiece_weighted (K : Type*) [CommRing K] {σ : Type*} {w : σ → ℕ}
    (hw_pos : ∀ v, 0 < w v) (hw_fin : ∀ m, {v : σ | w v ≤ m}.Finite)
    (I : Ideal (MvPolynomial σ K)) (h : ℕ) :
    Module.Finite K (quotientPiece (weightedHomogeneousSubmodule K w) I h) := by
  have _ := moduleFinite_weightedHomogeneousSubmodule K hw_pos hw_fin h; infer_instance

/-- Index subtype of standard monomials of `w`-weight `h` outside `I`. -/
abbrev StandardWeightIdx {σ M K : Type*} [AddCommMonoid M] [CommSemiring K] (w : σ → M)
    (I : Ideal (MvPolynomial σ K)) (h : M) : Type _ :=
  {d : σ →₀ ℕ // Finsupp.weight w d = h ∧ monomial d (1 : K) ∉ I}

private noncomputable def stdCoeffMap {σ M K : Type*} [AddCommMonoid M] [CommRing K]
    (w : σ → M) (I : Ideal (MvPolynomial σ K)) (h : M) :
    MvPolynomial σ K →ₗ[K] (StandardWeightIdx w I h →₀ K) where
  toFun p := Finsupp.comapDomain Subtype.val p.coeff Subtype.val_injective.injOn
  map_add' p q := by ext d; simp [Finsupp.comapDomain_apply, AddMonoidAlgebra.coeff_add]
  map_smul' r p := by ext d; exact MvPolynomial.coeff_smul d r p

private lemma stdCoeffMap_apply {σ M K : Type*} [AddCommMonoid M] [CommRing K] (w : σ → M)
    (I : Ideal (MvPolynomial σ K)) (h : M) (p : MvPolynomial σ K) (d : StandardWeightIdx w I h) :
    stdCoeffMap w I h p d = p.coeff d.1 :=
  Finsupp.comapDomain_apply Subtype.val p.coeff Subtype.val_injective.injOn d

private noncomputable def stdMonomialLift {σ M K : Type*} [AddCommMonoid M] [CommRing K]
    (w : σ → M) (I : Ideal (MvPolynomial σ K)) (h : M) :
    (StandardWeightIdx w I h →₀ K) →ₗ[K] quotientPiece (weightedHomogeneousSubmodule K w) I h :=
  Finsupp.lsum K fun d ↦ (((Ideal.Quotient.mkₐ K I).toLinearMap.comp (monomial d.1)).codRestrict
    (quotientPiece (weightedHomogeneousSubmodule K w) I h) fun r ↦
    mk_mem_quotientPiece _ I (isWeightedHomogeneous_monomial w d.1 r d.2.1))

private noncomputable def quotientStdCoeffMap {σ M K : Type*} [AddCommMonoid M] [CommRing K]
    (w : σ → M) {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (h : M) :
    quotientPiece (weightedHomogeneousSubmodule K w) I h →ₗ[K] (StandardWeightIdx w I h →₀ K) where
  toFun x := QuotientAddGroup.lift I.toAddSubgroup (stdCoeffMap w I h).toAddMonoidHom (fun p hp ↦ by
    ext d; rw [LinearMap.toAddMonoidHom_coe, stdCoeffMap_apply, Finsupp.zero_apply]
    exact not_not.mp fun hne ↦ d.2.2 (hI.mem_iff.mp hp d.1 (mem_support_iff.mpr hne))) x.1
  map_add' x y := map_add _ x.1 y.1
  map_smul' r x := by
    obtain ⟨p, _, hpx⟩ := (mem_quotientPiece_iff (weightedHomogeneousSubmodule K w) I).mp x.2
    have hrx : (r • x).1 = Ideal.Quotient.mk I (r • p) := by
      rw [SetLike.val_smul, ← hpx, ← Ideal.Quotient.mkₐ_eq_mk K I, map_smul,
        Ideal.Quotient.mkₐ_eq_mk]
    change _ = r • _; rw [hrx, ← hpx]; exact (stdCoeffMap w I h).map_smul r p

/-- Standard-monomial `K`-linear equivalence between the `h`-graded quotient piece of a monomial
ideal `I` and finitely supported functions on `StandardWeightIdx w I h`. -/
noncomputable def quotientPieceEquivFinsupp {σ M K : Type*} [AddCommMonoid M] [CommRing K]
    (w : σ → M) {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (h : M) :
    quotientPiece (weightedHomogeneousSubmodule K w) I h ≃ₗ[K] (StandardWeightIdx w I h →₀ K) :=
  LinearEquiv.ofLinearMap (quotientStdCoeffMap w hI h) (stdMonomialLift w I h)
    (by
      apply Finsupp.lhom_ext; intro d' r; ext d; classical
      change quotientStdCoeffMap w hI h (stdMonomialLift w I h (Finsupp.single d' r)) d =
        Finsupp.single d' r d
      rw [stdMonomialLift, Finsupp.lsum_single]
      change stdCoeffMap w I h (monomial d'.1 r) d = Finsupp.single d' r d
      rw [stdCoeffMap_apply, coeff_monomial, Finsupp.single_apply]
      by_cases hd : d' = d
      · subst hd; simp
      · simp [hd, show d'.1 ≠ d.1 from fun hv ↦ hd (Subtype.ext hv)])
    (by
      ext x; obtain ⟨p, hp, hpx⟩ :=
        (mem_quotientPiece_iff (weightedHomogeneousSubmodule K w) I).mp x.2
      have htf : quotientStdCoeffMap w hI h x = stdCoeffMap w I h p := by
        rw [show x = ⟨Ideal.Quotient.mk I p, hpx ▸ x.2⟩ from Subtype.ext hpx.symm]; rfl
      change (stdMonomialLift w I h (quotientStdCoeffMap w hI h x) : MvPolynomial σ K ⧸ I) = x.1
      rw [htf]; set c := stdCoeffMap w I h p; let q := c.sum fun d r ↦ monomial d.1 r
      have hlift : (stdMonomialLift w I h c : MvPolynomial σ K ⧸ I) = Ideal.Quotient.mk I q := by
        change ((c.sum fun d r ↦ _) : quotientPiece _ I h).1 = Ideal.Quotient.mk I q
        simp only [Finsupp.sum, Submodule.coe_sum, q, map_sum]; rfl
      rw [hlift, ← hpx, Ideal.Quotient.eq]; refine hI.mem_iff.mpr fun m hm ↦ ?_; by_contra hm_notI
      have hqc : q.coeff m = ∑ d ∈ c.support, (monomial d.1 (c d)).coeff m := by
        simp only [q, Finsupp.sum, coeff_sum]
      have hpm_ne : (q - p).coeff m ≠ 0 := mem_support_iff.mp hm; rw [coeff_sub] at hpm_ne
      have hwt : Finsupp.weight w m = h := by
        by_cases hpc : p.coeff m ≠ 0
        · exact hp hpc
        · push Not at hpc; rw [hpc, sub_zero, hqc] at hpm_ne
          obtain ⟨d, _, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpm_ne
          classical rw [coeff_monomial] at hd_ne
          split_ifs at hd_ne with hdm
          · exact hdm ▸ d.2.1
          · exact False.elim (hd_ne rfl)
      let d₀ : StandardWeightIdx w I h := ⟨m, hwt, hm_notI⟩
      have hqm : q.coeff m = p.coeff m := by
        classical
        rw [hqc]; by_cases hd₀ : d₀ ∈ c.support
        · rw [Finset.sum_eq_single d₀ (fun d _ hdd₀ ↦ ?_) (fun hn ↦ False.elim (hn hd₀))]
          · simp [coeff_monomial, d₀, c, stdCoeffMap_apply]
          · rw [coeff_monomial, ite_eq_right_iff]
            intro hv; change d.1 = d₀.1 at hv; exact False.elim (hdd₀ (Subtype.ext hv))
        · rw [Finset.sum_eq_zero fun d hd_supp ↦ ?_]
          · simpa [c, stdCoeffMap_apply, d₀] using (Finsupp.notMem_support_iff.mp hd₀).symm
          · rw [coeff_monomial, ite_eq_right_iff]
            intro hv; change d.1 = d₀.1 at hv; exact False.elim (hd₀ (Subtype.ext hv ▸ hd_supp))
      exact hpm_ne (sub_eq_zero.mpr hqm))

/-- Standard-monomial `K`-basis of `quotientPiece (weightedHomogeneousSubmodule K w) I h`. -/
noncomputable def quotientPieceMonomialBasis {σ M K : Type*} [AddCommMonoid M] [CommRing K]
    (w : σ → M) {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (h : M) :
    Module.Basis (StandardWeightIdx w I h) K
      (quotientPiece (weightedHomogeneousSubmodule K w) I h) :=
  Module.Basis.ofRepr (quotientPieceEquivFinsupp w hI h)

@[simp, grind =]
theorem coe_quotientPieceMonomialBasis_apply {σ M K : Type*} [AddCommMonoid M] [CommRing K]
    (w : σ → M) {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (h : M)
    (d : StandardWeightIdx w I h) :
    (quotientPieceMonomialBasis w hI h d : MvPolynomial σ K ⧸ I) =
      Ideal.Quotient.mk I (monomial d.1 1) := by
  have h1 : quotientPieceMonomialBasis w hI h d =
      (quotientPieceEquivFinsupp w hI h).symm (Finsupp.single d 1) := by
    rw [quotientPieceMonomialBasis, Module.Basis.coe_ofRepr]
  rw [h1, quotientPieceEquivFinsupp, LinearEquiv.symm_ofLinearMap]
  change (stdMonomialLift w I h (Finsupp.single d 1) : MvPolynomial σ K ⧸ I) =
    Ideal.Quotient.mk I (monomial d.1 1)
  rw [stdMonomialLift, Finsupp.lsum_single]; rfl

/-- Any bijection between `StandardWeightIdx` sets induces a `K`-linear equivalence of pieces. -/
noncomputable def quotientPieceEquivOfStandardWeightIdxEquiv
    {σ τ M K : Type*} [AddCommMonoid M] [CommRing K] {w₁ : σ → M} {w₂ : τ → M}
    {I₁ : Ideal (MvPolynomial σ K)} {I₂ : Ideal (MvPolynomial τ K)}
    (hI₁ : IsMonomialIdeal I₁) (hI₂ : IsMonomialIdeal I₂) {h : M}
    (φ : StandardWeightIdx w₁ I₁ h ≃ StandardWeightIdx w₂ I₂ h) :
    quotientPiece (weightedHomogeneousSubmodule K w₁) I₁ h ≃ₗ[K]
      quotientPiece (weightedHomogeneousSubmodule K w₂) I₂ h :=
  (quotientPieceEquivFinsupp w₁ hI₁ h).trans
    ((Finsupp.domLCongr φ).trans (quotientPieceEquivFinsupp w₂ hI₂ h).symm)

/-- Over a field `K`, `Module.finrank` of the `h`-graded quotient piece equals the number of
exponents `d` of weight `h` with `monomial d 1 ∉ I`. -/
theorem finrank_quotientPiece_weighted_of_isMonomialIdeal {σ K : Type*} [Field K] {w : σ → ℕ}
    (hw_pos : ∀ v, 0 < w v) (hw_fin : ∀ m, {v : σ | w v ≤ m}.Finite)
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (h : ℕ) :
    Module.finrank K (quotientPiece (weightedHomogeneousSubmodule K w) I h) =
      (finite_weight_notMem hw_pos hw_fin I h).toFinset.card := by
  classical let hfin := finite_weight_notMem hw_pos hw_fin I h
  let e : StandardWeightIdx w I h ≃ hfin.toFinset :=
    { toFun := fun d ↦ ⟨d.1, hfin.mem_toFinset.mpr d.2⟩
      invFun := fun d ↦ ⟨d.1, hfin.mem_toFinset.mp d.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let _ : Fintype (StandardWeightIdx w I h) := Fintype.ofEquiv hfin.toFinset e.symm
  rw [Module.finrank_eq_card_basis (quotientPieceMonomialBasis w hI h), Fintype.card_congr e,
    Fintype.card_coe]

/-! ### 3. Univariate Hilbert-Poincare series -/

/-- The univariate Hilbert-Poincare series $\sum_{h \ge 0} (\dim_K \mathcal{A}_h) X^h$ in `R⟦X⟧`. -/
noncomputable def hilbertPoincareSeries (K : Type*) [Field K] (R : Type*) [CommRing R]
    {A : Type*} [CommRing A] [Algebra K A] (𝒜 : ℕ → Submodule K A) : R⟦X⟧ :=
  PowerSeries.mk fun h ↦ (Module.finrank K (𝒜 h) : R)

theorem hilbertPoincareSeries_def (K : Type*) [Field K] (R : Type*) [CommRing R]
    {A : Type*} [CommRing A] [Algebra K A] (𝒜 : ℕ → Submodule K A) :
    hilbertPoincareSeries K R 𝒜 = PowerSeries.mk fun h ↦ (Module.finrank K (𝒜 h) : R) := by rfl

@[simp, grind =]
theorem coeff_hilbertPoincareSeries (K : Type*) [Field K] (R : Type*) [CommRing R]
    {A : Type*} [CommRing A] [Algebra K A] (𝒜 : ℕ → Submodule K A) (h : ℕ) :
    PowerSeries.coeff h (hilbertPoincareSeries K R 𝒜) = (Module.finrank K (𝒜 h) : R) :=
  PowerSeries.coeff_mk h _

@[simp, grind =]
theorem constantCoeff_hilbertPoincareSeries (K : Type*) [Field K] (R : Type*) [CommRing R]
    {A : Type*} [CommRing A] [Algebra K A] (𝒜 : ℕ → Submodule K A) :
    PowerSeries.constantCoeff (hilbertPoincareSeries K R 𝒜) = (Module.finrank K (𝒜 0) : R) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hilbertPoincareSeries]

/-- Applying a ring homomorphism `φ : R →+* S` to `hilbertPoincareSeries K R 𝒜` yields
`hilbertPoincareSeries K S 𝒜`. -/
@[simp, grind =]
theorem map_hilbertPoincareSeries (K : Type*) [Field K] {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {A : Type*} [CommRing A] [Algebra K A] (𝒜 : ℕ → Submodule K A) :
    PowerSeries.map φ (hilbertPoincareSeries K R 𝒜) = hilbertPoincareSeries K S 𝒜 := by ext h; simp

/-- Degreewise `K`-linearly equivalent submodule families have identical Hilbert-Poincare series. -/
theorem hilbertPoincareSeries_congr {K : Type*} [Field K] (R : Type*) [CommRing R]
    {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {𝒜 : ℕ → Submodule K A} {ℬ : ℕ → Submodule K B} (e : ∀ h, 𝒜 h ≃ₗ[K] ℬ h) :
    hilbertPoincareSeries K R 𝒜 = hilbertPoincareSeries K R ℬ := by ext h; simp [(e h).finrank_eq]

/-- Variable-renaming invariance of `hilbertPoincareSeries` for monomial ideals generated by
exponent sets intertwined by `e : σ ≃ τ`. -/
theorem hilbertPoincareSeries_span_monomial_equiv (K : Type*) [Field K] (R : Type*) [CommRing R]
    {σ τ : Type*} {w₁ : σ → ℕ} {w₂ : τ → ℕ} (e : σ ≃ τ) (hw : ∀ v, w₂ (e v) = w₁ v)
    {G₁ : Set (σ →₀ ℕ)} {G₂ : Set (τ →₀ ℕ)} (hG : Finsupp.mapDomain e '' G₁ = G₂) :
    hilbertPoincareSeries K R (quotientPiece (weightedHomogeneousSubmodule K w₁)
        (Ideal.span ((fun α ↦ monomial α (1 : K)) '' G₁))) =
      hilbertPoincareSeries K R (quotientPiece (weightedHomogeneousSubmodule K w₂)
        (Ideal.span ((fun β ↦ monomial β (1 : K)) '' G₂))) := by
  set I₁ : Ideal (MvPolynomial σ K) := Ideal.span ((fun α ↦ monomial α (1 : K)) '' G₁)
  set I₂ : Ideal (MvPolynomial τ K) := Ideal.span ((fun β ↦ monomial β (1 : K)) '' G₂)
  have hmem_iff :
      ∀ d : σ →₀ ℕ, monomial (d.mapDomain e) (1 : K) ∈ I₂ ↔ monomial d (1 : K) ∈ I₁ := by
    intro d; classical
    rw [mem_ideal_span_monomial_image, mem_ideal_span_monomial_image]
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton, forall_eq, ← hG]
    refine ⟨fun ⟨_, ⟨α, hα, rfl⟩, hle⟩ ↦ ⟨α, hα, fun v ↦ ?_⟩,
      fun ⟨α, hα, hle⟩ ↦ ⟨α.mapDomain e, ⟨α, hα, rfl⟩, Finsupp.mapDomain_mono hle⟩⟩
    simpa only [mapDomain_apply_of_injective e.injective] using hle (e v)
  refine hilbertPoincareSeries_congr R fun h ↦
    quotientPieceEquivOfStandardWeightIdxEquiv (isMonomialIdeal_span_monomial_image G₁)
      (isMonomialIdeal_span_monomial_image G₂)
      { toFun := fun d ↦ ⟨d.1.mapDomain e,
          by rw [weight_mapDomain, show w₂ ∘ e = w₁ from funext hw]; exact d.2.1,
          (hmem_iff d.1).not.mpr d.2.2⟩
        invFun := fun d ↦ ⟨d.1.mapDomain e.symm, by
            have hw' : w₁ ∘ e.symm = w₂ := funext fun u ↦ by simpa using (hw (e.symm u)).symm
            rw [weight_mapDomain, hw']; exact d.2.1,
          fun hm ↦ d.2.2 (by
            have hmd : (d.1.mapDomain e.symm).mapDomain e = d.1 := by
              rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]
            exact hmd ▸ (hmem_iff _).mpr hm)⟩
        left_inv := fun d ↦ Subtype.ext <| by
          dsimp only; rw [← Finsupp.mapDomain_comp, e.symm_comp_self, Finsupp.mapDomain_id]
        right_inv := fun d ↦ Subtype.ext <| by
          dsimp only; rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id] }

/-- Unconditional `HasSum` expansion of `hilbertPoincareSeries K R 𝒜` in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_hilbertPoincareSeries (K : Type*) [Field K] (R : Type*) [CommRing R]
    [TopologicalSpace R] {A : Type*} [CommRing A] [Algebra K A] (𝒜 : ℕ → Submodule K A) :
    HasSum (fun h : ℕ ↦ PowerSeries.monomial h (Module.finrank K (𝒜 h) : R))
      (hilbertPoincareSeries K R 𝒜) := by
  simpa only [coeff_hilbertPoincareSeries] using
    PowerSeries.hasSum_of_monomials_self (hilbertPoincareSeries K R 𝒜)

/-! ### 4. One-step square polarization (`IsLeftRegular` and `(1 - X ^ w x₀)` factor) -/

/-- One-step square polarization of `α : σ →₀ ℕ` at variable `x₀ : σ`: if `α x₀ = 2`, replaces the
square at `x₀` by `1` at `some x₀` and `1` at `none`; otherwise embeds `α` via `Option.some`. -/
noncomputable def polarizeExpAt {σ : Type*} (x₀ : σ) (α : σ →₀ ℕ) : Option σ →₀ ℕ :=
  if α x₀ = 2 then (α.mapDomain Option.some - Finsupp.single (some x₀) 2) +
    Finsupp.single (some x₀) 1 + Finsupp.single none 1 else α.mapDomain Option.some

theorem polarizeExpAt_def {σ : Type*} (x₀ : σ) (α : σ →₀ ℕ) : polarizeExpAt x₀ α =
    if α x₀ = 2 then (α.mapDomain Option.some - Finsupp.single (some x₀) 2) +
      Finsupp.single (some x₀) 1 + Finsupp.single none 1 else α.mapDomain Option.some := by rfl

@[simp, grind =]
theorem polarizeExpAt_none {σ : Type*} (x₀ : σ) (α : σ →₀ ℕ) :
    polarizeExpAt x₀ α none = if α x₀ = 2 then 1 else 0 := by
  have hnone : (α.mapDomain Option.some) none = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, ⟨⟩⟩
  rw [polarizeExpAt]; split_ifs <;> simp [hnone]

@[simp, grind =]
theorem polarizeExpAt_some_self {σ : Type*} (x₀ : σ) (α : σ →₀ ℕ) :
    polarizeExpAt x₀ α (some x₀) = if α x₀ = 2 then 1 else α x₀ := by
  have hsome := mapDomain_apply_of_injective (Option.some_injective σ) α x₀
  rw [polarizeExpAt]; split_ifs with h2 <;> simp [hsome, h2]

@[simp, grind =]
theorem polarizeExpAt_some_of_ne {σ : Type*} {x₀ v : σ} (α : σ →₀ ℕ) (hv : v ≠ x₀) :
    polarizeExpAt x₀ α (some v) = α v := by
  have hsome := mapDomain_apply_of_injective (Option.some_injective σ) α v
  have hne : some v ≠ some x₀ := fun h ↦ hv (Option.some.inj h)
  rw [polarizeExpAt]; split_ifs <;> simp [hsome, Finsupp.single_eq_of_ne hne]

theorem polarizeExpAt_of_ne_two {σ : Type*} {x₀ : σ} {α : σ →₀ ℕ} (h : α x₀ ≠ 2) :
    polarizeExpAt x₀ α = α.mapDomain Option.some := by simp [polarizeExpAt, h]

@[simp, grind =] theorem polarizeExpAt_single_two {σ : Type*} (x₀ : σ) :
    polarizeExpAt x₀ (Finsupp.single x₀ 2) =
      Finsupp.single (some x₀) 1 + Finsupp.single none 1 := by
  ext u; cases u with
  | none => simp
  | some v =>
    if hv : v = x₀ then subst hv; simp
    else simp [polarizeExpAt_some_of_ne _ hv, Finsupp.single_eq_of_ne hv,
      Finsupp.single_eq_of_ne (fun h ↦ hv (Option.some.inj h) : some v ≠ some x₀)]

theorem polarizeExpAt_two_nsmul_single {σ : Type*} (x₀ : σ) :
    polarizeExpAt x₀ (2 • Finsupp.single x₀ 1) =
      Finsupp.single (some x₀) 1 + Finsupp.single none 1 := by simp

private lemma polarizeExpAt_add_single_two {σ : Type*} {x₀ : σ} {α : σ →₀ ℕ} (h2 : α x₀ = 2) :
    polarizeExpAt x₀ α + Finsupp.single (some x₀) 2 =
      α.mapDomain Option.some + Finsupp.single (some x₀) 1 + Finsupp.single none 1 := by
  ext u; cases u with
  | none =>
    have hnone : (α.mapDomain Option.some) none = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, ⟨⟩⟩
    simp [h2, hnone]
  | some v =>
    have hsome := mapDomain_apply_of_injective (Option.some_injective σ) α v
    by_cases hv : v = x₀
    · subst hv; simp [h2, hsome]
    · simp [polarizeExpAt_some_of_ne _ hv, hsome,
        Finsupp.single_eq_of_ne (fun h ↦ hv (Option.some.inj h) : some v ≠ some x₀)]

/-- Specializing `none ↦ x₀` and `some v ↦ v` recovers `α` from `polarizeExpAt x₀ α`. -/
@[simp, grind =]
theorem mapDomain_elim_polarizeExpAt {σ : Type*} (x₀ : σ) (α : σ →₀ ℕ) :
    (polarizeExpAt x₀ α).mapDomain (Option.elim' x₀ id) = α := by
  have hcomp : (α.mapDomain Option.some).mapDomain (Option.elim' x₀ id) = α := by
    rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_id
  by_cases h2 : α x₀ = 2
  · have hadd := congrArg (Finsupp.mapDomain (Option.elim' x₀ id)) (polarizeExpAt_add_single_two h2)
    simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Option.elim'_some, id_eq,
      Option.elim'_none, hcomp] at hadd
    ext v; have hv := congrArg (fun f : σ →₀ ℕ ↦ f v) hadd; simp only [Finsupp.add_apply] at hv
    have h11 : (Finsupp.single x₀ 1 : σ →₀ ℕ) v + (Finsupp.single x₀ 1 : σ →₀ ℕ) v =
        (Finsupp.single x₀ 2 : σ →₀ ℕ) v := by rw [← Finsupp.add_apply, ← Finsupp.single_add]
    omega
  · rw [polarizeExpAt_of_ne_two h2, hcomp]

/-- One-step polarization preserves weighted degree when `none` is assigned weight `w x₀`. -/
@[simp, grind =]
theorem weight_polarizeExpAt {σ M : Type*} [AddCommMonoid M] (w : σ → M) (x₀ : σ) (α : σ →₀ ℕ) :
    Finsupp.weight (Option.elim' (w x₀) w) (polarizeExpAt x₀ α) = Finsupp.weight w α := by
  have hfn : w ∘ Option.elim' x₀ id = Option.elim' (w x₀) w := by ext u; cases u <;> rfl
  rw [← hfn, ← weight_mapDomain, mapDomain_elim_polarizeExpAt]

/-- One-step polarization regularity: if every generator exponent `α ∈ G_unpol` satisfies
`α x₀ ≤ 2`, then the residue class of `X none - X (some x₀)` is `IsLeftRegular` on the polarized
quotient `MvPolynomial (Option σ) K ⧸ I_pol`. -/
theorem isLeftRegular_mk_X_none_sub_X_some_polarize
    {σ K : Type*} [CommRing K] {x₀ : σ} {G_unpol : Set (σ →₀ ℕ)} (hG : ∀ α ∈ G_unpol, α x₀ ≤ 2) :
    IsLeftRegular
      (Ideal.Quotient.mk
        (Ideal.span ((fun α ↦ monomial (polarizeExpAt x₀ α) (1 : K)) '' G_unpol))
        (X none - X (some x₀) : MvPolynomial (Option σ) K)) := by
  classical
  set I_pol : Ideal (MvPolynomial (Option σ) K) :=
    Ideal.span ((fun α ↦ monomial (polarizeExpAt x₀ α) (1 : K)) '' G_unpol)
  intro a b hab
  rw [← sub_eq_zero, ← mul_sub] at hab
  obtain ⟨f₀, hf₀⟩ := Ideal.Quotient.mk_surjective (a - b)
  rw [← hf₀, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hab
  rw [← sub_eq_zero, ← hf₀, Ideal.Quotient.eq_zero_iff_mem]
  let f_in : MvPolynomial (Option σ) K :=
    ∑ γ ∈ f₀.support with monomial γ (1 : K) ∈ I_pol, monomial γ (f₀.coeff γ)
  let f : MvPolynomial (Option σ) K :=
    ∑ γ ∈ f₀.support with monomial γ (1 : K) ∉ I_pol, monomial γ (f₀.coeff γ)
  have hf_decomp : f₀ = f_in + f := by
    conv_lhs => rw [f₀.as_sum]
    exact (Finset.sum_filter_add_sum_filter_not f₀.support
      (fun γ ↦ monomial γ (1 : K) ∈ I_pol) _).symm
  have hf_in_mem : f_in ∈ I_pol := Ideal.sum_mem _ fun γ hγ ↦ by
    rw [← mul_one (f₀.coeff γ), ← C_mul_monomial]
    exact I_pol.mul_mem_left _ (Finset.mem_filter.mp hγ).2
  have hf_mul_mem : (X none - X (some x₀)) * f ∈ I_pol := by
    have heq : (X none - X (some x₀)) * f =
        (X none - X (some x₀)) * f₀ - (X none - X (some x₀)) * f_in := by
      rw [hf_decomp, mul_add, add_sub_cancel_left]
    exact heq ▸ I_pol.sub_mem hab (I_pol.mul_mem_left _ hf_in_mem)
  suffices hf_zero : f = 0 by rw [hf_decomp, hf_zero, add_zero]; exact hf_in_mem
  by_contra hf_ne
  have hf_supp_sub : ∀ γ ∈ f.support, ¬ ∃ α ∈ G_unpol, polarizeExpAt x₀ α ≤ γ := by
    intro γ hγ ⟨α, hα, hle⟩
    have hcoeff : f.coeff γ ≠ 0 := mem_support_iff.mp hγ
    simp only [f, coeff_sum, coeff_monomial] at hcoeff
    obtain ⟨γ', hγ', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    split_ifs at hne with heq
    · subst heq; exact (Finset.mem_filter.mp hγ').2
        (monomial_one_mem_of_le hle (Ideal.subset_span ⟨α, hα, rfl⟩))
    · exact hne rfl
  have hf_nonempty : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hf_ne)
  set D : ℕ := f.support.sup (fun γ ↦ γ none)
  obtain ⟨γ_star, hγ_star_mem, hγ_star_sup⟩ :=
    Finset.exists_mem_eq_sup f.support hf_nonempty (fun γ ↦ γ none)
  have hγ_star_D : γ_star none = D := hγ_star_sup.symm
  have hc_ne : f.coeff γ_star ≠ 0 := mem_support_iff.mp hγ_star_mem
  let δ : Option σ →₀ ℕ := γ_star + Finsupp.single none 1
  have hδ_coeff : ((X none - X (some x₀)) * f).coeff δ = f.coeff γ_star := by
    rw [sub_mul, coeff_sub]
    have h1 : (X none * f).coeff δ = f.coeff γ_star := by
      simpa only [δ, add_comm] using coeff_X_mul γ_star none f
    have h2 : (X (some x₀) * f).coeff δ = 0 := by
      rw [coeff_X_mul']; split_ifs with hs
      · by_contra hne; let γ' : Option σ →₀ ℕ := δ - Finsupp.single (some x₀) 1
        have hle_D : γ' none ≤ D :=
          Finset.le_sup (f := fun γ ↦ γ none) (mem_support_iff.mpr hne)
        have hγ'_none : γ' none = D + 1 := by simp [γ', δ, hγ_star_D]
        omega
      · rfl
    rw [h1, h2, sub_zero]
  have hmem_span : (X none - X (some x₀)) * f ∈
      Ideal.span ((fun β ↦ monomial β (1 : K)) '' (polarizeExpAt x₀ '' G_unpol)) := by
    rwa [Set.image_image]
  obtain ⟨_, ⟨α, hαG, rfl⟩, hβδ⟩ := mem_ideal_span_monomial_image.mp hmem_span δ
    (mem_support_iff.mpr (hδ_coeff.symm ▸ hc_ne))
  have hsome_le : ∀ v : σ, polarizeExpAt x₀ α (some v) ≤ γ_star (some v) := fun v ↦ by
    simpa only [δ, Finsupp.add_apply, Finsupp.single_eq_of_ne (Option.some_ne_none v),
      add_zero] using hβδ (some v)
  have hα_two : α x₀ = 2 := by
    by_contra hne2; refine hf_supp_sub γ_star hγ_star_mem ⟨α, hαG, fun u ↦ ?_⟩
    cases u with | none => simp [hne2] | some v => exact hsome_le v
  have hD_zero : D = 0 := by
    by_contra hD_pos; refine hf_supp_sub γ_star hγ_star_mem ⟨α, hαG, fun u ↦ ?_⟩
    cases u with
    | none => simp only [polarizeExpAt_none, hα_two, ↓reduceIte, hγ_star_D]; omega
    | some v => exact hsome_le v
  have hx₀_pos : 1 ≤ γ_star (some x₀) := by
    simpa only [polarizeExpAt_some_self, hα_two, ↓reduceIte] using hsome_le x₀
  let δ' : Option σ →₀ ℕ := γ_star + Finsupp.single (some x₀) 1
  have hδ'_none : δ' none = 0 := by simp [δ', hγ_star_D, hD_zero]
  have hδ'_coeff : ((X none - X (some x₀)) * f).coeff δ' = -f.coeff γ_star := by
    rw [sub_mul, coeff_sub]
    have h1 : (X none * f).coeff δ' = 0 := by
      rw [coeff_X_mul', ite_eq_right_iff]
      intro hs; exact False.elim (Finsupp.mem_support_iff.mp hs hδ'_none)
    have h2 : (X (some x₀) * f).coeff δ' = f.coeff γ_star := by
      simpa only [δ', add_comm] using coeff_X_mul γ_star (some x₀) f
    rw [h1, h2, zero_sub]
  obtain ⟨_, ⟨α', hα'G, rfl⟩, hβ'δ'⟩ := mem_ideal_span_monomial_image.mp hmem_span δ'
    (mem_support_iff.mpr (hδ'_coeff.symm ▸ neg_ne_zero.mpr hc_ne))
  have hβ'_none : polarizeExpAt x₀ α' none = 0 := by have := hβ'δ' none; omega
  have hα'_ne2 : α' x₀ ≠ 2 := fun h2 ↦ by simp [h2] at hβ'_none
  have hα'_le1 : α' x₀ ≤ 1 := by have := hG α' hα'G; omega
  exact hf_supp_sub γ_star hγ_star_mem ⟨α', hα'G, fun u ↦ by
    cases u with
    | none => rw [hβ'_none]; exact Nat.zero_le _
    | some v =>
      by_cases hv : v = x₀
      · subst hv; simp only [polarizeExpAt_some_self, hα'_ne2, ↓reduceIte]; omega
      · have hsne : some v ≠ some x₀ := fun h ↦ hv (Option.some.inj h)
        simpa only [δ', Finsupp.add_apply, Finsupp.single_eq_of_ne hsne, add_zero] using
          hβ'δ' (some v)⟩

private lemma rename_some_comp_elim_sub_mem_span {σ K : Type*} [CommRing K] (x₀ : σ)
    (p : MvPolynomial (Option σ) K) :
    rename Option.some (rename (Option.elim' x₀ id) p) - p ∈
      Ideal.span ({X none - X (some x₀)} : Set (MvPolynomial (Option σ) K)) := by
  set J : Ideal (MvPolynomial (Option σ) K) := Ideal.span {X none - X (some x₀)}
  rw [← Ideal.Quotient.eq]
  have halg : (Ideal.Quotient.mkₐ K J).comp ((rename Option.some).comp
      (rename (Option.elim' x₀ id))) = Ideal.Quotient.mkₐ K J := by
    apply algHom_ext; intro u; cases u with
    | none =>
      simp only [AlgHom.comp_apply, rename_X, Option.elim'_none, Ideal.Quotient.mkₐ_eq_mk]
      exact (Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))).symm
    | some v => simp
  exact AlgHom.congr_fun halg p

private lemma polarize_spec_ker {σ K : Type*} [CommRing K] (x₀ : σ) (G_unpol : Set (σ →₀ ℕ)) :
    Ideal.span ((fun α ↦ monomial (polarizeExpAt x₀ α) (1 : K)) '' G_unpol) ⊔
        Ideal.span ({X none - X (some x₀)} : Set (MvPolynomial (Option σ) K)) ≤
      RingHom.ker ((Ideal.Quotient.mkₐ K
        (Ideal.span ((fun α ↦ monomial α (1 : K)) '' G_unpol))).comp
          (rename (Option.elim' x₀ id))) := by
  refine sup_le ?_ (by rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; simp [map_sub])
  rw [Ideal.span_le]; rintro _ ⟨α, hα, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, rename_monomial,
    mapDomain_elim_polarizeExpAt, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨α, hα, rfl⟩

private lemma polarize_incl_ker {σ K : Type*} [CommRing K] (x₀ : σ) (G_unpol : Set (σ →₀ ℕ)) :
    Ideal.span ((fun α ↦ monomial α (1 : K)) '' G_unpol) ≤
      RingHom.ker ((Ideal.Quotient.mkₐ K
        (Ideal.span ((fun α ↦ monomial (polarizeExpAt x₀ α) (1 : K)) '' G_unpol) ⊔
          Ideal.span ({X none - X (some x₀)} : Set (MvPolynomial (Option σ) K)))).comp
        (rename Option.some)) := by
  rw [Ideal.span_le]; rintro _ ⟨α, hα, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  let q : MvPolynomial (Option σ) K := monomial (polarizeExpAt x₀ α) (1 : K)
  have hq_spec : rename (Option.elim' x₀ id) q = monomial α 1 := by simp [q, rename_monomial]
  have hdiff := hq_spec ▸ rename_some_comp_elim_sub_mem_span x₀ q
  have heq : rename Option.some (monomial α (1 : K)) =
      q + (rename Option.some (monomial α (1 : K)) - q) := by abel
  exact heq ▸ Submodule.add_mem_sup (Ideal.subset_span ⟨α, hα, rfl⟩) hdiff

/-- Canonical `K`-algebra isomorphism between
`MvPolynomial (Option σ) K ⧸ (I_pol ⊔ ⟨X none - X (some x₀)⟩)` and `MvPolynomial σ K ⧸ I_unpol`. -/
noncomputable def polarizeQuotSupAlgEquiv {σ K : Type*} [CommRing K] (x₀ : σ)
    (G_unpol : Set (σ →₀ ℕ)) :
    (MvPolynomial (Option σ) K ⧸
        (Ideal.span ((fun α ↦ monomial (polarizeExpAt x₀ α) (1 : K)) '' G_unpol) ⊔
          Ideal.span ({X none - X (some x₀)} : Set (MvPolynomial (Option σ) K)))) ≃ₐ[K]
      (MvPolynomial σ K ⧸ Ideal.span ((fun α ↦ monomial α (1 : K)) '' G_unpol)) :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp (rename (Option.elim' x₀ id)))
      (fun _ hp ↦ RingHom.mem_ker.mp (polarize_spec_ker x₀ G_unpol hp)))
    (Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp (rename Option.some))
      (fun _ hp ↦ RingHom.mem_ker.mp (polarize_incl_ker x₀ G_unpol hp)))
    (by
      apply Ideal.Quotient.algHom_ext
      rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, ← AlgHom.comp_assoc,
        Ideal.Quotient.liftₐ_comp, AlgHom.id_comp]; apply algHom_ext; intro v; simp)
    (by
      apply Ideal.Quotient.algHom_ext
      rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, ← AlgHom.comp_assoc,
        Ideal.Quotient.liftₐ_comp, AlgHom.id_comp]; apply algHom_ext; intro u; cases u with
      | none =>
        simp only [AlgHom.comp_apply, rename_X, Option.elim'_none, Ideal.Quotient.mkₐ_eq_mk]
        exact (Ideal.Quotient.eq.mpr
          (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))).symm
      | some v => simp)

private lemma rename_mem_weightedHomogeneousSubmodule {σ τ M K : Type*} [AddCommMonoid M]
    [CommSemiring K] {w₁ : σ → M} {w₂ : τ → M} {f : σ → τ} (hf : w₂ ∘ f = w₁) {h : M}
    {p : MvPolynomial σ K} (hp : p ∈ weightedHomogeneousSubmodule K w₁ h) :
    rename f p ∈ weightedHomogeneousSubmodule K w₂ h := by
  classical rw [p.as_sum, map_sum]; refine Submodule.sum_mem _ fun d hd ↦ ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_monomial w₂ (d.mapDomain f) (p.coeff d)
    (by rw [weight_mapDomain, hf]; exact hp (mem_support_iff.mp hd))

private noncomputable def quotientPieceEquivOfIdealEq {K A : Type*} [CommSemiring K] [CommRing A]
    [Algebra K A] (𝒜 : ℕ → Submodule K A) {I₁ I₂ : Ideal A} (hI : I₁ = I₂) (h : ℕ) :
    quotientPiece 𝒜 I₁ h ≃ₗ[K] quotientPiece 𝒜 I₂ h :=
  hI ▸ LinearEquiv.refl K (quotientPiece 𝒜 I₁ h)

/-- Degree-preserving `K`-linear equivalence on every graded piece `h` between the quotient of the
polarized ring modulo `X none - X (some x₀)` and the unpolarized quotient ring. -/
noncomputable def polarizeStepQuotientPieceEquiv {σ K : Type*} [CommRing K] (w : σ → ℕ) (x₀ : σ)
    (G_unpol : Set (σ →₀ ℕ)) (h : ℕ) :
    quotientPiece
        (quotientPiece (weightedHomogeneousSubmodule K (Option.elim' (w x₀) w))
          (Ideal.span ((fun α ↦ monomial (polarizeExpAt x₀ α) (1 : K)) '' G_unpol)))
        (Ideal.span
          {Ideal.Quotient.mk
            (Ideal.span ((fun α ↦ monomial (polarizeExpAt x₀ α) (1 : K)) '' G_unpol))
            (X none - X (some x₀) : MvPolynomial (Option σ) K)}) h ≃ₗ[K]
      quotientPiece (weightedHomogeneousSubmodule K w)
        (Ideal.span ((fun α ↦ monomial α (1 : K)) '' G_unpol)) h :=
  let I_unpol : Ideal (MvPolynomial σ K) := Ideal.span ((fun α ↦ monomial α (1 : K)) '' G_unpol)
  let I_pol : Ideal (MvPolynomial (Option σ) K) :=
    Ideal.span ((fun α ↦ monomial (polarizeExpAt x₀ α) (1 : K)) '' G_unpol)
  let J : Ideal (MvPolynomial (Option σ) K) := Ideal.span {X none - X (some x₀)}
  let w_opt : Option σ → ℕ := Option.elim' (w x₀) w
  have hJ_map : Ideal.span {Ideal.Quotient.mk I_pol (X none - X (some x₀))} =
      J.map (Ideal.Quotient.mkₐ K I_pol) :=
    le_antisymm
      (by rw [Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K I_pol]
          exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _)))
      (by rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
            Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.subset_span (Set.mem_singleton _))
  let e₀ := quotientPieceEquivOfIdealEq
    (quotientPiece (weightedHomogeneousSubmodule K w_opt) I_pol) hJ_map h
  let e_double := Submodule.equivMapOfInjective
    (DoubleQuot.quotQuotEquivQuotSupₐ K I_pol J).toLinearMap
    (DoubleQuot.quotQuotEquivQuotSupₐ K I_pol J).injective
    (quotientPiece (quotientPiece (weightedHomogeneousSubmodule K w_opt) I_pol)
      (J.map (Ideal.Quotient.mkₐ K I_pol)) h)
  let e_sup := Submodule.equivMapOfInjective
    (polarizeQuotSupAlgEquiv (K := K) x₀ G_unpol).toLinearMap
    (polarizeQuotSupAlgEquiv (K := K) x₀ G_unpol).injective
    (quotientPiece (weightedHomogeneousSubmodule K w_opt) (I_pol ⊔ J) h)
  have hmap2 : (quotientPiece (weightedHomogeneousSubmodule K w_opt) (I_pol ⊔ J) h).map
      (polarizeQuotSupAlgEquiv (K := K) x₀ G_unpol).toLinearMap =
      quotientPiece (weightedHomogeneousSubmodule K w) I_unpol h :=
    le_antisymm
      (by rw [Submodule.map_le_iff_le_comap]; intro x hx
          obtain ⟨p, hp, rfl⟩ := (mem_quotientPiece_iff _ _).mp hx
          have heval : polarizeQuotSupAlgEquiv (K := K) x₀ G_unpol
              (Ideal.Quotient.mk (I_pol ⊔ J) p) =
              Ideal.Quotient.mk I_unpol (rename (Option.elim' x₀ id) p) := rfl
          rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, heval]
          exact mk_mem_quotientPiece _ I_unpol
            (rename_mem_weightedHomogeneousSubmodule (by ext u; cases u <;> rfl) hp))
      (fun x hx ↦ by
        obtain ⟨q, hq, rfl⟩ := (mem_quotientPiece_iff _ _).mp hx
        refine ⟨Ideal.Quotient.mk (I_pol ⊔ J) (rename Option.some q),
          mk_mem_quotientPiece _ (I_pol ⊔ J) (rename_mem_weightedHomogeneousSubmodule rfl hq), ?_⟩
        change Ideal.Quotient.mk I_unpol (rename (Option.elim' x₀ id) (rename Option.some q)) =
          Ideal.Quotient.mk I_unpol q
        have hr : (rename (Option.elim' x₀ id)).comp (rename (R := K) Option.some) =
            AlgHom.id K (MvPolynomial σ K) := by apply algHom_ext; intro v; simp
        exact congrArg (Ideal.Quotient.mk I_unpol) (AlgHom.congr_fun hr q))
  e₀.trans (e_double.trans ((LinearEquiv.ofEq _ _ (map_quotientPiece_quotientPiece
    (weightedHomogeneousSubmodule K w_opt) I_pol J h)).trans
    (e_sup.trans (LinearEquiv.ofEq _ _ hmap2))))

/-- One-step polarization Hilbert-Poincare identity: over any field `K` and commutative ring `R`, if
`w : σ → ℕ` is positive with finite sublevel sets and every `α ∈ G_unpol` has `α x₀ ≤ 2`, then
`HP(I_unpol) = HP(I_pol) * (1 - X ^ w x₀)` in `R⟦X⟧`. -/
theorem hilbertPoincareSeries_polarize_step
    (K : Type*) [Field K] (R : Type*) [CommRing R] {σ : Type*} {w : σ → ℕ}
    (hw_pos : ∀ v, 0 < w v) (hw_fin : ∀ m, {v : σ | w v ≤ m}.Finite) {x₀ : σ}
    {G_unpol : Set (σ →₀ ℕ)} (hG : ∀ α ∈ G_unpol, α x₀ ≤ 2) :
    hilbertPoincareSeries K R
        (quotientPiece (weightedHomogeneousSubmodule K w)
          (Ideal.span ((fun α ↦ monomial α (1 : K)) '' G_unpol))) =
      hilbertPoincareSeries K R
          (quotientPiece (weightedHomogeneousSubmodule K (Option.elim' (w x₀) w))
            (Ideal.span ((fun α ↦ monomial (polarizeExpAt x₀ α) (1 : K)) '' G_unpol))) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ w x₀) := by
  set I_pol : Ideal (MvPolynomial (Option σ) K) :=
    Ideal.span ((fun α ↦ monomial (polarizeExpAt x₀ α) (1 : K)) '' G_unpol)
  let w_opt : Option σ → ℕ := Option.elim' (w x₀) w
  have hw_opt_pos : ∀ u : Option σ, 0 < w_opt u := fun u ↦ by
    cases u with | none => exact hw_pos x₀ | some v => exact hw_pos v
  have hw_opt_fin : ∀ m : ℕ, {u : Option σ | w_opt u ≤ m}.Finite := fun m ↦
    (Set.finite_singleton none |>.union ((hw_fin m).image Option.some)).subset fun u hu ↦ by
      cases u with | none => exact .inl rfl | some v => exact .inr ⟨v, hu, rfl⟩
  have hI_pol_mon : IsMonomialIdeal I_pol := by
    dsimp only [I_pol]
    rw [← Set.image_image (g := fun β ↦ monomial β (1 : K)) (f := polarizeExpAt x₀)]
    exact isMonomialIdeal_span_monomial_image _
  let 𝒜_pol := quotientPiece (weightedHomogeneousSubmodule K w_opt) I_pol
  let _ : GradedAlgebra 𝒜_pol := gradedAlgebraWeightedMonomialQuotient w_opt hI_pol_mon
  have _ : ∀ n, Module.Finite K (𝒜_pol n) :=
    moduleFinite_quotientPiece_weighted K hw_opt_pos hw_opt_fin I_pol
  let f_reg : MvPolynomial (Option σ) K ⧸ I_pol := Ideal.Quotient.mk I_pol (X none - X (some x₀))
  have hf_mem : f_reg ∈ 𝒜_pol (w x₀) := mk_mem_quotientPiece _ I_pol
    ((isWeightedHomogeneous_X K w_opt none).sub (isWeightedHomogeneous_X K w_opt (some x₀)))
  have hreg : IsLeftRegular f_reg := isLeftRegular_mk_X_none_sub_X_some_polarize hG
  rw [(hilbertPoincareSeries_congr R (polarizeStepQuotientPieceEquiv (K := K) w x₀ G_unpol)).symm,
    hilbertPoincareSeries_def, hilbertPoincareSeries_def]
  exact mk_finrank_quotientPiece_span_singleton 𝒜_pol hf_mem hreg

end Papers.arxiv_2201_02481

end
