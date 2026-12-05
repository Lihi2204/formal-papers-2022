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

public import Papers.arxiv_2201_02481.DualIdentities
public import Papers.arxiv_2201_02481.EdgeIdealHilbert
public import Papers.arxiv_2201_02481.MonomialPolarization
public import Papers.arxiv_2201_02481.NeighborlyPartitions

/-!
# Weighted Multigraded Hilbert-Poincare Series of Infinite Neighborly Edge Rings

This module formalizes the weighted specialization $\mathcal{H}^w_{\mathcal{P}_i}(q)$ of the
multigraded Hilbert series of the infinite neighborly graph $G_i^\infty$, its identification with
the univariate Hilbert-Poincare series $\mathcal{HP}_{\mathcal{P}_i}(q)$ of the weighted graded
edge ring $\mathcal{P}_i = K[x_j, y_j : j \ge 3 - i]/\mathcal{I}(G_i^\infty)$, the weighted
specialization of the multivariate Euler product to $\prod_{j \ge 3 - i} (1 - q^j)^2$, and the
rational generating-series expression for $\mathcal{HP}_{\mathcal{P}_i}(q)$ over neighborly
partitions from Section 2.3 of Zahraa Mohsen and Hussein Mourtada, *Neighborly partitions and the
numerators of Rogers-Ramanujan identities* (`arXiv:2201.02481v1`), under standard Lean axioms.

## Main declarations

* `weightedMultigradedHilbertSeries`, `coeff_weightedMultigradedHilbertSeries`,
  `hilbertPoincareSeries_polarized_eq_weightedMultigradedHilbertSeries`,
  `finrank_polarizedGrading_zero`, `constantCoeff_hilbertPoincareSeries_polarized`: weighted
  substitution $\mathcal{H}^w_{\mathcal{P}_i}(X)$ of $\mathcal{H}_{G_i^\infty}(\mathbf{v})$ and its
  equality with $\mathcal{HP}_{\mathcal{P}_i}(X)$.
* `coeff_infiniteEulerFactor`, `hasProd_one_sub_X_pow_shift_sq`, `tprod_one_sub_X_pow_shift_sq`,
  `constantCoeff_tprod_one_sub_X_pow_shift_sq`, `isUnit_tprod_one_sub_X_pow_shift_sq`,
  `subst_weightSubstMap_eulerFactorProd`, `subst_weightSubstMap_eulerFactorProd_eq_tprod_sq`:
  convergence, unit invertibility, and weighted multivariate substitution of
  $\prod_{j \ge 3 - i} (1 - X^j)^2$.
* `weightedMultigradedHilbertSeries_mul_infiniteEulerFactor_sq`,
  `hilbertPoincareSeries_polarized_mul_infiniteEulerFactor_sq`,
  `hilbertPoincareSeries_polarized_mul_tprod_sq`,
  `hilbertPoincareSeries_polarized_eq_neighborly_mul_invOfUnit`,
  `hilbertPoincareSeries_polarized_eq_tsum_neighborly_mul_invOfUnit`,
  `hilbertPoincareSeries_polarized_eq_one_add_tsum_pos_neighborly_mul_invOfUnit`: product and
  rational quotient formulas for $\mathcal{HP}_{\mathcal{P}_i}(X)$.
* `hilbertPoincareSeries_polarized_ne_posNeighborly_mul_invOfUnit`,
  `hilbertPoincareSeries_polarized_ne_tsum_pos_neighborly_mul_invOfUnit`: constant-term discrepancy
  witnesses over $K = \mathbb{Q}$ and $R = \mathbb{Z}$ for $\bigcup_{n > 0} \mathcal{N}_i(n)$.

## Source correspondence

* Section 2.3, inline weighted substitution identity (`arXiv:2201.02481v1`, `main.tex`
  lines 349–355): `weightedMultigradedHilbertSeries`, `coeff_weightedMultigradedHilbertSeries`,
  `hilbertPoincareSeries_polarized_eq_weightedMultigradedHilbertSeries`.
* Section 2.3, Proposition 12 (, `arXiv:2201.02481v1`, `main.tex` lines 356–360):
  `hasProd_one_sub_X_pow_shift_sq`, `tprod_one_sub_X_pow_shift_sq`,
  `subst_weightSubstMap_eulerFactorProd`, `subst_weightSubstMap_eulerFactorProd_eq_tprod_sq`,
  `weightedMultigradedHilbertSeries_mul_infiniteEulerFactor_sq`,
  `hilbertPoincareSeries_polarized_mul_infiniteEulerFactor_sq`,
  `hilbertPoincareSeries_polarized_mul_tprod_sq`,
  `hilbertPoincareSeries_polarized_eq_neighborly_mul_invOfUnit`,
  `hilbertPoincareSeries_polarized_eq_tsum_neighborly_mul_invOfUnit`,
  `hilbertPoincareSeries_polarized_eq_one_add_tsum_pos_neighborly_mul_invOfUnit`.

## Formalization Notes

* In Section 1 (`main.tex` line 200), $\mathcal{N}_i$ is written as
  $\bigcup_{n \in \mathbf{N}_{>0}} \mathcal{N}_i(n)$. Inheriting that positive-$n$ indexing in the
  numerator of Proposition 12 (, `main.tex` lines 358–360) yields constant term $0$,
  whereas $\mathcal{HP}_{\mathcal{P}_i}(q)$ has constant term $\dim_K \mathcal{P}_{i, 0} = 1$
  (`hilbertPoincareSeries_polarized_ne_posNeighborly_mul_invOfUnit`,
  `hilbertPoincareSeries_polarized_ne_tsum_pos_neighborly_mul_invOfUnit`). Including $n = 0$
  (equivalently adding $1$ to the positive-$n$ sum) gives exact equality across all $h \ge 0$.
-/

public section

namespace Papers.arxiv_2201_02481

open MvPolynomial SimpleGraph TauCeti.GradedAlgebra
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Weighted substitution of the multigraded Hilbert series -/

/-- Weighted specialization $\mathcal{H}^w_{\mathcal{P}_i}(X) \in R\llbracket X \rrbracket$
obtained by substituting $x_j, y_j \mapsto X^j$ into the multigraded Hilbert series
$\mathcal{H}_{G_i^\infty}(\mathbf{v})$ of the infinite neighborly graph $G_i^\infty$. -/
noncomputable def weightedMultigradedHilbertSeries (K : Type*) [CommRing K] (R : Type*)
    [CommRing R] (i : ℕ) : R⟦X⟧ :=
  MvPowerSeries.subst (weightSubstMap R i)
    (multigradedHilbertSeries K R (infiniteNeighborlyGraph i))

theorem weightedMultigradedHilbertSeries_def (K : Type*) [CommRing K] (R : Type*) [CommRing R]
    (i : ℕ) : weightedMultigradedHilbertSeries K R i = MvPowerSeries.subst (weightSubstMap R i)
      (multigradedHilbertSeries K R (infiniteNeighborlyGraph i)) := by rfl

private lemma finsuppProd_weightSubstMap_eq_X_pow_weight (R : Type*) [CommRing R] (i : ℕ)
    (d : InfiniteGraphVertex i →₀ ℕ) : (d.prod fun v e ↦ weightSubstMap R i v ^ e) =
      (PowerSeries.X : R⟦X⟧) ^ (Finsupp.weight (vertWeight i) d) := by
  rw [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [weightSubstMap_apply, ← pow_mul, ← vertWeight_def, smul_eq_mul, mul_comm]

/-- For `i ≤ 2`, the `h`-th coefficient of `weightedMultigradedHilbertSeries K R i` counts in `R`
the multidegrees `d` of vertex weight `h` whose monomial `monomial d 1` lies outside
`(infiniteNeighborlyGraph i).edgeIdeal K`. -/
theorem coeff_weightedMultigradedHilbertSeries (K : Type*) [CommRing K] (R : Type*) [CommRing R]
    {i : ℕ} (hi : i ≤ 2) (h : ℕ) :
    PowerSeries.coeff h (weightedMultigradedHilbertSeries K R i) =
      ((finite_weight_notMem (vertWeight_pos hi) (finite_vertWeight_le i)
        ((infiniteNeighborlyGraph i).edgeIdeal K) h).toFinset.card : R) := by
  classical
  let hfin := finite_weight_notMem (vertWeight_pos hi) (finite_vertWeight_le i)
    ((infiniteNeighborlyGraph i).edgeIdeal K) h
  rw [← PowerSeries.coeff_coeToMvPowerSeries, weightedMultigradedHilbertSeries_def,
    MvPowerSeries.coeff_subst (hasSubst_weightSubstMap R hi)]
  let term : (InfiniteGraphVertex i →₀ ℕ) → R := fun d ↦
    MvPowerSeries.coeff d (multigradedHilbertSeries K R (infiniteNeighborlyGraph i)) •
      MvPowerSeries.coeff (Finsupp.single () h) (d.prod fun v e ↦ weightSubstMap R i v ^ e)
  have hterm : ∀ d, term d =
      if Finsupp.weight (vertWeight i) d = h ∧
          monomial d (1 : K) ∉ (infiniteNeighborlyGraph i).edgeIdeal K then (1 : R) else 0 := by
    intro d; simp only [term, coeff_multigradedHilbertSeries_eq_ite_notMem,
      finsuppProd_weightSubstMap_eq_X_pow_weight, PowerSeries.coeff_coeToMvPowerSeries,
      PowerSeries.coeff_X_pow, smul_eq_mul]
    by_cases hw : Finsupp.weight (vertWeight i) d = h
    · by_cases hm : monomial d (1 : K) ∉ (infiniteNeighborlyGraph i).edgeIdeal K <;> simp [hw, hm]
    · simp [hw, Ne.symm hw]
  have hsupp : Function.support term ⊆ (hfin.toFinset : Set (InfiniteGraphVertex i →₀ ℕ)) := by
    intro d hd; rw [Function.mem_support, hterm d] at hd; rw [Finset.mem_coe, hfin.mem_toFinset]
    by_contra hnot; exact hd (ite_eq_right hnot)
  change ∑ᶠ d, term d = (hfin.toFinset.card : R)
  rw [finsum_eq_sum_of_support_subset term hsupp]
  have hsum : ∑ d ∈ hfin.toFinset, term d = ∑ _d ∈ hfin.toFinset, (1 : R) :=
    Finset.sum_congr rfl fun d hd ↦ by
      rw [hterm d, ite_eq_left (Set.mem_ofPred.mp (hfin.mem_toFinset.mp hd))]
  rw [hsum, Finset.sum_const, nsmul_one]

/-- Over nontrivial coefficient rings `K` and `K'`, `weightedMultigradedHilbertSeries K R i` is
independent of the polynomial base ring. -/
theorem weightedMultigradedHilbertSeries_congr_ring (K K' : Type*) [CommRing K] [Nontrivial K]
    [CommRing K'] [Nontrivial K'] (R : Type*) [CommRing R] (i : ℕ) :
    weightedMultigradedHilbertSeries K R i = weightedMultigradedHilbertSeries K' R i := by
  rw [weightedMultigradedHilbertSeries_def, weightedMultigradedHilbertSeries_def,
    multigradedHilbertSeries_congr_ring K K' R (infiniteNeighborlyGraph i)]

/-- Over `[Nontrivial K]` and for `i ≤ 2`, the constant coefficient of
`weightedMultigradedHilbertSeries K R i` is `1`. -/
@[simp, grind =]
theorem constantCoeff_weightedMultigradedHilbertSeries (K : Type*) [CommRing K] [Nontrivial K]
    (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) :
    PowerSeries.constantCoeff (weightedMultigradedHilbertSeries K R i) = 1 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_weightedMultigradedHilbertSeries K R hi 0]
  let hfin := finite_weight_notMem (vertWeight_pos hi) (finite_vertWeight_le i)
    ((infiniteNeighborlyGraph i).edgeIdeal K) 0
  have hzero_set : hfin.toFinset = {0} := by
    ext d; rw [hfin.mem_toFinset, Finset.mem_singleton]
    refine ⟨fun ⟨hw, _⟩ ↦ ?_, fun hd ↦ ?_⟩
    · ext v; by_contra hne
      have hpos : 0 < vertWeight i v := vertWeight_pos hi v
      have hle : d v * vertWeight i v ≤ Finsupp.weight (vertWeight i) d := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        simpa only [smul_eq_mul] using Finset.single_le_sum
          (fun a _ ↦ Nat.zero_le (d a • vertWeight i a)) (Finsupp.mem_support_iff.mpr hne)
      have := Nat.mul_le_mul_right (vertWeight i v) (Nat.pos_of_ne_zero hne); omega
    · subst hd; refine ⟨map_zero _, ?_⟩
      rw [monomial_one_notMem_edgeIdeal_iff K, Finsupp.support_zero, Finset.coe_empty]
      exact fun _ hv ↦ False.elim hv
  change (hfin.toFinset.card : R) = 1; rw [hzero_set, Finset.card_singleton, Nat.cast_one]

/-- Over any field `K` and commutative ring `R`, for `i ≤ 2`, the univariate Hilbert-Poincare
series of the weighted graded edge ring $\mathcal{P}_i$ equals the weighted specialization
$\mathcal{H}^w_{\mathcal{P}_i}(X)$ of the multigraded Hilbert series of $G_i^\infty$. -/
theorem hilbertPoincareSeries_polarized_eq_weightedMultigradedHilbertSeries (K : Type*) [Field K]
    (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) :
    hilbertPoincareSeries K R (polarizedGrading K i) = weightedMultigradedHilbertSeries K R i := by
  ext h; rw [coeff_hilbertPoincareSeries, polarizedGrading_def,
    finrank_quotientPiece_weighted_of_isMonomialIdeal (vertWeight_pos hi) (finite_vertWeight_le i)
      (isMonomialIdeal_edgeIdeal_infiniteNeighborlyGraph K i) h,
    coeff_weightedMultigradedHilbertSeries K R hi h]

/-- Over any fields `K` and `K'`, the univariate Hilbert-Poincare series of `polarizedGrading K i`
is independent of the base field for `i ≤ 2`. -/
theorem hilbertPoincareSeries_polarized_congr_field (K K' : Type*) [Field K] [Field K']
    (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) :
    hilbertPoincareSeries K R (polarizedGrading K i) =
      hilbertPoincareSeries K' R (polarizedGrading K' i) := by
  rw [hilbertPoincareSeries_polarized_eq_weightedMultigradedHilbertSeries K R hi,
    hilbertPoincareSeries_polarized_eq_weightedMultigradedHilbertSeries K' R hi,
    weightedMultigradedHilbertSeries_congr_ring K K' R i]

/-- For `i ≤ 2`, the degree-`0` piece $\mathcal{P}_{i, 0}$ has `K`-dimension `1`. -/
@[simp]
theorem finrank_polarizedGrading_zero (K : Type*) [Field K] {i : ℕ} (hi : i ≤ 2) :
    Module.finrank K (polarizedGrading K i 0) = 1 := by
  have hc := congrArg PowerSeries.constantCoeff
    (hilbertPoincareSeries_polarized_eq_weightedMultigradedHilbertSeries K ℤ hi)
  rw [constantCoeff_hilbertPoincareSeries, constantCoeff_weightedMultigradedHilbertSeries K ℤ hi]
    at hc
  exact Int.ofNat.inj hc

/-- For `i ≤ 2`, the constant coefficient of `hilbertPoincareSeries K R (polarizedGrading K i)` is
`1`. -/
theorem constantCoeff_hilbertPoincareSeries_polarized (K : Type*) [Field K] (R : Type*)
    [CommRing R] {i : ℕ} (hi : i ≤ 2) :
    PowerSeries.constantCoeff (hilbertPoincareSeries K R (polarizedGrading K i)) = 1 := by
  rw [hilbertPoincareSeries_polarized_eq_weightedMultigradedHilbertSeries K R hi,
    constantCoeff_weightedMultigradedHilbertSeries K R hi]

/-! ### 2. Weighted substitution of the multivariate Euler product -/

/-- Degree-`h` finite-product stabilization formula for `infiniteEulerFactor R i`. -/
theorem coeff_infiniteEulerFactor (R : Type*) [CommRing R] (i h : ℕ) :
    PowerSeries.coeff h (infiniteEulerFactor R i) = PowerSeries.coeff h
      (∏ j ∈ Finset.range (h + 1), (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i)))) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have h1 := hasProd_one_sub_X_pow_shift R i
  have h2 : HasProd (fun j : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i)))
      (PowerSeries.mk fun n ↦ PowerSeries.coeff n
        (∏ j ∈ Finset.range (n + 1), (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))))) :=
    PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (n + 1))
      fun n j hj ↦ by
        simp only [Finset.mem_range, not_lt] at hj; rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (pow_dvd_pow _ (by omega))
  rw [h1.unique h2, PowerSeries.coeff_mk]

private lemma coeff_infiniteEulerFactor_of_le (R : Type*) [CommRing R] (i : ℕ) {m h : ℕ}
    (hmh : m ≤ h) : PowerSeries.coeff m (infiniteEulerFactor R i) = PowerSeries.coeff m
      (∏ j ∈ Finset.range (h + 1), (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i)))) := by
  rw [coeff_infiniteEulerFactor R i m]
  exact (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (Nat.add_le_add_right hmh 1)) fun j hj ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hj; rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow _ (by omega))).symm

private lemma coeff_infiniteEulerFactor_sq (R : Type*) [CommRing R] (i h : ℕ) :
    PowerSeries.coeff h ((infiniteEulerFactor R i) ^ 2) = PowerSeries.coeff h
      (∏ j ∈ Finset.range (h + 1), (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2) := by
  rw [Finset.prod_pow, sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab_sum : ab.1 + ab.2 = h := Finset.mem_antidiagonal.mp hab
  rw [coeff_infiniteEulerFactor_of_le R i (by omega : ab.1 ≤ h),
    coeff_infiniteEulerFactor_of_le R i (by omega : ab.2 ≤ h)]

/-- For `i ≤ 2`, the constant coefficient of `infiniteEulerFactor R i` is `1`. -/
@[simp, grind =]
theorem constantCoeff_infiniteEulerFactor (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) :
    PowerSeries.constantCoeff (infiniteEulerFactor R i) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_infiniteEulerFactor, Finset.range_one,
    Finset.prod_singleton, zero_add, PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_one,
    map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]

/-- For `i ≤ 2`, the constant coefficient of `(infiniteEulerFactor R i) ^ 2` is `1`. -/
@[simp, grind =]
theorem constantCoeff_infiniteEulerFactor_sq (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) :
    PowerSeries.constantCoeff ((infiniteEulerFactor R i) ^ 2) = 1 := by
  rw [map_pow, constantCoeff_infiniteEulerFactor R hi, one_pow]

/-- For `i ≤ 2`, `infiniteEulerFactor R i` is a unit in `R⟦X⟧`. -/
theorem isUnit_infiniteEulerFactor (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) :
    IsUnit (infiniteEulerFactor R i) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (constantCoeff_infiniteEulerFactor R hi ▸ isUnit_one)

/-- For `i ≤ 2`, `(infiniteEulerFactor R i) ^ 2` is a unit in `R⟦X⟧`. -/
theorem isUnit_infiniteEulerFactor_sq (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) :
    IsUnit ((infiniteEulerFactor R i) ^ 2) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (constantCoeff_infiniteEulerFactor_sq R hi ▸ isUnit_one)

/-- Unconditional `HasProd` convergence of $\prod_{j \ge 0} (1 - X^{j + (3 - i)})^2$ to
`(infiniteEulerFactor R i) ^ 2` in `PowerSeries.WithPiTopology` for any topological space
structure on `R`. -/
theorem hasProd_one_sub_X_pow_shift_sq (R : Type*) [CommRing R] [TopologicalSpace R] (i : ℕ) :
    HasProd (fun j : ℕ ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2)
      ((infiniteEulerFactor R i) ^ 2) := by
  have hp := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun j : ℕ ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2)
    (fun h ↦ Finset.range (h + 1)) fun h j hj ↦ by
      simp only [Finset.mem_range, not_lt] at hj
      set u : R⟦X⟧ := (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))
      have hfactor : (1 - u) ^ 2 - 1 = u * (u - 2) := by ring
      rw [hfactor]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  convert hp using 1; ext h; rw [coeff_infiniteEulerFactor_sq, PowerSeries.coeff_mk]

/-- Multipliability of `j ↦ (1 - X ^ (j + (3 - i))) ^ 2` in `PowerSeries.WithPiTopology`. -/
theorem multipliable_one_sub_X_pow_shift_sq (R : Type*) [CommRing R] [TopologicalSpace R] (i : ℕ) :
    Multipliable fun j : ℕ ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2 :=
  (hasProd_one_sub_X_pow_shift_sq R i).multipliable

/-- Over a Hausdorff space `R`, the infinite product of `(1 - X ^ (j + (3 - i))) ^ 2` equals
`(infiniteEulerFactor R i) ^ 2`. -/
theorem tprod_one_sub_X_pow_shift_sq_eq_infiniteEulerFactor_sq (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (i : ℕ) :
    (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2) =
      (infiniteEulerFactor R i) ^ 2 :=
  (hasProd_one_sub_X_pow_shift_sq R i).tprod_eq

/-- Over a Hausdorff space `R`, `∏' j : ℕ, (1 - X ^ (j + (3 - i))) ^ 2` equals the square of
`∏' j : ℕ, (1 - X ^ (j + (3 - i)))`. -/
theorem tprod_one_sub_X_pow_shift_sq (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (i : ℕ) : (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2) =
      (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i)))) ^ 2 := by
  rw [(hasProd_one_sub_X_pow_shift_sq R i).tprod_eq, (hasProd_one_sub_X_pow_shift R i).tprod_eq]

/-- Over a Hausdorff space `R`, for `i ≤ 2`, the constant coefficient of
`∏' j : ℕ, (1 - X ^ (j + (3 - i))) ^ 2` is `1`. -/
theorem constantCoeff_tprod_one_sub_X_pow_shift_sq (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {i : ℕ} (hi : i ≤ 2) :
    PowerSeries.constantCoeff (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2) = 1 := by
  rw [(hasProd_one_sub_X_pow_shift_sq R i).tprod_eq, constantCoeff_infiniteEulerFactor_sq R hi]

/-- Over a Hausdorff space `R`, for `i ≤ 2`, `∏' j : ℕ, (1 - X ^ (j + (3 - i))) ^ 2` is a unit in
`R⟦X⟧`. -/
theorem isUnit_tprod_one_sub_X_pow_shift_sq (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {i : ℕ} (hi : i ≤ 2) :
    IsUnit (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr
    (constantCoeff_tprod_one_sub_X_pow_shift_sq R hi ▸ isUnit_one)

private lemma support_subset_sublevel_union {i h : ℕ} {d : InfiniteGraphVertex i →₀ ℕ}
    (hd : Finsupp.weight (vertWeight i) d = h) :
    let fx : ℕ → InfiniteGraphVertex i := fun j ↦ xVert i (j + (3 - i)) (Nat.le_add_left _ _)
    let fy : ℕ → InfiniteGraphVertex i := fun j ↦ yVert i (j + (3 - i)) (Nat.le_add_left _ _)
    ∀ v ∈ d.support,
      v ∈ (Finset.range (h + 1)).image fx ∨ v ∈ (Finset.range (h + 1)).image fy := by
  intro fx fy v hv
  have hdv_pos : 1 ≤ d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hle_wt : vertWeight i v ≤ h := by
    have hcoord : d v * vertWeight i v ≤ Finsupp.weight (vertWeight i) d := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      simpa only [smul_eq_mul] using Finset.single_le_sum
        (fun a _ ↦ Nat.zero_le (d a • vertWeight i a)) hv
    have := Nat.mul_le_mul_right (vertWeight i v) hdv_pos; omega
  rcases v with ⟨u, hu⟩; cases u with
  | x k =>
    have hk_le : k ≤ h := by simpa [vertWeight_def] using hle_wt
    have hk_ge : 3 - i ≤ k := by simpa using hu
    refine .inl (Finset.mem_image.mpr ⟨k - (3 - i), Finset.mem_range.mpr (by omega), ?_⟩)
    apply Subtype.ext; simp only [fx, xVert_val, PartVertex.x.injEq]; omega
  | y k =>
    have hk_le : k ≤ h := by simpa [vertWeight_def] using hle_wt
    have hk_ge : 3 - i ≤ k := by simpa using hu
    refine .inr (Finset.mem_image.mpr ⟨k - (3 - i), Finset.mem_range.mpr (by omega), ?_⟩)
    apply Subtype.ext; simp only [fy, yVert_val, PartVertex.y.injEq]; omega

/-- Substituting $x_j, y_j \mapsto X^j$ into the multivariate Euler product
$\prod_{v \in V(G_i^\infty)} (1 - v)$ yields `(infiniteEulerFactor R i) ^ 2` for `i ≤ 2`. -/
theorem subst_weightSubstMap_eulerFactorProd (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) :
    MvPowerSeries.subst (weightSubstMap R i) (eulerFactorProd (InfiniteGraphVertex i) R) =
      (infiniteEulerFactor R i) ^ 2 := by
  classical
  ext h
  let fx : ℕ → InfiniteGraphVertex i := fun j ↦ xVert i (j + (3 - i)) (Nat.le_add_left _ _)
  let fy : ℕ → InfiniteGraphVertex i := fun j ↦ yVert i (j + (3 - i)) (Nat.le_add_left _ _)
  let Sx : Finset (InfiniteGraphVertex i) := (Finset.range (h + 1)).image fx
  let Sy : Finset (InfiniteGraphVertex i) := (Finset.range (h + 1)).image fy
  let S : Finset (InfiniteGraphVertex i) := Sx ∪ Sy
  have hfx_inj : Function.Injective fx := fun _ _ heq ↦ by
    have hp := congrArg (fun v : InfiniteGraphVertex i ↦ v.1.part) heq
    simp only [fx, xVert_val, PartVertex.part_x] at hp; omega
  have hfy_inj : Function.Injective fy := fun _ _ heq ↦ by
    have hp := congrArg (fun v : InfiniteGraphVertex i ↦ v.1.part) heq
    simp only [fy, yVert_val, PartVertex.part_y] at hp; omega
  have hdisj : Disjoint Sx Sy := Finset.disjoint_left.mpr fun _ hvx hvy ↦ by
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hvx; obtain ⟨_, -, heq⟩ := Finset.mem_image.mp hvy
    have hv := congrArg Subtype.val heq; simp [fx, fy] at hv
  have hstab : PowerSeries.coeff h
      (MvPowerSeries.subst (weightSubstMap R i) (eulerFactorProd (InfiniteGraphVertex i) R)) =
      PowerSeries.coeff h (MvPowerSeries.subst (weightSubstMap R i)
        (∏ v ∈ S, (1 - (MvPowerSeries.X v : MvPowerSeries (InfiniteGraphVertex i) R)))) := by
    rw [← PowerSeries.coeff_coeToMvPowerSeries, ← PowerSeries.coeff_coeToMvPowerSeries,
      MvPowerSeries.coeff_subst (hasSubst_weightSubstMap R hi),
      MvPowerSeries.coeff_subst (hasSubst_weightSubstMap R hi)]
    refine finsum_congr fun d ↦ ?_
    rw [finsuppProd_weightSubstMap_eq_X_pow_weight, PowerSeries.coeff_coeToMvPowerSeries,
      PowerSeries.coeff_X_pow]
    by_cases hw : h = Finsupp.weight (vertWeight i) d
    · rw [coeff_prod_one_sub_X_of_support_subset R fun v hv ↦
        Finset.mem_union.mpr (support_subset_sublevel_union hw.symm v hv)]
    · rw [ite_eq_right hw, smul_zero, smul_zero]
  have hsubst_fin : MvPowerSeries.subst (weightSubstMap R i)
      (∏ v ∈ S, (1 - (MvPowerSeries.X v : MvPowerSeries (InfiniteGraphVertex i) R))) =
      (∏ j ∈ Finset.range (h + 1), (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i)))) ^ 2 := by
    let φ := MvPowerSeries.substAlgHom (R := R) (hasSubst_weightSubstMap R hi)
    rw [← MvPowerSeries.substAlgHom_apply (R := R) (hasSubst_weightSubstMap R hi), map_prod]
    have hfac : ∀ v : InfiniteGraphVertex i,
        φ (1 - (MvPowerSeries.X v : MvPowerSeries (InfiniteGraphVertex i) R)) =
          1 - weightSubstMap R i v := fun v ↦ by rw [map_sub, map_one, MvPowerSeries.substAlgHom_X]
    simp only [φ] at hfac; simp only [hfac]
    rw [Finset.prod_union hdisj, Finset.prod_image fun _ _ _ _ heq ↦ hfx_inj heq,
      Finset.prod_image fun _ _ _ _ heq ↦ hfy_inj heq, sq]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ by simp [fx])
      (Finset.prod_congr rfl fun j _ ↦ by simp [fy])
  rw [hstab, hsubst_fin, coeff_infiniteEulerFactor_sq, Finset.prod_pow]

/-- Over a Hausdorff space `R`, substituting $x_j, y_j \mapsto X^j$ into
`eulerFactorProd (InfiniteGraphVertex i) R` yields `∏' j : ℕ, (1 - X ^ (j + (3 - i))) ^ 2` for
`i ≤ 2`. -/
theorem subst_weightSubstMap_eulerFactorProd_eq_tprod_sq (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i ≤ 2) :
    MvPowerSeries.subst (weightSubstMap R i) (eulerFactorProd (InfiniteGraphVertex i) R) =
      ∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2 := by
  rw [subst_weightSubstMap_eulerFactorProd R hi, (hasProd_one_sub_X_pow_shift_sq R i).tprod_eq]

/-! ### 3. Neighborly Hilbert-Poincare series identities and constant-term discrepancy -/

/-- Weighted product identity for `weightedMultigradedHilbertSeries`: over `[Nontrivial K]` and for
`i ≤ 2`, multiplying $\mathcal{H}^w_{\mathcal{P}_i}(X)$ by `(infiniteEulerFactor R i) ^ 2` yields
$S_i^w(X, -1)$. -/
theorem weightedMultigradedHilbertSeries_mul_infiniteEulerFactor_sq (K : Type*) [CommRing K]
    [Nontrivial K] (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ 2) :
    weightedMultigradedHilbertSeries K R i * (infiniteEulerFactor R i) ^ 2 =
      weightedSubgraphEvalNegOne R i := by
  rw [weightedMultigradedHilbertSeries_def, ← subst_weightSubstMap_eulerFactorProd R hi,
    ← MvPowerSeries.subst_mul (R := R) (hasSubst_weightSubstMap R hi),
    multigradedHilbertSeries_mul_eulerFactorProd_eq_subgraphEvalSeries_neg_one K R
      (infiniteNeighborlyGraph i), ← weightedSubgraphEvalNegOne_def]

/-- Topology-free product form of the neighborly Hilbert-Poincare series identity: over any field
`K` and commutative ring `R`, for $i \in \{1, 2\}$, multiplying $\mathcal{HP}_{\mathcal{P}_i}(X)$
by `(infiniteEulerFactor R i) ^ 2` yields the signed neighborly partition generating series. -/
theorem hilbertPoincareSeries_polarized_mul_infiniteEulerFactor_sq (K : Type*) [Field K]
    (R : Type*) [CommRing R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    hilbertPoincareSeries K R (polarizedGrading K i) * (infiniteEulerFactor R i) ^ 2 =
      PowerSeries.mk fun n ↦ ∑ p ∈ neighborlyPartitions i n, (neighborlySignature p : R) := by
  rw [hilbertPoincareSeries_polarized_eq_weightedMultigradedHilbertSeries K R (by omega),
    weightedMultigradedHilbertSeries_mul_infiniteEulerFactor_sq K R (by omega),
    neighborlyGeneratingSeries_eq_weightedSubgraphEvalNegOne R hi]

/-- Infinite-product (`tprod`) form of the neighborly Hilbert-Poincare series product identity over
a Hausdorff ring `R` for $i \in \{1, 2\}$. -/
theorem hilbertPoincareSeries_polarized_mul_tprod_sq (K : Type*) [Field K] (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    hilbertPoincareSeries K R (polarizedGrading K i) *
        (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2) =
      PowerSeries.mk fun n ↦ ∑ p ∈ neighborlyPartitions i n, (neighborlySignature p : R) := by
  rw [(hasProd_one_sub_X_pow_shift_sq R i).tprod_eq,
    hilbertPoincareSeries_polarized_mul_infiniteEulerFactor_sq K R hi]

/-- Rational quotient (`PowerSeries.invOfUnit`) form of the neighborly Hilbert-Poincare series
identity over a Hausdorff ring `R` for $i \in \{1, 2\}$, summing over all $n \ge 0$. -/
theorem hilbertPoincareSeries_polarized_eq_neighborly_mul_invOfUnit (K : Type*) [Field K]
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    hilbertPoincareSeries K R (polarizedGrading K i) =
      (PowerSeries.mk fun n ↦ ∑ p ∈ neighborlyPartitions i n, (neighborlySignature p : R)) *
        PowerSeries.invOfUnit (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2) 1 := by
  set P : R⟦X⟧ := ∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2
  have hconst : PowerSeries.constantCoeff P = ((1 : Rˣ) : R) :=
    (Units.val_one (α := R)).symm ▸ constantCoeff_tprod_one_sub_X_pow_shift_sq R (by omega)
  rw [← mul_one (hilbertPoincareSeries K R (polarizedGrading K i)),
    ← PowerSeries.mul_invOfUnit P 1 hconst, ← mul_assoc,
    hilbertPoincareSeries_polarized_mul_tprod_sq K R hi]

/-- Unconditional `tsum` quotient form of the neighborly Hilbert-Poincare series identity over all
pairs `(n, p)` with `n : ℕ` and `p ∈ neighborlyPartitions i n` for $i \in \{1, 2\}$. -/
theorem hilbertPoincareSeries_polarized_eq_tsum_neighborly_mul_invOfUnit (K : Type*) [Field K]
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    hilbertPoincareSeries K R (polarizedGrading K i) =
      (∑' q : (n : ℕ) × {p : n.Partition // p ∈ neighborlyPartitions i n},
        PowerSeries.C (neighborlySignature q.2.1 : R) * (PowerSeries.X : R⟦X⟧) ^ q.1) *
        PowerSeries.invOfUnit (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2) 1 := by
  rw [(hasSum_neighborlySignature_eq_weightedSubgraphEvalNegOne R hi).tsum_eq,
    ← neighborlyGeneratingSeries_eq_weightedSubgraphEvalNegOne R hi,
    hilbertPoincareSeries_polarized_eq_neighborly_mul_invOfUnit K R hi]

/-- Positive-`n` `1 + tsum` quotient form of the neighborly Hilbert-Poincare series identity over
a Hausdorff ring `R` for $i \in \{1, 2\}$, separating the degree-`0` constant term `1` from the
sum over `(n : ℕ+) × {p // p ∈ neighborlyPartitions i n}`. -/
theorem hilbertPoincareSeries_polarized_eq_one_add_tsum_pos_neighborly_mul_invOfUnit
    (K : Type*) [Field K] (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {i : ℕ}
    (hi : i = 1 ∨ i = 2) :
    hilbertPoincareSeries K R (polarizedGrading K i) =
      (1 + ∑' q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ neighborlyPartitions i n},
        PowerSeries.C (neighborlySignature q.2.1 : R) * (PowerSeries.X : R⟦X⟧) ^ (q.1 : ℕ)) *
        PowerSeries.invOfUnit (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2) 1 := by
  rw [one_add_tsum_pos_neighborlySignature_eq_weightedSubgraphEvalNegOne R hi,
    ← neighborlyGeneratingSeries_eq_weightedSubgraphEvalNegOne R hi,
    hilbertPoincareSeries_polarized_eq_neighborly_mul_invOfUnit K R hi]

/-- Constant-term discrepancy witness over $K = \mathbb{Q}$ and $R = \mathbb{Z}$: for
$i \in \{1, 2\}$, omitting $n = 0$ from the neighborly partition numerator yields constant
coefficient $0$, whereas $\mathcal{HP}_{\mathcal{P}_i}(X)$ has constant coefficient
$\dim_{\mathbb{Q}} \mathcal{P}_{i, 0} = 1$, so the two series in $\mathbb{Z}\llbracket X \rrbracket$
are unequal. -/
theorem hilbertPoincareSeries_polarized_ne_posNeighborly_mul_invOfUnit {i : ℕ}
    (hi : i = 1 ∨ i = 2) :
    hilbertPoincareSeries ℚ ℤ (polarizedGrading ℚ i) ≠
      (PowerSeries.mk fun n ↦
        if n = 0 then (0 : ℤ) else ∑ p ∈ neighborlyPartitions i n, neighborlySignature p) *
        PowerSeries.invOfUnit (∏' j : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + (3 - i))) ^ 2) 1 := by
  intro heq; have hc := congrArg PowerSeries.constantCoeff heq
  have hc0 : PowerSeries.constantCoeff (PowerSeries.mk fun n ↦
      if n = 0 then (0 : ℤ) else ∑ p ∈ neighborlyPartitions i n, neighborlySignature p) = 0 := by
    simpa only [Int.cast_id] using constantCoeff_posNeighborlySeries ℤ i
  rw [constantCoeff_hilbertPoincareSeries_polarized ℚ ℤ (by omega), map_mul, hc0, zero_mul] at hc
  exact one_ne_zero hc

/-- Positive-`n` `tsum` form of the constant-term discrepancy witness over $K = \mathbb{Q}$ and
$R = \mathbb{Z}$ for $i \in \{1, 2\}$. -/
theorem hilbertPoincareSeries_polarized_ne_tsum_pos_neighborly_mul_invOfUnit {i : ℕ}
    (hi : i = 1 ∨ i = 2) :
    hilbertPoincareSeries ℚ ℤ (polarizedGrading ℚ i) ≠
      (∑' q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ neighborlyPartitions i n},
        PowerSeries.C (neighborlySignature q.2.1) * (PowerSeries.X : ℤ⟦X⟧) ^ (q.1 : ℕ)) *
        PowerSeries.invOfUnit (∏' j : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + (3 - i))) ^ 2) 1 := by
  have htsum : (∑' q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ neighborlyPartitions i n},
        PowerSeries.C (neighborlySignature q.2.1) * (PowerSeries.X : ℤ⟦X⟧) ^ (q.1 : ℕ)) =
      PowerSeries.mk fun n ↦
        if n = 0 then (0 : ℤ) else ∑ p ∈ neighborlyPartitions i n, neighborlySignature p := by
    simpa only [Int.cast_id] using (hasSum_pos_neighborlySignature ℤ i).tsum_eq
  rw [htsum]; exact hilbertPoincareSeries_polarized_ne_posNeighborly_mul_invOfUnit hi

end Papers.arxiv_2201_02481

end
